# reproduce_tables.ps1
# Self-contained reproduction script for all numerical tables and analytical constants in Paper 4:
# "Asymmetric Harman--Buchstab Type-II Reductions, Top-Collar Principal-Character Clearance,
#  and Deleted-Pair Obstructions for Binary Goldbach under GRH"
#
# Reproduces:
#   - Table 1: Piecewise Gauss-Legendre Harman-Buchstab Type-II sub-window lower bounds under GRH
#              and exact analytical balanced-gap ceiling alpha_2 > 1 / (1 + exp(1/3)).
#   - Table 2: Explicit strictly non-negative minimum-L2 compensated deleted-pair pseudoprime b_n
#              and exact periodic Farey DFT Major-Arc vs. Top-Collar decomposition (2N = 4000, 10000).
#   - Table 3: Top-collar principal-character branch I_{chi_0} decay and zero-mean cross-modulus
#              cancellation ratio (Lambda vs. b_n) on [1/3, 0.451].

$ErrorActionPreference = "Stop"

$csharpCode = @"
using System;
using System.Collections.Generic;
using System.Numerics;

public class Paper4Reproduce
{
    // =========================================================================
    // PART 1: Piecewise Gauss-Legendre Harman-Buchstab Sieve Tree (Table 1)
    // =========================================================================
    const int NGRID = 20000;
    const double DU = 0.001;
    static double[] omegaTab = new double[NGRID + 1];
    static double[] f0Tab = new double[NGRID + 1];
    static double[] F0Tab = new double[NGRID + 1];

    static void InitSieveTables()
    {
        for (int i = 1000; i <= 2000; i++) omegaTab[i] = 1.0 / (i * DU);
        for (int i = 2001; i <= NGRID; i++)
        {
            double uPrev = (i - 1) * DU, uCur = i * DU;
            double rhs = 0.5 * (omegaTab[i - 1001] + omegaTab[i - 1000]);
            omegaTab[i] = (uPrev * omegaTab[i - 1] + DU * rhs) / uCur;
        }
        for (int i = 1; i <= 3000; i++)
        {
            double s = i * DU;
            F0Tab[i] = 2.0 / s;
            f0Tab[i] = (s <= 2.0) ? 0.0 : (2.0 * Math.Log(s - 1.0) / s);
        }
        for (int i = 3001; i <= NGRID; i++)
        {
            double sPrev = (i - 1) * DU, sCur = i * DU;
            double rhsF = 0.5 * (f0Tab[i - 1001] + f0Tab[i - 1000]);
            F0Tab[i] = (sPrev * F0Tab[i - 1] + DU * rhsF) / sCur;
            if (sCur <= 4.0) f0Tab[i] = 2.0 * Math.Log(sCur - 1.0) / sCur;
            else
            {
                double rhsf = 0.5 * (F0Tab[i - 1001] + F0Tab[i - 1000]);
                f0Tab[i] = (sPrev * f0Tab[i - 1] + DU * rhsf) / sCur;
            }
        }
    }

    static double Omega(double u)
    {
        if (u < 1.0 - 1e-12) return 0.0;
        if (u <= 2.0) return 1.0 / u;
        if (u >= NGRID * DU) return Math.Exp(-0.57721566490153286);
        double idx = u / DU; int i = (int)idx; double frac = idx - i;
        return omegaTab[i] * (1.0 - frac) + omegaTab[Math.Min(NGRID, i + 1)] * frac;
    }

    static double F0(double s)
    {
        if (s <= 0.0) return 1e18;
        if (s <= 3.0) return 2.0 / s;
        if (s >= NGRID * DU) return Math.Exp(-0.57721566490153286);
        double idx = s / DU; int i = (int)idx; double frac = idx - i;
        return F0Tab[i] * (1.0 - frac) + F0Tab[Math.Min(NGRID, i + 1)] * frac;
    }

    static double f0(double s)
    {
        if (s <= 2.0) return 0.0;
        if (s <= 4.0) return 2.0 * Math.Log(s - 1.0) / s;
        if (s >= NGRID * DU) return Math.Exp(-0.57721566490153286);
        double idx = s / DU; int i = (int)idx; double frac = idx - i;
        return f0Tab[i] * (1.0 - frac) + f0Tab[Math.Min(NGRID, i + 1)] * frac;
    }

    static double RefW(double uSum, double v)
    {
        if (1.0 - uSum < v - 1e-12) return 0.0;
        if (1.0 - uSum < 2.0 * v) return 1.0 / (1.0 - uSum);
        return (1.0 / v) * Omega((1.0 - uSum) / v);
    }

    static bool CoveredByTypeII(List<double> facs, double a1, double a2)
    {
        if (a2 <= a1) return false;
        int n = facs.Count, lim = 1 << n;
        for (int mask = 1; mask < lim; mask++)
        {
            double s = 0.0;
            for (int j = 0; j < n; j++) if (((mask >> j) & 1) != 0) s += facs[j];
            if ((s >= a1 - 1e-9 && s <= a2 + 1e-9) || (s >= (1.0 - a2) - 1e-9 && s <= (1.0 - a1) + 1e-9))
                return true;
        }
        return false;
    }

    static List<double> GetPieces(double lo, double hi, double uSum, double thetaI, double a1, double a2)
    {
        double[] raw = new double[] {
            lo, hi, a1, a2, 1.0 - a2, 1.0 - a1,
            a1 - uSum, a2 - uSum, (1.0 - a2) - uSum, (1.0 - a1) - uSum,
            0.5 * (1.0 - uSum), (1.0 - uSum) / 3.0, thetaI - uSum, (thetaI - uSum) / 3.0
        };
        Array.Sort(raw);
        var pts = new List<double>(raw.Length);
        pts.Add(lo);
        for (int i = 0; i < raw.Length; i++)
        {
            double x = raw[i];
            if (x > lo + 1e-7 && x < hi - 1e-7 && x - pts[pts.Count - 1] > 1e-7) pts.Add(x);
        }
        if (hi - pts[pts.Count - 1] > 1e-7) pts.Add(hi);
        return pts;
    }

    static double MinBranchLoss(List<double> facs, double uSum, double v, int sign, double thetaI, double a1, double a2,
                                double Kminus, double Kplus, bool useTypeIIOnEven, int depth, int maxDepth, double duStep)
    {
        if (1.0 - uSum < v - 1e-9) return 0.0;
        double wRef = RefW(uSum, v);
        double typeIILoss = 1e18;
        if (CoveredByTypeII(facs, a1, a2))
        {
            if (sign < 0) typeIILoss = Math.Max(0.0, (Kplus - 1.0) * wRef);
            else if (useTypeIIOnEven) typeIILoss = Math.Max(0.0, (1.0 - Kminus) * wRef);
            if (typeIILoss == 0.0) return 0.0;
        }
        double stopLoss;
        if (sign < 0)
        {
            double dirLoss = (uSum < thetaI - 1e-7) ? Math.Max(0.0, (1.0 / v) * F0((thetaI - uSum) / v) - wRef) : 1e18;
            stopLoss = Math.Min(dirLoss, 3.0 * wRef);
        }
        else
        {
            double lb = (uSum < thetaI - 1e-7) ? ((1.0 / v) * f0((thetaI - uSum) / v)) : 0.0;
            stopLoss = Math.Max(0.0, wRef - lb);
        }
        stopLoss = Math.Min(stopLoss, typeIILoss);
        if (depth >= maxDepth || (1.0 - uSum < 2.0 * v + 1e-7) || (uSum > thetaI - 0.010)) return stopLoss;

        double eps0 = 0.0005, uMax = Math.Min(v, 0.5 * (1.0 - uSum));
        if (uMax <= eps0 + 1e-7) return stopLoss;

        double expLoss = 0.0;
        var pieces = GetPieces(eps0, uMax, uSum, thetaI, a1, a2);
        const double gOff = 0.28867513459481288;
        for (int p = 0; p < pieces.Count - 1; p++)
        {
            double segA = pieces[p], segB = pieces[p + 1];
            int steps = Math.Max(1, (int)Math.Ceiling((segB - segA) / duStep));
            double h = (segB - segA) / steps;
            for (int s = 0; s < steps; s++)
            {
                double c0 = segA + s * h;
                for (int q = -1; q <= 1; q += 2)
                {
                    double uNext = c0 + (0.5 + q * gOff) * h;
                    facs.Add(uNext);
                    double sub = MinBranchLoss(facs, uSum + uNext, uNext, -sign, thetaI, a1, a2, Kminus, Kplus, useTypeIIOnEven, depth + 1, maxDepth, duStep * 2.5);
                    facs.RemoveAt(facs.Count - 1);
                    expLoss += (0.5 * h / uNext) * sub;
                }
                if (expLoss >= stopLoss) break;
            }
            if (expLoss >= stopLoss) break;
        }
        return Math.Min(stopLoss, expLoss);
    }

    static double HarmanLowerBound(double thetaI, double a1, double a2, double Kminus = 1.0, double Kplus = 1.0, bool useTypeIIOnEven = true, double gridH = 0.002, int maxDepth = 4)
    {
        double totalLoss = 0.0;
        var facs = new List<double>(6);
        var pieces = GetPieces(0.0005, 0.5, 0.0, thetaI, a1, a2);
        const double gOff = 0.28867513459481288;
        for (int p = 0; p < pieces.Count - 1; p++)
        {
            double segA = pieces[p], segB = pieces[p + 1];
            int steps = Math.Max(1, (int)Math.Ceiling((segB - segA) / gridH));
            double h = (segB - segA) / steps;
            for (int s = 0; s < steps; s++)
            {
                double c0 = segA + s * h;
                for (int q = -1; q <= 1; q += 2)
                {
                    double u1 = c0 + (0.5 + q * gOff) * h;
                    facs.Add(u1);
                    double loss = MinBranchLoss(facs, u1, u1, -1, thetaI, a1, a2, Kminus, Kplus, useTypeIIOnEven, 1, maxDepth, gridH * 1.5);
                    facs.RemoveAt(0);
                    totalLoss += (0.5 * h / u1) * loss;
                }
            }
        }
        return 1.0 - totalLoss;
    }

    // =========================================================================
    // PART 2 & 3: Explicit Pseudoprime b_n, Farey DFT, and Collar Split (Tables 2 & 3)
    // =========================================================================
    static bool[] Sieve(int maxN)
    {
        bool[] isP = new bool[maxN + 1];
        for (int i = 2; i <= maxN; i++) isP[i] = true;
        for (int i = 2; i * i <= maxN; i++)
            if (isP[i]) for (int j = i * i; j <= maxN; j += i) isP[j] = false;
        return isP;
    }

    static int Gcd(int a, int b) { while (b != 0) { int t = a % b; a = b; b = t; } return a; }

    static double[] SolveLinear(double[,] A, double[] b, int m)
    {
        double avgDiag = 0.0;
        for (int i = 0; i < m; i++) avgDiag += A[i, i];
        avgDiag = Math.Max(1.0, avgDiag / Math.Max(1, m));
        double[,] M = new double[m, m + 1];
        for (int i = 0; i < m; i++)
        {
            for (int j = 0; j < m; j++) M[i, j] = A[i, j];
            M[i, i] += 1e-8 * avgDiag;
            M[i, m] = b[i];
        }
        for (int col = 0; col < m; col++)
        {
            int piv = col; double best = Math.Abs(M[col, col]);
            for (int r = col + 1; r < m; r++)
                if (Math.Abs(M[r, col]) > best) { best = Math.Abs(M[r, col]); piv = r; }
            if (piv != col)
                for (int c = col; c <= m; c++) { double tmp = M[col, c]; M[col, c] = M[piv, c]; M[piv, c] = tmp; }
            double diag = M[col, col];
            if (Math.Abs(diag) < 1e-13) continue;
            for (int c = col; c <= m; c++) M[col, c] /= diag;
            for (int r = 0; r < m; r++)
            {
                if (r == col) continue;
                double f = M[r, col];
                if (Math.Abs(f) < 1e-15) continue;
                for (int c = col; c <= m; c++) M[r, c] -= f * M[col, c];
            }
        }
        double[] x = new double[m];
        for (int i = 0; i < m; i++) x[i] = M[i, m];
        return x;
    }

    struct FareyFrac : IComparable<FareyFrac>
    {
        public int a, q; public double val;
        public int CompareTo(FareyFrac other) { return val.CompareTo(other.val); }
    }

    static Complex EvalTrig(double[] seq, int maxIdx, double alpha, int twoN, bool shiftNeg2N)
    {
        double re = 0.0, im = 0.0;
        double w = 2.0 * Math.PI * alpha;
        double cw = Math.Cos(w), sw = Math.Sin(w);
        double cn = 1.0, sn = 0.0;
        for (int n = 1; n <= maxIdx; n++)
        {
            double nextC = cn * cw - sn * sw;
            double nextS = sn * cw + cn * sw;
            cn = nextC; sn = nextS;
            double v = seq[n];
            if (v != 0.0) { re += v * cn; im += v * sn; }
        }
        Complex s = new Complex(re, im);
        if (!shiftNeg2N) return s;
        double ang = -2.0 * Math.PI * twoN * alpha;
        return s * new Complex(Math.Cos(ang), Math.Sin(ang));
    }

    static void RunExplicitBnAndCollar(int twoN, int Q0)
    {
        bool[] isP = Sieve(twoN);
        double[] lam = new double[twoN];
        for (int p = 2; p < twoN; p++)
        {
            if (!isP[p]) continue;
            double lp = Math.Log(p);
            for (long pk = p; pk < twoN; pk *= p) lam[pk] = lp;
        }
        // Verify mod-3 vs mod-15 prime-only exact-progression impossibility (10 mod 15 has 0 primes, yet Sum(Lambda) >= ln 5 > 0):
        int p10Mod15 = 0; double lam10Mod15 = 0.0;
        for (int n = 10; n < twoN; n += 15) { if (isP[n]) p10Mod15++; lam10Mod15 += lam[n]; }
        if (p10Mod15 != 0 || lam10Mod15 < Math.Log(5.0))
            throw new Exception("Mod-3 vs Mod-15 prime-only progression obstruction check failed");

        double rTrue = 0.0;
        for (int n = 1; n < twoN; n++) rTrue += lam[n] * lam[twoN - n];

        // Strictly prime-supported (supp(b) subset Primes, 0 prime powers) randomized log(p):log(r) deleted-pair sequence b_n >= 0:
        Random rng = new Random(42);
        double[] bn = new double[twoN];
        for (int p = 2; p <= twoN / 2; p++)
        {
            int r = twoN - p;
            bool pPrime = isP[p], rPrime = (r < twoN) && isP[r];
            if (p == r)
            {
                bn[p] = 0.0;
            }
            else if (pPrime && rPrime)
            {
                double lp = Math.Log(p), lr = Math.Log(r), tot = lp + lr;
                if (rng.NextDouble() < lp / tot) { bn[p] = tot; bn[r] = 0.0; }
                else { bn[p] = 0.0; bn[r] = tot; }
            }
            else
            {
                if (pPrime) bn[p] = Math.Log(p);
                if (rPrime && r > twoN / 2) bn[r] = Math.Log(r);
            }
        }

        double minBn = 1e18;
        int negCount = 0, nonPrimeSupp = 0;
        for (int n = 1; n < twoN; n++)
        {
            if (bn[n] < 0.0) negCount++;
            if (bn[n] > 0.0)
            {
                if (!isP[n]) nonPrimeSupp++;
                if (bn[n] < minBn) minBn = bn[n];
            }
        }
        if (negCount != 0 || nonPrimeSupp != 0)
            throw new Exception("b_n must be strictly non-negative and supported exclusively on primes");

        double normScale = Math.Sqrt(twoN) * Math.Log(twoN);
        double maxLowModErr = 0.0;
        int linTests = 0;
        for (int q = 2; q <= Math.Max(Q0, 20); q++)
            for (int r = 0; r < q; r++)
            {
                linTests++;
                double err = 0.0;
                for (int n = (r == 0 ? q : r); n < twoN; n += q) err += (bn[n] - lam[n]);
                if (Math.Abs(err) > maxLowModErr) maxLowModErr = Math.Abs(err);
            }
        double rBn = 0.0;
        for (int n = 1; n < twoN; n++) rBn += bn[n] * bn[twoN - n];
        if (rBn != 0.0) throw new Exception("Expected R_b(2N) == 0");

        int Qmax = (int)Math.Floor(Math.Sqrt(twoN));
        double maxTwistLam = 0.0, maxTwistBn = 0.0;
        for (int q = Q0 + 1; q <= Math.Min(2 * Qmax, 120); q++)
            for (int a = 1; a < q; a++)
            {
                if (Gcd(a, q) != 1) continue;
                double alpha = (double)a / q;
                double sL = EvalTrig(lam, twoN - 1, alpha, twoN, false).Magnitude / (Math.Sqrt(q) * normScale);
                double sB = EvalTrig(bn, twoN - 1, alpha, twoN, false).Magnitude / (Math.Sqrt(q) * normScale);
                if (sL > maxTwistLam) maxTwistLam = sL;
                if (sB > maxTwistBn) maxTwistBn = sB;
            }

        // Exact periodic DFT Farey mediant dissection (N_DFT = 2 * twoN)
        var fracs = new List<FareyFrac>();
        for (int q = 1; q <= Qmax; q++)
            for (int a = 0; a < q; a++)
                if (Gcd(a, q) == 1) fracs.Add(new FareyFrac { a = a, q = q, val = (double)a / q });
        fracs.Sort();
        int F = fracs.Count;
        double[] leftB = new double[F], rightB = new double[F];
        for (int i = 0; i < F; i++)
        {
            FareyFrac cur = fracs[i];
            FareyFrac nxt = (i + 1 < F) ? fracs[i + 1] : new FareyFrac { a = 1, q = 1, val = 1.0 };
            double medR = (double)(cur.a + nxt.a) / (cur.q + nxt.q);
            rightB[i] = medR;
            if (i + 1 < F) leftB[i + 1] = medR;
        }
        FareyFrac last = fracs[F - 1];
        leftB[0] = (double)(last.a - last.q + 0) / (last.q + 1); // negative wraparound mediant (last - 1) and 0/1

        int Ndft = 2 * twoN;
        double majLam = 0.0, colLam = 0.0, majBn = 0.0, colBn = 0.0;
        int fIdx = 0;
        for (int k = 0; k < Ndft; k++)
        {
            double alpha = (double)k / Ndft;
            int qAssigned;
            if (alpha >= rightB[F - 1]) qAssigned = 1; // wraps into arc around 1/1 == 0/1 (q = 1)
            else
            {
                while (fIdx + 1 < F && alpha >= rightB[fIdx]) fIdx++;
                qAssigned = fracs[fIdx].q;
            }
            Complex sL = EvalTrig(lam, twoN - 1, alpha, twoN, false);
            Complex sB = EvalTrig(bn, twoN - 1, alpha, twoN, false);
            double ang = -2.0 * Math.PI * twoN * alpha;
            Complex eShift = new Complex(Math.Cos(ang), Math.Sin(ang));
            double vL = (sL * sL * eShift).Real / Ndft;
            double vB = (sB * sB * eShift).Real / Ndft;
            if (qAssigned <= Q0) { majLam += vL; majBn += vB; }
            else { colLam += vL; colBn += vB; }
        }

        // Collar principal vs non-principal decomposition on (Lambda - Lambda_I) and (bn - Lambda_I)
        int U = (int)Math.Floor(Math.Pow(twoN, 1.0 / 3.0));
        int[] mu = new int[U + 1]; mu[1] = 1;
        for (int i = 1; i <= U; i++) for (int j = 2 * i; j <= U; j += i) mu[j] -= mu[i];
        double[] lamI = new double[twoN];
        for (int d = 1; d <= U; d++) if (mu[d] != 0) for (int k = 2; d * k < twoN; k++) lamI[d * k] += mu[d] * Math.Log(k);
        double[] resLam = new double[twoN], resBn = new double[twoN];
        for (int n = 1; n < twoN; n++) { resLam[n] = lam[n] - lamI[n]; resBn[n] = bn[n] - lamI[n]; }

        double[] g9x = new double[] { -0.9681602395, -0.8360311073, -0.6133714327, -0.3242534234, 0.0, 0.3242534234, 0.6133714327, 0.8360311073, 0.9681602395 };
        double[] g9w = new double[] {  0.0812743884,  0.1806481607,  0.2606106964,  0.3123470770, 0.3302393550, 0.3123470770, 0.2606106964, 0.1806481607, 0.0812743884 };

        double chi0RL = 0.0, npRL = 0.0, absRL = 0.0;
        double chi0RB = 0.0, npRB = 0.0, absRB = 0.0;
        for (int q = Q0 + 1; q <= Qmax; q++)
        {
            double Bq = 1.0 / (2.0 * q * Math.Sqrt(twoN));
            var cop = new List<int>();
            for (int a = 1; a <= q; a++) if (Gcd(a, q) == 1) cop.Add(a);
            int phi = cop.Count;
            double qC_RL = 0.0, qN_RL = 0.0, qC_RB = 0.0, qN_RB = 0.0;
            for (int g = 0; g < 9; g++)
            {
                double beta = g9x[g] * Bq, w = g9w[g] * Bq;
                Complex avgDL = Complex.Zero, avgDB = Complex.Zero;
                var dL = new Complex[phi]; var dB = new Complex[phi];
                var wRL = new Complex[phi]; var wRB = new Complex[phi];
                for (int idx = 0; idx < phi; idx++)
                {
                    double alpha = (double)cop[idx] / q + beta;
                    dL[idx] = EvalTrig(lam, twoN - 1, alpha, twoN, true);
                    dB[idx] = EvalTrig(bn, twoN - 1, alpha, twoN, true);
                    wRL[idx] = EvalTrig(resLam, twoN - 1, alpha, twoN, false);
                    wRB[idx] = EvalTrig(resBn, twoN - 1, alpha, twoN, false);
                    avgDL += dL[idx]; avgDB += dB[idx];
                }
                avgDL /= phi; avgDB /= phi;
                for (int idx = 0; idx < phi; idx++)
                {
                    qC_RL += w * (avgDL * wRL[idx]).Real;
                    qN_RL += w * ((dL[idx] - avgDL) * wRL[idx]).Real;
                    qC_RB += w * (avgDB * wRB[idx]).Real;
                    qN_RB += w * ((dB[idx] - avgDB) * wRB[idx]).Real;
                }
            }
            chi0RL += qC_RL; npRL += qN_RL; absRL += Math.Abs(qN_RL);
            chi0RB += qC_RB; npRB += qN_RB; absRB += Math.Abs(qN_RB);
        }

        Console.WriteLine(String.Format("\n--- [Tables 2 & 3] Target 2N = {0} (Q0 = {1}, Q_Farey = {2}) ---", twoN, Q0, Qmax));
        Console.WriteLine(String.Format("  10 mod 15: primes = {0}, Sum(Lambda) = {1:F4} > 0 | Prime-only b_n: nonPrimeSupp = {2}, min_S(b_n) = {3:+0.0000;-0.0000}, R_b(2N) = {4:F6}",
            p10Mod15, lam10Mod15, nonPrimeSupp, minBn, rBn));
        Console.WriteLine(String.Format("  Max progression dev (q <= {0}, {1} classes): {2:F2} = {3:F4} * sqrt(2N) log(2N)",
            Math.Max(Q0, 20), linTests, maxLowModErr, maxLowModErr / normScale));
        Console.WriteLine(String.Format("  Max collar twist |S(a/q)|/(sqrt(q*2N) log 2N): Lambda = {0:F4} vs b_n = {1:F4}", maxTwistLam, maxTwistBn));
        Console.WriteLine(String.Format("  Farey DFT Lambda: Major = {0,10:+0.00;-0.00}, Collar = {1,10:+0.00;-0.00}, Sum = {2,10:F2} (True = {3:F2})", majLam, colLam, majLam + colLam, rTrue));
        Console.WriteLine(String.Format("  Farey DFT b_n   : Major = {0,10:+0.00;-0.00}, Collar = {1,10:+0.00;-0.00}, Sum = {2,10:F2}", majBn, colBn, majBn + colBn));
        Console.WriteLine(String.Format("  Collar (Lambda - Lambda_I): I_chi0/(2N) = {0:+0.000;-0.000}, Cross-q cancel |Sum M_q|/Sum|M_q| = {1:F3}", chi0RL / twoN, Math.Abs(npRL) / Math.Max(1e-12, absRL)));
        Console.WriteLine(String.Format("  Collar (b_n    - Lambda_I): I_chi0/(2N) = {0:+0.000;-0.000}, Cross-q cancel |Sum M_q|/Sum|M_q| = {1:F3}", chi0RB / twoN, Math.Abs(npRB) / Math.Max(1e-12, absRB)));
    }

    public static void Main()
    {
        InitSieveTables();
        double alphaCeiling = 1.0 / (1.0 + Math.Exp(1.0 / 3.0));
        double gapCeiling = 0.5 - alphaCeiling;
        Console.WriteLine("=== [Paper 4 Reproduction] Table 1: Unconditional ZFC Harman-Buchstab Windows & One-Sided K+_crit ===");
        Console.WriteLine(String.Format("  Analytical balanced-gap ceiling: alpha_2 > 1/(1+e^(1/3)) = {0:F6} (max gap delta_0 < {1:F6})", alphaCeiling, gapCeiling));

        double[][] wins = new double[][] {
            new double[] { 0.50, 0.0, 0.0 },
            new double[] { 0.50 + 1.0/82.0, 0.0, 0.0 },
            new double[] { 0.50, 0.250, 0.419 },
            new double[] { 0.50, 1.0/3.0, 0.451 },
            new double[] { 0.50, 0.359, 0.476 },
            new double[] { 0.50, 1.0/3.0, 0.480 },
            new double[] { 0.50, 1.0/3.0, 0.500 },
            new double[] { 0.50, 1.0/6.0, 0.451 },
            new double[] { 0.50, 1.0/6.0, 0.500 }
        };
        foreach (var w in wins)
        {
            double th = w[0], a1 = w[1], a2 = w[2];
            double lb = HarmanLowerBound(th, a1, a2);
            double gap = (a2 > a1) ? (0.5 - a2) : double.NaN;
            double epsCrit = double.NaN, kCrit = double.NaN;
            if (lb > 0.0)
            {
                double loE = 0.0, hiE = 1.0;
                for (int it = 0; it < 20; it++) { double mid = 0.5 * (loE + hiE); if (HarmanLowerBound(th, a1, a2, 1.0 - mid, 1.0 + mid, true) > 0.0) loE = mid; else hiE = mid; }
                epsCrit = loE;
                if (HarmanLowerBound(th, a1, a2, 0.0, 1.0, false) > 0.0)
                {
                    double loK = 1.0, hiK = 2.0;
                    for (int it = 0; it < 20; it++) { double mid = 0.5 * (loK + hiK); if (HarmanLowerBound(th, a1, a2, 0.0, mid, false) > 0.0) loK = mid; else hiK = mid; }
                    kCrit = loK;
                }
            }
            Console.WriteLine(String.Format("  theta_I = {0:F5} | Window [{1:F4}, {2:F4}] | gap = {3,6:F4} | LB = {4:+0.0000;-0.0000} | eps_crit = {5,6:F4} | OneSided K+_crit = {6,6:F4}",
                th, a1, a2, gap, lb, epsCrit, kCrit));
        }

        Console.WriteLine("\n=== [Paper 4 Reproduction] Tables 2 & 3: Explicit Pseudoprime b_n & Collar Decomposition ===");
        RunExplicitBnAndCollar(4000, 10);
        RunExplicitBnAndCollar(10000, 14);

        Console.WriteLine("\n=== [Paper 4 Reproduction] Table 4: Subblock De-Dilution, Rough-Kernel V_{z*} Centering & Zero-Float BigRat Cert ===");
        RunTable4SubblockTier1();
        RunZeroFloatBigRatK23Cert();
        RunOmega3BalancedFreeSubdomainCheck();
        RunEvenNodeWfPackingAndBfiAbsorbentCheck();
    }

    static bool CanPack2Way(double u1, double u2, double t1, double t2)
    {
        return (u1 + u2 <= t1 + 1e-12) || (u1 + u2 <= t2 + 1e-12)
            || (u1 <= t1 + 1e-12 && u2 <= t2 + 1e-12) || (u2 <= t1 + 1e-12 && u1 <= t2 + 1e-12);
    }

    static bool CanPack3Way(double u1, double u2, double t1, double t2, double t3)
    {
        double[] t = new double[] { t1, t2, t3 };
        for (int b1 = 0; b1 < 3; b1++)
            for (int b2 = 0; b2 < 3; b2++)
            {
                if (b1 == b2 && u1 + u2 <= t[b1] + 1e-12) return true;
                if (b1 != b2 && u1 <= t[b1] + 1e-12 && u2 <= t[b2] + 1e-12) return true;
            }
        return false;
    }

    static void RunEvenNodeWfPackingAndBfiAbsorbentCheck()
    {
        Random rng = new Random(20261212);
        double vt = 0.60;
        for (int tr = 0; tr < 1000; tr++)
        {
            double u1 = 0.02 + 0.33 * rng.NextDouble();
            double u2 = 0.005 + (u1 - 0.005) * rng.NextDouble();
            if (u1 + u2 >= vt - 0.001) continue;
            bool law2 = (2.0 * u1 <= vt + 1e-12) && (u1 + 2.0 * u2 <= vt + 1e-12);
            bool ok2 = CanPack2Way(u1, u2, 0.5 * vt, 0.5 * vt) && CanPack2Way(u1, u2, 0.5 * (vt - u1), 0.5 * (vt + u1));
            for (int s = 0; s <= 20 && ok2; s++) { double t1 = vt * s / 20.0; if (!CanPack2Way(u1, u2, t1, vt - t1)) ok2 = false; }
            if (law2 != ok2) throw new Exception("K=2 WF packing IFF check failed");

            bool law3 = (3.0 * u1 <= vt + 1e-12) && (u1 + 3.0 * u2 <= vt + 1e-12);
            bool ok3 = CanPack3Way(u1, u2, vt / 3.0, vt / 3.0, vt / 3.0);
            if (ok3 && u1 + 3.0 * u2 > vt)
            {
                double del = 0.25 * (u1 + 3.0 * u2 - vt);
                if (u2 - del >= 0.0 && !CanPack3Way(u1, u2, u2 - del, u2 - del, vt - 2.0 * u2 + 2.0 * del)) ok3 = false;
            }
            for (int s1 = 0; s1 <= 10 && ok3; s1++)
                for (int s2 = s1; s1 + s2 <= 20 && ok3; s2++)
                {
                    double t1 = vt * s1 / 30.0, t2 = vt * s2 / 30.0;
                    if (!CanPack3Way(u1, u2, t1, t2, vt - t1 - t2)) ok3 = false;
                }
            if (law3 != ok3) throw new Exception("K=3 WF packing IFF check failed");
        }
        double lbBfi5 = HarmanLowerBound(0.50, 1.0 / 7.0, 3.0 / 7.0, 0.0, 1.0, false, 0.004, 5);
        double limBfi = 1.0 - 3.0 * Math.Log(4.0 / 3.0);
        if (Math.Abs(lbBfi5 - limBfi) > 0.002) throw new Exception("BFI [1/7, 3/7] absorbent limit check failed");
        Console.WriteLine(String.Format("  [Even-Node K=2,3 WF Packing IFF & BFI [1/7,3/7] Absorbent Check] 1000/1000 IFF splits PASS | BFI [1/7,3/7] 1-Sided LB = {0:+0.0000} (1 - 3 log(4/3) = {1:+0.0000})",
            lbBfi5, limBfi));
    }

    static void RunOmega3BalancedFreeSubdomainCheck()
    {
        double eta = 1.0 / 6.0;
        int N1 = 36, N2 = 36;
        double h1 = (1.0 / 3.0 - eta) / N1;
        double c3Tot = 0.0, c3Bal = 0.0, c3Mid = 0.0, c3Skew = 0.0, c3Bfi = 0.0;
        double cap = 0.5 * (1.0 - eta), hiMid = 0.5 * (1.0 + eta);
        for (int i = 0; i < N1; i++)
        {
            double u1 = eta + (i + 0.5) * h1;
            double u2Max = 0.5 * (1.0 - u1);
            if (u2Max <= u1) continue;
            double h2 = (u2Max - u1) / N2;
            for (int j = 0; j < N2; j++)
            {
                double u2 = u1 + (j + 0.5) * h2;
                double u3 = 1.0 - u1 - u2;
                double w = (h1 * h2) / (u1 * u2 * u3);
                c3Tot += w;
                if (u3 <= cap) c3Bal += w;
                else if (u3 < hiMid) c3Mid += w;
                else c3Skew += w;
                if ((u2 >= 5.0 / 24.0 && u2 <= 5.0 / 12.0) || (u3 >= 5.0 / 24.0 && u3 <= 5.0 / 12.0) || (u1 + u2 >= 5.0 / 24.0 && u1 + u2 <= 5.0 / 12.0))
                    c3Bfi += w;
            }
        }
        if (Math.Abs(c3Bfi - c3Tot) > 1e-10) throw new Exception("Omega=3 [5/24, 5/12] cover check failed");
        Console.WriteLine(String.Format("  [Omega=3 Balanced-Free 3-Subdomain Cover @ eta=1/6] c3={0:F4} (bal={1:F4}, mid={2:F4}, skew={3:F4}) | [5/24,5/12] subset [1/7,3/7] coverage = {4:F2}%",
            c3Tot, c3Bal, c3Mid, c3Skew, 100.0 * c3Bfi / c3Tot));
    }

    struct BigRatLocal : IComparable<BigRatLocal>
    {
        public BigInteger Num, Den;
        public BigRatLocal(BigInteger n, BigInteger d)
        {
            if (d.Sign < 0) { n = -n; d = -d; }
            if (n.IsZero) { Num = BigInteger.Zero; Den = BigInteger.One; }
            else { BigInteger g = BigInteger.GreatestCommonDivisor(BigInteger.Abs(n), d); Num = n / g; Den = d / g; }
        }
        public static BigRatLocal FromInt(long n) { return new BigRatLocal(new BigInteger(n), BigInteger.One); }
        public static BigRatLocal operator +(BigRatLocal a, BigRatLocal b) { return new BigRatLocal(a.Num * b.Den + b.Num * a.Den, a.Den * b.Den); }
        public static BigRatLocal operator -(BigRatLocal a, BigRatLocal b) { return new BigRatLocal(a.Num * b.Den - b.Num * a.Den, a.Den * b.Den); }
        public static BigRatLocal operator *(BigRatLocal a, BigRatLocal b) { return new BigRatLocal(a.Num * b.Num, a.Den * b.Den); }
        public static BigRatLocal operator /(BigRatLocal a, BigRatLocal b) { return new BigRatLocal(a.Num * b.Den, a.Den * b.Num); }
        public int CompareTo(BigRatLocal other) { return (Num * other.Den).CompareTo(other.Num * Den); }
        public static BigRatLocal Max(BigRatLocal a, BigRatLocal b) { return (a.CompareTo(b) >= 0) ? a : b; }
        public static BigRatLocal Min(BigRatLocal a, BigRatLocal b) { return (a.CompareTo(b) <= 0) ? a : b; }
        public string Approx8()
        {
            BigInteger sc = BigInteger.Pow(10, 8), v = (BigInteger.Abs(Num) * sc) / Den;
            string s = v.ToString().PadLeft(9, '0');
            return s.Substring(0, s.Length - 8) + "." + s.Substring(s.Length - 8);
        }
    }

    static void RunZeroFloatBigRatK23Cert()
    {
        BigRatLocal log2Lo = BigRatLocal.FromInt(0); BigInteger p3 = 3;
        for (int k = 0; k <= 9; k++) { log2Lo = log2Lo + new BigRatLocal(2, (2 * k + 1) * p3); p3 *= 9; }
        BigRatLocal log2Hi = log2Lo + new BigRatLocal(18, 168 * p3);
        BigRatLocal log54Hi = BigRatLocal.FromInt(0); BigInteger p9 = 9;
        for (int k = 0; k <= 5; k++) { log54Hi = log54Hi + new BigRatLocal(2, (2 * k + 1) * p9); p9 *= 81; }
        log54Hi = log54Hi + new BigRatLocal(162, 1040 * p9);
        BigRatLocal c2Hi = (BigRatLocal.FromInt(2) * log2Hi) + log54Hi;
        BigRatLocal c5Hi = new BigRatLocal(6480, 3732480); // 1 / 576
        BigRatLocal lo = new BigRatLocal(1, 6), h8 = new BigRatLocal(1, 96), half = new BigRatLocal(1, 2), one = BigRatLocal.FromInt(1);
        BigRatLocal c4Hi = BigRatLocal.FromInt(0); int b4 = 0;
        for (int i = 0; i < 8; i++)
        {
            BigRatLocal a1 = lo + (BigRatLocal.FromInt(i) * h8), b1 = a1 + h8;
            for (int j = i; j < 16; j++)
            {
                BigRatLocal a2 = lo + (BigRatLocal.FromInt(j) * h8), b2 = a2 + h8;
                if ((a1 + (BigRatLocal.FromInt(3) * a2)).CompareTo(one) >= 0) break;
                for (int k = j; k < 24; k++)
                {
                    BigRatLocal a3 = lo + (BigRatLocal.FromInt(k) * h8), b3 = a3 + h8;
                    if ((a1 + a2 + (BigRatLocal.FromInt(2) * a3)).CompareTo(one) >= 0) break;
                    BigRatLocal u3Cap = BigRatLocal.Min(b3, half * (one - a1 - a2));
                    if (u3Cap.CompareTo(a3) <= 0) continue;
                    BigRatLocal mult = (i == j && j == k) ? new BigRatLocal(1, 6) : ((i == j || j == k) ? half : one);
                    if (u3Cap.CompareTo(b3) < 0 && j == k) mult = one;
                    BigRatLocal minU4 = BigRatLocal.Max(a3, one - b1 - b2 - u3Cap);
                    c4Hi = c4Hi + ((h8 * h8 * (u3Cap - a3) * mult) / (a1 * a2 * a3 * minU4)); b4++;
                }
            }
        }
        BigRatLocal h3 = new BigRatLocal(1, 384), c3Hi = BigRatLocal.FromInt(0);
        for (int i = 0; i < 64; i++)
        {
            BigRatLocal a1 = lo + (BigRatLocal.FromInt(i) * h3), b1 = a1 + h3;
            for (int j = i; j < 192; j++)
            {
                BigRatLocal a2 = lo + (BigRatLocal.FromInt(j) * h3), b2 = a2 + h3;
                if ((a1 + (BigRatLocal.FromInt(2) * a2)).CompareTo(one) >= 0) break;
                BigRatLocal u2Cap = BigRatLocal.Min(b2, half * (one - a1));
                if (u2Cap.CompareTo(a2) <= 0) continue;
                BigRatLocal minU3 = BigRatLocal.Max(a2, one - b1 - u2Cap);
                BigRatLocal mult = (i == j && u2Cap.CompareTo(b2) >= 0) ? half : one;
                c3Hi = c3Hi + ((h3 * (u2Cap - a2) * mult) / (a1 * a2 * minU3));
            }
        }
        BigRatLocal k23 = ((BigRatLocal.FromInt(4) * log2Lo) - (BigRatLocal.FromInt(4) * (c4Hi + c5Hi))) / (c2Hi + c3Hi);
        if (k23.CompareTo(new BigRatLocal(10394, 10000)) <= 0) throw new Exception("BigRat K23 check failed");
        Console.WriteLine(String.Format("  [Zero-Float BigRat Theorem 1.2(3)(b) Cert] c5 <= {0}/{1}, c4 ({2} boxes) <= {3}, K_(2,3)^crit(1/6) >= {4} > 10394/10000",
            c5Hi.Num, c5Hi.Den, b4, c4Hi.Approx8(), k23.Approx8()));
    }

    static void RunTable4SubblockTier1()
    {
        int maxN = 8500000;
        int[] spf = new int[maxN + 1];
        byte[] om = new byte[maxN + 1];
        var pr = new List<int>(maxN / 10);
        for (int i = 2; i <= maxN; i++)
        {
            if (spf[i] == 0) { spf[i] = i; pr.Add(i); om[i] = 1; }
            for (int j = 0; j < pr.Count; j++)
            {
                int p = pr[j]; long prod = (long)i * p;
                if (prod > maxN) break;
                spf[(int)prod] = p;
                int w = om[i] + 1; om[(int)prod] = (byte)(w > 250 ? 250 : w);
                if (i % p == 0) break;
            }
        }
        const double sg = 2.0 * 0.66016181584686957393;
        int[] targets = new int[] { 524288, 2097152, 8388608 };
        foreach (int twoN in targets)
        {
            int zStar = Math.Max(7, (int)Math.Floor(Math.Pow(twoN, 0.16)));
            int z16 = zStar;
            int m1Lo = (int)Math.Floor(Math.Pow(twoN, 0.43)), m1Hi = (int)Math.Floor(1.20 * m1Lo);
            int m2Lo = (int)Math.Floor(Math.Pow(twoN, 0.45)), m2Hi = (int)Math.Floor(1.20 * m2Lo);
            var P1 = new List<int>(); for (int m = m1Lo; m <= m1Hi; m++) if (spf[m] == m && (m & 1) == 1) P1.Add(m);
            var P2 = new List<int>(); for (int m = m2Lo; m <= m2Hi; m++) if (spf[m] == m && (m & 1) == 1) P2.Add(m);
            int k1Lo = (int)Math.Floor(0.22 * twoN / m1Hi), k1Hi = (int)Math.Floor(0.74 * twoN / m1Lo);
            int k2Lo = (int)Math.Floor(0.24 * twoN / m2Hi), k2Hi = (int)Math.Floor(0.80 * twoN / m2Lo);

            float[] W2 = new float[twoN];
            foreach (int m2 in P2)
            {
                int kMax = Math.Min(k2Hi, (twoN - 1) / m2);
                for (int k2 = k2Lo; k2 <= kMax; k2++)
                    if (spf[k2] >= z16 && spf[k2] != k2 && (k2 & 1) == 1) W2[m2 * k2] += 1.0f;
            }
            int envBins = 64; double[] envMean = new double[envBins]; int[] envCnt = new int[envBins];
            double[] roughMean = new double[envBins]; int[] roughCnt = new int[envBins];
            for (int n2 = 1; n2 < twoN; n2 += 2) {
                int b = (int)((long)n2 * envBins / twoN); envMean[b] += W2[n2]; envCnt[b]++;
                if (n2 > 1 && spf[n2] >= z16) { roughMean[b] += W2[n2]; roughCnt[b]++; }
            }
            for (int b = 0; b < envBins; b++) { envMean[b] /= Math.Max(1, envCnt[b]); roughMean[b] /= Math.Max(1, roughCnt[b]); }
            double mod3Rough = 0.0;
            for (int n2 = 3; n2 < twoN; n2 += 6) if (spf[n2] >= z16) mod3Rough += W2[n2] - roughMean[(int)((long)n2 * envBins / twoN)];
            if (Math.Abs(mod3Rough) > 1e-12) throw new Exception("Rough-kernel V_{z*} mod-3 orthogonality failed");

            double expPP = 0.0, d1 = 1.0 / Math.Log(0.5 * (k1Lo + k1Hi)), d2 = 1.0 / Math.Log(0.5 * (k2Lo + k2Hi));
            foreach (int m1 in P1) foreach (int m2 in P2)
            {
                int lo = Math.Max(m1 * k1Lo, twoN - m2 * k2Hi), hi = Math.Min(m1 * k1Hi, twoN - m2 * k2Lo);
                if (hi >= lo) expPP += (double)(hi - lo + 1) / ((double)m1 * m2) * sg * d1 * d2;
            }

            int Q1 = Math.Max(z16, (int)Math.Floor(Math.Pow(twoN, 0.22))), Q1Hi = (int)Math.Floor(1.38 * Q1);
            var sliceQ = new List<int>(); for (int q = Q1; q <= Q1Hi; q++) if (spf[q] == q && (q & 1) == 1) sliceQ.Add(q);
            int l1Lo = Math.Max(Q1, k1Lo / Q1Hi), l1Hi = k1Hi / Q1;
            int u1Max = Math.Min((twoN - 1) / Q1, m1Hi * l1Hi), u1Min = Math.Max(1, m1Lo * l1Lo);
            byte[] alphaM = new byte[u1Max + 1]; long alphaL2 = 0; int roughL1 = 0;
            for (int l1 = l1Lo; l1 <= l1Hi; l1++) if (spf[l1] >= Q1 && (l1 & 1) == 1) roughL1++;
            foreach (int m1 in P1) for (int l1 = l1Lo; l1 <= l1Hi; l1++)
            {
                if (spf[l1] < Q1 || (l1 & 1) == 0) continue;
                long u = (long)m1 * l1; if (u <= u1Max) alphaM[(int)u]++;
            }
            for (int u = u1Min; u <= u1Max; u++) if (alphaM[u] > 0) alphaL2 += (long)alphaM[u] * alphaM[u];

            double diagT0 = 0.0, diagT2 = 0.0;
            int uStart = (u1Min & 1) == 1 ? u1Min : u1Min + 1;
            for (int u = uStart; u <= u1Max; u += 2)
            {
                double sq = 0.0;
                for (int i = 0; i < sliceQ.Count; i++)
                {
                    int n2 = twoN - sliceQ[i] * u;
                    if (n2 > 0 && n2 < twoN) { double v = W2[n2] - envMean[(int)((long)n2 * envBins / twoN)]; sq += v * v; }
                }
                diagT0 += sq; if (alphaM[u] > 0) diagT2 += sq;
            }
            double diagT1 = 0.0, totSqT1 = 0.0;
            int lStart = (l1Lo & 1) == 1 ? l1Lo : l1Lo + 1;
            for (int l1 = lStart; l1 <= l1Hi; l1 += 2)
            {
                double s = 0.0, sq = 0.0;
                foreach (int m1 in P1)
                {
                    int ml = m1 * l1;
                    for (int i = 0; i < sliceQ.Count; i++)
                    {
                        long prod = (long)ml * sliceQ[i]; if (prod >= twoN) continue;
                        int n2 = twoN - (int)prod; double v = W2[n2] - envMean[(int)((long)n2 * envBins / twoN)];
                        s += v; sq += v * v;
                    }
                }
                diagT1 += sq; totSqT1 += s * s;
            }
            Console.WriteLine(String.Format("  2N={0,7} | (z*,Q1)=({1,2},{2,2}) | Tier0_Diag={3,6:F3} | Tier2_Diag={4,5:F3} | Tier1_Diag={5,5:F3} | Tier1_FullCS={6,5:F3}",
                twoN, z16, Q1, Math.Sqrt(alphaL2 * diagT0) / expPP, Math.Sqrt(alphaL2 * diagT2) / expPP,
                Math.Sqrt((double)roughL1 * diagT1) / expPP, Math.Sqrt((double)roughL1 * totSqT1) / expPP));
        }
        // Verify Theorem 1.2(3)(b) global zero-recursion peak at eta = 5/32 (10, 28, 80):
        const long CS = 1000000000L;
        long l11_5 = 0;
        for (int k = 0; k < 12; k++) { int p = 2 * k + 1; l11_5 += (long)((2 * System.Numerics.BigInteger.Pow(3, p) * CS) / (p * System.Numerics.BigInteger.Pow(8, p))); }
        long l2Hi = (long)((18 * (System.Numerics.BigInteger)CS) / (168 * System.Numerics.BigInteger.Pow(3, 21))) + 1L;
        for (int k = 0; k < 10; k++) { int p = 2 * k + 1; l2Hi += (long)((2 * (System.Numerics.BigInteger)CS) / (p * System.Numerics.BigInteger.Pow(3, p))) + 1L; }
        long c2H = 2 * l2Hi + (long)((2209 * System.Numerics.BigInteger.Pow(7, 11) * CS) / (11880 * System.Numerics.BigInteger.Pow(47, 11))) + 1L;
        for (int k = 0; k < 5; k++) { int p = 2 * k + 1; c2H += (long)((2 * System.Numerics.BigInteger.Pow(7, p) * CS) / (p * System.Numerics.BigInteger.Pow(47, p))) + 1L; }
        long c6H = CS / 1406250L + 1L, c3H = 0, c4H = 0, c5H = 0, D3 = 192 * 80, D4 = 64 * 28, D5 = 320 * 10;
        for (int i = 0; i < 80; i++) {
            long I = 2400 + 34 * i, B1 = I + 34;
            for (int j = i; j < 160; j++) {
                long J = 2400 + 34 * j, B2 = J + 34;
                if (I + 2 * J >= D3) continue;
                if (i < j && B1 + 2 * B2 <= D3) c3H += (289 * D3 * CS / (I * J * (D3 - I - J)) + 1) + (289 * D3 * CS / (B1 * J * (D3 - B1 - J)) + 1) + (289 * D3 * CS / (I * B2 * (D3 - I - B2)) + 1) + (289 * D3 * CS / (B1 * B2 * (D3 - B1 - B2)) + 1);
                else {
                    long U = Math.Min(B2, 6480 - 17 * i); if (U <= J) continue;
                    long V = Math.Max(J, D3 - (B1 + U));
                    if (i == j) c3H += (D3 * (U - J) * (U - J) * CS) / (2 * I * J * V) + 1;
                    else if (B1 + 2 * J <= D3) c3H += (17 * D3 * (Math.Min(2 * B2, 12960 - 34 * i - 17) - 2 * J) * CS) / (I * J * V) + 1;
                    else c3H += (34 * D3 * (U - J) * CS) / (I * J * V) + 1;
                }
            }
        }
        for (int i = 0; i < 28; i++) {
            long A1 = 280 + 6 * i, B1 = A1 + 6;
            for (int j = i; j < 56; j++) {
                long A2 = 280 + 6 * j, B2 = A2 + 6; if (A1 + 3 * A2 >= D4) continue;
                for (int k = j; k < 56; k++) {
                    long A3 = 280 + 6 * k, B3 = A3 + 6; if (A1 + A2 + 2 * A3 >= D4) continue;
                    if (i < j && j < k && B1 + B2 + 2 * B3 <= D4) {
                        for (int m = 0; m < 8; m++) { long u1 = (m % 2 == 0) ? A1 : B1, u2 = ((m / 2) % 2 == 0) ? A2 : B2, u3 = ((m / 4) % 2 == 0) ? A3 : B3; c4H += (27 * D4 * CS) / (u1 * u2 * u3 * (D4 - u1 - u2 - u3)) + 1; }
                    } else {
                        long U3 = Math.Min(B3, 616 - 3 * (i + j)); if (U3 <= A3) continue;
                        long V4 = Math.Max(A3, D4 - (B1 + B2 + U3)), den = A1 * A2 * A3 * V4, Del = D4 - A1 - A2 - 2 * A3, d = U3 - A3;
                        if (i == j && j == k) c4H += (long)(((System.Numerics.BigInteger)D4 * d * d * d * CS) / (6 * den)) + 1;
                        else if (j == k) c4H += (long)(((System.Numerics.BigInteger)(3 * D4 * d * d) * CS) / den) + 1;
                        else if (i == j) { long v12 = Math.Min((B1 + B2 + 2 * A3 <= D4) ? 216 * (Math.Min(B3, 613 - 3 * (i + j)) - A3) : 216 * d, (Del * Del * Del) / 2); c4H += (long)(((System.Numerics.BigInteger)D4 * v12 * CS) / (12 * den)) + 1; }
                        else { long v12 = Math.Min((B1 + B2 + 2 * A3 <= D4) ? 432 * (Math.Min(B3, 613 - 3 * (i + j)) - A3) : 432 * d, Del * Del * Del); c4H += (long)(((System.Numerics.BigInteger)D4 * v12 * CS) / (12 * den)) + 1; }
                    }
                }
            }
        }
        for (int i1 = 0; i1 < 10; i1++) {
            long A1 = 500 + 14 * i1, B1 = A1 + 14;
            for (int i2 = i1; i2 < 20; i2++) {
                long A2 = 500 + 14 * i2, B2 = A2 + 14; if (A1 + 4 * A2 >= D5) continue;
                for (int i3 = i2; i3 < 20; i3++) {
                    long A3 = 500 + 14 * i3, B3 = A3 + 14; if (A1 + A2 + 3 * A3 >= D5) continue;
                    for (int i4 = i3; i4 < 30; i4++) {
                        long A4 = 500 + 14 * i4, B4 = A4 + 14; if (A1 + A2 + A3 + 2 * A4 >= D5) continue;
                        long U4 = Math.Min(B4, 850 - 7 * (i1 + i2 + i3)); if (U4 <= A4) continue;
                        if (i1 < i2 && i2 < i3 && i3 < i4 && B1 + B2 + B3 + 2 * B4 <= D5) {
                            for (int m = 0; m < 16; m++) { long u1 = (m % 2 == 0) ? A1 : B1, u2 = ((m / 2) % 2 == 0) ? A2 : B2, u3 = ((m / 4) % 2 == 0) ? A3 : B3, u4 = ((m / 8) % 2 == 0) ? A4 : B4; c5H += (long)(((System.Numerics.BigInteger)(2401 * D5) * CS) / ((System.Numerics.BigInteger)u1 * u2 * u3 * u4 * (D5 - u1 - u2 - u3 - u4))) + 1; }
                        } else {
                            long mu24 = (i1 == i2 && i2 == i3 && i3 == i4) ? 1 : (((i1 == i2 && i2 == i3) || (i2 == i3 && i3 == i4)) ? 4 : ((i1 == i2 && i3 == i4) ? 6 : ((i1 == i2 || i2 == i3 || i3 == i4) ? 12 : 24)));
                            long V5 = Math.Max(A4, D5 - (B1 + B2 + B3 + U4));
                            c5H += (long)(((System.Numerics.BigInteger)(343 * D5 * (U4 - A4) * mu24) * CS) / ((System.Numerics.BigInteger)3 * A1 * A2 * A3 * A4 * V5)) + 1;
                        }
                    }
                }
            }
        }
        long num532 = 4 * l11_5 - 4 * (c4H + c5H + c6H), den532 = c2H + c3H;
        if (10874L * den532 >= 10000L * num532) throw new Exception("eta=5/32 10874/10000 certificate check failed");
        Console.WriteLine(String.Format("  [eta=5/32 Cert (10,28,80)] K23_crit(5/32) >= {0:F8} > 10874/10000 PASS", (double)num532 / den532));

        // Verify eta = 1/7 subset-sum peeled, uniform all-composite, and collar-avoiding [1/7, 9/20] rational certificates (8, 24, 64):
        long l5_2Lo = 0;
        for (int k = 0; k < 12; k++) { int p = 2 * k + 1; l5_2Lo += (long)((2 * System.Numerics.BigInteger.Pow(3, p) * CS) / (p * System.Numerics.BigInteger.Pow(7, p))); }
        long l3_2Hi = (long)((25 * (System.Numerics.BigInteger)CS) / (204 * System.Numerics.BigInteger.Pow(5, 17))) + 1L;
        for (int k = 0; k < 8; k++) { int p = 2 * k + 1; l3_2Hi += (long)((2 * (System.Numerics.BigInteger)CS) / (p * System.Numerics.BigInteger.Pow(5, p))) + 1L; }
        long c2H7 = 2 * l2Hi + l3_2Hi, c6H7 = (7L * CS) / 86400L + 1L, c3H7 = 0, c4H7 = 0, c5H7 = 0;
        long l11_9Lo = 0, l11_9Hi = (long)((200 * (System.Numerics.BigInteger)CS) / (1287 * System.Numerics.BigInteger.Pow(10, 13))) + 1L;
        for (int k = 0; k < 6; k++) { int p = 2 * k + 1; long term = (long)((2 * (System.Numerics.BigInteger)CS) / (p * System.Numerics.BigInteger.Pow(10, p))); l11_9Lo += term; l11_9Hi += term + 1L; }
        long D37 = 21 * 64, D47 = 56 * 24, D57 = 70 * 8;
        for (int i = 0; i < 64; i++) {
            long I = 192 + 4 * i, B1 = I + 4;
            for (int j = i; j < 128; j++) {
                long J = 192 + 4 * j, B2 = J + 4; if (I + 2 * J >= D37) continue;
                if (i < j && B1 + 2 * B2 <= D37) c3H7 += (4 * D37 * CS / (I * J * (D37 - I - J)) + 1) + (4 * D37 * CS / (B1 * J * (D37 - B1 - J)) + 1) + (4 * D37 * CS / (I * B2 * (D37 - I - B2)) + 1) + (4 * D37 * CS / (B1 * B2 * (D37 - B1 - B2)) + 1);
                else { long U = Math.Min(B2, 576 - 2 * i); if (U <= J) continue; long V = Math.Max(J, D37 - (B1 + U)); c3H7 += (i == j) ? ((D37 * (U - J) * (U - J) * CS) / (2 * I * J * V) + 1) : ((4 * D37 * (U - J) * CS) / (I * J * V) + 1); }
            }
        }
        for (int i = 0; i < 24; i++) {
            long A1 = 192 + 6 * i, B1 = A1 + 6;
            for (int j = i; j < 48; j++) {
                long A2 = 192 + 6 * j, B2 = A2 + 6; if (A1 + 3 * A2 >= D47) continue;
                for (int k = j; k < 48; k++) {
                    long A3 = 192 + 6 * k, B3 = A3 + 6; if (A1 + A2 + 2 * A3 >= D47) continue;
                    if (i < j && j < k && B1 + B2 + 2 * B3 <= D47) { for (int m = 0; m < 8; m++) { long u1 = (m % 2 == 0) ? A1 : B1, u2 = ((m / 2) % 2 == 0) ? A2 : B2, u3 = ((m / 4) % 2 == 0) ? A3 : B3; c4H7 += (27 * D47 * CS) / (u1 * u2 * u3 * (D47 - u1 - u2 - u3)) + 1; } }
                    else { long U3 = Math.Min(B3, 480 - 3 * (i + j)); if (U3 <= A3) continue; long V4 = Math.Max(A3, D47 - (B1 + B2 + U3)), den = A1 * A2 * A3 * V4, d = U3 - A3; c4H7 += (i == j && j == k) ? ((D47 * d * d * d * CS) / (6 * den) + 1) : ((j == k) ? ((3 * D47 * d * d * CS) / den + 1) : ((i == j) ? ((18 * D47 * d * CS) / den + 1) : ((36 * D47 * d * CS) / den + 1))); }
                }
            }
        }
        for (int i1 = 0; i1 < 8; i1++) {
            long A1 = 80 + 4 * i1, B1 = A1 + 4;
            for (int i2 = i1; i2 < 16; i2++) {
                long A2 = 80 + 4 * i2, B2 = A2 + 4; if (A1 + 4 * A2 >= D57) continue;
                for (int i3 = i2; i3 < 16; i3++) {
                    long A3 = 80 + 4 * i3, B3 = A3 + 4; if (A1 + A2 + 3 * A3 >= D57) continue;
                    for (int i4 = i3; i4 < 24; i4++) {
                        long A4 = 80 + 4 * i4, B4 = A4 + 4; if (A1 + A2 + A3 + 2 * A4 >= D57) continue;
                        long U4 = Math.Min(B4, 160 - 2 * (i1 + i2 + i3)); if (U4 <= A4) continue;
                        if (i1 < i2 && i2 < i3 && i3 < i4 && B1 + B2 + B3 + 2 * B4 <= D57) { for (int m = 0; m < 16; m++) { long u1 = (m % 2 == 0) ? A1 : B1, u2 = ((m / 2) % 2 == 0) ? A2 : B2, u3 = ((m / 4) % 2 == 0) ? A3 : B3, u4 = ((m / 8) % 2 == 0) ? A4 : B4; c5H7 += (long)(((System.Numerics.BigInteger)(16 * D57) * CS) / ((System.Numerics.BigInteger)u1 * u2 * u3 * u4 * (D57 - u1 - u2 - u3 - u4))) + 1; } }
                        else { long mu24 = (i1 == i2 && i2 == i3 && i3 == i4) ? 1 : (((i1 == i2 && i2 == i3) || (i2 == i3 && i3 == i4)) ? 4 : ((i1 == i2 && i3 == i4) ? 6 : ((i1 == i2 || i2 == i3 || i3 == i4) ? 12 : 24))); long V5 = Math.Max(A4, D57 - (B1 + B2 + B3 + U4)); c5H7 += (long)(((System.Numerics.BigInteger)(8 * D57 * (U4 - A4) * mu24) * CS) / ((System.Numerics.BigInteger)3 * A1 * A2 * A3 * A4 * V5)) + 1; }
                    }
                }
            }
        }
        long L7 = 4 * l5_2Lo, cGe4_7 = c4H7 + c5H7 + c6H7, c23_7 = c2H7 + c3H7, cAll_7 = c23_7 + cGe4_7;
        if (12622L * c23_7 >= 10000L * (L7 - cGe4_7)) throw new Exception("eta=1/7 peeled 12622/10000 check failed");
        if (12453L * cAll_7 >= 10000L * L7) throw new Exception("eta=1/7 uniform 12453/10000 check failed");
        if (10437L * (cAll_7 - l11_9Lo) >= 10000L * (L7 - 4 * l11_9Hi)) throw new Exception("eta=1/7 collar-avoiding [1/7,9/20] 10437/10000 check failed");
        Console.WriteLine(String.Format("  [eta=1/7 Certs (8,24,64)] K23_peel >= {0:F6} (>1.2622) | K_all >= {1:F6} (>1.2453) | K_sub[1/7,9/20] >= {2:F6} (>1.0437) PASS",
            (double)(L7 - cGe4_7) / c23_7, (double)L7 / cAll_7, (double)(L7 - 4 * l11_9Hi) / (cAll_7 - l11_9Lo)));
    }
}
"@

Add-Type -TypeDefinition $csharpCode -ReferencedAssemblies "System.Numerics.dll"
[Paper4Reproduce]::Main()
