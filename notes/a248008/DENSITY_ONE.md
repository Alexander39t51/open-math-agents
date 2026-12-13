# A248008 holds for almost all n

Status: paper proof (13 Dec 2026). The algebraic core is the kernel-checked Lean theorem
`A248008.saturated_merge` (module `Master`, file `A248008_master.lean`). The counting part
below uses only classical analytic number theory and is NOT formalised.

Part I below gives W(x) = O(x log_4 x / log_3 x). Part II (at the end) sharpens this to
W(x) = O(x (log_3 x)^2 / log_2 x) using the Lean theorem `pigeon_two_pow_merge`.

Notation: sigma is the sum of divisors, p^e || n means p^e divides n exactly, log_k is the
k-fold iterated logarithm.

## Theorem

Let W(x) be the number of n <= x for which there is NO m > 0 with m + n | sigma(m n). Then

    W(x) = O( x * log_4 x / log_3 x ) = o(x).

So Sun's conjecture A248008 holds on a set of natural density one. The witness is explicit:
m = sigma(K^2) sigma(V) - n, where K is the part of n made of the primes below about
log log n and V = n / K.

## Step 1: the algebraic input (Lean-checked)

`saturated_merge`: let n = K V > 1 with gcd(K, V) = 1 and suppose

    (S1)  K p | sigma(K^2) sigma(V)   for every prime p | K,
    (S2)  gcd(V, sigma(K^2) sigma(V)) = 1.

Then m = sigma(K^2) sigma(V) - n is a witness.

(Reason: put D = sigma(K^2) sigma(V) > n. By (S1) every prime p | K divides D to a higher power
than it divides n, so p^e || n implies p^e || m; by (S2) m is prime to V. Hence m = K w with w
prime to K V, m n = K^2 V w with three pairwise coprime factors, and
sigma(m n) = sigma(K^2) sigma(V) sigma(w) is a multiple of D = m + n.)

## Step 2: six conditions that imply (S1) and (S2)

Fix a large x and put

    L = log log x,   eps = 2 log log L / log L,   y = L^(1 - eps),   z = L^(1 + eps).

Note L^eps = (log L)^2. For n <= x let K be the product of the prime powers p^e || n with
p <= y, and V = n / K. Consider the conditions

    (A1) n has no prime factor in (y, z];
    (A2) p^2 does not divide n for any prime p > y;
    (A3) no prime power p^e with p <= y and p^e > L^2 divides n;
    (A4) for every p^e || n with p <= y, n has at least e + 1 distinct prime factors
         q > z with q = -1 (mod p);
    (A5) n has no two prime factors q, q' with q > z and q | q' + 1;
    (A6) there are no p^e || n with p <= y and prime q > z with q | n and q | sigma(p^(2e)).

Claim: if 1 < n <= x satisfies (A1)-(A6), then (S1) and (S2) hold for n = K V.

Proof. By (A1) and (A2), V is a squarefree product of primes > z, so sigma(V) is the product
of the q + 1 over the primes q | V. If a prime q | V divided sigma(V), it would divide q' + 1
for a prime q' | V, against (A5). If a prime q | V divided sigma(K^2), it would divide
sigma(p^(2e)) for some p^e || K, against (A6). This is (S2). For (S1): let p^e || K. The e + 1
primes of (A4) are > z, so they divide V, and each contributes a factor p to sigma(V). Hence
p^(e+1) | sigma(V) for every p^e || K, so K p | sigma(V) for every prime p | K. QED.

## Step 3: each condition fails for o(x) integers n <= x

Constants in O(.) are absolute, x is large.

(A1) The number of n <= x with a prime factor in (y, z] is at most x * sum_{y < p <= z} 1/p.
By Mertens this is x (log(log z / log y) + O(1 / log y))
= x (log((1 + eps)/(1 - eps)) + O(1 / log L)) = O(x eps).

(A2) At most x * sum_{p > y} 1/p^2 <= 2x / y.

(A3) For each prime p <= y let p^f be the least power > L^2. At most
x * sum_{p <= y} p^(-f) <= x y / L^2 integers fail.

(A4) Fix p <= y and e >= 1 with p^e <= L^2 (larger powers are covered by (A3)). Let Q be the set
of primes q > z with q = -1 (mod p) and let w(n) be the number of q in Q dividing n. If
p^e || n, write n = p^e n' with n' <= X := x / p^e; then w(n') = w(n) because p is not in Q.
So the number of failures for this (p, e) is at most #{n' <= X : w(n') <= e}.

Put mu = sum_{q in Q, q <= X} 1/q.

Variance (Turan, elementary): sum_{n <= X} w(n) = sum_q [X/q] >= X mu - pi(X), and
sum_{n <= X} w(n)^2 = sum_{q != q'} [X/(q q')] + sum_q [X/q] <= X mu^2 + X mu. Therefore
sum_{n <= X} (w(n) - mu)^2 <= X mu + 2 mu pi(X) <= 3 X mu, and by Chebyshev

    #{n' <= X : w(n') <= mu / 2} <= 12 X / mu.

Lower bound for mu: put T = exp(L) = log x. For t >= T the modulus satisfies p <= y < L <= log t,
so the Siegel-Walfisz theorem gives pi(t; p, -1) = li(t)/(p - 1) + O(t exp(-c sqrt(log t))).
Partial summation over T < q <= X (note z < T and log log X >= L - 1) gives

    mu >= (L - 1 - log L)/(p - 1) - O(sqrt(L) exp(-c sqrt(L))) >= L / (2p).

Since p <= y this is mu >= L^eps / 2 = (log L)^2 / 2, while e <= log(L^2)/log 2 <= 3 log L
<= mu / 2. So the number of failures for (p, e) is at most 12 X / mu <= 24 x p^(1-e) / L, and
summing over e >= 1 and p <= y gives at most

    (24 x / L) * sum_{p <= y} 2 <= 48 x y / L = 48 x L^(-eps) = 48 x / (log L)^2.

(A5) The number of failures is at most
x * sum_{z < q <= x} (1/q) * sum_{q' <= x, q' = -1 (mod q)} 1/q'.
In the inner sum q' >= 2q - 1. The terms with q' <= q^2 contribute at most
sum_{2 <= j <= q + 1} 1/(j q - 1) <= (1 + log q)/q. For q' > q^2 the Brun-Titchmarsh inequality
pi(t; q, -1) <= 2t / ((q - 1) log(t/q)) <= 4t / ((q - 1) log t) (t >= q^2) and partial summation
give at most 4 (1 + L)/(q - 1). So the inner sum is at most (10 L + 2 log q)/q, and the number
of failures is at most x * sum_{k > z} (10 L + 2 log k)/k^2 = O(x L / z + x log z / z)
= O(x L^(-eps)).

(A6) Let p <= y, p^e <= L^2. Then sigma(p^(2e)) < 2 p^(2e) <= 2 L^4 < z^5, so it has at most
4 prime factors q > z. The number of failures is at most
sum_{p <= y} sum_e sum_q x/(p^e q) <= (4x/z) * sum_{p <= y} 1/(p - 1) <= 4 x y / z
= 4 x L^(-2 eps).

Total: W(x) = O(x (eps + 1/log L + L^(-eps) + y/L^2 + 1/y)) = O(x log log L / log L), which is
the bound of the theorem with L = log log x. QED.

## Remarks

1. The classical inputs are Mertens' theorem, the Siegel-Walfisz theorem (only for moduli
   p <= log t), the Brun-Titchmarsh inequality and Chebyshev's inequality with Turan's
   elementary variance bound.
2. The rate is slow. Numerically (`density_check.py`) the proportion of n <= N for which some
   split "K = primes up to a threshold, V = the rest" satisfies (S1), (S2) is 59.1 % at 10^4,
   59.9 % at 10^5, 60.8 % at 10^6, 61.2 % at 3 * 10^6. The finer theorems of this folder
   (switching, critical prime powers, pigeonhole, boost) are what covers the small n: they
   leave 69 numbers below 10^6.
3. The main exceptional n are those where a prime p || n near log log n divides sigma(V) exactly
   to the first power ("critical" primes). The switching and pigeonhole theorems treat exactly
   that case, so the exceptional set can be thinned further, but not to the empty set by
   density arguments alone.

---

# Part II: a sharper estimate, W(x) = O(x (log_3 x)^2 / log_2 x)

Status: paper proof (13 Dec 2026). Algebraic core: the kernel-checked Lean theorem
`A248008.pigeon_two_pow_merge` (module `PigeonSat`, file `A248008_pigeon_two_pow_merge.lean`),
a corollary of the pigeonhole master theorem `unified_fam`. Counting not formalised.
The deterministic Step 2 (conditions (B1)-(B7) imply a witness) is also kernel-checked:
`A248008.density_step` (module `DensityStep`, file `A248008_density_step.lean`). So the only part
of Theorem II that is not machine-checked is the counting in Step 3.

## Theorem II

    W(x) = O( x (log log log x)^2 / log log x ).

The gain over Part I comes from treating the primes p of n near log log n ("transition
primes") instead of excluding them: such a prime goes into V if it does not divide sigma(V),
into K otherwise, and if it divides sigma(K^2) sigma(V) only to the first power ("critical")
it is resolved by a pigeonhole over the r + 1 numbers sigma(K^2) sigma(V) / 2^i.

## Step 1: the algebraic input (Lean-checked)

`pigeon_two_pow_merge`: let n = K V with gcd(K, V) = 1, let X be a set of r primes, and suppose

    (P1)  sigma(K^2) sigma(V) = K * 2^(r+1) * Q,
    (P2)  every prime p | K is 2, or divides Q, or lies in X,
    (P3)  every x in X satisfies: x does not divide Q, and x > 2^r,
    (P4)  gcd(V, sigma(K^2) sigma(V)) = 1,
    (P5)  V < 2 Q.

Then n has a witness m (one of sigma(K^2) sigma(V) / 2^i - n, 0 <= i <= r).

(Reason: put D_i = K 2^(r+1-i) Q. Every prime of K outside X divides D_i to a higher power
than n. If x in X failed for two indices i < j, then K x would divide
D_i - D_j = K 2^(r+1-j) Q (2^(j-i) - 1), so x | 2^(j-i) - 1 < x, impossible. So each x spoils
at most one of the r + 1 options, and one option is good for all x.)

## Step 2: seven conditions that imply (P1)-(P5)

Fix a large x and put

    L = log log x,   y = L / (20 log L),   z = L^2,   R = floor(log_2 y).

For n <= x let V0 be the product of the primes q > z dividing n. Conditions:

    (B1) p^2 does not divide n for any prime p > y;
    (B2) no prime power p^e with p <= y and p^e > L^3 divides n;
    (B3) n has at most R prime factors in (y, z];
    (B4) for every prime p <= y that divides n, and also for p = 2, with p^e || n (e >= 0):
         n has at least e + R + 1 distinct prime factors q > z with q = -1 (mod p);
    (B5) n has no two prime factors q, q' with q > z and q | q' + 1;
    (B6) there are no primes p, q | n with p <= z, q > y, p^e || n and q | sigma(p^(2e));
    (B7) n has no two prime factors u, u' in (y, z] with u | u' + 1.

Claim: if 1 < n <= x satisfies (B1)-(B7), then n has a witness.

(Lean: `density_step S TK U G e y z R`. Here S is the set of primes <= y of n together with 2,
with exponents e p >= 0; TK and U are the primes of n in (y, z] that do / do not divide
A = prod_{q in G} (q + 1); G is the set of primes > z of n; all primes outside S have exponent 1
by (B1). The hypotheses are y <= z, 2^R <= y and (B3)-(B7) in exactly the form below; (B2) is
only used in the counting. The conclusion is a witness for n = prod p^(e p) * prod q.)

Proof. Let T be the set of primes of n in (y, z]; by (B1) each divides n exactly once, and V0 is
squarefree. Let U be the set of u in T that do not divide sigma(V0), and put
V = V0 * prod(U), K = n / V. Then gcd(K, V) = 1, V is squarefree, and
D0 := sigma(K^2) sigma(V) = sigma(K^2) sigma(V0) prod_{u in U} (u + 1).

(P4): Let q be a prime of V0. It does not divide sigma(V0) by (B5). It does not divide u + 1
for u in U, because u + 1 <= z + 1 is even, so its prime factors are < q. It does not divide
sigma(K^2), the product of the sigma(p^(2e)) over p^e || K, by (B6) (the primes of K are <= z).
Let u be in U. It does not divide sigma(V0) by definition, it does not divide u' + 1 for
u' in U by (B7), and it does not divide sigma(K^2) by (B6).

(P1): By (B4), every odd prime power p^e || K with p <= y satisfies p^(e+1) | sigma(V0), and
2^(e_2 + R + 1) | sigma(V0), where 2^(e_2) || n (each prime q > z is odd, and V0 is squarefree).
Every p in T \ U divides sigma(V0). So K | D0. Let X be the set of x in T \ U with x^2 not
dividing D0, and r = |X|. Then r <= R by (B3), so K 2^(r+1) | D0; put Q = D0 / (K 2^(r+1)).

(P2): an odd prime p <= y of K divides D0 / K, hence Q. A prime of T \ U outside X divides D0
twice and K once, so it divides Q.

(P3): x in X divides D0 exactly once, and K once, so not Q. And x > y >= 2^R >= 2^r.

(P5): by (B4) for p = 2, V0 > 1, so sigma(V) > V and K 2^(r+1) Q = D0 > K^2 V. Since
K >= prod(X) >= 3^r >= 2^r, this gives 2 Q > K V / 2^r >= V. QED.

## Step 3: each condition fails for O(x (log L)^2 / L) integers n <= x

(B1) At most 2x / y.

(B2) At most x y / L^3.

(B3) An n that fails is divisible by a product of R + 1 distinct primes of (y, z]. With
S = sum_{y < p <= z} 1/p <= log(log z / log y) + O(1 / log y) <= 2, the number of failures is at
most x S^(R+1) / (R+1)! <= x (2e / (R+1))^(R+1) = O(x L^(-2)), because R + 1 >= log L.

(B4) Fix p <= y and e >= 0 with p^e <= L^3 (larger powers: (B2)). Let Q_p be the set of primes
q > z with q = -1 (mod p), w(n) the number of q in Q_p dividing n, k = e + R. As in Part I,
the number of failures for (p, e) is at most #{n' <= X : w(n') <= k}, X = x / p^e, and this is
at most 2^k sum_{n' <= X} 2^(-w(n')). The function f = 2^(-w) is multiplicative with values in
(0, 1], so by the Hall-Tenenbaum mean value theorem (Tenenbaum, Introduction to Analytic and
Probabilistic Number Theory, III.3, Theorem 3.5 and its corollary; numbering from memory)

    sum_{n' <= X} f(n') << X prod_{q <= X} (1 - 1/q)(1 + f(q)/q + f(q^2)/q^2 + ...)
                        = X prod_{q in Q_p, q <= X} (1 - 1/(2q)) <= X exp(-mu / 2),

mu = sum_{q in Q_p, q <= X} 1/q. As in Part I (Siegel-Walfisz for the modulus p <= log t,
t >= log x; for p = 2 Mertens), mu >= (L - 2 - log L)/(p - 1) - o(1) >= 18 log L, because
p <= y = L / (20 log L). Also k <= 3 log_2 L + log_2 L <= 6 log L, so 2^k <= L^4.2. Hence the
number of failures for (p, e) is O(x p^(-e) L^(-4.8)), and summing over e >= 0 and p <= y gives
O(x y L^(-4.8)) = O(x L^(-3.8)).

(B5) As (A5) of Part I with z = L^2: O(x L / z + x log z / z) = O(x / L).

(B6) For p <= y we may assume p^e <= L^3 by (B2); then sigma(p^(2e)) < 2 L^6 < y^10 has at
most 9 prime factors q > y, and the number of failures is at most
sum_{p <= y} sum_e 9x / (p^e y) = O(x log log L / y). For p in (y, z] we have e = 1 by (B1),
sigma(p^2) < 2 z^2 < y^7 has at most 6 prime factors q > y, and the number of failures is at
most sum_{y < p <= z} 6x / (p y) = O(x / y).

(B7) At most x sum_{u > y} (1/u) sum_{u' <= z, u' = -1 (mod u)} 1/u'
<= x sum_{u > y} (4 + 2 log z) / u^2 = O(x log L / y).

Total: W(x) = O(x log L / y) = O(x (log L)^2 / L) with L = log log x. QED.

## Remarks on Part II

1. Numerically (`density_check2.py`): the proportion of n <= N for which some split n = K V
   satisfies (P1)-(P5) is 67.2 % at 10^4, 69.9 % at 10^5, 72.3 % at 10^6, 73.3 % at 3 * 10^6
   (Part I: 59.1 %, 59.9 %, 60.8 %, 61.2 %). All cases below 30000 were re-checked: one of the
   r + 1 options is a true witness.
2. The remaining exceptional n are, in order of size of the bound: two primes near log log n with
   u | u' + 1 (B7), a square of a prime near log log n (B1), and a prime q > z dividing q' + 1
   (B5). These cases are of the kind treated by the other theorems of this folder (prime powers
   in the merged part, switching), so the bound can probably be improved further. This has not
   been worked out.
3. The Claim of Step 2 was also tested by brute force (`density_claim_check.py 200000`): for all
   n <= 200000 and 72 pairs (y, z), with R = floor(log_2 y), whenever (B1), (B3)-(B7) hold the
   construction of the proof gives a true witness: 604245 cases, none bad; 30745 of them have one
   critical prime and 2 have two.

