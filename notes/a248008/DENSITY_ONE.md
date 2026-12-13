# A248008 holds for almost all n

Status: paper proof (13 Dec 2026). The algebraic core is the kernel-checked Lean theorem
`A248008.saturated_merge` (module `Master`, file `A248008_master.lean`). The counting part
below uses only classical analytic number theory and is NOT formalised.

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
