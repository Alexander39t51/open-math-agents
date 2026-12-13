# A248008: every n = 2^a p q with a > v_2((p+1)(q+1)) has a witness

14 Dec 2026. Paper proof, please check. The case tree of the proof is also a program
(`pq_proof.py`) and was tested against an independent evaluator and against real witnesses
(section 6). Lean: the window theorem (module ClassWindow, `A248008.window`) is the tool behind
case A1; the rest is not formalized yet.

**Theorem.** Let p < q be odd primes, b = v_2((p+1)(q+1)) and a > b. Then n = 2^a p q has a
witness: there is m > 0 with m + n | sigma(m n).

These n are the "class (d)" numbers with two odd prime factors (2^a does not divide sigma(pq)), the
side where no Goldbach-type family applies. The README listed this as an open step. Every witness
is of one shape (a "row"): m + n = 2^j (2^(a+j+1) - 1) u with j < a and u an explicit odd number.

## 1. Notation and the row lemma

p < q odd primes, e_p = v_2(p+1), e_q = v_2(q+1), b = e_p + e_q, a > b >= 2, n = 2^a p q,
M_j = 2^(a+j+1) - 1 = sigma(2^(a+j)), P = p^2 + p + 1 = sigma(p^2).

**Lemma 1 (row).** Let K be 1, p or q, and V = pq / K. Let 0 <= j < a, u odd, D = 2^j M_j u,
m = D - n. Assume
- (R1) D > n;
- (R2) gcd(M_j u, V) = 1;
- (R3) if K = x is a prime: x | M_j u, and x^2 | M_j u or x^2 does not divide m;
- (R4) 2^j u | tau sigma(K^2) sigma(V) for some tau that divides sigma(w), where
  w = m / (2^j K).

Then m + n | sigma(m n).

Proof. v_2(D) = j < a = v_2(n), so v_2(m) = j. If K = x: x | D and x || n give x | m; if
x^2 | D then v_x(m) = 1 because x || n; otherwise v_x(m) = 1 by (R3). So m = 2^j K w with w an
integer prime to 2K. A prime y of V that divides w divides m and n, hence D, against (R2). So
2^(a+j), K^2, V, w are pairwise coprime with product m n, and
sigma(m n) = M_j sigma(K^2) sigma(V) sigma(w), which D = M_j * 2^j u divides by (R4). QED

**Lemma 2 (free factors).** Let w be odd. If w = 5, 3, 7 (mod 8) then 2, 4, 8 divides sigma(w).
If w = 2 (mod 3) then 3 | sigma(w). Write beta(w) = 0, 1, 2, 3 for w = 1, 5, 3, 7 (mod 8); so
2^beta(w) | sigma(w), and 3 * 2^beta(w) | sigma(w) if also w = 2 (mod 3).

Proof. In each case w is not a square, so the divisors pair up as (d, w/d). Both are odd, so
d + w/d is even. If d (w/d) = 3 (mod 4) the two are 1 and 3 mod 4; if it is 7 (mod 8) then
w/d = -d (mod 8) because d^2 = 1; if it is 2 (mod 3) the two are 1 and 2 mod 3. QED

So in (R4) we may take tau = 2^beta(w), or 3 * 2^beta(w) when w = 2 (mod 3). A row with tau > 1
is called boosted; a row whose u carries the extra factor 3 is called a T row, the others P rows.

**Residues of w.** If K | u then w = M_j (u/K) - 2^(a-j) V. If a - j >= 3 this gives
w = -u/K (mod 8), because M_j = -1 (mod 8). If 3 | u/K then w = -2^(a-j) V (mod 3).

**Lemma 3 (Mersenne numbers).** Let y be an odd prime.
(i) If y | M_j and y | M_j' with j < j' then y | 2^(j'-j) - 1. So y never divides two consecutive
M_j; it divides M_j and M_(j+2) only if y = 3; M_j and M_(j+3) only if y = 7.
(ii) If y | 2^N - 1 with N odd then y = 1 or 7 (mod 8) (2 = 2^(N+1) is a square mod y).
(iii) 3 | M_j if and only if a + j + 1 is even.

We say that y kills the row j if y | M_j.

**Lemma 4 (two candidates in one row).** Let K = x be p or q and y the other prime. Let
D_1 = 2^j M_j u_1 and D_2 = 2^j M_j u_2 with x || M_j u_1 and x || M_j u_2, and u_1 c = u_2 for a
rational c whose numerator and denominator are prime to x. If x^2 | D_1 - n and x^2 | D_2 - n then
c = 1 (mod x).

Proof. (D_i - n)/x = 2^j (M_j u_i / x) - 2^a y. Subtracting, x | 2^j (M_j u_1 / x)(1 - c), and
M_j u_1 / x is prime to x. QED

So if c is not 1 mod x, at least one of the two candidates satisfies (R3). We use c = 3 (x >= 5)
and c = 1/d with d not 1 mod x.

**Lemma 5.** If p | q + 1 then q does not divide P = p^2 + p + 1.

Proof. q + 1 = k p with k even, so q >= 2p - 1. If P = l q then l is odd and, mod p, 1 = -l, so
l >= p - 1, hence l >= 2p - 1 (parity). Then l q >= (2p-1)^2 > p^2 + p + 1. QED

**Sizes.** For K = 1 and u = c C', C' = (p+1)(q+1)/2^b:
D/n = 2^(2j+1-b) (1 - 2^(-a-j-1)) (1 + 1/p)(1 + 1/q) c.
For K = p, p | q + 1 and u = c P (q+1)/2^(e_q):
D/n = 2^(2j+1-e_q) (1 - 2^(-a-j-1)) (P/p) ((q+1)/q) c > 2^(2j+1-e_q) (15/16)(p + 1) c.
(a >= 3, so 2^(-a-j-1) <= 1/16.)

## 2. Case A: p does not divide q + 1

Then also q does not divide p + 1, so C' is prime to pq. We use K = 1, V = pq, u = C' (P rows)
or u = 3 C' (T rows, only if 3 does not divide pq). (R3) is empty, (R2) says that neither p nor q
kills the row, and (R4) says j <= b + beta(w), plus w = 2 (mod 3) for a T row.
For a P row with a - j >= 3: w = -C' (mod 8). For a T row with a - j >= 3: w = -3C' (mod 8), and
w = -2^(a-j) p q (mod 3).

**A1: b >= 4 and p >= 5.** The P rows b-2, b-1, b have 2j + 1 - b >= 1, so D > n, and j <= b.
By Lemma 3(i) each of p, q kills at most one of three consecutive rows (neither is 3). One row
survives. (This is the window theorem with K = 1, w = 3.)

**A1', b >= 4 and p = 3.** e_p = 2, e_q = b - 2. Rows b-2, b-1, b are valid P rows. By Lemma 3,
3 kills the rows with a + j + 1 even, and q kills at most one of any three consecutive rows.
If a + b is even, 3 kills only row b-1 among the three, and q cannot kill both b-2 and b
(it would be 3). If a + b is odd, 3 kills b and b-2. Row b-1 works unless q | M_(b-1) = 2^(a+b) - 1;
then q = 1 or 7 (mod 8) by Lemma 3(ii), so e_q is not 2 and b >= 5. Take row b-3: it has the
parity of b-1 (not killed by 3), q does not kill it (Lemma 3(i), q is not 3), and D > n: for
b >= 6 because 2(b-3) + 1 - b >= 1; for b = 5 (j = 2) because 2j + 1 - b = 0 and
(1 - 2^(-a-3))(4/3)(1 + 1/q) > 1.

**A2: b = 2 or 3.** The P rows b and b-1 are valid (2j + 1 - b >= 1). If one of them is not
killed we are done. Otherwise, by Lemma 3(i), one prime x divides M_b and the other, y, divides
M_(b-1) ("bad case"). Note that p >= 5 if b = 2 (both primes are 1 mod 4).

*Small a.* If a <= b + 3 then a + b <= 9 and x | 2^(a+b+1) - 1, y | 2^(a+b) - 1 with exponents at
most 10. Going through 2^5 - 1, ..., 2^10 - 1 with the right valuations e_p, e_q leaves exactly
(a, p, q) = (5, 3, 73), (6, 3, 73), (6, 11, 73); these three n are below 10^9 and have witnesses
(for the first, n = 7008: m + n = 2 * 127 * 37 = 9398, m = 2390 = 2 * 5 * 239; for the others the
rows K = 3, j = 1 and K = 1, j = 1; found by `pq_mod.py`).
From now on a >= b + 4, so a - j >= 3 for j <= b + 1.

*y = 3.* Then b = 3, p = 3, q = x = 1 (mod 4), 3 | M_2 so a is odd, and q | M_3. Take the P row
j = 1: 3 does not kill it (a + 2 is odd), q does not (it would divide M_1 and M_3, so q = 3),
and D/n = (1 - 2^(-a-2))(4/3)(1 + 1/q) > 1.

*y is not 3 and C' is not 7 mod 8.* Take the P row b + 1: w = -C' is 5, 3 or 7 mod 8, so
beta(w) >= 1 and (R4) holds. x does not kill it (consecutive to b), y does not (it would divide
M_(b-1) and M_(b+1), so y = 3).

*y is not 3 and C' = 7 mod 8.* First, 3 does not divide pq: otherwise p = 3 = x, b = 3, q = y,
3 | M_3 so a is even, q | M_2 = 2^(a+3) - 1 with a + 3 odd, so q = 1 or 7 (mod 8); as e_q = 1,
q = 1 (mod 8) and C' = (q+1)/2 = 1 (mod 4), not 7 (mod 8). So T rows are available:
w = -3 C' = 3 (mod 8), beta = 2. Let j be the one of b-2, b+1 with a - j of the parity that makes
2^(a-j) p q = 1 (mod 3) (the two have different parity). Then w = 2 (mod 3), (R4) holds
(j <= b + 2), D/n >= (3/2)(15/16) > 1, and the row is not killed: for j = b-2, x would divide
M_b and M_(b-2) (x = 3) and y would divide two consecutive ones; for j = b+1 as before.

This finishes case A.

## 3. Case B: p | q + 1

Write q + 1 = 2^e p^s r with e = e_q, s >= 1, r odd and prime to p. By Lemma 5, q does not divide P.
Rows with K = p, V = q: u = c P p^s r, where c is 1, 3 (T row, if 3 does not divide pq) or 1/d
for a divisor d of P r. Here sigma(K^2) sigma(V) = 2^e P p^s r. (R2) holds if q does not kill the
row (q does not divide P p r, and q is not 3). (R4) holds for j <= e (and for boosted rows as in
Lemma 2). (R1) holds when 2^(2j+1-e) (15/16)(p+1) c >= 1.
For these rows w = M_j P p^(s-1) r c - 2^(a-j) q.

**B1: s >= 2.** p^2 | u, so (R3) holds. Rows e-1 and e (c = 1) have D > n, and q kills at most
one of them.

From now on s = 1. Then p || u, and (R3) holds for a row if p | M_j or p does not divide w.
Since P = 1 and q = -1 (mod p): w = M_j r c + 2^(a-j) (mod p). (*)

**B2: p >= 5 and P composite.** Let d be the least prime factor of P; d <= sqrt(P) < p + 1 and
d is not p, so 1 < d < p. Rows e-1, e with c = 1 or c = 1/d: D > n since
2^(2j+1-e) >= 1 and (15/16)(p+1)/d > 1. One of the two rows is not killed by q; in that row, if
p | M_j both candidates work, and otherwise Lemma 4 (c = 1/d, d not 1 mod p) says one works.

**B3: p >= 5 and 3 | r.** The same with d = 3 ((15/16)(p+1)/3 > 1).

**B4: p >= 5, P prime, 3 does not divide r.** Then p = 2 (mod 3) (otherwise 3 | P), and
q = 2^e p r - 1 is not 2 (mod 3), so q = 1 (mod 3). T rows: u = 3 P p r; w = 2 (mod 3) holds
exactly when a - j is even. In a row j with a - j even that q does not kill, one of the P and T
candidates works (Lemma 4 with c = 3, or p | M_j), provided j <= e and D > n.

- e >= 3: among the rows e-3, ..., e two have a - j even; they are 2 apart, so q kills at most
  one; D > n as 2^(2j+1-e)(15/16)(p+1) >= 2^(-2) (15/16) 6 > 1.
- e = 2, a even: rows 0 and 2.
- e = 2, a odd: row 1, unless q | M_1 = 2^(a+2) - 1; but then q = 1 or 7 (mod 8) (Lemma 3(ii)),
  while e = 2 means q = 3 (mod 8). So row 1 works.
- e = 1: let j_0 be 0 or 1 with a - j_0 even. If q does not kill row j_0 we are done. Otherwise
  q | M_(j_0), q does not kill the other row j_1 = 1 - j_0, and the P row j_1 works unless
  p divides its w. In that last case:

  **B4a: p does not divide M_(j_0).** Merge q instead: K = q, V = p, row j_0,
  u = sigma(q^2) d_0 or u = sigma(q^2), where d_0 is the odd part of p + 1; d_0 >= 3 because
  3 | p + 1. (R1): D >= M_(j_0) sigma(q^2) > 2^a q^2 > n. (R2): p does not divide M_(j_0), nor
  sigma(q^2) = 1 (mod p), nor d_0. (R4): 2^(j_0) u | sigma(q^2)(p+1) since j_0 <= 1 <= e_p.
  (R3): q | M_(j_0). If q^2 | M_(j_0) both candidates work. Otherwise q || M_(j_0) u for both
  (q does not divide sigma(q^2) d_0), and by Lemma 4 with c = 1/d_0 one of them works, because
  1 < d_0 < q.

  **B4b: p | M_(j_0).** So p and q both divide 2^N - 1 with N = a + 1 + j_0 odd. By Lemma 3(ii)
  and e = 1, q = 1 (mod 8), so p r = 1 (mod 4), and then rho := P r = (p + 2) r is 3 or 7 (mod 8).
  Also the order of 2 mod p is odd, so p is none of 5, 17, 29 (orders 4, 8, 28). Use (*):
  - j_0 = 0 (a even): 2^(a+1) = 1 (mod p). Row 1 is bad: r + 1/4 = 0, so r = -1/4. Row 2:
    w = 3 r c + 1/8 = (1 - 6c)/8, that is -5/8 for c = 1 and -17/8 for c = 3: nonzero mod p.
    If rho = 3 take the P row 2: w = -rho = 5 (mod 8), beta = 1, j = 2 <= e + 1. If rho = 7 take
    the T row 2: w = -3 rho = 3 (mod 8), beta = 2, and a - 2 is even. q does not kill row 2
    (it would be 3). a - 2 >= 3 because 2^(a+1) - 1 >= p q >= 45.
  - j_0 = 1 (a odd): 2^(a+2) = 1 (mod p). Row 0 is bad: -r/2 + 1/4 = 0, so r = 1/2. If rho = 3
    take the P row 2: w = r + 1/16 = 9/16 (mod p), nonzero, and beta = 1. If rho = 7 take the T
    row 3: w = 3 r * 3 + 1/32 = 145/32 (mod p), nonzero since p is not 5 or 29; beta = 2,
    j = 3 <= e + 2, a - 3 even. q kills neither row 2 nor 3. a - 3 >= 3: a is odd, a >= 5 from
    2^(a+2) - 1 >= 45, and a = 5 would need p q | 127.
  In both sub-cases D > n is clear (j >= 2).

**B5: p = 3 (s = 1).** n = 2^a * 3 * q, q + 1 = 2^e * 3 r, 3 does not divide r, e_p = 2, P = 13.
No T rows. Two families:
- K = 3: u = 39 r, rows 0 <= j <= e. D > n for 2j + 1 >= e - 2 (at j = 0, e = 3 directly:
  (2 - 2^(-a)) 13 r > 24 r - 1). By (*), with 3 not dividing M_j exactly when a + j is even:
  the row is good for the prime 3 if a + j is odd (then 9 | D), and if a + j is even it is good
  exactly when r = 1 (mod 3). q does not divide 39 r (q = 13 would need 14 = 2^e 3 r).
- K = 1: u = r (the 3 is removed from C'), V = 3q, rows j <= b = e + 2 not killed by 3 or q;
  3 kills the rows with a + j odd. D/n = 2^j M_j r / (2^a 3 q) > 1 for j = 2 if e = 1
  ((32 - 2^(2-a)) r > 18 r - 3) and for j >= 3 if e = 2.

Now: if r = 1 (mod 3), the K = 3 rows e-1, e are good and q kills at most one. Let r = 2 (mod 3).
- e >= 3: the K = 3 rows j_1 and j_1 - 2, where j_1 is e or e-1 with a + j_1 odd; q kills at most
  one of them.
- e = 2, a odd: K = 3 rows 0 and 2.
- e = 2, a even: K = 3 row 1 and K = 1 row 4; q cannot kill both (it would be 7 = 12 r - 1).
- e = 1, a even: K = 3 row 1 and K = 1 row 2: consecutive, q kills at most one.
- e = 1, a odd: K = 3 row 0 and K = 1 row 3; q cannot kill both (7 = 6 r - 1 is impossible).

This finishes case B and the proof.

## 4. What the proof uses

Only rows: m + n = 2^j (2^(a+j+1) - 1) u with u built from sigma of the prime powers of n,
at most one merged prime, the free factors 2, 4, 8, 3 of Lemma 2, and the pigeonhole of Lemma 4
on two candidates. No Goldbach-type input. Earlier notes (README of 13 Dec, site note #2550304)
said that Mersenne-type pairs such as (a, p, q) = (45, 673, 13264529) and (97, 73, 1801) need the
boosted pigeonhole theorems; that was an artefact of a search that bounded the second divisor by
40. Both are single rows (for the second: j = 3, u = 37 * 901).

## 5. What is not covered

- a <= b for two primes (the Goldbach side): rows with j < a exist only for a > b/2, and the
  over-merged row (v_2(m) > a) is a single candidate. Not attempted here.
- More primes: the same game has more players. The window theorem handles the case of much 2-adic
  room (rows > number of primes); the general case needs more merged primes at once.

## 6. Checks

- `pq_mod.py`: evaluator of rows from the definition (R1)-(R4) with modular arithmetic; agrees with
  a big-integer version (`pq_tree.py`) on 4,000 random cases. `pq_truth.py`: 4,271 rows accepted by
  the evaluator were confirmed as real witnesses by factoring m (P and T rows, boosted or not,
  K = 1, p, q).
- `pq_proof.py`: the case tree above. For every prime pair p < 60, q < 400 and every a over a full
  period of the conditions (capped at 400): 322,800 cases; for every pair with p | q + 1, p < 120,
  q < 6000: 878,724 cases; for every pair p < 200, q < 2500 (cap 1500): 20,433,276 cases. In each
  case one of the candidates named by the proof is accepted by the evaluator. No failure.
- `pq_locked_mersenne.py`: 47,221 cases built from prime factors q < 200,000 of 2^N - 1, N <= 200, with p a
  factor of q + 1 or of a neighbouring Mersenne number. No failure.
- `pq_adv.py`, `pq_adv2.py`: 184 + 936 hand-built instances of the two rarest leaves (B4a with both
  merged-p candidates dead; B4b), exponents a up to 10^10. No failure; in all of them the candidate
  that works is the one the proof names.
- `pq_truth2.py`: for 3,081 small cases the certificate named by the proof was confirmed as a real
  witness by factoring m.
- The leaves marked "cannot happen" in the program (the three places where the proof derives a
  contradiction) were never reached.
