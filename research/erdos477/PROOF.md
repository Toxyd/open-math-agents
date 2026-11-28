# The cubes have a tiling complement in Z (draft proof)

Status: draft of 2026-11-28. Sections 1, 2 and 9 are checked in Lean. Sections 3 to 8 are a paper
argument that relies on three cited theorems (Section 3). It has not been refereed.

## 0. Statement

Let B = {m^3 : m in Z} and D = B - B = {u^3 - v^3 : u, v in Z}. For an integer c put

    T_c = { t in Z : c - t^3 in D }.

**Theorem A.** Let c be an integer that is not a cube. Then, with a constant C(c),

    #{ t : |t| <= T, t in T_c } <= C(c) * T / log log T      for all T >= 16.

**Corollary B.** For every finite set of non-cubes c_1, ..., c_k there is t in Z with c_i - t^3 not in D
for all i. Consequently there is a set A of integers such that every integer has exactly one
representation a + m^3 with a in A, m in Z (Erdos problem 477 for X^3: the expectation of Erdos and
Graham fails for cubes).

Proof of B from A: the union of the T_{c_i} has fewer than 2T + 1 elements in [-T, T] for large T,
which gives t. The passage from this avoidance property to the tiling is the greedy criterion
(Lemma 1.7 of the pipeline-math note on problem 477); it is formalized in
`lean/e477_reduction.lean` (`disproof_of_avoid`, axioms propext, Classical.choice, Quot.sound).

## 1. Reduction to pairs (t, d)

Fix a non-cube c. For t in Z put N = c - t^3 (nonzero), e = sign(N).

If N = u^3 - v^3, write w = -v, delta = u + w, s = u - w. Then

    4N = delta^3 + 3*delta*s^2,      N = delta*(u^2 - u*w + w^2).

So delta != 0, sign(delta) = e, and with d = |delta| >= 1:

    (R1) d | c - t^3,
    (R2) 4*e*(c - t^3)/d - d^2 = 3*s^2,   in particular d^3 <= 4|c - t^3|.

Call (t, d) a *bad pair* if (R1), (R2) hold for some integer s. If |t| <= T and T >= T_0(c) then
d <= 1.6*T. Hence #(T_c meet [-T,T]) is at most the number of bad pairs with |t| <= T.

For d >= 1 let R(d) be the set of residues nu mod d with nu^3 = c (mod d), and nu(d) = #R(d).
nu is multiplicative; for p not dividing 3c, nu(p^a) = nu(p), which is 1 if p = 2 mod 3 and 0 or 3
if p = 1 mod 3; and nu(p^a) <= C_0(c) for all prime powers. (R1) says t mod d lies in R(d).

## 2. The bijection

**Lemma 1.** Let l be a prime, l = 2 mod 3, l >= 5, b in F_l nonzero, e = +1 or -1. The map

    phi_b : F_l -> F_l,   a -> 3*(4*e*(c - a^3)/b - b^2)

is a bijection. Hence sum over a of the Legendre symbol (phi_b(a) | l) is 0, and exactly (l+1)/2
values of a make phi_b(a) a square (0 included). If (t, d) is a bad pair and l does not divide d, then
phi_{d mod l}(t mod l) = 9*s^2 mod l is a square.

Proof. Cubing is a bijection of F_l because gcd(3, l-1) = 1 (Lean: `cube_inj_zmod`), and the rest is
an affine map of nonzero slope. For the last claim, (c - t^3)/d = (c - t^3)*d^{-1} mod l.

## 3. Cited inputs

(M) Mertens for the cubic field. sum over p <= y of nu(p)/p = log log y + O_c(1). (Prime ideal
theorem for Q(c^{1/3}): for p not dividing 3c, nu(p) is the number of prime ideals of degree one
above p.) Together with Mertens in progressions mod 3 (sum over p <= y, p = 2 mod 3, of 1/p equals
(1/2) log log y + O(1)) this gives

    sum over p <= y with nu(p) = 3 of 1/p = (1/6) log log y + O(1),
    sum over p <= y of nu(p)^{1/2}/p = theta * log log y + O(1),   theta = 1/2 + sqrt(3)/6 < 0.789.

(Sh) Shiu's Brun-Titchmarsh theorem for multiplicative functions (J. reine angew. Math. 313, 1980):
for a nonnegative multiplicative g with g(p^a) <= A^a and g(n) << n^eps, uniformly for (a, q) = 1,
q <= y^{1/2}:

    sum over n <= y, n = a mod q, of g(n)  <<  (y/phi(q)) * (1/log y) * exp( sum over p <= y, p not | q, of g(p)/p ).

The implied constant and the threshold depend on g only through A and the function eps -> (constant in
g(n) << n^eps); this uniformity is explicit in Nair and Tenenbaum, Acta Math. 180 (1998), Theorem 1.
It matters because (Sh) is applied below to a function that depends on a parameter xi. The exact
statement used is:

(Sh') for x >= x_0(c), xi <= x, k_1 <= x^{1/4}, y >= x^{3/4}, (a, k_1) = 1: the sum of nu(n) over n <= y,
n = a mod k_1, all prime factors of n exceeding xi, is at most C(c) * y/(phi(k_1) * log xi).

(Sh') follows from (Sh) and (M). The case k_1 = 1 is the same statement without congruence condition.

(MV) Consequence of (Sh) with q = 1 and (M): sum over d <= y of nu(d) <= C*y. By partial summation,
sum over d <= y of nu(d)*d^{-2/3} <= C*y^{1/3} and sum over D_1 < d <= D_2 of nu(d)/d <= C*(1 + log(D_2/D_1)).

(V) Vaaler / Erdos-Turan-Koksma. With psi(y) = y - floor(y) - 1/2, for real y_1..y_N and H >= 1:

    | sum over n of psi(y_n) |  <<  N/H + sum over 1 <= h <= H of (1/h) * | sum over n of e(h*y_n) |.

(P) Primes in progressions: for Lambda >= Lambda_0 there are at least Lambda/(3 log Lambda) primes
l = 2 mod 3 in (Lambda, 2*Lambda].

## 4. Small d: the square sieve

**Lemma 2.** Let T >= T_0, 1 <= d <= T/(log T)^6, nu in R(d), e = +1 or -1, and J an interval inside
[-T, T] on which sign(c - t^3) = e. The number of t in J with t = nu mod d such that (t, d) is a bad
pair with s != 0 is at most C*(T/d)^{2/3} * log T.

Proof. Write t = nu + d*m; m runs over at most 2T/d + 1 consecutive integers. Enlarge this range, if
necessary, to a range of X consecutive integers with (log T)^6 <= X <= 2T/d + 1 + (log T)^6 <= 4T/d:
this is harmless, because F(m) below is an integer for every integer m (d divides c - t^3 whenever
t = nu mod d) and the right side of the sieve inequality is a sum of nonnegative terms. Put
Lambda = X^{1/3} >= (log T)^2 and let P be the set of primes l = 2 mod 3 in (Lambda, 2*Lambda] not
dividing d. By (P), #P >= Lambda/(4 log Lambda) for large T (at most log T / log Lambda primes > Lambda
divide d). For each m let F(m) = 3*(4*e*(c - t^3)/d - d^2), an integer, with
F(m) = phi_{d mod l}(t mod l) mod l for l in P (l does not divide d).

If m is bad with s != 0, F(m) = 9*s^2 with 0 < s <= 2*T^{3/2}, so (F(m) | l) = 1 unless l | s, and at
most 2*log T/log Lambda <= #P/2 primes of P divide s. Hence sum over l in P of (F(m)|l) >= #P/2, and

    #bad m  <=  (4/#P^2) * sum over m of ( sum over l in P of (F(m)|l) )^2.

Expand the square. Diagonal terms give at most X*#P. For l != l', the function m -> (F(m)|l)(F(m)|l')
has period l*l' and its sum over a period is the product of the two complete sums, which vanish by
Lemma 1 (m -> t is a bijection mod l since l does not divide d). So each off-diagonal sum is at most
l*l' <= 4*Lambda^2 in absolute value. Therefore

    #bad m <= 4X/#P + 16*Lambda^2 <= C * X^{2/3} * log X.

## 5. The case s = 0

**Lemma 3.** The number of t with |t| <= T and c - t^3 = 2u^3 for some integer u is at most C(c)*log T.

Proof. Let g = 2^{1/3}. From c = (t + g*u)(t^2 - g*t*u + g^2*u^2) and t^2 - g*t*u + g^2*u^2 >= (3/4)t^2 we
get |t + g*u| <= 2|c|/t^2. Take two distinct solutions with T' < t, t' <= 2T' and (a, b) = (t - t', u - u').
Then a != 0, |a + g*b| <= 4|c|/T'^2, and a^3 + 2b^3 is a nonzero integer, so

    1 <= |a + g*b| * (a^2 - g*a*b + g^2*b^2) <= (4|c|/T'^2) * 3*max(|a|, |g*b|)^2,

which forces |a| >= T'/(4*sqrt|c|) - 1. So each dyadic block holds at most 10*sqrt|c| + 2 solutions of
each sign.

## 6. A Hooley-type bound

For integers g and d >= 1 let S(g, d) = sum over nu in R(d) of e(g*nu/d), where e(x) = exp(2*pi*i*x).

**Lemma 4.** There are C and B depending only on c such that for all x >= 3, all integers h != 0 and
L >= 1 (Lbar denotes an inverse of L mod d):

    sum over d <= x with (d, L) = 1 of |S(h*Lbar, d)|  <=  C * tau(h)^B * x * (log x)^{-1/5}.

Proof (Hooley's method, Mathematika 11, 1964). Two facts.

(F1) If (k_1, k_2) = 1 then R(k_1 k_2) = R(k_1) x R(k_2) by the Chinese remainder theorem, with
nu/(k_1 k_2) = nu_1*k_2bar/k_1 + nu_2*k_1bar/k_2 mod 1, so S(g, k_1 k_2) = S(g*k_2bar, k_1) * S(g*k_1bar, k_2).

(F2) sum over b mod k of |S(h*b, k)|^2 = k * #{(nu, nu') in R(k)^2 : k | h(nu - nu')} <= k*nu(k)*(h, k).
By Cauchy-Schwarz, sum over units b mod k of |S(h*b, k)| <= k * (nu(k)*(h,k))^{1/2}.

Let xi = exp(log x/(log log x)^2). Write each d as k_1*k_2, k_1 the xi-smooth part, k_2 the part with
all prime factors > xi.

Large smooth part. By (MV) and Rankin's trick with eta = 1/log xi,

    sum over d <= x with k_1 > x^{1/4} of nu(d) <= C*x * sum over smooth k_1 > x^{1/4} of nu(k_1)/k_1
        <= C*x * x^{-eta/4} * prod over p <= xi of (1 + sum over a >= 1 of C_0 * p^{a(eta - 1)}) << x * exp(-(log log x)^2/4) * (log x)^{3C_0},

which is << x/log x. (Here p^eta = exp(log p/log xi) <= exp(1) for p <= xi and p^eta <= 2^{1/2} for
p <= xi^{1/3}, so the factor at p is 1 + C_0*p^eta/p + O(C_0/p^2) uniformly, and the product is
<< (log xi)^{3C_0}.)

Small x. The argument below is for x >= x_0(c). For 3 <= x < x_0(c) the lemma holds with a larger C by
|S| <= nu(d) and (MV).

Main part, k_1 <= x^{1/4}. By (F1), |S(h*Lbar, d)| <= |S(h*b, k_1)| * nu(k_2) with b = (L*k_2)^{-1} mod k_1.
For fixed k_1 and unit b, k_2 runs over one residue class mod k_1, k_2 <= y = x/k_1 >= x^{3/4}, all prime
factors > xi. By (Sh) applied to g(k) = nu(k)*1[all prime factors of k exceed xi], and by (M),

    sum over such k_2 of nu(k_2) << (y/phi(k_1)) * (1/log y) * exp( sum over xi < p <= y of nu(p)/p ) << y/(phi(k_1) * log xi).

With (F2) the main part is at most

    C * (x/log xi) * sum over xi-smooth k_1 of (nu(k_1)*(h,k_1))^{1/2}/phi(k_1).

The sum is an Euler product over p <= xi. For p not dividing h the factor is 1 + nu(p)^{1/2}/p + O(1/p^2).
For p | h it is at most 1 + 7*sqrt(C_0). So the product is << tau(h)^B * exp(theta*log log xi) by (M), and
the main part is << tau(h)^B * x * (log xi)^{theta - 1}. Since theta - 1 < -0.211 and
log xi = log x/(log log x)^2, this is << tau(h)^B * x * (log x)^{-1/5}.

## 7. Large d: counting in residue classes

**Lemma 5.** Let l_1 < ... < l_r be primes, all = 2 mod 3, all >= 5, L their product, L <= log T. Let
e = +1 or -1, J = (alpha, beta] inside [-T, T], 1 <= D_1 < D_2 <= 1.6*T. Let U be the number of pairs (t, d)
with t in J, D_1 < d <= D_2, (d, L) = 1, d | c - t^3, and phi_{d mod l_i}(t mod l_i) a square mod l_i for every i.
Then

    U <= prod over i of (l_i + 1)/(2*l_i) * (beta - alpha) * sum over D_1 < d <= D_2 of nu(d)/d + C * L * T * (log T)^{-1/6}.

Proof. For a unit b mod L let W_b be the set of a mod L with phi_{b}(a) a square mod every l_i; by Lemma 1,
#W_b = prod (l_i + 1)/2. For d coprime to L, nu in R(d), a in W_{d mod L}, the conditions t = nu mod d,
t = a mod L define one class tau mod d*L, with tau/(dL) = nu*Lbar/d + a*dbar/L mod 1, and

    #{t in J : t = tau mod dL} = (beta - alpha)/(dL) + psi((alpha - tau)/(dL)) - psi((beta - tau)/(dL)).

Summing the first term over (d, nu, a) gives the main term. For gamma in {alpha, beta} apply (V) to the
N <= L * sum over d <= D_2 of nu(d) <= C*L*T numbers gamma/(dL) - nu*Lbar/d - a*dbar/L. For h >= 1,

    | sum over (d, nu, a) of e(h*(...)) | <= sum over d of #W * |S(-h*Lbar, d)| <= L * C * tau(h)^B * T * (log T)^{-1/5}

by Lemma 4: the phase e(h*gamma/(dL)) depends only on d, the sum over a has at most #W <= L terms, and
both disappear once absolute values are taken inside the sum over d. Since
sum over h <= H of tau(h)^B/h << (log H)^{2^B}, taking H = (log T)^{1/5} gives an error
<< L*T*( (log T)^{-1/5} + (log log T)^{2^B} * (log T)^{-1/5} ) << L*T*(log T)^{-1/6}.
(The hypothesis L <= log T is not needed: the bound is uniform in L.)

## 8. Proof of Theorem A

Let T be large, D_1 = T/(log T)^6. Split [-T, T] into the two intervals where sign(c - t^3) is constant.

(i) Bad pairs with s = 0: at most C*log T values of t (Lemma 3), each with one d.

(ii) Bad pairs with s != 0 and d <= D_1. By Lemma 2 and (MV),

    <= sum over d <= D_1 of 2*nu(d)*C*(T/d)^{2/3}*log T << T^{2/3} * log T * D_1^{1/3} = T/log T.

(iii) Bad pairs with D_1 < d <= 1.6*T. Let r = ceil(5 log log log T), Lambda = (log log T)^3, and let
l_1 < ... < l_r be the r smallest primes = 2 mod 3 above Lambda. By (P) they are below 2*Lambda, so
L <= (2*Lambda)^r <= (log T)^{1/100}, and no l_i divides 3c.

Pairs with (d, L) = 1: by Lemma 1 they are counted by U in Lemma 5. Since (l+1)/(2l) <= 0.6 and, by (MV),
sum over D_1 < d <= 1.6T of nu(d)/d <= C*log log T,

    U << 0.6^r * T * log log T + L*T*(log T)^{-1/6} << T*(log log T)^{-1.5}.

Pairs with some l_i | d: for a prime l = 2 mod 3 not dividing 3c, nu(l^a * d') = nu(d') when l does not
divide d', so sum over d <= y with l | d of nu(d) <= C*y/(l-1). Hence these pairs number at most

    sum over i of sum over D_1 < d <= 1.6T, l_i | d, of nu(d)*(2T/d + 1) << (r/Lambda) * T * log log T << T/log log T.

Adding (i), (ii), (iii) gives Theorem A (in fact with (log log T)^{-3/2} in place of 1/log log T).

Review. An independent adversarial reading of this draft (2026-11-28) found no fatal error; the two gaps
it found (the range of m in Lemma 2, the uniformity in Shiu's theorem) are repaired above. The parts
that still deserve a fully detailed write-up are Lemma 4 and the derivation of (M).

## 9. What is formal and what is not

Lean-checked: the key lemma, avoidance for one c, and "avoidance for finite sets implies the tiling"
(`lean/`). Not formal: Theorem A. Its formalization needs (M), (Sh), (V), (P) and Lemma 4, none of
which is in Mathlib.

## 10. Numerical sanity checks (scripts/hooley_check.c)

For c = 2 and T = 2000, 8000, 30000: (1/T)*sum over d <= T of nu(d) = 0.5075, 0.5069, 0.5077 (bounded, as in
(MV)); the average of |S(1,d)|/nu(d) weighted by nu is 0.786, 0.753, 0.725 (slow decay, as in Lemma 4);
bad pairs with d > T/5 (counting only pairs with d^3 <= 4|c - t^3|): 5 of 2448, 10 of 9669, 15 of 36537; distinct bad t: 32, 60, 106 (the family
t = -6s^2 accounts for about sqrt(T/6) of them). For c = 63 and c = 10 at T = 30000: 24 and 10 bad t
out of 60001.

## 11. Related work found after writing this draft (2026-11-28)

- **Earlier unvetted claims for cubes.** github.com/pw/erdos477-cubic (P. White with Claude, construction
  credited to GPT-5.6 Sol; created 2026-07-23, last pushed 2026-10-11) claims a tiling complement for
  X^K for every K >= 3, K = 3 included. Its README says that no human mathematician has reviewed it and
  that it was not posted to the erdosproblems forum. Its route is different from this draft: Heath-Brown
  2009 for the balanced range and Browning-Heath-Brown (Math. Z. 251, 2005) on the fibres with small d.
  A Preprints.org manuscript 202610.1046 ("On Problem 477 of Erdos and Graham: The Cubic Case") also
  claims the result; not read. So the statement of Corollary B is not new as a claim. What is not
  available anywhere, as far as we could find, is a refereed proof or a Lean proof.
- **A published theorem covers Section 6 and 7 on paper.** Heath-Brown, Sums and differences of three
  k-th powers, J. Number Theory 129 (2009), Theorem 1: for F = x^3 + y^3 + z^3 and a fixed N that is not
  a cube, the number of integer solutions of F = N with max |x_i| <= B is O(B^{9/10 + eps}).
- **Hooley's bound with the inverse twist is in the literature**: Dartyge and Martin, Discrete Analysis
  2019:15, Lemma 5; with absolute values and arbitrary subsets of moduli: Crisan and Pollack,
  Math. Res. Lett. 27 (2020), Proposition 2.6.
- **(M)**: Garcia, Lee, Suh, Yu, J. Aust. Math. Soc. 113 (2022), eq. (29) and Theorem 1 (after Nagell 1921).

## 12. A shorter paper proof of Theorem A, with a power saving

Let 0 < eta < 1/10. Use Lemma 2 for d <= T^{1 - eta} (it holds in this range, since T/d >= (log T)^6)
and (MV): these pairs number << T^{2/3} * T^{(1-eta)/3} * log T = T^{1 - eta/3} * log T.
For d > T^{1 - eta}, a bad pair coming from c - t^3 = u^3 + w^3 has |u + w| = d <= 1.6T and
3*d*s^2 <= 4.04*T^3, so |u - w| <= 1.2*T^{1 + eta/2}: the solution (t, u, w) of x^3 + y^3 + z^3 = c lies in
the box of side B = 2*T^{1 + eta/2}. By Heath-Brown's theorem there are O(B^{9/10 + eps}) = O(T^{0.95 + eps})
of them. With Lemma 3 this gives #(T_c meet [-T, T]) << T^{1 - eta/4}.
This proof uses only Lemma 1, Lemma 2, Lemma 3, (MV), (P) and Heath-Brown's theorem. It is the better
proof to cite; Sections 6 to 8 are the route with the lighter prerequisites for a formalization.

## 13. A softer version of Lemma 4 for formalization (sketch)

Only "o(x) for fixed h and L" is needed. Take a finite set Q of primes q with nu(q) = 3, q not dividing
3chL, and let k_1 be the Q-part of d. Then

    sum over d <= x of |S(h*Lbar, d)| <= sum over k_1 of [sum over units b of |S(h*b, k_1)|] * max over a of
        sum over k_2 <= x/k_1, k_2 = a mod k_1, of nu(k_2).

If nu-weighted integers are asymptotically equidistributed (as an upper bound, with a factor 1 + delta)
among the unit classes modulo k_1, the right side is at most
(1 + delta) * kappa * x * prod over q in Q of (1 - (3 - sqrt 3)/q + O(1/q^2)), which tends to 0 as Q grows
provided sum over primes q with nu(q) = 3 of 1/q diverges. Needed inputs, all qualitative:
(a) roots (d, nu) inject into ideals of norm d of the ring of integers of Q(c^{1/3}) (d coprime to the index);
(b) counting ideals with norm <= y and norm in a class mod k_1 (lattice points of cosets in a cone; Mathlib
    has the count without the congruence condition);
(c) divergence of the sum of 1/q over primes with nu(q) = 3 (pole of the Dedekind zeta function, in Mathlib,
    plus the Euler product and the Kummer-Dedekind correspondence);
(d) no Shiu, no Mertens with O(1) error, no Selberg sieve.
