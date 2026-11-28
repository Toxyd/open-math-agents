# Erdős problem 477, variant X^3: work in progress

Target: `Erdos477.erdos_477.variants.X_pow_three` (formal-conjectures, commit 9097e2f90e66).
Aim: `OMA.disproof`, i.e. the set of integer cubes has a tiling complement in Z.
This is not a finished proof. No pull request has been opened.

## What is checked in Lean

All files compile with Lean 4.33.1 and the pinned Mathlib, and depend only on
`propext`, `Classical.choice`, `Quot.sound`. Each file starts with `import Mathlib`
(`e477_lemma.lean` and `e477_reduction.lean` also import the upstream module).
Compile from a formal-conjectures checkout with `lake env lean <file>`.

| File | Content |
|---|---|
| `lean/e477_lemma.lean` | cubing is injective mod p = 2 (mod 3); a nonzero multiple N of such p with 4\|N\| < p^3 is not a difference of two cubes; avoidance for one non-cube c |
| `lean/e477_reduction.lean` | `AvoidFinite -> not X_pow_three` (greedy criterion, after Codex's `Tiling.lean` in plby/lean-proofs) |
| `lean/e477_density.lean` | `DensityZero -> AvoidFinite` |
| `lean/e477_pairs.lean` | N = u^3 - v^3, N != 0 gives d > 0, d \| N, 4\|N\| = d(d^2 + 3 s^2); bijection lemma |
| `lean/e477_main.lean` | abstract square sieve; `square_sieve`; `primesQuant` (at least L primes = 2 mod 3 in (L, L^160]); `small_bound_uncond` |
| `lean/e477_mv.lean` | cubic field Q(c^(1/3)); norms of d, a - theta, a^2 + a theta + theta^2; ideals (d, r - theta); `MV`: the number of pairs (d, r), d <= y, r < d, d \| r^3 - c, is O(y) |
| `lean/e477_chain.lean` | everything in one file (imports the upstream module): `small_range`, `densityZero_of_largeRange`, `disproof_of_largeRange : (for all non-cubes c, LargeRange c) -> not X_pow_three` |

The single statement still missing in Lean is `LargeRange c` for non-cubes c (see the end of `e477_chain.lean`):
for all k and A > 0, for T large, k * #{t in [-T, T] : some d > T/A and some s have d \| c - t^3 and 4\|c - t^3\| = d(d^2 + 3s^2)} <= T.
Equivalently: x^3 + y^3 + z^3 = c has o(B) integer solutions in a box of side B.

## Paper argument

`PROOF.md` is a draft proof that for a non-cube c the set of t with c - t^3 a difference of two cubes
has density zero. It has not been refereed by a mathematician. Section 11 lists earlier, unvetted
claims of the same result by other people, and the published theorems the argument can rely on.

`ROADMAP.md` and `NOTES.md` (in French) are the working plan and log. `notes-postees/` holds the notes
posted on the lefttosolve desk. `scripts/` holds the numerical checks.
