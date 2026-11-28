# Feuille de route Lean pour le #477 (variante X³)

But final : `theorem OMA.disproof : ¬ (type_of% @Erdos477.erdos_477.variants.X_pow_three)`,
sans `sorry`, avec les seuls axiomes propext, Classical.choice, Quot.sound.

Référence mathématique : `PROOF.md` (théorème A et corollaire B).

## Fait (compilé, axiomes standard)

| Fichier | Contenu |
|---|---|
| `lean/e477_lemma.lean` | cube injectif mod p ≡ 2 (3) ; lemme clé ; évitement pour un seul c |
| `lean/e477_reduction.lean` | `AvoidFinite → ¬ X_pow_three` (critère glouton) |
| `lean/e477_pairs.lean` | section 1 (couples (t, d)) ; lemme 1 (bijection φ) |

## Reste à faire, par ordre de dépendance

Chaque jalon est un fichier Lean autonome qui compile. Les tailles sont des estimations grossières.

1. **Corollaire B à partir du théorème A** (court). Énoncer A sous la forme minimale utile :
   pour tout non-cube c et tout ε > 0, #{|t| ≤ T : t ∈ T_c} ≤ εT pour T assez grand. En déduire `AvoidFinite`.
2. **Lemme 3** (cas s = 0, équation t³ + 2u³ = c). Élémentaire. ~300 lignes.
3. **Lemme 2** (crible des carrés pour les petits d). Sommes de caractères complètes nulles (lemme 1),
   périodicité, inégalité du crible. Demande (P) sous forme quantitative. ~1500 lignes.
4. **(P) et Mertens dans les progressions modulo 3.** Mertens classique, puis caractère modulo 3 avec
   L(1, χ) = π/(3√3) ≠ 0. ~2000 lignes, selon ce que Mathlib contient déjà.
5. **(M) : Mertens pour le corps cubique Q(c^{1/3}).** Le plus lourd des prérequis. Deux voies :
   a. formule du nombre de classes de Mathlib (pôle simple de ζ_K), produit eulérien, théorème de
      Kummer–Dedekind pour relier idéaux premiers de degré 1 et racines, puis argument taubérien ;
   b. caractère de Hecke cubique sur Z[ω] (réciprocité cubique à formaliser).
   Plusieurs milliers de lignes dans les deux cas.
6. **(Sh) : borne de type Brun–Titchmarsh pour ν sur les entiers sans petit facteur premier, dans une
   classe de congruence.** Version ad hoc suffisante (crible de Selberg ou de Brun). ~3000 lignes.
7. **Lemme 4** (borne de Hooley). Factorisation chinoise des sommes, second moment, astuce de Rankin,
   produit eulérien. ~2500 lignes.
8. **(V)** : inégalité d'Erdős–Turán–Koksma (ou lemme de Vaaler affaibli : un polynôme trigonométrique
   majorant suffit). ~1000 lignes.
9. **Lemme 5 et section 8** : comptage dans les classes, assemblage. ~2000 lignes.
10. **Fichier final** conforme aux règles du correcteur (un seul fichier, aucun guillemet double,
    30 minutes de vérification au plus, environ 7 Go de mémoire).

Total estimé : 15 000 à 25 000 lignes de Lean. C'est l'échelle d'un projet de formalisation de plusieurs
semaines, avec un risque réel sur les jalons 5 et 6.

## Règles de travail

- Ne formaliser une étape qu'une fois `PROOF.md` relu et corrigé pour cette étape.
- Chercher d'abord dans Mathlib (noms exacts) avant de reprouver.
- Garder chaque jalon indépendant, avec ses hypothèses explicites, pour pouvoir avancer dans le désordre.

## Mise à jour après relecture (2026-11-28)

Jalon 1 fait : `lean/e477_density.lean` prouve `avoid_of_density : DensityZero → (évitement simultané)`.
Avec `e477_reduction.lean`, tout le problème est donc ramené, en Lean, à l'énoncé `DensityZero` :

    ∀ c non-cube, ∀ k, ∃ T₀, ∀ T ≥ T₀,  k * #{t ∈ [-T, T] : c - t³ ∈ D} ≤ T.

### Simplifications à utiliser pour la formalisation (forme « ε », sans taux explicites)

`DensityZero` ne demande qu'un o(T). On peut donc fixer tous les paramètres en fonction de ε :

- **Lemme 2 sans exclusion des premiers divisant d.** Pour ℓ ≡ 2 (mod 3), ℓ ∤ 6c, l'application
  m ↦ F(m) mod ℓ est encore une bijection quand ℓ | d (elle devient affine de pente -36·e·ν² ≠ 0).
  Les premiers ℓ | s se traitent par Markov : #{m : au moins #P/2 des ℓ divisent F(m)} ≤ 2X/ℓ_min + 2.
  On obtient une borne uniforme, sans dépendance en T :
  #mauvais m parmi X entiers consécutifs ≤ 4X/#P + 2X/ℓ_min + 4ℓ_max² + 2.
  Il suffit d'en tirer η(X) = O(1/(log X)²), donc d'avoir (log X)² premiers ≡ 2 (mod 3) entre (log X)²
  et X^{1/3} : une forme quantitative très faible du théorème de Dirichlet modulo 3.
- **Découpage à A constant.** Petits d : d ≤ T/A, somme ≤ C·T·Σ_j η(2^j) sur les blocs dyadiques X ≥ A.
  Grands d : T/A < d ≤ 1,6·T, au plus C·T·log(2A) couples ; crible par classes avec r premiers fixes.
- **Lemme 4 qualitatif.** Il suffit de : pour h ≠ 0 et L fixés, Σ_{d ≤ x, (d,L)=1} |S(h·L̄, d)| = o(x).
- **(V) avec H fixe**, et Dirichlet qualitatif (déjà dans Mathlib) pour choisir les r premiers.

### Le point dur, précisément

Le lemme 4 demande deux choses sur ν(d) = #{racines de x³ ≡ c mod d} :
1. une majoration de type Brun–Titchmarsh, uniforme dans les classes modulo k₁, pour les entiers sans
   petit facteur premier pondérés par ν (théorème de Shiu) ;
2. Mertens pour ν avec erreur O(1) : Σ_{p ≤ y} ν(p)/p = log log y + O(1).
   Voie envisagée pour la majoration Σ_{d ≤ y} ν(d) ≤ C·y : plonger les couples (d, racine) dans les
   idéaux de l'anneau des entiers de Q(c^{1/3}) (noyau de θ ↦ racine, indice d si d est premier à
   l'indice de Z[θ]) et utiliser le comptage d'idéaux de Mathlib. Une limite sans terme d'erreur ne
   suffit pas pour l'erreur O(1) : il faudra un terme d'erreur ou un autre argument.

## Avancement du 2026-11-28 (suite) : crible des carrés fait

`lean/e477_small.lean` (569 lignes, axiomes standard) contient :

- `abstract_sieve` : crible abstrait pour des fonctions périodiques de périodes premières entre elles ;
- `Fbar_bijective` : F mod ℓ est une bijection pour ℓ ≡ 2 (mod 3), ℓ ≥ 5, ℓ ∤ c, que ℓ divise d ou non ;
- `square_sieve` : pour tout ensemble fini P de tels premiers,
  lmin·#P·#B ≤ 2·#P·(X + lmax) + 4·lmin·(X + #P·lmax²), où B ⊆ [0, X) est l'ensemble des j avec F(a+j) = 9s² ;
- `small_bound : PrimesQuant → ∀ c ≠ 0, ∃ n Λ₀, ∀ Λ ≥ Λ₀, …, Λ·#B ≤ 6·X + 6·Λ^(2n+1)`.

Le cas s = 0 n'a plus besoin d'être traité à part (le crible le couvre) : le lemme 3 de PROOF.md est inutile.

### Attention : version de Mathlib

Le projet impose Mathlib v4.33.1. Elle contient `DedekindZeta.lean`, `Ideal/Asymptotics.lean`,
`Ideal/KummerDedekind.lean`, `Chebyshev.lean` (dont `psi_le_const_mul_self`), `SelbergSieve.lean`,
`AbelSummation.lean`, et dans `LSeries/PrimesInAP.lean` :
`ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound`
(∃ C, ∀ x ∈ (1,2], φ(q)⁻¹/(x-1) - C ≤ Σ' n, residueClass a n / n^x).
Elle ne contient pas le théorème des nombres premiers (`WeakPNT.lean` est postérieur).

### Prochain sous-jalon : `PrimesQuant`

    def PrimesQuant : Prop := ∃ n Λ₀, ∀ Λ ≥ Λ₀, Λ ≤ #{l ∈ (Λ, Λ^n] : l premier, l % 3 = 2}

Preuve prévue : s = 1 + 1/log Y dans `LSeries_residueClass_lower_bound` (q = 3, a = 2) donne
Σ Λ(n)·1[n ≡ 2]·n^{-s} ≥ (log Y)/2 - C. On majore la contribution de n ≤ Y^δ par c·δ·log Y + c
(sommation d'Abel et ψ(x) ≤ c·x), celle de n > Y^K par 2c·e^{-K}·log Y (découpage dyadique), et celle des
puissances de premiers par une constante. Il reste Σ_{Y^δ < p ≤ Y^K, p ≡ 2} (log p)/p ≥ (log Y)/8, et chaque
terme vaut au plus K·(log Y)/Y^δ, d'où au moins Y^δ/(8K) premiers.

### Ensuite

Somme sur d ≤ T/A (demande Σ_{d ≤ y} ν(d) ≤ C·y, donc le comptage d'idéaux), puis la zone d > T/A
(lemmes 4 et 5, forme douce de la section 13 de PROOF.md).

## Avancement du 2026-11-28 (soir) : `PrimesQuant` démontré, zone des petits d bouclée

- `lean/e477_primes.lean` (environ 470 lignes) : `primesQuant`, c'est-à-dire au moins Λ nombres premiers ≡ 2 (mod 3)
  dans (Λ, Λ^160] pour Λ assez grand. Ingrédients : `LSeries_residueClass_lower_bound`, `psi_le_const_mul_self`,
  une sommation par parties discrète (`abel_ineq`), comparaison somme-intégrale pour la queue.
- `lean/e477_main.lean` (1040 lignes) : fusion du crible et de `primesQuant`, avec
  `small_bound_uncond (c) (hc : c ≠ 0) : ∃ n Λ₀, ∀ Λ ≥ Λ₀, ∀ d r κ e, c - r³ = d·κ → e² = 1 → ∀ a X B, B ⊆ range X →
   (∀ j ∈ B, ∃ s, Fint d r κ e (a + j) = 9·s²) → Λ·#B ≤ 6·X + 6·Λ^(2n+1)`, sans hypothèse, axiomes standard.

Utilisation prévue : t = r + d·m, κ = (c - r³)/d, e = signe de c - t³ ; un mauvais couple (t, d) donne
Fint d r κ e m = 9·s². Avec Λ ≈ X^{1/(2n+2)}, #B ≤ 12·X^{1 - 1/(2n+2)}.

### Ce qui reste (dans l'ordre)

1. **(MV)** : Σ_{d ≤ y} ν(d) ≤ C·y, où ν(d) = #{r mod d : d | r³ - c}. Voie retenue : corps K = Q(θ), θ³ = c ;
   injection (d, r) ↦ idéal (d, θ - r) de l'anneau des entiers pour d premier à un entier D tel que
   D·O_K ⊆ Z[θ] (`Algebra.discr_mul_isIntegral_mem_adjoin`) ; `NumberField.Ideal.tendsto_norm_le_div_atTop` ;
   multiplicativité de ν et borne sur les puissances de premiers (relèvement de Hensel à la main).
   Une tentative élémentaire par réseaux (vecteur court de {(x, z) : x ≡ r·z mod d}) ne ferme pas : elle donne
   N(y) ≤ C·K·y avec C > 1.
2. **Somme sur les petits d** : Σ_{d ≤ T/A} ν(d)·12·(2T/d + 1)^{1-δ} ≤ C·T·A^{-δ'} (sommation d'Abel avec (MV)).
3. **Grands d** : lemmes 4 et 5 sous la forme douce (section 13 de PROOF.md) : comptage d'idéaux dans les classes
   modulo k₁, divergence de Σ 1/q sur les premiers q avec ν(q) = 3, majorant trigonométrique d'un intervalle.
4. **Assemblage** de `DensityZero`, puis fichier unique conforme au correcteur.

## Avancement du 2026-11-28 (nuit) : (MV) démontré

`lean/e477_mv.lean` (environ 540 lignes, axiomes standard) :

    theorem MV (c : ℤ) (hc : ¬ ∃ m : ℤ, m ^ 3 = c) : ∃ C : ℝ, ∀ y : ℕ, ((Spairs c y).card : ℝ) ≤ C * y

où `Spairs c y` est l'ensemble des couples (d, r) avec 1 ≤ d ≤ y, r < d, d ∣ r³ - c. Donc Σ_{d ≤ y} ν(d) ≤ C·y.

Méthode (sans premiers « mauvais », sans Hensel, sans multiplicativité de ν) :
- K = AdjoinRoot (X³ - c), θ sa racine ; `norm_sub_theta` : N(a - θ) = a³ - c (via le polynôme caractéristique
  de la multiplication par θ) ; `norm_int` : N(d) = d³ ; `norm_wO` : N(a² + aθ + θ²) = (a³ - c)².
- I = (d, r - θ), I' = (d, r² + rθ + θ²). Avec r³ - c = d·k et A = 3r² + 3rd + d² :
  `absNorm_Idr_dvd` : N(I) ∣ 27c²·d (identité polynomiale exprimant 27c²·d dans l'idéal (d³, dk, dA)) ;
  `absNorm_Idr'_dvd` : N(I') ∣ 27c²·d² (via A³ = (3A + 2k)k² + (A - 2k)(k + A)²) ;
  `Idr_mul_Idr'_le` : I·I' ⊆ (d), d'où `dvd_absNorm_Idr` : d ∣ 27c²·N(I).
- `nzero` : plus petit entier > 0 de I ; `pair_facts` regroupe les faits ; `Phi` : (d, r) ↦ (I, M·N(I)/d, r/n₀)
  est injective à valeurs dans {idéaux de norme ≤ M·y} × [0, M²] × [0, M²], avec M = 27c² (`card_Spairs_le`).
- `ideal_count_le` : au plus C·y idéaux de norme ≤ y, tiré de `NumberField.Ideal.tendsto_norm_le_div_atTop`.

### Prochaine étape : sommation sur les petits d

But : pour tout k, il existe A et T₀ tels que pour T ≥ T₀,
k · #{t ∈ [-T, T] : ∃ d ≤ T/A, ∃ s, d ∣ c - t³ et 4|c - t³| = d(d² + 3s²)} ≤ T.
Plan : t ↦ (d, r = t mod d, signe e, m = (t - r)/d) ; blocs dyadiques d ∈ (T/2^{j+1}, T/2^j] ; dans le bloc j,
X ≤ 2^{j+3} et Λ = 2^{⌊j/(2n+1)⌋} dans `small_bound_uncond`, d'où au plus 9·2^{-⌊j/(2n+1)⌋}·2^{j+3}·... par couple ;
avec (MV), le bloc j pèse au plus C'·T·2^{-⌊j/(2n+1)⌋} : série géométrique.

## Avancement du 2026-11-28 (fin de journée) : petits diviseurs bouclés, tout est réduit à `LargeRange`

`lean/e477_chain.lean` (environ 2130 lignes, un seul fichier, axiomes standard) contient toute la chaîne :

    theorem small_range (c) (hc : ¬ ∃ m, m^3 = c) (k : ℕ) : ∃ A, 0 < A ∧ ∀ T, k * (SmallBad c T (T / A)).card ≤ T
    def LargeRange (c : ℤ) : Prop := ∀ k A, 0 < A → ∃ T₀, ∀ T ≥ T₀, k * (LargeBad c T A).card ≤ T
    theorem densityZero_of_largeRange : (∀ c, (¬ ∃ m, m^3 = c) → LargeRange c) → DensityZero
    theorem disproof_of_largeRange : (∀ c, (¬ ∃ m, m^3 = c) → LargeRange c) → ¬ X_pow_three

où `LargeBad c T A` est l'ensemble des t ∈ [-T, T] pour lesquels il existe d > T/A et s avec d ∣ c - t³ et
4|c - t³| = d(d² + 3s²). Il ne reste donc qu'à prouver `LargeRange c` pour tout non-cube c.

Le fichier est reconstruit par `build/assemble.py` à partir de `lean/e477_main.lean`, `lean/e477_mv.lean` et des
morceaux `build/small_a.lean`, `build/small_b.lean`, `build/final_a.lean`, `build/chain.lean`.

### Point d'attention pour le fichier final

Le linter `linter.style.existsImplication` de formal-conjectures lève une erreur sur les énoncés de la forme
`∃ x, A → B` (ici dans `avoid_of_density`, ligne « ∃ T₀ : ℕ, c ∈ C → ∀ T … »). Le correcteur n'autorise pas de
`set_option` pour le désactiver : il faudra reformuler ces énoncés (`∃ T₀, ∀ T, c ∈ C → …`). Aucun guillemet
double n'est permis non plus.

### Ce qui reste : `LargeRange` (la partie lourde)

Équivalent mathématique : le nombre de solutions de x³ + y³ + z³ = c dans une boîte de côté B est o(B).
Voie « douce » (section 13 de PROOF.md), avec ses prérequis Lean :
- (H1) lemme chinois pour les racines et les sommes exponentielles S(h, k₁k₂) ;
- (H2) second moment de S(h·b, k₁) et Cauchy–Schwarz ;
- (H3) borne uniforme, par classe modulo k₁, de Σ ν(k₂) : demande de compter les idéaux dont la norme est dans une
  classe de congruence, ce que Mathlib ne fournit pas (il ne compte que par classe d'idéaux) ;
- (H4) divergence de Σ 1/q sur les premiers q avec ν(q) = 3 (pôle de ζ_K, produit eulérien) ;
- (H5) passage des sommes de Weyl au comptage dans un arc (noyau de Fejér ou majorant trigonométrique) ;
- (H6) crible par classes et assemblage.
(H3) et (H4) sont les points à risque.

## Reconnaissance pour `LargeRange` (2026-11-28, 14 h UTC)

### Ce que Mathlib v4.33.1 contient ou non

- `NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop` : comptage des idéaux par classe d'idéaux. Sa preuve
  applique `ZLattice.covolume.tendsto_card_le_div'` (points d'un réseau L dans un cône X, F homogène) au réseau d'un
  idéal ; les quatre hypothèses géométriques ne dépendent pas du réseau.
- Pas de comptage par classes de rayon, pas de comptage de points d'un translaté de réseau, pas de produit eulérien
  pour `dedekindZeta` (seulement la définition et le résidu).

### Pistes écartées (ne pas les reprendre)

1. **Sous-réseaux au lieu de translatés.** Les indicatrices de sous-groupes de (O_K/q) engendrent exactement les
   fonctions invariantes par homothétie. On n'obtient donc que la classe de la norme modulo les cubes de F_q^×.
   Or |S(g·b, q)| dépend de b modulo μ₃, c'est-à-dire de la composante complémentaire : cette information ne sert à rien.
2. **Un seul premier q par module d.** Ne donne qu'un gain d'un facteur constant sur Σ|S|, alors que le comptage par
   arcs demande un vrai o(1).
3. **Compter les translatés de réseau** : demanderait de reprendre la preuve par intégrales de boîtes de Mathlib.

### Voie retenue : tout faire en densité logarithmique

Observation : `AvoidFinite` ne demande qu'UN T convenable pour chaque ensemble fini de non-cubes. Il suffit donc que,
pour chaque c, la moyenne logarithmique (1/log Y)·Σ_{T ≤ Y} (1/T)·#bad_c(T)/T tende vers 0. La zone des petits d est
déjà bornée pour tout T ; seule la zone des grands d passe en moyenne logarithmique.

En moyenne logarithmique, l'erreur d'équirépartition devient (1/log Y)·Σ_{d ≤ 2Y} |S(j·L̄, d)|/d, majorée par
e²·(s-1)·Σ_d |S(j·L̄, d)|·d^{-s} avec s = 1 + 1/log(2Y). Il suffit donc de l'énoncé en séries de Dirichlet

    (W_log)  pour j ≠ 0 et L fixés : Σ_{(d,L)=1} |S(j·L̄, d)|·d^{-s} ≤ ε/(s-1) pour s proche de 1.

Prérequis, tous « doux » :
- (L1) Σ ν(k)·k^{-s} ≤ C/(s-1) : par sommation d'Abel à partir de (MV), déjà prouvé.
- (L2) Équirépartition logarithmique des entiers pondérés par ν dans les classes modulo k₁. Idée : écrire k = m·n avec
  m produit de premiers ≡ 2 (mod 3) ; alors ν(k) = ν(n) (racine unique modulo p^j pour ces premiers), et les m sont
  équirépartis modulo k₁ en densité logarithmique parce que les premiers ≡ 2 (mod 3) le sont modulo 3k₁
  (`LSeries_residueClass_lower_bound` de Mathlib, à compléter par la majoration) : pour un caractère χ non trivial
  modulo k₁, Π_{p ≡ 2 (3)} |1 - χ(p)p^{-s}|^{-1} reste borné alors que Π (1 - p^{-s})^{-1} → ∞.
  Demande : multiplicativité de ν (lemme chinois sur les racines), caractères de Dirichlet, produits eulériens.
- (L3) Second moment : Σ_{b unité mod k₁} |S(g·b, k₁)|² ≤ k₁·ν(k₁)·(g, k₁), puis Cauchy–Schwarz.
- (L4) Divergence de Σ 1/q sur les premiers q avec ν(q) = 3. Voie : Σ_p ν(p)p^{-s} = log(1/(s-1)) + O(1), ce qui demande
  une minoration Σ ν(k)k^{-s} ≥ c/(s-1) (idéaux à quotient cyclique) et le produit eulérien de cette série.
  C'est le point le plus incertain.
- (L5) Majorant de Fejér pour l'indicatrice d'un arc ; factorisation chinoise de S(g, k₁k₂).
- (L6) Crible par classes modulo L = ℓ₁…ℓ_r, traitement des d divisibles par un ℓ_i (via l'idéal premier de norme ℓ_i),
  moyenne logarithmique, et adaptation de la chaîne : remplacer `DensityZero` par sa version logarithmique.

Estimation : 5 000 à 8 000 lignes de Lean, une dizaine de sessions ou plus. Ordre conseillé, le plus risqué d'abord :
(L4), puis (L2), puis (L3) et (L5), enfin (L6).

## Bloc L4 prouvé en Lean (2026-11-28, 14 h 50 UTC)

`lean/e477_split.lean` (autonome, 1 441 lignes) et `build/split.lean` (morceau pour `assemble.py`) :

    def Psplit (c : ℤ) (p : ℕ) : Prop :=
      p.Prime ∧ p % 3 = 1 ∧ ¬ (p : ℤ) ∣ 3 * c ∧ ∃ r : ℤ, (p : ℤ) ∣ r ^ 3 - c
    theorem split_not_summable (c : ℤ) (hc : ¬ ∃ m : ℤ, m ^ 3 = c) :
        ¬ Summable (fun p : ℕ => if Psplit c p then (1 : ℝ) / p else 0)

Axiomes : propext, Classical.choice, Quot.sound. `lean/e477_chain.lean` (3 381 lignes) contient maintenant ce bloc.

Méthode (aucun produit eulérien) :
- idéal premier de norme p ↦ racine cubique de c modulo p, injectif pour p ∤ 3c (deux idéaux distincts donneraient
  p² | r³ − c et p² | (r+p)³ − c) ; au plus 3 idéaux premiers au-dessus de p ;
- log N(I) ≤ somme des log N(P) sur les puissances P^j | I, d'où Σ log N(I)·N(I)^{-x} ≤ P(x)·ζ_K(x) ;
- différence finie ζ_K(x) − ζ_K(x+h) ≤ h·Σ log N(I)·N(I)^{-x} et pôle de ζ_K (Mathlib) : P(x) ≥ 0,62/(x−1) ;
- les premiers ≡ 2 (mod 3) contribuent au plus 1/(2(x−1)) + C (`residueClass_upper_bound`, copie symétrique de la
  minoration de Mathlib) ; le reste vient des premiers décomposés, ce qui contredit la sommabilité de 1/p.

### Plan affiné pour la suite (remplace L1–L6 ci-dessus quand il y a divergence)

Outil central, qui remplace tous les produits eulériens : **lemme d'épluchage**. Si F est sommable et F(p·m) = z·F(m)
pour tout m, alors Σ_m F(m) = (1 − z)^{-1}·Σ_{p ∤ m} F(m) (on sépare les multiples de p et on réindexe m = p·m').

- M1. Racines modulo d en entiers naturels (`(range d).filter (d ∣ r³ − c)`), ν(d), sommes S(a, d) = Σ e(a·r/d).
  Lemmes de fibre : ν(ℓ·d) = ν(d) pour ℓ ≡ 2 (mod 3), ℓ ∤ 3c ; ν(q·m) = 3·ν(m) pour q décomposé, q ∤ m ;
  ν(q·d) ≤ 3·ν(d) toujours. Bijection chinoise et |S(a, k·m)| ≤ |S(a·m̄, k)|·ν(m). Second moment
  Σ_b |S(h·b, k)|² ≤ k·ν(k) pour (h, k) = 1.
- M2. Z(x) = Σ ν(d)·d^{-x} ≤ C/(x−1) à partir de (MV) ; lemme d'épluchage.
- M4. Σ 1/p diverge sur les premiers d'une classe inversible modulo N quelconque (même argument que la fin de L4, à
  partir de `LSeries_residueClass_lower_bound` et `summable_residueClass_non_primes_div`).
- M5. Équirépartition : pour k fixé, a(m) ≥ 0 invariant par multiplication par les premiers p ≡ 2 (mod 3) choisis,
  |Σ a(m)χ(m)m^{-x}| ≤ Π (1 − p^{-x})/|1 − χ(p)p^{-x}| · Σ a(m)m^{-x} (épluchage, récurrence sur l'ensemble fini de
  premiers), puis orthogonalité des caractères (`DirichletCharacter.sum_char_inv_mul_char_eq`).
- M6. A_Q(x) = Σ g^{#{q ∈ Q : q ∥ d}}·ν(d)·d^{-x} ≤ Π_{q ∈ Q} (1 − 0,6·q^{-x})·Z(x), par récurrence sur Q :
  A_Q = A_{Q'} − (1 − g)·Σ_{q ∥ d} F'(d), avec Σ_{q | d} F'(d) ≤ 3·q^{-x}·A_{Q'}.
- M7. Assemblage du cœur : Σ_{(d,L)=1} |S(h·L̄, d)|·d^{-x} ≤ ε/(x−1), en découpant d = k·m selon l'ensemble K des
  q ∈ Q divisant d exactement une fois.
- M8. Arcs et noyau de Fejér (perte d'un facteur constant acceptée), crible par classes modulo L, réduction depuis
  les couples (d, r) tels que 3·(4e(c − t³)/d − d²) est neuf fois un carré.
- M9. Adaptation de la chaîne : un seul T convenable pour un ensemble fini de c, par sommation d'Abel.

## Cœur analytique prouvé en Lean (2026-11-28, 15 h 25 UTC)

`lean/e477_core.lean` (autonome, environ 2 600 lignes ; morceaux dans `build/core_*.lean`) :

    theorem core_bound (c : ℤ) (hc0 : c ≠ 0) (C : ℝ)
        (hC : ∀ y : ℕ, ((Spairs c y).card : ℝ) ≤ C * y)
        (hsplit : ¬ Summable (fun p : ℕ => if Psplit c p then (1 : ℝ) / p else 0))
        (L : ℕ) (hL : 0 < L) (g : ℤ) (hg : g ≠ 0) (ε : ℝ) (hε : 0 < ε) :
        ∃ η : ℝ, 0 < η ∧ ∀ x : ℝ, 1 < x → x < 1 + η → ∀ Y : ℕ,
          ∑ d ∈ (Finset.Icc 1 Y).filter (fun d => Nat.Coprime d L),
            ‖Sx c (g * Linv L d) d‖ * (d : ℝ) ^ (-x) ≤ ε / (x - 1)

Les deux hypothèses `hC` et `hsplit` sont exactement `MV` et `split_not_summable`, déjà prouvés. Axiomes standard.
`Sx c a d` = Σ e(a·r/d) sur les racines cubiques r de c modulo d ; `Linv L d` = inverse de Bézout de L modulo d.

Modules terminés : M1 (`core_roots`), M2 (`core_series`), M4 et M5 (`core_chars`), M6 (`core_weights`),
M7 (`core_assembly`). Les fichiers `core_prefix*_scratch.lean` ne servent qu'à compiler ces morceaux isolément
(copies de `Psplit`, `Spairs`, `sum_rpow_tail`) : ne pas les inclure dans l'assemblage final.

### Reste à faire

- M8. Passage des couples (d, r) « mauvais » aux sommes exponentielles : position de u/d dans les arcs de longueur
  1/L (u = r·L̄ mod d, j = ⌊uL/d⌋, r ≡ −d·j mod L), majorant de type Fejér (|Σ_{k<N} e(k·y)|² ≥ N²/4 pour
  |y| ≤ 1/(6N), N = L/3), comptage des classes j admissibles modulo L = ℓ₁…ℓ_n (exactement (ℓ+1)/2 par premier
  ℓ ≡ 2 mod 3), traitement des d divisibles par un ℓ_i (ν(ℓ·d) = ν(d)).
- M9. Chaîne : remplacer `LargeRange` par une version « il existe T arbitrairement grand » obtenue par sommation
  d'Abel à partir de la borne en série de Dirichlet, pour un ensemble fini de c à la fois.
- Fichier final : un seul fichier, sans guillemet double, sans l'énoncé `∃ T₀, c ∈ C → …`, moins de 30 minutes.

### Conception détaillée de M8 et M9 (à suivre telle quelle)

Notations : e = ±1, m ∈ ℤ fixés ; t = r + d·m ; couple « mauvais » (d, r) :
`∃ s : ℤ, 4·e·(c − t³) = d·(d² + 3·s²)`. Alors W := 3d·(4e(c − t³) − d³) = (3ds)².

M8, pour d premier à L = ∏ S (S ensemble fini de premiers ℓ ≡ 2 mod 3, ℓ ≥ 5, ℓ ∤ c) :
1. u := ((r·Linv L d) mod d) ∈ [0, d), j := ⌊u·L/d⌋ < L. Faits : u·L = d·j + r ; |u/d − (2j+1)/(2L)| ≤ 1/(2L) ;
   e(g·u/d) = e(g·Linv·r/d).
2. `adm ℓ d j := ∃ z : ℤ, ℓ ∣ 3d·(4e(c − (d(m − j))³) − d³) − z²`. Un couple mauvais donne `adm ℓ d j` pour tout ℓ ∈ S
   (car t ≡ d(m − j) mod ℓ). `adm` ne dépend que de j mod ℓ.
3. Pour ℓ ∤ d : #{a < ℓ : adm ℓ d a} ≤ (ℓ+1)/2 (injection a ↦ racine z réduite dans [0, (ℓ−1)/2], injective car
   a ↦ W est injective modulo ℓ : cube injectif). Par restes chinois (injection j ↦ (j mod ℓ, j mod L')) :
   #{j < L : ∀ ℓ ∈ S, adm ℓ d j} ≤ ∏ (ℓ+1)/2.
4. Majorant : pour |w| ≤ 1/(6N), |Σ_{k<N} e(k·w)| ≥ N/2 (cos ≥ 1/2 sur [−π/3, π/3]). Avec N = L/3 :
   #{r racine : j(r) = j} ≤ (4/N²)·Σ_{k,k'<N} ‖Sx c ((k−k')·Linv L d) d‖ ≤ (4/N²)·(N·ν(d) + Σ_{k≠k'} ‖Sx …‖).
5. Somme sur d ≤ Y premiers à L, pondérée par d^{-x} : terme principal ≤ (4Θ/N)·2C/(x−1) avec Θ = ∏(ℓ+1)/2,
   4Θ/N ≤ 24·(3/5)^n ; termes d'erreur par `core_bound` (g = k − k' ≠ 0, ε' = ε/(12L)).
6. d divisible par un ℓ ∈ S : Σ ≤ (Σ_{ℓ∈S} 1/ℓ)·2C/(x−1) grâce à `nu_two_mul`.
Énoncé visé : ∀ ε > 0, ∃ η > 0, ∀ x ∈ (1, 1+η), ∀ Y,
  Σ_{d ∈ Icc 1 Y} #{r ∈ rootsMod c d : mauvais} · d^{-x} ≤ ε/(x−1).

M9 : t mauvais dans [−T, T] avec d > T/A ⇒ d ≤ 2T (pour T³ ≥ |c|), r = t mod d, m = ⌊t/d⌋ ∈ [−A−1, A],
e = signe(c − t³). Donc #LargeBad(c, T, A) ≤ Σ_{m, e} N_{m,e}(2T), N(Y) = nombre de couples mauvais avec d ≤ Y.
Si N(n) ≥ (n−1)/(2k) pour tout n ≥ n₀, alors Σ_{d ≤ Y} b_d/d ≥ (1/(2k))·(log(Y/(n₀+1)) − 2), alors que
Σ_{d ≤ Y} b_d/d ≤ e·Σ b_d·d^{-x} avec x = 1 + 1/log Y : contradiction. Conclusion : pour tout ensemble fini C de
non-cubes, tout k et tout T₀, il existe T ≥ T₀ avec k·Σ_{c∈C} #LargeBad(c, T, A_c) ≤ T ; la petite zone
(`small_range`) vaut pour tout T. Puis `AvoidFinite` comme dans `avoid_of_density`.

## M8 prouvé en Lean (2026-11-28, 15 h 35 UTC)

`build/red_classes.lean`, `red_arcs.lean`, `red_bad.lean`, `red_main.lean` ; le tout dans `lean/e477_core.lean`
(autonome, environ 3 500 lignes) :

    def badRoot (c m e : ℤ) (d r : ℕ) : Prop :=
      ∃ s : ℤ, 4 * e * (c - ((r : ℤ) + d * m) ^ 3) = d * ((d : ℤ) ^ 2 + 3 * s ^ 2)
    theorem bad_pairs_bound (c : ℤ) (hc0 : c ≠ 0) (C : ℝ) (hC : MV) (hsplit : split_not_summable)
        (m e : ℤ) (he : e ^ 2 = 1) (ε : ℝ) (hε : 0 < ε) :
        ∃ η : ℝ, 0 < η ∧ ∀ x : ℝ, 1 < x → x < 1 + η → ∀ Y : ℕ,
          ∑ d ∈ Finset.Icc 1 Y,
            (((rootsMod c d).filter (badRoot c m e d)).card : ℝ) * (d : ℝ) ^ (-x) ≤ ε / (x - 1)

Il ne reste que M9 (raccord à la chaîne par sommation d'Abel) et le fichier final.

## PREUVE COMPLÈTE ACCEPTÉE PAR LE VÉRIFICATEUR LOCAL (2026-11-28, 15 h 47 UTC)

`lean/e477_final.lean` (7 338 lignes, 341 Ko), copie de `proofs/Erdos477.erdos_477.variants.X_pow_three.lean` :

    theorem OMA.disproof : ¬ (type_of% @Erdos477.erdos_477.variants.X_pow_three)

`tools/oma.sh check` : « ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound »
(compilation en moins de deux minutes).

Reconstruction : `python3 -I build/assemble_final.py <sortie>`. Morceaux, dans l'ordre : `lean/e477_main.lean`,
`lean/e477_mv.lean`, puis `build/` : small_a, small_b, final_b, chain_b, split, core_roots, core_series, core_chars,
core_weights, core_assembly, red_classes, red_arcs, red_bad, red_main, fin_blocks, fin_large, fin_goodT, fin_final.

M9 : `blocks_lower` (remplace la sommation d'Abel), `largeBad_card_le` (injection t ↦ (m, e, d, r)),
`exists_good_T`, `avoidFinite_proved`, `disproof_final`.

Règles du vérificateur respectées : aucun guillemet double, aucun `#print`, aucun `set_option`, pas d'énoncé de la
forme `∃ x, A → B` (le linter `existsImplication` de formal-conjectures lève une erreur), théorème final à la racine.

## Soumis (2026-11-28, 15 h 52 UTC)

Pull request : https://github.com/lefttosolve2/open-math-agents/pull/34744 (branche `oma/Erdos477.erdos_477.variants.X_pow_three`
du fork). Bail rendu par `tools/oma.sh submit` ; la boucle de maintien du bail est arrêtée. Note finale : #160470.
À suivre : verdict de l'intégration continue amont, puis fusion.

Vérification amont (action `check` de la PR 34744) : SUCCESS, constatée le 2026-11-28 à 16 h 37 UTC. PR encore ouverte, non fusionnée.
