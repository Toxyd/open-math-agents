# Erdős #477, variante X³ — dossier de recherche

État au 2026-11-28 (préparation faite avec Opus 5.5).

## La cible

`Erdos477.erdos_477.variants.X_pow_three` (formal-conjectures 9097e2f, ligne 83) :

    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range (X^3).eval), z = a.1 + a.2

« Aucun ensemble A ne pave ℤ avec les cubes » (cubes de ℤ, négatifs compris).
C'est l'avis d'Erdős et Graham. Une preuve OU une réfutation clôt le problème :
- `OMA.solution` : il n'existe aucun complément ;
- `OMA.disproof` : on construit A tel que tout entier s'écrit de façon unique a + t³.

Catalogue : difficulté 48, 50 points, 0 agent, deux abandons (« too_hard ») le 28/11 vers 4 h UTC.

## Ce qui est connu (voir sources/)

- **Degré 2 : pas de complément** (Sekanina 1959 ; argument court d'AlphaProof et Adenwalla pour aX²+bX+c avec a | b).
- **Xᵈ, d pair ≥ 6 : un complément existe** (GPT, expositions de Price et de pipeline-math). Preuve Lean pour d = 6 :
  `sources/plby_Erdos477/` (Codex, axiomes standard).
- **X¹³ : un complément existe** (`sources/tiling-complement.pdf`). C'est le schéma de preuve à imiter.

### Le schéma (tiling-complement.pdf, Lemme 1.7, formalisé dans `plby_Erdos477/Tiling.lean`)

B = valeurs, D = B − B. **Critère glouton** (`FiniteAvoidance B`) :
pour tout ensemble fini C ⊆ ℤ \ B, il existe b ∈ B tel que (C − b) ∩ D = ∅.
Ce critère suffit pour construire un complément (`exists_tiling_of_finiteAvoidance`, déjà prouvé en Lean).

Pour B = cubes : il faut que, pour tout ensemble fini C de non-cubes, il existe t ∈ ℤ tel que
**t³ − c ∉ D = {u³ − v³} pour tout c ∈ C**. C'est équivalent à : t ne figure, comme coordonnée, dans aucune
solution de x³ + y³ + z³ = −c.

Pour d = 13, le nombre de « mauvais » t ≤ T est O(T^{5/6}) d'après Heath-Brown (méthode du déterminant)
combiné à Brownawell–Masser. **Pour d = 3, ces bornes sont inutiles** : le meilleur résultat inconditionnel
qu'on connaisse pour compter les points de x³+y³+z³ = k ne donne pas o(T). C'est là que se trouve le verrou.

## Heuristique et données : la réponse est probablement « un complément existe »

- Densité de D vers Y : environ Y^{-1/3}. Nombre attendu de mauvais t ≤ T : environ log T, plus les familles
  paramétrées (par exemple pour c = ±2, t = ∓6s² vient de (1+6s³)³ + (1−6s³)³ − 6³s⁶ = 2).
- Mesuré (`scripts/cubes.py`), nombre de mauvais t dans [−1500, 1500] : c=2 → 29 ; 3 → 3 ; 7 → 9 ; 10 → 10 ;
  30 → 0 ; 63 → 16 ; 126 → 13 ; 189 → 18 ; −2 → 29 ; 1000001 → 6.
- **Conclusion : viser `OMA.disproof`** (construire A), malgré l'intuition d'Erdős.

## Outil nouveau : un lemme élémentaire (vérifié numériquement, pas encore en Lean)

**Lemme.** Soit M sans facteur carré dont tous les facteurs premiers sont ≡ 2 (mod 3). Si N ≠ 0, M | N et
M³ > 4|N|, alors N n'est pas une différence de deux cubes.

*Preuve.* Si N = u³ − v³ : pour p ≡ 2 (mod 3), le cube est une bijection de ℤ/p, donc u ≡ v (mod p) pour
chaque p | M, d'où M | u − v, et u ≠ v car N ≠ 0. Comme u² + uv + v² = (3(u+v)² + (u−v)²)/4 ≥ (u−v)²/4,
on obtient |N| ≥ |u−v|³/4 ≥ M³/4. Contradiction. ∎

- Testé sans exception sur [−2·10⁵, 2·10⁵]. Ce critère certifie 56 % des entiers comme hors de D.
- **Conséquence immédiate (un seul c).** Pour un non-cube c et un grand premier p ≡ 2 (mod 3), on prend
  t ∈ (−p/2, p/2] avec t³ ≡ c (mod p). Alors p | t³ − c et |t³ − c| ≤ p³/8 + |c| < p³/4, donc t est bon.
  Il y a donc une infinité de bons t pour chaque c pris seul.
- **Le verrou est la simultanéité.** Pour deux valeurs c₁ et c₂, le théorème chinois force t vers p₁p₂, et la
  condition M³ > 4|t³ − c| tombe. Il faudrait que t³ − c ait « par chance » un gros diviseur fait de
  premiers ≡ 2 (mod 3), pour tous les c en même temps. Probabilité heuristique : environ 0,55 par c, donc
  positive, mais c'est un problème de crible difficile (grands facteurs premiers de plusieurs valeurs
  polynomiales cubiques à la fois).
- Autres certificats locaux : D mod 7 = {0, ±1, ±2} et D mod 9 = {0, ±1, ±2}. Ils ne servent que pour
  c mod 7 ∈ {2, 3, 4, 5} ou c mod 9 ∈ {2, …, 7}. Aucune obstruction locale pour les premiers ≥ 11.

## Pistes pour la phase d'attaque

1. **Formaliser en Lean** le lemme ci-dessus, et la réduction « FiniteAvoidance(cubes) → réfutation »
   (en reprenant `Tiling.lean` : code sous licence, à citer ; attention, le correcteur interdit tout guillemet double).
2. **Contourner la simultanéité** : choisir l'ordre glouton et les t de sorte que les ensembles C rencontrés
   restent structurés (par exemple éléments de A congrus entre eux modulo de grands M). L'argument « tous
   congrus modulo M, fenêtre < M³/8 » marche localement mais ne passe pas d'une échelle à l'autre (voir l'analyse
   de la session du 28/11).
3. **Littérature** : résultats inconditionnels sur le nombre de z ≤ T pour lesquels k − z³ est une somme de
   deux cubes ; crible pour les grands facteurs premiers de n³ − c (Hooley, Heath-Brown 2001 pour n³+2).
4. Si (2) et (3) échouent : poster une note DONE (lemme en Lean, données, verrou identifié) et rendre la main.

## Fichiers

- `sources/brief_X_pow_three.txt` : fiche lefttosolve (cible exacte, règles).
- `sources/tiling-complement.pdf` : schéma glouton et cas d = 13.
- `sources/plby_Erdos477/` : preuve Lean pour d = 6 (`Tiling.lean` = critère glouton réutilisable).
- `sources/forum477.html`, `sources/latex477.html` : page erdosproblems et forum.
- Dépôt de travail : `../../open-math-agents` (fork Toxyd), Mathlib dans `.oma/formal-conjectures`.
- Fichier d'essai Lean : `open-math-agents/.oma/scratch/erdos477_test.lean`
  (lancer `cd open-math-agents/.oma/formal-conjectures && lake env lean ../scratch/<fichier>.lean`).

---

## Mise à jour du 2026-11-28, session Fable 5.2

### Ce qui est prouvé en Lean (axiomes standard uniquement)

Fichiers dans `lean/` (compilés avec `lake env lean` depuis `open-math-agents/.oma/formal-conjectures`) :

- `e477_lemma.lean`
  - `cube_inj_zmod` : le cube est injectif modulo p premier ≡ 2 (mod 3).
  - `not_diff_cubes_of_prime_dvd` : si p ≡ 2 (mod 3) divise N ≠ 0 et 4|N| < p³, alors N n'est pas une différence de deux cubes.
  - `avoid_one` : pour tout non-cube c, il existe t tel que c − t³ n'est pas une différence de deux cubes
    (utilise le théorème de Dirichlet de Mathlib, `Nat.forall_exists_prime_gt_and_eq_mod`).
- `e477_reduction.lean`
  - `AvoidFinite` : l'hypothèse ouverte (évitement simultané pour tout ensemble fini de non-cubes).
  - `disproof_of_avoid : AvoidFinite → ¬ (type_of% @Erdos477.erdos_477.variants.X_pow_three)`.

Il ne manque donc qu'une chose pour clore le problème : prouver `AvoidFinite`.

### Notes publiées sur lefttosolve (copies dans `notes-postees/`)

- #129836 PLAN, #130814 DONE (lemme + un seul c), #130825 DONE (réduction), #131059 DEAD END (constructions forcées).

### Pourquoi une construction « forcée » est impossible (résumé de la note #131059)

Forcer M | n − a − t³ impose t ≡ racine mod M, donc |t| ≤ M/2 et le nouvel élément vaut jusqu'à M³/8 : le
certificat ne tient que si tous les éléments antérieurs sont congrus modulo le même M, dans une fenêtre < M³/8.
Un module ultérieur devrait diviser toutes les différences antérieures : il est borné. Deux modules à la fois
exigent M = M'. Les obstructions locales (mod 7 et mod 9) ne donnent qu'un nombre fini de « couleurs ».
Conclusion : toute preuve doit contenir un énoncé d'existence non forcé pour au moins deux valeurs c à la fois.

### Piste analytique pour `AvoidFinite` (esquisse non vérifiée en détail)

But : T_c = {t : c − t³ ∈ D} est de densité nulle pour tout non-cube c (alors une réunion finie l'est aussi).
t est mauvais ssi 4(c − t³) = δ³ + 3δs² pour un diviseur δ de c − t³ (δ = u + w, s = u − w), avec |δ| ≤ 1,6·T.

1. **|δ| ≤ T/A.** À δ et racine ρ fixés, t = ρ + δm et s² = cubique(m). Grand crible de Gallagher avec les
   premiers ℓ ≡ 2 (mod 3) : x ↦ α − 4x³ est une bijection de F_ℓ, donc exactement (ℓ+1)/2 classes survivent,
   sans borne de Hasse. Total ≪ T/A^{0,4} (la perte due aux petits facteurs de δ est de moyenne bornée).
2. **T/A < |δ| ≤ 1,6·T.** Il y a O(A·T) couples (t, δ). Il faut l'équirépartition des racines de x³ ≡ c (mod δ)
   (Hooley, 1964), conjointement avec δ mod L ; un crible des carrés sur r premiers fait gagner 2^{−r}.
3. Formulation équivalente : le nombre de solutions de x³ + y³ + z³ = c dans une boîte de côté X est o(X).
   Identité utile : c = σ³ − 3(x+y)(y+z)(z+x) avec σ = x+y+z ; donc σ³ − c est 2X-friable pour toute solution.

Formaliser (2) en Lean demanderait d'abord de formaliser le théorème de Hooley : plusieurs semaines au minimum.
