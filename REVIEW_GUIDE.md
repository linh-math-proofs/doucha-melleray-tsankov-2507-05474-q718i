# Review guide: A Non-Trivial Minimal Subshift of Finite Type on a Non-Finitely Generated Group

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`NOTE.pdf`](NOTE.pdf).

- **Source problem:** [arXiv:2507.05474](https://arxiv.org/abs/2507.05474)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 106 | `8aa263d7846985810b67f03168963b8ad749a0f6e4b2616175adbc0bfbcc8362` |
| [`Defs.lean`](Defs.lean) | 57 | `1e31e80b1427a760728448f212bcffa975c0b93f15d0c8346b58231b3c433bb9` |
| [`comparator.json`](comparator.json) | 15 | `679c1408a3c0e07c6e0f21c77d1891c7e31fb85bcd7c2cd04e6748f37c6659c1` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `DMT2507.main_target`
- **Exported answer/definition(s):** `DMT2507.answer`
- **Permitted axioms:** `propext, Classical.choice, Quot.sound`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Data.Countable.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order

@[expose] public section

namespace DMT2507

/-- Left-shift action `(g · x)(h) = x(g⁻¹ h)` of a group `G` on `A^G`
(`arXiv:2507.05474v2`, Section 2.2, PDF p. 6). -/
def shiftLeft {G A : Type*} [instG : Group G] (g : G) (x : G → A) : G → A :=
  fun h => x (g⁻¹ * h)

/-- For a finite support `F : Finset G` and an `F`-pattern `p : F → A`, the cylinder set
`C_p = {x ∈ A^G : x|_F = p}` (`arXiv:2507.05474v2`, Section 2.2, eq. (2.4), PDF p. 7). -/
def cylinder {G A : Type*} (F : Finset G) (p : F → A) : Set (G → A) :=
  {x : G → A | ∀ f : F, x f.1 = p f}

/-- A subshift `X ∈ 𝒮(A^G)` is a non-empty, closed, `G`-shift-invariant subset of `A^G`
equipped with the product topology (`arXiv:2507.05474v2`, Definition 2.1 & Section 2.2,
PDF pp. 5–7). -/
def IsSubshift {G A : Type*} [instG : Group G] [instTop : TopologicalSpace A]
    (X : Set (G → A)) : Prop :=
  X.Nonempty ∧ IsClosed X ∧ ∀ (g : G) (x : G → A), x ∈ X → shiftLeft g x ∈ X

/-- A subshift `X ∈ 𝒮(A^G)` is minimal (`X ∈ 𝒮_min(A^G)`) if it has no proper subshifts
(`arXiv:2507.05474v2`, Definition 2.4 & Section 2.2, PDF pp. 6–7). -/
def IsMinimalSubshift {G A : Type*} [instG : Group G] [instTop : TopologicalSpace A]
    (X : Set (G → A)) : Prop :=
  IsSubshift X ∧ ∀ (Y : Set (G → A)), IsSubshift Y → Y ⊆ X → Y = X

/-- A subshift `X ⊆ A^G` is of finite type (`IsSFT`, `arXiv:2507.05474v2`, Section 2.2,
eq. (2.5), PDF p. 7) if `X` is non-empty and there exist a finite defining window `F : Finset G`
and a collection `P : Set (F → A)` of forbidden `F`-patterns (automatically finite whenever `A`
is finite) such that `X` consists of all configurations whose `G`-shifts avoid every `p ∈ P`. -/
def IsSFT {G A : Type*} [instG : Group G] (X : Set (G → A)) : Prop :=
  X.Nonempty ∧
    ∃ (F : Finset G) (P : Set (F → A)),
      X = {x : G → A | ∀ (g : G) (p : F → A), p ∈ P → shiftLeft g x ∉ cylinder F p}

/-- Question 7.18(i) (`\label{q:sofic-min-exist}`) of Doucha, Melleray, and Tsankov
(*"Dense and comeager conjugacy classes in zero-dimensional dynamics"*, `arXiv:2507.05474v2`,
Section 7.3, PDF p. 31; also Question 1 of Salo, `arXiv:2507.06599`, Section 1, PDF p. 1):
does there exist a countable non-finitely generated group `G` which admits a non-trivial,
minimal subshift of finite type over a finite discrete alphabet `A`? -/
def ExistsNonFGMinimalSFT : Prop :=
  ∃ (G : Type) (instG : Group G) (instCnt : Countable G),
    ¬ Group.FG G ∧
    ∃ (A : Type) (instFin : Fintype A) (instTop : TopologicalSpace A)
      (instDisc : DiscreteTopology A) (X : Set (G → A)),
      X.Nontrivial ∧ IsSFT X ∧ IsMinimalSubshift X

/-- Anchor 1 (Definition 2.4 & Section 2.2, PDF pp. 6–7): over any discrete alphabet `A`,
every SFT is a closed shift-invariant subshift (`IsSFT X → IsSubshift X`), and `IsMinimalSubshift X`
is equivalent to every `G`-orbit being dense in `X`. -/
theorem sanity_sft_isSubshift_and_minimal_iff_dense_orbit {G A : Type*} [Group G]
    [TopologicalSpace A] [DiscreteTopology A] (X : Set (G → A)) :
    (IsSFT X → IsSubshift X) ∧
    (IsMinimalSubshift X ↔
      IsSubshift X ∧ ∀ x ∈ X, closure (Set.range fun g : G => shiftLeft g x) = X) := by
  sorry

/-- Anchor 2 (Hypothesis non-vacuity & single-step co-induction on `C_2 ≤ C_4`, PDF pp. 25, 31):
(1) dropping `X.Nontrivial` makes Question 7.18(i) true via a singleton SFT on `FreeGroup ℕ`
(`Countable` and `¬ Group.FG`);
(2) dropping `¬ Group.FG G` makes Question 7.18(i) true via the 4-element minimal SFT on
`Multiplicative (ZMod 4)` co-induced from `{0, 2}`. -/
theorem sanity_nonfg_singleton_and_fg_c4_coinduced_minimal_sft :
    (∃ (G : Type) (_ : Group G) (_ : Countable G),
      ¬ Group.FG G ∧
      ∃ X : Set (G → Bool), IsSFT X ∧ IsMinimalSubshift X) ∧
    (∃ (G : Type) (_ : Group G) (_ : Countable G),
      Group.FG G ∧
      ∃ X : Set (G → Bool), X.Nontrivial ∧ IsSFT X ∧ IsMinimalSubshift X) := by
  sorry

/-- Anchor 3 (Section 7.1 co-induction & Proposition 7.16 / Ceccherini-Silberstein–Coornaert
Corollary 5.2, PDF pp. 25, 31): on any non-finitely generated group `G`, every non-trivial SFT
is infinite (`X.Infinite`), confirming `X.Nontrivial ↔ X.Infinite` for SFTs when `¬ Group.FG G`. -/
theorem sanity_nontrivial_sft_infinite_of_not_fg {G A : Type*} [Group G]
    (hNotFG : ¬ Group.FG G) {X : Set (G → A)} (hNontriv : X.Nontrivial) (hSFT : IsSFT X) :
    X.Infinite := by
  sorry

/-- Anchor 4 (Direct-product co-induction obstruction — Salo `arXiv:2507.06599` Theorem 19 /
Doucha `arXiv:2211.08145` Theorem 5.5): for any non-trivial SFT `XH` on `H` and any non-trivial
group `L`, the co-induced SFT `X = {z : H × L → A | ∀ l, (fun h => z (h, l)) ∈ XH}` on `H × L`
is a non-trivial SFT that is never minimal. -/
theorem sanity_direct_product_coinduced_not_minimal {H L A : Type*} [Group H] [Group L]
    [Nontrivial L] [TopologicalSpace A] [DiscreteTopology A]
    {XH : Set (H → A)} (hNontriv : XH.Nontrivial) (hSFT : IsSFT XH) :
    let X : Set (H × L → A) := {z | ∀ l : L, (fun h => z (h, l)) ∈ XH}
    X.Nontrivial ∧ IsSFT X ∧ ¬ IsMinimalSubshift X := by
  sorry

def answer : Bool := sorry

theorem main_target :
    if answer then ExistsNonFGMinimalSFT else ¬ ExistsNonFGMinimalSFT := by
  sorry

end DMT2507
```

## 2. Dictionary to the paper and mechanization boundary

- **Formalized scope:** Complete, sorry-free Lean 4 formalization verified with Comparator using standard axioms (propext, Classical.choice, Quot.sound).
- **Statement divergences from source paper:** None.

## 3. Proof architecture and module map

Total Lean source: **8 modules** (**4,381 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 106 | `shiftLeft` (L15), `cylinder` (L20), `IsSubshift` (L26), `IsMinimalSubshift` (L32), `IsSFT` (L40), `ExistsNonFGMinimalSFT` (L50), +6 more |
| [`Defs.lean`](Defs.lean) | 57 | `shiftLeft` (L15), `cylinder` (L20), `IsSubshift` (L26), `IsMinimalSubshift` (L32), `IsSFT` (L40), `ExistsNonFGMinimalSFT` (L50) |
| [`GroupK.lean`](GroupK.lean) | 724 | Part 1: Ping-Pong Embedding `F_2 →* V` and Disjoint-Support Commutator (Lemma 4) — `U` (L15), `ppWord` (L17), `ppTable` (L23), `ppEval` (L29), `ppEval_apply` (L32), `checkDisjWords` (L37), +52 more |
| [`Solution.lean`](Solution.lean) | 387 | Part 1: General SFT Subshift & Dense-Orbit Minimality Equivalence — `shiftLeft_one` (L13), `shiftLeft_mul` (L18), `continuous_shiftLeft` (L23), `isOpen_cylinder` (L27), `isSFT_shiftInvariant` (L36), `isSubshift_of_isSFT` (L43), +32 more |
| [`ThompsonSFT.lean`](ThompsonSFT.lean) | 927 | Part 1: Clopen Cylinder Algebra `IsClopenCyl` on `Cantor` — `take_takePrefix` (L11), `mem_cyl_iff_takePrefix` (L21), `takePrefix_succ_eq_iff` (L31), `cyl_takePrefix_zero` (L46), `cyl_takePrefix_succ` (L50), `IsClopenCyl` (L57), +39 more |
| [`ThompsonV.lean`](ThompsonV.lean) | 6 | Supporting module |
| [`ThompsonVBase.lean`](ThompsonVBase.lean) | 963 | Part 1: Cantor Space `ℕ → Bool` and Prefix Operations — `Cantor` (L14), `bcons` (L16), `btail` (L20), `bcons_head_tail` (L27), `bcons_inj` (L31), `prepend` (L35), +149 more |
| [`ThompsonVGen.lean`](ThompsonVGen.lean) | 1211 | Part 1: Binary Trees, Complete Prefix Codes, and Finite Generation of `V` (Lemma 2) — `getElem_congr_coll` (L13), `getElem_congr_idx` (L18), `BinTree` (L23), `BinTree.leaves` (L27), `BinTree.numLeaves` (L31), `BinTree.numLeaves_pos` (L40), +43 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=8 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms DMT2507.main_target'
```
