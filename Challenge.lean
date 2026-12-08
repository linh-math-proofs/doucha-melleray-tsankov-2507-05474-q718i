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
