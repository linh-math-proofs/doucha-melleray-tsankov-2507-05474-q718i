module
public import Defs
public import ThompsonV
public import ThompsonSFT
public import GroupK

@[expose] public section

namespace DMT2507

/-! ### Part 1: General SFT Subshift & Dense-Orbit Minimality Equivalence -/

lemma shiftLeft_one {H A : Type*} [Group H] (x : H → A) :
    shiftLeft (1 : H) x = x := by
  funext h
  simp [shiftLeft]

lemma shiftLeft_mul {H A : Type*} [Group H] (g₁ g₂ : H) (x : H → A) :
    shiftLeft (g₁ * g₂) x = shiftLeft g₁ (shiftLeft g₂ x) := by
  funext h
  simp [shiftLeft, mul_assoc]

lemma continuous_shiftLeft {H A : Type*} [Group H] [TopologicalSpace A] (g : H) :
    Continuous (shiftLeft g : (H → A) → (H → A)) :=
  continuous_pi fun h => continuous_apply (g⁻¹ * h)

lemma isOpen_cylinder {H A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (F : Finset H) (p : F → A) :
    IsOpen (cylinder F p) := by
  have heq : cylinder F p = ⋂ f : F, (fun x : H → A => x f.1) ⁻¹' {p f} := by
    ext x
    simp [cylinder]
  rw [heq]
  exact isOpen_iInter_of_finite fun f => (isOpen_discrete {p f}).preimage (continuous_apply f.1)

lemma isSFT_shiftInvariant {H A : Type*} [Group H] {X : Set (H → A)} (hSFT : IsSFT X) :
    ∀ (g : H), ∀ x ∈ X, shiftLeft g x ∈ X := by
  rcases hSFT with ⟨_, F, P, rfl⟩
  intro h x hx g p hp
  rw [← shiftLeft_mul]
  exact hx (g * h) p hp

lemma isSubshift_of_isSFT {H A : Type*} [Group H] [TopologicalSpace A] [DiscreteTopology A]
    {X : Set (H → A)} (hSFT : IsSFT X) :
    IsSubshift X := by
  refine ⟨hSFT.1, ?_, isSFT_shiftInvariant hSFT⟩
  rcases hSFT with ⟨_, F, P, rfl⟩
  have heq :
      {x : H → A | ∀ (g : H) (p : F → A), p ∈ P → shiftLeft g x ∉ cylinder F p} =
        ⋂ (g : H) (p : F → A) (_ : p ∈ P), ((shiftLeft g) ⁻¹' cylinder F p)ᶜ := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun g => isClosed_iInter fun p => isClosed_iInter fun _ =>
    ((isOpen_cylinder F p).preimage (continuous_shiftLeft g)).isClosed_compl

lemma isMinimalSubshift_of_dense_orbit {H A : Type*} [Group H] [TopologicalSpace A]
    {X : Set (H → A)} (hsub : IsSubshift X)
    (horb : ∀ x ∈ X, X ⊆ closure (Set.range fun g : H => shiftLeft g x)) :
    IsMinimalSubshift X := by
  refine ⟨hsub, fun Y hY hYX => ?_⟩
  obtain ⟨y, hyY⟩ := hY.1
  have hX_sub_Y : X ⊆ Y := by
    refine Set.Subset.trans (horb y (hYX hyY)) (closure_minimal ?_ hY.2.1)
    rintro _ ⟨g, rfl⟩
    exact hY.2.2 g y hyY
  exact Set.Subset.antisymm hYX hX_sub_Y

/-! ### Part 2: Pullback `K`-SFT `X_K` (Lemma 8) -/

noncomputable def F_K : Finset ↥K :=
  open Classical in ({1} : Finset ↥K) ∪ S_N1List.toFinset ∪ F_V.image secK

lemma one_mem_FK : (1 : ↥K) ∈ F_K := by
  classical simp [F_K]

lemma mem_FK_of_S_N1 {n : ↥K} (hn : n ∈ S_N1List) : n ∈ F_K := by
  classical
  simp only [F_K, Finset.mem_union, List.mem_toFinset]
  exact Or.inl (Or.inr hn)

lemma secK_mem_FK (f : F_V) : secK f.1 ∈ F_K := by
  classical
  simp only [F_K, Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨f.1, f.2, rfl⟩

def Valid_K (q : F_K → Bool) : Prop :=
  (∀ (n : ↥K) (hn : n ∈ S_N1List), q ⟨n, mem_FK_of_S_N1 hn⟩ = q ⟨1, one_mem_FK⟩) ∧
  Valid_V (fun f : F_V => q ⟨secK f.1, secK_mem_FK f⟩)

noncomputable def P_K : Set (F_K → Bool) := {q | ¬ Valid_K q}

noncomputable def X_K : Set (↥K → Bool) :=
  {y | ∀ (k : ↥K) (q : F_K → Bool), q ∈ P_K → shiftLeft k y ∉ cylinder F_K q}

/-- Lemma 8: `y ∈ X_K` if and only if `y = (Φ ξ) ∘ evalOne` for some `ξ : Cantor`. -/
theorem mem_X_K_iff (y : ↥K → Bool) :
    y ∈ X_K ↔ ∃ ξ : Cantor, y = fun k => Φ ξ (evalOne k) := by
  constructor
  · intro hy
    have hv : ∀ k : ↥K, Valid_K (fun u : F_K => y (k * u.1)) :=
      (mem_sft_valid_iff F_K Valid_K y).mp hy
    have hy_N1 : ∀ (k n : ↥K), evalOne n = 1 → y (k * n) = y k := by
      intro k n hn
      have hn_cl := mem_closure_S_N1List_of_evalOne_eq_one hn
      revert k
      refine Subgroup.closure_induction
        (fun m hm k => by
          have := (hv k).1 m hm
          simpa using this)
        (fun k => by simp)
        (fun m₁ m₂ _ _ ih₁ ih₂ k => by rw [← mul_assoc, ih₂ (k * m₁), ih₁ k])
        (fun m _ ih k => by
          have := ih (k * m⁻¹)
          rw [inv_mul_cancel_right] at this
          exact this.symm)
        hn_cl
    have hy_fact : ∀ k : ↥K, y k = y (secK (evalOne k)) := by
      intro k
      let n : ↥K := (secK (evalOne k))⁻¹ * k
      have hn : evalOne n = 1 := by simp [n]
      have hmul : secK (evalOne k) * n = k := mul_inv_cancel_left _ _
      conv_lhs => rw [← hmul]
      exact hy_N1 (secK (evalOne k)) n hn
    let x : ↥V → Bool := fun v => y (secK v)
    have hx : x ∈ X_V := by
      change ∀ (v : ↥V) (p : F_V → Bool), ¬ Valid_V p → shiftLeft v x ∉ cylinder F_V p
      rw [mem_sft_valid_iff]
      intro v
      have hv_sec := (hv (secK v)).2
      have hfun : (fun f : F_V => x (v * f.1)) = (fun f : F_V => y (secK v * secK f.1)) := by
        funext f
        simp [x, map_mul]
      rwa [hfun]
    obtain ⟨ξ, hξ⟩ := (mem_X_V_iff x).mp hx
    refine ⟨ξ, ?_⟩
    funext k
    rw [hy_fact k]
    exact congrFun hξ (evalOne k)
  · rintro ⟨ξ, rfl⟩
    change ∀ (k : ↥K) (q : F_K → Bool), ¬ Valid_K q →
      shiftLeft k (fun k' => Φ ξ (evalOne k')) ∉ cylinder F_K q
    rw [mem_sft_valid_iff]
    intro k
    refine ⟨?_, ?_⟩
    · intro n hn
      simp [evalOne_mem_S_N1List hn]
    · have hV := (mem_sft_valid_iff F_V Valid_V (Φ ξ)).mp (phi_mem_X_V ξ) (evalOne k)
      have hfun : (fun f : F_V => Φ ξ (evalOne (k * secK f.1))) =
          (fun f : F_V => Φ ξ (evalOne k * f.1)) := by
        funext f
        simp
      rwa [hfun]

/-! ### Part 3: Co-Induced `G`-SFT `X_G` (Lemma 9) -/

def embK : ↥K ↪ G :=
  ⟨SemidirectProduct.inl, SemidirectProduct.inl_injective⟩

noncomputable def F_G : Finset G :=
  F_K.map embK

lemma embK_mem_FG (u : F_K) : embK u.1 ∈ F_G :=
  Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩

noncomputable def P_G : Set (F_G → Bool) :=
  {r | (fun u : F_K => r ⟨embK u.1, embK_mem_FG u⟩) ∈ P_K}

noncomputable def X_G : Set (G → Bool) :=
  {z | ∀ (g : G) (r : F_G → Bool), r ∈ P_G → shiftLeft g z ∉ cylinder F_G r}

lemma inv_mul_embK (g : G) (u : ↥K) :
    g⁻¹ * embK u = ⟨σ_K g.right⁻¹ (g.left⁻¹ * u), g.right⁻¹⟩ := by
  ext
  · simp [embK, map_mul]
  · simp [embK]

lemma mem_X_G_iff_slices (z : G → Bool) :
    z ∈ X_G ↔ ∀ d : ↥D, (fun k : ↥K => z ⟨σ_K d k, d⟩) ∈ X_K := by
  constructor
  · intro hz d k₀ q hq hcyl
    let r : F_G → Bool := fun w =>
      let hw := Finset.mem_map.mp w.2
      q ⟨w.1.left, by
        obtain ⟨u, hu, hueq⟩ := hw
        have hl : u = w.1.left := congrArg SemidirectProduct.left hueq
        exact hl ▸ hu⟩
    have hr : r ∈ P_G := by
      change (fun u : F_K => r ⟨embK u.1, embK_mem_FG u⟩) ∈ P_K
      have heq : (fun u : F_K => r ⟨embK u.1, embK_mem_FG u⟩) = q := by
        funext u
        rfl
      rwa [heq]
    refine hz ⟨k₀, d⁻¹⟩ r hr ?_
    intro w
    obtain ⟨u, hu, hueq⟩ := Finset.mem_map.mp w.2
    have hw_eq : w.1 = embK u := hueq.symm
    have hc := hcyl ⟨u, hu⟩
    dsimp only [shiftLeft] at hc ⊢
    rw [hw_eq, inv_mul_embK]
    simpa [r, hw_eq, embK] using hc
  · intro hslices g r hr hcyl
    have hy := hslices g.right⁻¹ g.left (fun u : F_K => r ⟨embK u.1, embK_mem_FG u⟩) hr
    refine hy fun u => ?_
    have hc := hcyl ⟨embK u.1, embK_mem_FG u⟩
    dsimp only [shiftLeft] at hc ⊢
    rwa [inv_mul_embK] at hc

def z_cfg (ξ : ↥D → Cantor) (g : G) : Bool :=
  Φ (ξ g.right) (g.left.1 g.right)

lemma z_cfg_mem_X_G (ξ : ↥D → Cantor) : z_cfg ξ ∈ X_G := by
  rw [mem_X_G_iff_slices]
  intro d
  rw [mem_X_K_iff]
  refine ⟨ξ d, ?_⟩
  funext k
  simp [z_cfg, evalOne]

/-- Lemma 9: `z ∈ X_G` if and only if `z = z_cfg ξ` for some `ξ : ↥D → Cantor`. -/
theorem mem_X_G_iff (z : G → Bool) :
    z ∈ X_G ↔ ∃ ξ : ↥D → Cantor, z = z_cfg ξ := by
  constructor
  · intro hz
    have hsl := (mem_X_G_iff_slices z).mp hz
    choose ξ hξ using fun d : ↥D => (mem_X_K_iff _).mp (hsl d)
    refine ⟨ξ, ?_⟩
    funext g
    let d := g.right
    let k : ↥K := σ_K d⁻¹ g.left
    have hg_eq : g = ⟨σ_K d k, d⟩ := by
      ext
      · dsimp only [k, d]
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      · rfl
    have hval := congrFun (hξ d) k
    conv_lhs => rw [hg_eq]
    rw [hval]
    change Φ (ξ d) (((σ_K d⁻¹) g.left).1 1) = Φ (ξ d) (g.left.1 d)
    rw [sigma_K_apply, inv_inv, mul_one]
  · rintro ⟨ξ, rfl⟩
    exact z_cfg_mem_X_G ξ

lemma X_G_nontrivial : X_G.Nontrivial := by
  let ξ₀ : ↥D → Cantor := fun _ _ => false
  let ξ₁ : ↥D → Cantor := fun _ _ => true
  refine ⟨z_cfg ξ₀, z_cfg_mem_X_G ξ₀, z_cfg ξ₁, z_cfg_mem_X_G ξ₁, ?_⟩
  intro heq
  have h1 := congrFun heq (1 : G)
  have hv0 : z_cfg ξ₀ 1 = true := rfl
  have hv1 : z_cfg ξ₁ 1 = false := rfl
  rw [hv0, hv1] at h1
  exact Bool.false_ne_true h1.symm

lemma X_G_isSFT : IsSFT X_G :=
  ⟨X_G_nontrivial.nonempty, F_G, P_G, rfl⟩

/-! ### Part 4: Minimality of `X_G` and Resolution of Question 7.18(i) -/

lemma shiftLeft_inl_z_cfg (k₀ : ↥K) (ξ : ↥D → Cantor) :
    shiftLeft (SemidirectProduct.inl k₀) (z_cfg ξ) =
      z_cfg (fun d => (k₀.1 d).1 (ξ d)) := by
  funext g
  have hprod : (SemidirectProduct.inl k₀ : G)⁻¹ * g = ⟨k₀⁻¹ * g.left, g.right⟩ := by
    ext <;> simp
  dsimp only [shiftLeft]
  rw [hprod]
  dsimp only [z_cfg, Φ]
  have hinv : ((k₀⁻¹ * g.left).1 g.right)⁻¹ = (g.left.1 g.right)⁻¹ * (k₀.1 g.right) := by
    change ((k₀.1 g.right)⁻¹ * g.left.1 g.right)⁻¹ = _
    simp [mul_inv_rev]
  rw [hinv, V_mul_apply]

noncomputable def prodSingleK (f : ↥D → ↥V) : List ↥D → ↥K
  | [] => 1
  | d :: tl => ⟨singleDV d (f d), singleDV_mem_K d (f d)⟩ * prodSingleK f tl

lemma prodSingleK_not_mem (f : ↥D → ↥V) :
    ∀ (L : List ↥D) {e : ↥D}, e ∉ L → (prodSingleK f L).1 e = 1
  | [], _, _ => rfl
  | d :: tl, e, hnot => by
      have hne : e ≠ d := fun h => hnot (by simp [h])
      have hnot_tl : e ∉ tl := fun h => hnot (List.mem_cons_of_mem d h)
      change singleDV d (f d) e * (prodSingleK f tl).1 e = 1
      rw [singleDV_of_ne (f d) hne, prodSingleK_not_mem f tl hnot_tl, mul_one]

lemma prodSingleK_mem (f : ↥D → ↥V) :
    ∀ {L : List ↥D} (_hnd : L.Nodup) {e : ↥D} (_he : e ∈ L), (prodSingleK f L).1 e = f e
  | [], _, _, he => by cases he
  | d :: tl, hnd, e, he => by
      obtain ⟨hd_not, htl_nd⟩ := List.nodup_cons.mp hnd
      change singleDV d (f d) e * (prodSingleK f tl).1 e = f e
      by_cases hed : e = d
      · subst hed
        rw [singleDV_same, prodSingleK_not_mem f tl hd_not, mul_one]
      · have he_tl : e ∈ tl := (List.mem_cons.mp he).resolve_left hed
        rw [singleDV_of_ne (f d) hed, prodSingleK_mem f htl_nd he_tl, one_mul]

lemma prepend_zero_eq_of_pos {u : List Bool} (hu : 1 ≤ u.length) (θ₁ θ₂ : Cantor) :
    prepend u θ₁ 0 = prepend u θ₂ 0 := by
  cases u with
  | nil => simp at hu
  | cons b _ => rfl

noncomputable def depthV (u : ↥V) : ℕ :=
  Classical.choose u.2

lemma depthV_spec (u : ↥V) :
    ∀ w : List Bool, w.length = depthV u →
      ∃ v : List Bool, ∀ ζ : Cantor, u.1 (prepend w ζ) = prepend v ζ :=
  Classical.choose_spec u.2

lemma z_cfg_mem_closure_orbit (ξ η : ↥D → Cantor) :
    z_cfg η ∈ closure (Set.range fun g : G => shiftLeft g (z_cfg ξ)) := by
  rw [mem_closure_iff]
  intro U hU hηU
  obtain ⟨I, u, hu_mem, hpi_sub⟩ := isOpen_pi_iff.mp hU (z_cfg η) hηU
  classical
  let D_I : Finset ↥D := I.image SemidirectProduct.right
  let L : List ↥D := D_I.toList
  let N_d : ↥D → ℕ := fun d => 1 + I.sup (fun g => depthV (g.left.1 d)⁻¹)
  let f : ↥D → ↥V := fun d =>
    swapWords (takePrefix (N_d d) (ξ d)) (takePrefix (N_d d) (η d)) (by simp)
  let k₀ : ↥K := prodSingleK f L
  have hagree : ∀ g ∈ I, shiftLeft (SemidirectProduct.inl k₀) (z_cfg ξ) g = z_cfg η g := by
    intro g hg
    rw [shiftLeft_inl_z_cfg]
    let d := g.right
    have hd_mem : d ∈ L :=
      Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨g, hg, rfl⟩)
    have hk₀_d : k₀.1 d = f d :=
      prodSingleK_mem f (Finset.nodup_toList D_I) hd_mem
    dsimp only [z_cfg, Φ]
    rw [hk₀_d]
    let a : ↥V := g.left.1 d
    let Na : ℕ := depthV a⁻¹
    have hNa_lt : Na + 1 ≤ N_d d := by
      have hle : Na ≤ I.sup (fun g' => depthV (g'.left.1 d)⁻¹) :=
        Finset.le_sup (f := fun g' : G => depthV (g'.left.1 d)⁻¹) hg
      dsimp only [N_d]
      omega
    let w : List Bool := takePrefix (N_d d) (η d)
    have hw_len : w.length = N_d d := length_takePrefix _ _
    have hζ₁ : (f d).1 (ξ d) = prepend w (dropPrefixN (N_d d) (ξ d)) := by
      have hξ_eq := (prepend_takePrefix_dropPrefixN (N_d d) (ξ d)).symm
      conv_lhs => arg 2; rw [hξ_eq]
      exact swapWords_prepend_left _ _ _ _
    have hζ₂ : η d = prepend w (dropPrefixN (N_d d) (η d)) :=
      (prepend_takePrefix_dropPrefixN (N_d d) (η d)).symm
    have htake_len : (w.take Na).length = Na := by simp [hw_len]; omega
    obtain ⟨v_out, hv_out⟩ := depthV_spec a⁻¹ (w.take Na) htake_len
    have happ : ∀ θ : Cantor,
        a⁻¹.1 (prepend w θ) = prepend (v_out ++ w.drop Na) θ := by
      intro θ
      conv_lhs => rw [← List.take_append_drop Na w, prepend_append]
      rw [hv_out, prepend_append]
    have hpos : 1 ≤ (v_out ++ w.drop Na).length := by
      simp [hw_len]
      omega
    have hbit0 : (a⁻¹.1 ((f d).1 (ξ d))) 0 = (a⁻¹.1 (η d)) 0 := by
      rw [hζ₁]
      conv_rhs => rw [hζ₂]
      rw [happ, happ]
      exact prepend_zero_eq_of_pos hpos _ _
    exact congrArg Bool.not hbit0
  refine ⟨shiftLeft (SemidirectProduct.inl k₀) (z_cfg ξ), ?_, ⟨SemidirectProduct.inl k₀, rfl⟩⟩
  apply hpi_sub
  intro g hg
  rw [hagree g hg]
  exact (hu_mem g hg).2

lemma X_G_isMinimalSubshift : IsMinimalSubshift X_G := by
  refine isMinimalSubshift_of_dense_orbit (isSubshift_of_isSFT X_G_isSFT) ?_
  intro z hz y hy
  obtain ⟨ξ, rfl⟩ := (mem_X_G_iff z).mp hz
  obtain ⟨η, rfl⟩ := (mem_X_G_iff y).mp hy
  exact z_cfg_mem_closure_orbit ξ η

def answer : Bool := true

theorem main_target :
    if answer then ExistsNonFGMinimalSFT else ¬ ExistsNonFGMinimalSFT := by
  simp only [answer, ↓reduceIte]
  exact ⟨G, inferInstance, countable_G, not_fg_G, Bool, inferInstance, inferInstance,
    inferInstance, X_G, X_G_nontrivial, X_G_isSFT, X_G_isMinimalSubshift⟩

end DMT2507
