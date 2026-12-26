module

public import B0135.Coinduction.MeasureUpper
public import B0135.Coinduction.SecondMoment

@[expose] public section

namespace B0135

open MulAction Finset MeasureTheory

variable {G : Type*} [Group G] (H : Subgroup G) {A : Type*}

open Classical in
noncomputable def cosetIndex (W : Finset G) : Finset (G ⧸ H) :=
  W.image fun w : G => (w : G ⧸ H)

open Classical in
noncomputable def offsetWindow (W : Finset G) : Finset H :=
  W.image (cosetOffset H)

theorem cosetOffset_mem_offsetWindow {W : Finset G} (w : W) :
    cosetOffset H w ∈ offsetWindow H W := by
  classical
  exact Finset.mem_image_of_mem _ w.2

theorem mk_mem_cosetIndex {W : Finset G} (w : W) : ((w : G) : G ⧸ H) ∈ cosetIndex H W := by
  classical
  exact Finset.mem_image_of_mem _ w.2

def cosetPatternSet (W : Finset G) (b : W → A) (C : G ⧸ H) : Set (H → A) :=
  {z | ∀ w : W, ((w : G) : G ⧸ H) = C → z (cosetOffset H w) = b w}

open Classical in
noncomputable def consistentPatterns [Fintype A] (W : Finset G) (b : W → A) (C : G ⧸ H) :
    Finset (offsetWindow H W → A) :=
  univ.filter fun a => ∀ w : W, ((w : G) : G ⧸ H) = C →
    a ⟨cosetOffset H w, cosetOffset_mem_offsetWindow H w⟩ = b w

theorem preimage_consistentPatterns [Fintype A] (W : Finset G) (b : W → A) (C : G ⧸ H) :
    restrictPattern (offsetWindow H W) ⁻¹' (consistentPatterns H W b C : Set _) =
      cosetPatternSet H W b C := by
  classical
  ext z
  simp [consistentPatterns, cosetPatternSet, restrictPattern]

theorem measurableSet_cosetPatternSet [MeasurableSpace A] [MeasurableSingletonClass A]
    (W : Finset G) (b : W → A) (C : G ⧸ H) : MeasurableSet (cosetPatternSet H W b C) := by
  classical
  have : cosetPatternSet H W b C =
      ⋂ w : W, {z : H → A | ((w : G) : G ⧸ H) = C → z (cosetOffset H w) = b w} := by
    ext z
    simp [cosetPatternSet]
  rw [this]
  refine MeasurableSet.iInter fun w => ?_
  by_cases hw : ((w : G) : G ⧸ H) = C
  · have : {z : H → A | ((w : G) : G ⧸ H) = C → z (cosetOffset H w) = b w} =
        (fun z : H → A => z (cosetOffset H w)) ⁻¹' {b w} := by
      ext z
      simp [hw]
    rw [this]
    exact measurable_pi_apply _ (measurableSet_singleton _)
  · have : {z : H → A | ((w : G) : G ⧸ H) = C → z (cosetOffset H w) = b w} = Set.univ := by
      ext z
      simp [hw]
    rw [this]
    exact MeasurableSet.univ

theorem coinducedShiftMeasure_cylinder_eq_prod [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure (H → A)) [IsProbabilityMeasure μ] (W : Finset G) (b : W → A) :
    coinducedShiftMeasure H μ (cylinder W b) =
      ∏ C ∈ cosetIndex H W, μ (cosetPatternSet H W b C) := by
  classical
  rw [coinducedShiftMeasure,
    Measure.map_apply measurable_coinducedShiftMap (measurableSet_cylinder _ _)]
  have hpre : (fun (x : G ⧸ H → H → A) (g : G) => x (g : G ⧸ H) (cosetOffset H g)) ⁻¹'
      cylinder W b = Set.pi ↑(cosetIndex H W) (cosetPatternSet H W b) := by
    ext x
    simp only [Set.mem_preimage, cylinder, Set.mem_pi, cosetPatternSet, Finset.mem_coe]
    constructor
    · intro hx C _ w hw
      rw [← hw]
      exact hx w
    · intro hx w
      exact hx _ (mk_mem_cosetIndex H w) w rfl
  rw [hpre, Measure.infinitePi_pi]
  exact fun C _ => measurableSet_cosetPatternSet H W b C

noncomputable def basePoint {V : Type*} [MulAction G V] (C : G ⧸ H) (v : V) : V :=
  (C.out)⁻¹ • v

theorem nameOn_comp_mem_cylinder_iff {V : Type*} [MulAction G V] {σ : Equiv.Perm V}
    (hσ : σ ∈ equivariantPerms H V) (ψ : V → A) (W : Finset G) (b : W → A) (v : V) :
    nameOn (ψ ∘ σ) v ∈ cylinder W b ↔ ∀ C : cosetIndex H W,
      σ (basePoint H C v) ∈ {s | nameOn (Γ := H) ψ s ∈ cosetPatternSet H W b C} := by
  have key : ∀ w : W, ((cosetOffset H w)⁻¹ : H) • σ (basePoint H ((w : G) : G ⧸ H) v) =
      σ ((w : G)⁻¹ • v) := by
    intro w
    rw [← hσ, basePoint, Subgroup.smul_def, smul_smul, Subgroup.coe_inv, coe_cosetOffset]
    congr 2
    group
  simp only [cylinder, cosetPatternSet, nameOn, Function.comp, Set.mem_ofPred_eq]
  constructor
  · intro h C w hw
    rw [← h w, ← key w, hw]
  · intro h w
    rw [← h ⟨_, mk_mem_cosetIndex H w⟩ w rfl, key w]

section Quotient

variable (N : Subgroup G) [N.Normal]

theorem smul_ne_of_not_mem_sup {a a' : G} (h : a⁻¹ * a' ∉ H ⊔ N) (v : G ⧸ N) (k : H) :
    k • (a⁻¹ • v) ≠ a'⁻¹ • v := by
  induction v using QuotientGroup.induction_on with
  | H g =>
  intro heq
  apply h
  rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk,
    MulAction.Quotient.smul_mk, QuotientGroup.eq] at heq
  simp only [smul_eq_mul] at heq
  have hn : a * (k : G)⁻¹ * a'⁻¹ ∈ N := by
    have := (inferInstance : N.Normal).conj_mem _ heq g
    convert this using 1
    group
  have hn' : a'⁻¹ * (a * (k : G)⁻¹ * a'⁻¹) * a' ∈ N := by
    have := (inferInstance : N.Normal).conj_mem _ hn a'⁻¹
    convert this using 1
    group
  have : a⁻¹ * a' = (k : G)⁻¹ * (a'⁻¹ * (a * (k : G)⁻¹ * a'⁻¹) * a')⁻¹ := by group
  rw [this]
  exact Subgroup.mul_mem_sup (inv_mem k.2) (inv_mem hn')

theorem distinctOrbits_basePoint {W : Finset G}
    (hsep : ∀ C ∈ cosetIndex H W, ∀ C' ∈ cosetIndex H W, C ≠ C' →
      (C.out)⁻¹ * C'.out ∉ H ⊔ N) (v : G ⧸ N) :
    DistinctOrbits H (fun C : cosetIndex H W => basePoint H (C : G ⧸ H) v) := by
  intro C C' hCC k
  refine smul_ne_of_not_mem_sup H N (hsep C C.2 C' C'.2 fun h => hCC (Subtype.ext h)) v k

theorem tuplesTransitive_quotient (κ : Type*) [Finite κ] [N.FiniteIndex] :
    TuplesTransitive H (G ⧸ N) κ :=
  fun t t' ht ht' => exists_equivariantPerm H N t t' ht ht'

theorem ncard_orbit_eq [N.FiniteIndex] (a : G ⧸ N) :
    {x : G ⧸ N | ∃ k : H, k • a = x}.ncard = Nat.card (H ⧸ N.subgroupOf H) := by
  have := finite_orbits H N
  have := finite_quotient_subgroupOf H N
  obtain ⟨⟨O, y⟩, rfl⟩ := (orbitEquiv H N).surjective a
  have hset : {x : G ⧸ N | ∃ k : H, k • orbitEquiv H N (O, y) = x} =
      orbitEquiv H N '' (({O} : Set _) ×ˢ Set.univ) := by
    ext x
    obtain ⟨⟨O', y'⟩, rfl⟩ := (orbitEquiv H N).surjective x
    rw [Set.mem_ofPred_eq, exists_smul_orbitEquiv_iff, Set.mem_image_equiv,
      Equiv.symm_apply_apply]
    simp [eq_comm]
  rw [hset, Set.ncard_image_of_injective _ (orbitEquiv H N).injective, Set.ncard_prod,
    Set.ncard_singleton, Set.ncard_univ, one_mul]

theorem ncard_smul_preimage_orbit [N.FiniteIndex] (y : G) (a : G ⧸ N) :
    {x : G ⧸ N | ∃ k : H, k • a = y • x}.ncard = Nat.card (H ⧸ N.subgroupOf H) := by
  rw [← ncard_orbit_eq H N a]
  have : {x : G ⧸ N | ∃ k : H, k • a = y • x} =
      (fun x => y • x) ⁻¹' {x : G ⧸ N | ∃ k : H, k • a = x} := rfl
  rw [this]
  exact Set.ncard_preimage_of_injective_subset_range (MulAction.injective y)
    fun z _ => ⟨y⁻¹ • z, smul_inv_smul y z⟩

theorem card_quotient_eq_card_orbits_mul [N.FiniteIndex] :
    Nat.card (G ⧸ N) =
      Nat.card (orbitRel.Quotient H (G ⧸ N)) * Nat.card (H ⧸ N.subgroupOf H) :=
  card_quotient_eq_mul H N

theorem ncard_sameOrbit_mul {κ : Type*} [Fintype κ] [DecidableEq κ] [N.FiniteIndex]
    [Fintype (G ⧸ N)] {i i' : κ} (hii : i ≠ i') :
    {t : κ → G ⧸ N | ∃ k : H, k • t i = t i'}.ncard *
        Nat.card (orbitRel.Quotient H (G ⧸ N)) = Fintype.card (G ⧸ N) ^ Fintype.card κ := by
  classical
  let R := {j : κ // j ≠ i'} → G ⧸ N
  let e : (κ → G ⧸ N) ≃ R × (G ⧸ N) :=
    { toFun := fun t => (fun j => t j, t i')
      invFun := fun p j => if h : j = i' then p.2 else p.1 ⟨j, h⟩
      left_inv := fun t => by
        funext j
        by_cases h : j = i'
        · subst h
          simp
        · simp [h]
      right_inv := fun p => by
        refine Prod.ext ?_ ?_
        · funext j
          simp [j.2]
        · simp }
  have hset : {t : κ → G ⧸ N | ∃ k : H, k • t i = t i'} =
      e.symm '' {p : R × (G ⧸ N) | p.2 ∈ {x | ∃ k : H, k • p.1 ⟨i, hii⟩ = x}} := by
    rw [Equiv.image_symm_eq_preimage]
    rfl
  have h1 := ncard_setOf_prod (α := R) (β := G ⧸ N)
    (fun r => {x : G ⧸ N | ∃ k : H, k • r ⟨i, hii⟩ = x})
  rw [hset, Set.ncard_image_of_injective _ e.symm.injective, h1]
  simp only [ncard_orbit_eq]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc, mul_comm (Nat.card _),
    ← card_quotient_eq_mul H N, Nat.card_eq_fintype_card, ← Fintype.card_prod,
    ← Fintype.card_congr e, Fintype.card_fun]

theorem ncard_not_distinctOrbits_le {κ : Type*} [Fintype κ] [N.FiniteIndex] [Fintype (G ⧸ N)] :
    ({t : κ → G ⧸ N | ¬ DistinctOrbits H t}.ncard : ℝ) ≤
      (Fintype.card κ ^ 2 / Nat.card (orbitRel.Quotient H (G ⧸ N))) *
        Fintype.card (G ⧸ N) ^ Fintype.card κ := by
  classical
  have := finite_orbits H N
  have ho : (0 : ℝ) < Nat.card (orbitRel.Quotient H (G ⧸ N)) := by
    have : Nonempty (orbitRel.Quotient H (G ⧸ N)) := ⟨Quotient.mk _ ((1 : G) : G ⧸ N)⟩
    exact_mod_cast Nat.card_pos
  have hsub : {t : κ → G ⧸ N | ¬ DistinctOrbits H t} ⊆
      ⋃ p ∈ (univ : Finset κ).offDiag, {t : κ → G ⧸ N | ∃ k : H, k • t p.1 = t p.2} := by
    intro t ht
    simp only [DistinctOrbits, Set.mem_ofPred_eq, not_forall, not_not] at ht
    obtain ⟨i, i', hii, k, hk⟩ := ht
    simp only [Set.mem_iUnion]
    exact ⟨(i, i'), Finset.mem_offDiag.2 ⟨mem_univ _, mem_univ _, hii⟩, k, hk⟩
  have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (Finset.set_ncard_biUnion_le (univ : Finset κ).offDiag
      fun p => {t : κ → G ⧸ N | ∃ k : H, k • t p.1 = t p.2})
  have hterm : ∀ p ∈ (univ : Finset κ).offDiag,
      (({t : κ → G ⧸ N | ∃ k : H, k • t p.1 = t p.2}.ncard : ℕ) : ℝ) =
        Fintype.card (G ⧸ N) ^ Fintype.card κ / Nat.card (orbitRel.Quotient H (G ⧸ N)) := by
    intro p hp
    rw [eq_div_iff ho.ne']
    exact_mod_cast ncard_sameOrbit_mul H N (Finset.mem_offDiag.1 hp).2.2
  have hcard : (((univ : Finset κ).offDiag.card : ℕ) : ℝ) ≤ Fintype.card κ ^ 2 := by
    rw [Finset.offDiag_card, card_univ]
    have : Fintype.card κ * Fintype.card κ - Fintype.card κ ≤ Fintype.card κ ^ 2 := by
      rw [sq]
      exact Nat.sub_le _ _
    exact_mod_cast this
  calc ({t : κ → G ⧸ N | ¬ DistinctOrbits H t}.ncard : ℝ)
      ≤ ∑ p ∈ (univ : Finset κ).offDiag,
          (({t : κ → G ⧸ N | ∃ k : H, k • t p.1 = t p.2}.ncard : ℕ) : ℝ) := by
        exact_mod_cast hle
    _ = ((univ : Finset κ).offDiag.card : ℝ) *
          (Fintype.card (G ⧸ N) ^ Fintype.card κ / Nat.card (orbitRel.Quotient H (G ⧸ N))) := by
        rw [Finset.sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    _ ≤ Fintype.card κ ^ 2 *
          (Fintype.card (G ⧸ N) ^ Fintype.card κ / Nat.card (orbitRel.Quotient H (G ⧸ N))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

theorem ncard_bad_pairs_le {ι : Type*} [Fintype ι] [N.FiniteIndex] [Fintype (G ⧸ N)]
    (y : ι → G) (hu : ∀ v : G ⧸ N, DistinctOrbits H (fun i => (y i)⁻¹ • v)) :
    ({p : (G ⧸ N) × (G ⧸ N) | ¬ DistinctOrbits H
        (Sum.elim (fun i => (y i)⁻¹ • p.1) (fun i => (y i)⁻¹ • p.2))}.ncard : ℝ) ≤
      (Fintype.card ι ^ 2 / Nat.card (orbitRel.Quotient H (G ⧸ N))) *
        Fintype.card (G ⧸ N) ^ 2 := by
  classical
  have := finite_orbits H N
  have := finite_quotient_subgroupOf H N
  have ho : (0 : ℝ) < Nat.card (orbitRel.Quotient H (G ⧸ N)) := by
    have : Nonempty (orbitRel.Quotient H (G ⧸ N)) := ⟨Quotient.mk _ ((1 : G) : G ⧸ N)⟩
    exact_mod_cast Nat.card_pos
  have hsub : {p : (G ⧸ N) × (G ⧸ N) | ¬ DistinctOrbits H
        (Sum.elim (fun i => (y i)⁻¹ • p.1) (fun i => (y i)⁻¹ • p.2))} ⊆
      ⋃ q ∈ (univ : Finset (ι × ι)),
        {p : (G ⧸ N) × (G ⧸ N) | ∃ k : H, k • ((y q.1)⁻¹ • p.1) = (y q.2)⁻¹ • p.2} := by
    intro p hp
    simp only [DistinctOrbits, Set.mem_ofPred_eq, not_forall, not_not] at hp
    obtain ⟨i, i', hii, k, hk⟩ := hp
    simp only [Set.mem_iUnion, mem_univ, exists_true_left, Set.mem_ofPred_eq]
    rcases i with i | i <;> rcases i' with i' | i'
    · exact absurd hk (hu p.1 i i' (fun h => hii (congrArg Sum.inl h)) k)
    · exact ⟨(i, i'), k, hk⟩
    · refine ⟨(i', i), k⁻¹, ?_⟩
      simp only [Sum.elim_inl, Sum.elim_inr] at hk
      rw [← hk, inv_smul_smul]
    · exact absurd hk (hu p.2 i i' (fun h => hii (congrArg Sum.inr h)) k)
  have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (Finset.set_ncard_biUnion_le (univ : Finset (ι × ι))
      fun q => {p : (G ⧸ N) × (G ⧸ N) | ∃ k : H, k • ((y q.1)⁻¹ • p.1) = (y q.2)⁻¹ • p.2})
  have hterm : ∀ q : ι × ι,
      ({p : (G ⧸ N) × (G ⧸ N) | ∃ k : H, k • ((y q.1)⁻¹ • p.1) = (y q.2)⁻¹ • p.2}.ncard : ℝ) =
        Fintype.card (G ⧸ N) ^ 2 / Nat.card (orbitRel.Quotient H (G ⧸ N)) := by
    intro q
    have h1 := ncard_setOf_prod (α := G ⧸ N) (β := G ⧸ N)
      (fun v => {x : G ⧸ N | ∃ k : H, k • ((y q.1)⁻¹ • v) = (y q.2)⁻¹ • x})
    simp only [ncard_smul_preimage_orbit] at h1
    have h2 : {p : (G ⧸ N) × (G ⧸ N) | ∃ k : H, k • ((y q.1)⁻¹ • p.1) = (y q.2)⁻¹ • p.2} =
        {p : (G ⧸ N) × (G ⧸ N) | p.2 ∈
          {x : G ⧸ N | ∃ k : H, k • ((y q.1)⁻¹ • p.1) = (y q.2)⁻¹ • x}} := rfl
    rw [h2, h1, sum_const, card_univ, smul_eq_mul, eq_div_iff ho.ne']
    have h3 := card_quotient_eq_mul H N
    rw [Nat.card_eq_fintype_card (α := G ⧸ N)] at h3
    push_cast
    rw [sq, h3]
    push_cast
    ring
  calc ({p : (G ⧸ N) × (G ⧸ N) | ¬ DistinctOrbits H
        (Sum.elim (fun i => (y i)⁻¹ • p.1) (fun i => (y i)⁻¹ • p.2))}.ncard : ℝ)
      ≤ ∑ q : ι × ι,
          (({p : (G ⧸ N) × (G ⧸ N) | ∃ k : H,
            k • ((y q.1)⁻¹ • p.1) = (y q.2)⁻¹ • p.2}.ncard : ℕ) : ℝ) := by
        exact_mod_cast hle
    _ = Fintype.card ι ^ 2 * (Fintype.card (G ⧸ N) ^ 2 /
          Nat.card (orbitRel.Quotient H (G ⧸ N))) := by
        rw [Finset.sum_congr rfl fun q _ => hterm q, sum_const, card_univ, Fintype.card_prod,
          nsmul_eq_mul]
        push_cast
        ring
    _ = _ := by ring

end Quotient

end B0135
