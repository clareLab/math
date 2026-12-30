module

public import B0192.Hughes.UnitMaps
public import Mathlib.Data.Multiset.DershowitzManna

@[expose] public section

namespace B0192

noncomputable section

theorem isDershowitzMannaLT_map {α : Type*} {κ : Type*} [LinearOrder α] {s s' : Finset κ}
    {f f' : κ → α}
    (hss : s' ⊆ s) (hle : ∀ i ∈ s', f' i ≤ f i) (hne : ¬(s' = s ∧ ∀ i ∈ s', f' i = f i)) :
    Multiset.IsDershowitzMannaLT (s'.val.map f') (s.val.map f) := by
  classical
  have hP : s'.filter (fun i => f' i = f i) = s.filter (fun i => i ∈ s' ∧ f' i = f i) := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨hss h1, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
  have hQ : s'.filter (fun i => ¬f' i = f i) = s'.filter (fun i => f' i < f i) := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, lt_of_le_of_ne (hle i h1) h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.ne⟩⟩
  refine ⟨(s.filter fun i => i ∈ s' ∧ f' i = f i).val.map f,
    (s'.filter fun i => f' i < f i).val.map f',
    (s.filter fun i => ¬(i ∈ s' ∧ f' i = f i)).val.map f, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [Multiset.empty_eq_zero] at h
    rw [Multiset.map_eq_zero, Finset.val_eq_zero, Finset.filter_eq_empty_iff] at h
    refine hne ⟨Finset.Subset.antisymm hss fun i hi => ?_, fun i hi => ?_⟩
    · exact (not_not.1 (h hi)).1
    · exact (not_not.1 (h (hss hi))).2
  · rw [← hP, ← hQ, Finset.filter_val, Finset.filter_val, Multiset.map_congr rfl
      (f := f) (g := f') (fun i hi => (Multiset.mem_filter.1 hi).2.symm), ← Multiset.map_add,
      Multiset.filter_add_not]
  · rw [Finset.filter_val, Finset.filter_val, ← Multiset.map_add, Multiset.filter_add_not]
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hy
    have hi' := Finset.mem_filter.1 (Finset.mem_def.2 hi)
    exact ⟨f i, Multiset.mem_map.2 ⟨i, Finset.mem_def.1 (Finset.mem_filter.2
      ⟨hss hi'.1, fun h => hi'.2.ne h.2⟩), rfl⟩, hi'.2⟩

variable {U G : Type*} [Group U] [Group G] (deg : U →* G) {D : Type*} [DivisionRing D]
  (φ : U →* Dˣ)

def termValue (t : RationalTerm U) : D :=
  (t.value φ).getD 0

structure IsLinearRelation (M : Subgroup G) (s : Finset ℕ) (p : ℕ → RationalTerm U)
    (g : ℕ → U) : Prop where
  nonempty : s.Nonempty
  unitSet_subset : ∀ i ∈ s, (p i).unitSet ⊆ M.comap deg
  value_eq : ∀ i ∈ s, (p i).value φ = some (termValue φ (p i))
  termValue_ne : ∀ i ∈ s, termValue φ (p i) ≠ 0
  mul_inv_mem : ∀ i ∈ s, ∀ j ∈ s, deg (g i) * (deg (g j))⁻¹ ∈ M → i = j
  sum_eq : ∑ i ∈ s, termValue φ (p i) * (φ (g i) : D) = 0

def relationWeight (s : Finset ℕ) (p : ℕ → RationalTerm U) : Multiset NatOrdinal :=
  s.val.map fun i => (p i).tree

theorem termValue_eq {t : RationalTerm U} {d : D} (h : t.value φ = some d) :
    termValue φ t = d := by
  rw [termValue, h]
  rfl

variable {deg φ}

theorem exists_normalized {M : Subgroup G} {s : Finset ℕ} {p : ℕ → RationalTerm U}
    {g : ℕ → U} (hR : IsLinearRelation deg φ M s p g) :
    ∃ (q : ℕ → RationalTerm U) (g' : ℕ → U) (i₀ : ℕ),
      IsLinearRelation deg φ M s q g' ∧ relationWeight s q = relationWeight s p ∧ i₀ ∈ s ∧
        g' i₀ = 1 ∧ ∀ i ∈ s, (q i).IsPrimitive := by
  classical
  choose P u hP hequiv hPsub hu using fun i => (p i).exists_isPrimitive
  obtain ⟨i₀, hi₀⟩ := hR.nonempty
  set g' : ℕ → U := fun i => u i * g i * (u i₀ * g i₀)⁻¹ with hg'
  have hcl : ∀ i ∈ s, Subgroup.closure (p i).unitSet ≤ M.comap deg := fun i hi =>
    (Subgroup.closure_le _).2 (hR.unitSet_subset i hi)
  have huM : ∀ i ∈ s, deg (u i) ∈ M := fun i hi => hcl i hi (hu i)
  have hPM : ∀ i ∈ s, (P i).unitSet ⊆ M.comap deg := fun i hi => (hPsub i).trans (hcl i hi)
  have hval : ∀ i ∈ s, ∃ e : D, (P i).value φ = some e ∧
      termValue φ (p i) = e * φ (u i) := fun i hi => by
    have h1 := (hR.value_eq i hi).symm.trans (RationalTerm.value_eq_of_equiv φ (hequiv i))
    rw [RationalTerm.value_mulRight] at h1
    obtain ⟨a, b, ha, hb, hab⟩ := extendedMul_eq_some h1.symm
    rw [Option.some.injEq] at hb
    exact ⟨a, ha, by rw [hab, hb]⟩
  choose! e he hde using hval
  refine ⟨P, g', i₀, ⟨⟨i₀, hi₀⟩, hPM, fun i hi => ?_, fun i hi => ?_,
    fun i hi j hj hij => ?_, ?_⟩, ?_, hi₀, ?_, fun i _ => hP i⟩
  · rw [he i hi, termValue_eq φ (he i hi)]
  · rw [termValue_eq φ (he i hi)]
    have h1 := hR.termValue_ne i hi
    rw [hde i hi] at h1
    exact left_ne_zero_of_mul h1
  · refine hR.mul_inv_mem i hi j hj ?_
    have h1 := M.mul_mem (M.mul_mem (M.inv_mem (huM i hi)) hij) (huM j hj)
    convert h1 using 1
    simp only [hg', map_mul, map_inv]
    group
  · have key : ∀ i ∈ s, termValue φ (P i) * (φ (g' i) : D) =
        termValue φ (p i) * φ (g i) * ((φ (u i₀ * g i₀))⁻¹ : Dˣ) := fun i hi => by
      rw [termValue_eq φ (he i hi), hde i hi]
      simp only [hg', map_mul, map_inv, Units.val_mul, mul_assoc]
    rw [Finset.sum_congr rfl key, ← Finset.sum_mul, hR.sum_eq, zero_mul]
  · show s.val.map (fun i => (P i).tree) = s.val.map (fun i => (p i).tree)
    refine Multiset.map_congr rfl fun i _ => ?_
    rw [RationalTerm.tree_eq_of_equiv (hequiv i), RationalTerm.tree_mulRight]
  · show u i₀ * g i₀ * (u i₀ * g i₀)⁻¹ = 1
    exact mul_inv_cancel _

theorem exists_relation_of_kernel (hdeg : Function.Surjective deg) {M : Subgroup G}
    {s : Finset ℕ} {q : ℕ → RationalTerm U} {g : ℕ → U} (hR : IsLinearRelation deg φ M s q g)
    {i₀ : ℕ} (hi₀ : i₀ ∈ s) (hg₀ : g i₀ = 1) {G₀ : Subgroup G} (α : G₀ →* Multiplicative ℤ)
    (hα : Function.Surjective α) (hαI : IsPowerIndependent deg φ α)
    (hg : ∀ i ∈ s, deg (g i) ∈ G₀) (hq : ∀ i ∈ s, (q i).unitSet ⊆ (kernelSubgroup α).comap deg) :
    ∃ s' ⊆ s, IsLinearRelation deg φ M s' q g ∧
      ∀ i (hi : i ∈ s), i ∈ s' ↔ α ⟨deg (g i), hg i hi⟩ = 1 := by
  classical
  obtain ⟨x, hx⟩ := hα (Multiplicative.ofAdd 1)
  obtain ⟨y, hy⟩ := hdeg (x : G)
  have hyG : deg y ∈ G₀ := hy ▸ x.2
  have hαy : α ⟨deg y, hyG⟩ = Multiplicative.ofAdd 1 := by
    have e : (⟨deg y, hyG⟩ : G₀) = x := Subtype.ext hy
    rw [e, hx]
  set k : ℕ → ℤ := fun i => if hi : i ∈ s then Multiplicative.toAdd (α ⟨deg (g i), hg i hi⟩)
    else 0 with hk
  have hki : ∀ i (hi : i ∈ s), k i = Multiplicative.toAdd (α ⟨deg (g i), hg i hi⟩) :=
    fun i hi => dite_eq_left hi
  have hgx : ∀ i (hi : i ∈ s), deg (g i * y ^ (-k i)) ∈ kernelSubgroup α := fun i hi => by
    rw [map_mul, map_zpow]
    refine mem_kernelSubgroup.2 ⟨G₀.mul_mem (hg i hi) (G₀.zpow_mem hyG _), ?_⟩
    have e : (⟨deg (g i) * deg y ^ (-k i), G₀.mul_mem (hg i hi) (G₀.zpow_mem hyG _)⟩ : G₀) =
        ⟨deg (g i), hg i hi⟩ * (⟨deg y, hyG⟩ : G₀) ^ (-k i) := rfl
    rw [e, map_mul, map_zpow, hαy, hki i hi, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_neg,
      ofAdd_toAdd, mul_inv_cancel]
  set C : ℤ → D := fun j => ∑ i ∈ s.filter (fun i => k i = j),
    termValue φ (q i) * (φ (g i * y ^ (-j)) : D) with hC
  have hCmem : ∀ j, C j ∈ unitClosure deg φ (kernelSubgroup α) := fun j => by
    refine Subfield.sum_mem _ fun i hi => ?_
    obtain ⟨his, hij⟩ := Finset.mem_filter.1 hi
    refine Subfield.mul_mem _
      (value_mem_unitClosure deg φ (q i) (hq i his) (hR.value_eq i his)) ?_
    rw [← hij]
    exact unit_mem_unitClosure deg φ (hgx i his)
  have hsum : ∑ j ∈ s.image k, C j * (φ (y ^ j) : D) = 0 := by
    rw [← hR.sum_eq, ← Finset.sum_fiberwise_of_maps_to (g := k) (t := s.image k)
      (fun i hi => Finset.mem_image_of_mem k hi)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hC, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← Units.val_mul, ← map_mul, zpow_neg, inv_mul_cancel_right]
  have hone : (⟨deg (g i₀), hg i₀ hi₀⟩ : G₀) = 1 :=
    Subtype.ext (show deg (g i₀) = 1 by rw [hg₀, map_one])
  have hC0 := hαI y hyG hαy (s.image k) C hCmem hsum 0
    (Finset.mem_image.2 ⟨i₀, hi₀, by rw [hki i₀ hi₀, hone, map_one, toAdd_one]⟩)
  have hk0 : ∀ i (hi : i ∈ s), k i = 0 ↔ α ⟨deg (g i), hg i hi⟩ = 1 := fun i hi => by
    rw [hki i hi]
    exact ⟨fun h => by rw [← ofAdd_toAdd (α _), h, ofAdd_zero], fun h => by rw [h, toAdd_one]⟩
  refine ⟨s.filter fun i => k i = 0, Finset.filter_subset _ _, ⟨⟨i₀, Finset.mem_filter.2
    ⟨hi₀, (hk0 i₀ hi₀).2 (by rw [hone, map_one])⟩⟩,
    fun i hi => hR.unitSet_subset i (Finset.mem_filter.1 hi).1,
    fun i hi => hR.value_eq i (Finset.mem_filter.1 hi).1,
    fun i hi => hR.termValue_ne i (Finset.mem_filter.1 hi).1,
    fun i hi j hj h => hR.mul_inv_mem i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 h,
    ?_⟩, fun i hi => ?_⟩
  · have h1 := hC0
    simp only [hC, neg_zero, zpow_zero, mul_one] at h1
    exact h1
  · rw [Finset.mem_filter]
    exact ⟨fun h => (hk0 i hi).1 h.2, fun h => ⟨hi, (hk0 i hi).2 h⟩⟩

end

end B0192
