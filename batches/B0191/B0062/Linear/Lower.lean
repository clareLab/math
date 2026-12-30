module

public import B0062.Linear.Perm
public import B0062.Sofic.Hamming

@[expose] public section

namespace B0062

open Matrix

noncomputable section

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type*} [Field k]
variable {K : Type*} [CommRing K] {G : Type*} [Group G]

def goodSet [DecidableEq G] (σ : G → Equiv.Perm ι) (S : Finset G) : Finset ι :=
  Finset.univ.filter fun x => ∀ v ∈ S, ∀ w ∈ S, σ v x = σ w x → v = w

omit [Group G] in
theorem mem_goodSet [DecidableEq G] {σ : G → Equiv.Perm ι} {S : Finset G} {x : ι} :
    x ∈ goodSet σ S ↔ ∀ v ∈ S, ∀ w ∈ S, σ v x = σ w x → v = w := by
  unfold goodSet
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ x)

def rowSet (σ : G → Equiv.Perm ι) (S : Finset G) (x : ι) : Finset ι :=
  S.image fun v => σ v x

def IsSeparated (σ : G → Equiv.Perm ι) (S : Finset G) (X : Finset ι) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → Disjoint (rowSet σ S x) (rowSet σ S x')

def nbhd (σ : G → Equiv.Perm ι) (S : Finset G) (x : ι) : Finset ι :=
  S.biUnion fun v => S.image fun w => (σ w).symm (σ v x)

theorem card_le_card_goodSet_add [DecidableEq G] (σ : G → Equiv.Perm ι) (S : Finset G) :
    Fintype.card ι ≤ (goodSet σ S).card +
      ∑ v ∈ S, ∑ w ∈ S.erase v, (fixCount (σ (w⁻¹ * v)) + defect σ w (w⁻¹ * v)) := by
  have hcov : (Finset.univ : Finset ι) ⊆ goodSet σ S ∪ S.biUnion fun v =>
      (S.erase v).biUnion fun w =>
        (Finset.univ.filter fun x => σ (w⁻¹ * v) x = x) ∪
          (Finset.univ.filter fun x => σ (w * (w⁻¹ * v)) x ≠ σ w (σ (w⁻¹ * v) x)) := by
    intro x _
    by_cases hx : x ∈ goodSet σ S
    · exact Finset.mem_union_left _ hx
    · apply Finset.mem_union_right
      have hx' : ¬ ∀ v ∈ S, ∀ w ∈ S, σ v x = σ w x → v = w := fun h =>
        hx (mem_goodSet.mpr h)
      simp only [not_forall] at hx'
      obtain ⟨v, hv, w, hw, hvw, hne⟩ := hx'
      refine Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_biUnion.mpr
        ⟨w, Finset.mem_erase.mpr ⟨fun h => hne h.symm, hw⟩, ?_⟩⟩
      by_cases hdef : σ (w * (w⁻¹ * v)) x = σ w (σ (w⁻¹ * v) x)
      · apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [mul_inv_cancel_left, hvw] at hdef
        exact ((σ w).injective hdef).symm
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdef⟩)
  have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ] at h1
  refine h1.trans (Nat.add_le_add_left ?_ _)
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ => ?_)
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ => ?_)
  exact Finset.card_union_le _ _

omit [Fintype ι] [Group G] in
theorem card_nbhd_le (σ : G → Equiv.Perm ι) (S : Finset G) (x : ι) :
    (nbhd σ S x).card ≤ S.card * S.card := by
  unfold nbhd
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ v ∈ S, (S.image fun w => (σ w).symm (σ v x)).card ≤ ∑ _v ∈ S, S.card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = S.card * S.card := by rw [Finset.sum_const, smul_eq_mul]

omit [Fintype ι] [Group G] in
theorem mem_nbhd_of_not_disjoint (σ : G → Equiv.Perm ι) (S : Finset G) {x y : ι}
    (h : ¬ Disjoint (rowSet σ S y) (rowSet σ S x)) : y ∈ nbhd σ S x := by
  obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz1
  obtain ⟨v, hv, hvx⟩ := Finset.mem_image.mp hz2
  refine Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨w, hw, ?_⟩⟩
  rw [hvx, Equiv.symm_apply_apply]

omit [Group G] in
theorem card_goodSet_le [DecidableEq G] (σ : G → Equiv.Perm ι) (S : Finset G) (X : Finset ι)
    (hS : S.Nonempty)
    (hmax : ∀ y ∈ goodSet σ S, y ∉ X → ¬ IsSeparated σ S (insert y X))
    (hX : IsSeparated σ S X) :
    (goodSet σ S).card ≤ X.card * (S.card * S.card) := by
  obtain ⟨v₁, hv₁⟩ := hS
  have hcov : goodSet σ S ⊆ X.biUnion (nbhd σ S) := by
    intro y hy
    by_cases hyX : y ∈ X
    · refine Finset.mem_biUnion.mpr ⟨y, hyX, Finset.mem_biUnion.mpr ⟨v₁, hv₁,
        Finset.mem_image.mpr ⟨v₁, hv₁, Equiv.symm_apply_apply _ _⟩⟩⟩
    · have hnot := hmax y hy hyX
      unfold IsSeparated at hnot
      simp only [not_forall] at hnot
      obtain ⟨a, ha, b, hb, hab, hdis⟩ := hnot
      rcases Finset.mem_insert.mp ha with rfl | haX <;>
        rcases Finset.mem_insert.mp hb with rfl | hbX
      · exact absurd rfl hab
      · exact Finset.mem_biUnion.mpr ⟨b, hbX, mem_nbhd_of_not_disjoint σ S hdis⟩
      · exact Finset.mem_biUnion.mpr ⟨a, haX, mem_nbhd_of_not_disjoint σ S
          (fun h => hdis h.symm)⟩
      · exact absurd (hX a haX b hbX hab) hdis
  refine (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ x ∈ X, (nbhd σ S x).card ≤ ∑ _x ∈ X, S.card * S.card :=
        Finset.sum_le_sum fun x _ => card_nbhd_le σ S x
    _ = X.card * (S.card * S.card) := by rw [Finset.sum_const, smul_eq_mul]

omit [Group G] in
theorem card_le_rank_permModel [DecidableEq G] (f : K →+* k) (hf : Function.Injective f)
    (σ : G → Equiv.Perm ι) (r : MonoidAlgebra K G) (X : Finset ι)
    (hXG : X ⊆ goodSet σ r.coeff.support) (hX : IsSeparated σ r.coeff.support X)
    {v₁ : G} (hv₁ : v₁ ∈ r.coeff.support) :
    X.card ≤ (permModel f σ r).rank := by
  refine card_le_rank_of_diag _ X (fun x => σ v₁ x) ?_ ?_
  · intro x hx x' hx' hne
    rw [permModel_apply]
    refine Finset.sum_eq_zero fun v hv => ?_
    have hd := hX x hx x' hx' hne
    have h1 : σ v x ∈ rowSet σ r.coeff.support x := Finset.mem_image.mpr ⟨v, hv, rfl⟩
    have h2 : σ v₁ x' ∈ rowSet σ r.coeff.support x' := Finset.mem_image.mpr ⟨v₁, hv₁, rfl⟩
    have h3 : σ v x ≠ σ v₁ x' := fun h => Finset.disjoint_left.mp hd h1 (by rw [h]; exact h2)
    rw [ite_eq_right h3, mul_zero]
  · intro x hx
    rw [permModel_apply, Finset.sum_eq_single v₁]
    · rw [ite_eq_left rfl, mul_one]
      intro h0
      have h0' : r.coeff v₁ = 0 := hf (by rw [h0, map_zero])
      exact (Finsupp.mem_support_iff.mp hv₁) h0'
    · intro v hv hne
      have hgood := mem_goodSet.mp (hXG hx)
      rw [ite_eq_right (fun h => hne (hgood v hv v₁ hv₁ h)), mul_zero]
    · intro h
      exact absurd hv₁ h

theorem rank_permModel_lower [DecidableEq G] (f : K →+* k) (hf : Function.Injective f)
    (σ : G → Equiv.Perm ι) (r : MonoidAlgebra K G) (hr : r ≠ 0) :
    Fintype.card ι ≤ r.coeff.support.card * r.coeff.support.card * (permModel f σ r).rank +
      ∑ v ∈ r.coeff.support, ∑ w ∈ r.coeff.support.erase v,
        (fixCount (σ (w⁻¹ * v)) + defect σ w (w⁻¹ * v)) := by
  classical
  have hSne : r.coeff.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty, MonoidAlgebra.coeff_eq_zero]
    exact hr
  obtain ⟨v₁, hv₁⟩ := hSne
  obtain ⟨X, hXmem, hXmax⟩ := Finset.exists_max_image
    ((goodSet σ r.coeff.support).powerset.filter (IsSeparated σ r.coeff.support)) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,
      fun x hx => absurd hx (Finset.notMem_empty x)⟩⟩
  obtain ⟨hXG, hXsep⟩ := Finset.mem_filter.mp hXmem
  rw [Finset.mem_powerset] at hXG
  have hmax : ∀ y ∈ goodSet σ r.coeff.support, y ∉ X →
      ¬ IsSeparated σ r.coeff.support (insert y X) := by
    intro y hy hyX hsep
    have hmem : insert y X ∈
        (goodSet σ r.coeff.support).powerset.filter (IsSeparated σ r.coeff.support) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hy hXG), hsep⟩
    have h1 := hXmax _ hmem
    rw [Finset.card_insert_of_notMem hyX] at h1
    omega
  have h1 := card_le_card_goodSet_add σ r.coeff.support
  have h2 := card_goodSet_le σ r.coeff.support X ⟨v₁, hv₁⟩ hmax hXsep
  have h3 := card_le_rank_permModel f hf σ r X hXG hXsep hv₁
  have h4 : X.card * (r.coeff.support.card * r.coeff.support.card) ≤
      r.coeff.support.card * r.coeff.support.card * (permModel f σ r).rank := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ h3
  exact h1.trans (Nat.add_le_add_right (h2.trans h4) _)

end

end

end B0062
