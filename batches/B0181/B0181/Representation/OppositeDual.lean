module

public import B0181.Statements.Main
public import Mathlib.Algebra.Field.Opposite
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

noncomputable section

open B0178

namespace B0181

open Module Submodule MulOpposite

variable {D : Type} [DivisionRing D] {α : Type} [Fintype α] {d : ℕ}

def relationSpace (v : α → Fin d → D) : Submodule D (α → D) :=
  LinearMap.ker (Fintype.linearCombination D v)

theorem mem_relationSpace {v : α → Fin d → D} {c : α → D} :
    c ∈ relationSpace v ↔ ∑ i, c i • v i = 0 := by
  rw [relationSpace, LinearMap.mem_ker, Fintype.linearCombination_apply]

def oppositeRows (v : α → Fin d → D) {m : ℕ} (κ : Basis (Fin m) D (relationSpace v)) :
    α → Fin m → Dᵐᵒᵖ :=
  fun i l => op ((κ l : α → D) i)

theorem sum_mul_eq_zero_of_basis {v : α → Fin d → D} {m : ℕ}
    (κ : Basis (Fin m) D (relationSpace v)) (g : α → D)
    (hg : ∀ l, ∑ i, (κ l : α → D) i * g i = 0) {c : α → D} (hc : c ∈ relationSpace v) :
    ∑ i, c i * g i = 0 := by
  have h := congrArg Subtype.val (κ.sum_repr ⟨c, hc⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  rw [← h]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hg]

theorem sum_subtype_eq_sum {I : Set α} [DecidablePred (· ∈ I)] (f : α → D)
    (hf : ∀ i ∉ I, f i = 0) : ∑ i : I, f i = ∑ i, f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ I) f]
  have h0 : ∑ i : {x // ¬ x ∈ I}, f i = 0 := Finset.sum_eq_zero fun i _ => hf i.1 i.2
  rw [h0, add_zero]

theorem linearIndependent_oppositeRows_iff (v : α → Fin d → D) {m : ℕ}
    (κ : Basis (Fin m) D (relationSpace v)) (I : Set α) :
    LinearIndependent Dᵐᵒᵖ (fun i : I => oppositeRows v κ i) ↔
      span D (v '' Iᶜ) = span D (Set.range v) := by
  classical
  constructor
  · intro hli
    by_contra hne
    obtain ⟨i₀, hi₀, hnot⟩ : ∃ i₀ ∈ I, v i₀ ∉ span D (v '' Iᶜ) := by
      by_contra! hall
      apply hne
      refine le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.2 ?_)
      rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ I
      · exact hall i hi
      · exact subset_span ⟨i, hi, rfl⟩
    set S := span D (v '' Iᶜ)
    have hx : S.mkQ (v i₀) ≠ 0 := by
      rwa [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hlin : LinearIndepOn D id ({S.mkQ (v i₀)} : Set ((Fin d → D) ⧸ S)) :=
      (linearIndepOn_singleton_iff D).2 hx
    let b := Basis.extend hlin
    let x : hlin.extend (Set.subset_univ _) := ⟨S.mkQ (v i₀), hlin.subset_extend _ rfl⟩
    let f : (Fin d → D) →ₗ[D] D := (Finsupp.lapply x) ∘ₗ b.repr.toLinearMap ∘ₗ S.mkQ
    have hf₀ : f (v i₀) = 1 := by
      have hb : b x = S.mkQ (v i₀) := Basis.extend_apply_self hlin x
      simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, ← hb,
        Basis.repr_self, Finsupp.single_eq_same]
    have hfI (i : α) (hi : i ∉ I) : f (v i) = 0 := by
      have : S.mkQ (v i) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact subset_span ⟨i, hi, rfl⟩
      simp only [f, LinearMap.comp_apply, this, map_zero]
    have hrel := (Fintype.linearIndependent_iff.1 hli) (fun i => op (f (v i))) (by
      funext l
      simp only [oppositeRows, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      apply MulOpposite.unop_injective
      simp only [Finset.unop_sum, unop_mul, unop_op, unop_zero]
      refine (sum_subtype_eq_sum (I := I) (fun i => (κ l : α → D) i * f (v i))
        (fun i hi => by rw [hfI i hi, mul_zero])).trans ?_
      have hk := mem_relationSpace.1 (κ l).2
      have := congrArg f hk
      simpa [map_sum] using this) ⟨i₀, hi₀⟩
    have h1 : f (v i₀) = 0 := by simpa using hrel
    rw [hf₀] at h1
    exact one_ne_zero h1
  · intro hspan
    rw [Fintype.linearIndependent_iff]
    rintro g hg ⟨i₀, hi₀⟩
    let G : α → D := fun i => if h : i ∈ I then unop (g ⟨i, h⟩) else 0
    have hG : ∀ l, ∑ i, (κ l : α → D) i * G i = 0 := by
      intro l
      have h := congrFun hg l
      simp only [oppositeRows, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at h
      have h' := congrArg unop h
      simp only [Finset.unop_sum, unop_mul, unop_op, unop_zero] at h'
      refine (sum_subtype_eq_sum (I := I) (fun i => (κ l : α → D) i * G i)
        (fun i hi => by simp [G, hi])).symm.trans ?_
      simpa [G] using h'
    have hmem : v i₀ ∈ span D (v '' Iᶜ) := hspan ▸ subset_span ⟨i₀, rfl⟩
    obtain ⟨c, hcs, hc⟩ := (Finsupp.mem_span_image_iff_linearCombination D).1 hmem
    have hc0 (i : α) (hi : i ∈ I) : c i = 0 :=
      (Finsupp.mem_supported' D c).1 hcs i (fun h => h hi)
    have hs1 : ∑ i, (Pi.single i₀ (1 : D) : α → D) i • v i = v i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    have hs2 : ∑ i, c i • v i = v i₀ := by
      rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
      intro i
      exact zero_smul D _
    have hlam : (Pi.single i₀ 1 - ⇑c : α → D) ∈ relationSpace v := by
      rw [mem_relationSpace]
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hs1, hs2, sub_self]
    have h0 := sum_mul_eq_zero_of_basis κ G hG hlam
    rw [Finset.sum_eq_single i₀] at h0
    · simpa [G, hi₀, hc0 i₀ hi₀] using h0
    · intro i _ hi
      by_cases hiI : i ∈ I
      · simp [G, hiI, hc0 i hiI, hi]
      · simp [G, hiI]
    · simp

omit [Fintype α] in
theorem dual_indep_iff_span (M : Matroid α) (hE : M.E = Set.univ) (v : α → Fin d → D)
    (hv : ∀ I : Set α, M.Indep I ↔ LinearIndependent D (fun i : I => v i)) (I : Set α) :
    M✶.Indep I ↔ span D (v '' Iᶜ) = span D (Set.range v) := by
  have hspan {B : Set α} (hB : M.Indep B) (hmax : ∀ e, e ∉ B → ¬ M.Indep (insert e B))
      (e : α) : v e ∈ span D (v '' B) := by
    by_contra hne
    by_cases heB : e ∈ B
    · exact hne (subset_span ⟨e, heB, rfl⟩)
    · apply hmax e heB
      rw [hv]
      exact (linearIndepOn_insert heB).2 ⟨(hv B).1 hB, hne⟩
  rw [Matroid.dual_indep_iff_exists']
  constructor
  · rintro ⟨-, B, hB, hdisj⟩
    refine le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.2 ?_)
    rintro _ ⟨e, rfl⟩
    refine span_mono (Set.image_mono fun x hx => ?_) (hspan hB.indep (fun e he hi =>
      (hB.insert_dep ⟨by simp [hE], he⟩).not_indep hi) e)
    exact fun hxI => Set.disjoint_left.1 hdisj hxI hx
  · intro h
    obtain ⟨B, hB⟩ := M.exists_isBasis Iᶜ (by simp [hE])
    refine ⟨by simp [hE], B, hB.indep.isBase_of_forall_insert fun e he hi => ?_,
      Set.disjoint_right.2 fun x hx hxI => hB.subset hx hxI⟩
    have hsub : span D (v '' Iᶜ) ≤ span D (v '' B) := span_le.2 (by
      rintro _ ⟨j, hj, rfl⟩
      by_cases hjB : j ∈ B
      · exact subset_span ⟨j, hjB, rfl⟩
      · by_contra hne
        exact (hB.insert_dep ⟨hj, hjB⟩).not_indep
          ((hv _).2 ((linearIndepOn_insert hjB).2 ⟨(hv B).1 hB.indep, hne⟩)))
    have hve : v e ∈ span D (v '' B) := hsub (h ▸ subset_span ⟨e, rfl⟩)
    exact ((linearIndepOn_insert he.2).1 ((hv _).1 hi)).2 hve

theorem exists_oppositeRows (M : Matroid α) (hE : M.E = Set.univ) (v : α → Fin d → D)
    (hv : ∀ I : Set α, M.Indep I ↔ LinearIndependent D (fun i : I => v i)) :
    ∃ (m : ℕ) (w : α → Fin m → Dᵐᵒᵖ),
      ∀ I : Set α, M✶.Indep I ↔ LinearIndependent Dᵐᵒᵖ (fun i : I => w i) := by
  let κ := Module.finBasis D (relationSpace v)
  exact ⟨_, oppositeRows v κ, fun I => by
    rw [dual_indep_iff_span M hE v hv, linearIndependent_oppositeRows_iff]⟩

end B0181
