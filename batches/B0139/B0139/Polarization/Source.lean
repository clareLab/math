module

public import B0139.Entropy.Product
public import B0139.Entropy.Family
public import B0139.Polarization.Polymatroid
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace B0139

open Finset Real Matrix B0061

section DisjSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem disjSum_univ_union (S T : Finset ι) :
    S.disjSum (univ : Finset ι) ∪ T.disjSum univ = (S ∪ T).disjSum univ := by
  ext x
  rcases x with x | x <;> simp

theorem disjSum_univ_inter (S T : Finset ι) :
    S.disjSum (univ : Finset ι) ∩ T.disjSum univ = (S ∩ T).disjSum univ := by
  ext x
  rcases x with x | x <;> simp

omit [DecidableEq ι] in
theorem disjSum_univ_mono {S T : Finset ι} (h : S ⊆ T) :
    S.disjSum (univ : Finset ι) ⊆ T.disjSum univ := by
  intro x hx
  rcases x with x | x
  · simp only [inl_mem_disjSum] at hx ⊢
    exact h hx
  · simp

theorem disjSum_univ_insert (S : Finset ι) (x : ι) :
    (S.erase x).disjSum (univ : Finset ι) ∪ {Sum.inl x} = (insert x S).disjSum univ := by
  ext y
  rcases y with y | y
  · simp only [mem_union, inl_mem_disjSum, mem_erase, mem_singleton, Sum.inl.injEq,
      mem_insert]
    by_cases h : y = x <;> simp [h]
  · simp

end DisjSum

section Source

variable {p : ℕ} [Fact p.Prime] {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

def sourceFamily (C : Matrix ι ι (ZMod p)) (ω : ι → ZMod p × 𝒴) : ι ⊕ ι → ZMod p ⊕ 𝒴 :=
  Sum.elim (fun x => Sum.inl ((C *ᵥ fun y => (ω y).1) x)) fun x => Sum.inr (ω x).2

noncomputable def sideEntropy (μ : ZMod p × 𝒴 → ℝ) (C : Matrix ι ι (ZMod p))
    (S : Finset ι) : ℝ :=
  setEntropy (prodLaw fun _ : ι => μ) (sourceFamily C) (S.disjSum univ)

noncomputable def outputEntropy (μ : ZMod p × 𝒴 → ℝ) (C : Matrix ι ι (ZMod p))
    (S : Finset ι) : ℝ :=
  (sideEntropy μ C S - sideEntropy μ C ∅) / Real.log p

noncomputable def sourceEntropy (μ : ZMod p × 𝒴 → ℝ) : ℝ :=
  (entropyNats μ id - entropyNats μ Prod.snd) / Real.log p

omit [Fact p.Prime] [Fintype 𝒴] [DecidableEq 𝒴] [DecidableEq ι] in
theorem sourceFamily_inl (C : Matrix ι ι (ZMod p)) (ω : ι → ZMod p × 𝒴) (x : ι) :
    sourceFamily C ω (Sum.inl x) = Sum.inl ((C *ᵥ fun y => (ω y).1) x) := rfl

omit [Fact p.Prime] [Fintype 𝒴] [DecidableEq 𝒴] [DecidableEq ι] in
theorem sourceFamily_inr (C : Matrix ι ι (ZMod p)) (ω : ι → ZMod p × 𝒴) (x : ι) :
    sourceFamily C ω (Sum.inr x) = Sum.inr (ω x).2 := rfl

theorem log_prime_pos : 0 < Real.log p := by
  have h := (Fact.out : p.Prime).two_le
  exact Real.log_pos (by exact_mod_cast h)

theorem sideEntropy_univ {μ : ZMod p × 𝒴 → ℝ} (hμ : IsLaw μ) {C : Matrix ι ι (ZMod p)}
    (hC : IsUnit C) : sideEntropy μ C univ = Fintype.card ι * entropyNats μ id := by
  have hdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).1 hC
  unfold sideEntropy setEntropy
  rw [entropyNats_congr (prodLaw fun _ : ι => μ) (g := fun ω j => id (ω j)) fun ω ω' => ?_,
    entropyNats_prodLaw fun _ => hμ, sum_const, card_univ, nsmul_eq_mul]
  rw [restrict_eq_iff]
  suffices hω : (∀ i ∈ (univ : Finset ι).disjSum univ, sourceFamily C ω i = sourceFamily C ω' i)
      ↔ ω = ω' by
    rw [hω]
    exact ⟨fun h => by rw [h], fun h => funext fun j => congrFun h j⟩
  constructor
  · intro h
    have h1 : C *ᵥ (fun y => (ω y).1) = C *ᵥ (fun y => (ω' y).1) := funext fun x => by
      have := h (Sum.inl x) (by simp)
      simpa [sourceFamily_inl] using this
    have h2 : (fun y => (ω y).1) = fun y => (ω' y).1 := by
      have := congrArg (fun v => C⁻¹ *ᵥ v) h1
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C hdet] using this
    funext y
    refine Prod.ext (congrFun h2 y) ?_
    have := h (Sum.inr y) (by simp)
    simpa [sourceFamily_inr] using this
  · intro h i _
    rw [h]

theorem sideEntropy_empty {μ : ZMod p × 𝒴 → ℝ} (hμ : IsLaw μ) (C : Matrix ι ι (ZMod p)) :
    sideEntropy μ C ∅ = Fintype.card ι * entropyNats μ Prod.snd := by
  unfold sideEntropy setEntropy
  rw [entropyNats_congr (prodLaw fun _ : ι => μ) (g := fun ω j => (ω j).2) fun ω ω' => ?_,
    entropyNats_prodLaw fun _ => hμ, sum_const, card_univ, nsmul_eq_mul]
  rw [restrict_eq_iff, funext_iff]
  constructor
  · intro h y
    have := h (Sum.inr y) (by simp)
    simpa [sourceFamily_inr] using this
  · intro h i hi
    rcases i with i | i
    · simp at hi
    · simp only [sourceFamily_inr]
      exact congrArg Sum.inr (h i)

theorem setEntropy_single_le {μ : ZMod p × 𝒴 → ℝ} (hμ : IsLaw μ) (C : Matrix ι ι (ZMod p))
    (x : ι) : setEntropy (prodLaw fun _ : ι => μ) (sourceFamily C) {Sum.inl x} ≤ Real.log p := by
  have hP := isLaw_prodLaw fun _ : ι => hμ
  have h1 : setEntropy (prodLaw fun _ : ι => μ) (sourceFamily C) {Sum.inl x} ≤
      entropyNats (prodLaw fun _ : ι => μ) (fun ω => (C *ᵥ fun y => (ω y).1) x) := by
    refine entropyNats_le_of_determines hP.1 fun ω ω' h => ?_
    rw [restrict_eq_iff]
    intro i hi
    rw [mem_singleton] at hi
    rw [hi, sourceFamily_inl, sourceFamily_inl, h]
  have h2 := entropyNats_le_log_card hP (fun ω => (C *ᵥ fun y => (ω y).1) x)
  rw [ZMod.card] at h2
  exact h1.trans h2

theorem isPolymatroid_outputEntropy {μ : ZMod p × 𝒴 → ℝ} (hμ : IsLaw μ)
    {C : Matrix ι ι (ZMod p)} (hC : IsUnit C) :
    IsPolymatroid (outputEntropy μ C) (sourceEntropy μ) := by
  have hP := isLaw_prodLaw fun _ : ι => hμ
  have hl := log_prime_pos (p := p)
  refine ⟨fun S T => ?_, fun S T hST => ?_, ?_, ?_, fun x S => ?_⟩
  · have h := setEntropy_union_add_inter (sourceFamily C) hP (S.disjSum univ) (T.disjSum univ)
    rw [disjSum_univ_union, disjSum_univ_inter] at h
    unfold outputEntropy sideEntropy
    rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hl]
    linarith
  · unfold outputEntropy sideEntropy
    refine div_le_div_of_nonneg_right ?_ hl.le
    linarith [setEntropy_mono (sourceFamily C) hP.1 (disjSum_univ_mono hST)]
  · simp [outputEntropy]
  · unfold outputEntropy sourceEntropy
    rw [sideEntropy_univ hμ hC, sideEntropy_empty hμ C]
    ring
  · unfold grad outputEntropy sideEntropy
    have h := setEntropy_union_le (sourceFamily C) hP ((S.erase x).disjSum univ) {Sum.inl x}
    rw [disjSum_univ_insert] at h
    have h2 := setEntropy_single_le hμ C x
    rw [← sub_div, div_le_one hl]
    linarith

end Source

end B0139
