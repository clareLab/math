module

public import B0176.Valuation.ResidueImage
public import B0176.Series.DegreewiseFinite

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w z

variable {K : Type u} [Field K] {X : Type w} {W : Subring K} {k : Type z} [Field k]
  {ψ : W →+* k} {m r : ℕ} {P : Mat (Series K X) m r}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {v : AddValuation K (WithTop Γ)}

theorem zero_mem_residueTail : (0 : Fin m → Series k X) ∈ residueTail W ψ P :=
  ⟨zero_mem_residueImage ψ 0, rfl, fun _ => zero_mem_residueImage ψ 0⟩

def IndependentModuloTail (W : Subring K) (ψ : W →+* k) (P : Mat (Series K X) m r)
    {l : ℕ} (u : Fin l → Fin m → Series k X) : Prop :=
  ∀ c : Fin l → k, (fun i => ∑ j, u j i * C (c j)) ∈ residueTail W ψ P → c = 0

theorem exists_maximal_independent (hVW : ∀ x : K, 0 ≤ v x → x ∈ W)
    (ψ : W →+* k) (P : Mat (Series K X) m r) :
    ∃ (l : ℕ) (u : Fin l → Fin m → Series k X), l ≤ r ∧
      (∀ j, u j ∈ residueImage W ψ P 0) ∧ IndependentModuloTail W ψ P u ∧
      ∀ y ∈ residueImage W ψ P 0, ¬ IndependentModuloTail W ψ P (Fin.cons y u) := by
  classical
  let S : Set ℕ := {l | ∃ u : Fin l → Fin m → Series k X,
    (∀ j, u j ∈ residueImage W ψ P 0) ∧ IndependentModuloTail W ψ P u}
  have hbound : ∀ l ∈ S, l ≤ r := by
    rintro l ⟨u, hu, hi⟩
    by_contra! h
    obtain ⟨c, hc, hmem⟩ := exists_relation_residueTail
      (by rw [Fintype.card_fin]; exact h) hVW u hu
    exact hc (hi c hmem)
  have h0 : 0 ∈ S := ⟨fun _ => 0, fun j => Fin.elim0 j, fun _ _ => Subsingleton.elim _ _⟩
  have hb : BddAbove S := ⟨r, fun {l} hl => hbound l hl⟩
  have hl := Nat.sSup_mem (s := S) ⟨0, h0⟩ hb
  obtain ⟨u, hu, hi⟩ := hl
  refine ⟨sSup S, u, hbound _ ⟨u, hu, hi⟩, hu, hi, fun y hy h => ?_⟩
  have hs : sSup S + 1 ∈ S := by
    refine ⟨Fin.cons y u, fun j => ?_, h⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using hy
    · simpa using hu i
  exact Nat.not_succ_le_self _ (le_csSup hb hs)

theorem exists_residue_generators (hVW : ∀ x : K, 0 ≤ v x → x ∈ W)
    (hψ : Function.Surjective ψ) (P : Mat (Series K X) m r) :
    ∃ (l : ℕ) (U : Mat (Series k X) m l), l ≤ r ∧
      (∀ j, (fun i => U i j) ∈ residueImage W ψ P 0) ∧
      IndependentModuloTail W ψ P (fun j i => U i j) ∧
      ∀ y ∈ residueImage W ψ P 0, ∃ f, y = U *ᵥ f := by
  obtain ⟨l, u, hl, hu, hi, hmax⟩ := exists_maximal_independent hVW ψ P
  let U : Mat (Series k X) m l := Matrix.of fun i j => u j i
  refine ⟨l, U, hl, hu, hi, fun y hy => exists_eq_mulVec _ U (fun z hz => ?_) hy⟩
  have hn := hmax z hz
  unfold IndependentModuloTail at hn
  push Not at hn
  obtain ⟨c, hc, hc0⟩ := hn
  have h0 : c 0 ≠ 0 := by
    intro he
    have htail : Fin.tail c = 0 := by
      apply hi
      simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, he, C_zero, mul_zero,
        zero_add, Fin.tail] using hc
    apply hc0
    funext j
    exact Fin.cases he (fun i => congrFun htail i) j
  let d : Fin l → k := fun j => -(c j.succ * (c 0)⁻¹)
  have ht : z - U *ᵥ (fun j => C (d j)) ∈ residueTail W ψ P := by
    have he : z - U *ᵥ (fun j => C (d j)) =
        fun i => (∑ j, (Fin.cons z u : Fin (l + 1) → Fin m → Series k X) j i * C (c j)) *
          C (c 0)⁻¹ := by
      funext i
      ext w
      simp only [Pi.sub_apply, coeff_sub, coeff_add, Matrix.mulVec, dotProduct, U, Matrix.of_apply,
        coeff_sum,
        coeff_mul_C, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, d]
      rw [add_mul, mul_inv_cancel_right₀ h0, Finset.sum_mul]
      simp only [mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add, mul_assoc]
    rw [he]
    exact mul_C_mem_residueTail hψ hc _
  refine ⟨d, ?_, ht.2.2⟩
  have he := ht.2.1
  rwa [coeffVec_sub, coeffVec_mulVec_C, sub_eq_zero] at he

end B0176.Series
