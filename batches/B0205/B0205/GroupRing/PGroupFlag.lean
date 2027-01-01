module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public noncomputable section

namespace B0205.GroupRing

open Matrix Module
open scoped Classical

variable {Q : Type*} [Group Q] [Fintype Q]

def permutationMatrix (R : Type*) [Semiring R] (u : Q) : Matrix Q Q R :=
  Matrix.of fun x y => if u * y = x then 1 else 0

omit [Fintype Q] in
theorem permutationMatrix_one (R : Type*) [Semiring R] :
    permutationMatrix R (1 : Q) = 1 := by
  refine Matrix.ext fun x y => ?_
  simp only [permutationMatrix, Matrix.of_apply, one_mul, Matrix.one_apply]
  split_ifs <;> simp_all

theorem permutationMatrix_mul (R : Type*) [Semiring R] (u v : Q) :
    permutationMatrix R (u * v) = permutationMatrix R u * permutationMatrix R v := by
  refine Matrix.ext fun x y => ?_
  simp only [permutationMatrix, Matrix.of_apply, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (v * y)]
  · simp [mul_assoc]
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

variable {p : ℕ} [Fact p.Prime]

theorem exists_invariant_flag (hQ : IsPGroup p Q) :
    ∃ v : Fin (Fintype.card Q) → (Q → ZMod p), LinearIndependent (ZMod p) v ∧
      ∀ u k, permutationMatrix (ZMod p) u *ᵥ v k - v k ∈
        Submodule.span (ZMod p) (v '' {j | j < k}) := by
  suffices h : ∀ k ≤ Fintype.card Q, ∃ v : Fin k → (Q → ZMod p),
      LinearIndependent (ZMod p) v ∧ ∀ u j, permutationMatrix (ZMod p) u *ᵥ v j - v j ∈
        Submodule.span (ZMod p) (v '' {i | i < j}) from h _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨Fin.elim0, linearIndependent_empty_type, fun _ j => j.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨v, hv, hf⟩ := ih (Nat.le_of_succ_le hk)
    let W := Submodule.span (ZMod p) (Set.range v)
    have hW (u : Q) : W ≤ W.comap (permutationMatrix (ZMod p) u).mulVecLin := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      change permutationMatrix (ZMod p) u *ᵥ v j ∈ W
      have h1 : permutationMatrix (ZMod p) u *ᵥ v j - v j ∈ W :=
        Submodule.span_mono (Set.image_subset_range _ _) (hf u j)
      have h2 : v j ∈ W := Submodule.subset_span ⟨j, rfl⟩
      simpa using W.add_mem h1 h2
    let _ : SMul Q ((Q → ZMod p) ⧸ W) :=
      ⟨fun u => W.mapQ W (permutationMatrix (ZMod p) u).mulVecLin (hW u)⟩
    have hs (u : Q) (z : Q → ZMod p) : u • (Submodule.Quotient.mk z : (Q → ZMod p) ⧸ W) =
        Submodule.Quotient.mk (permutationMatrix (ZMod p) u *ᵥ z) := rfl
    let _ : MulAction Q ((Q → ZMod p) ⧸ W) :=
      { one_smul := fun x => by
          induction x using Submodule.Quotient.induction_on with
          | H z => rw [hs, permutationMatrix_one, one_mulVec]
        mul_smul := fun a b x => by
          induction x using Submodule.Quotient.induction_on with
          | H z => rw [hs, hs, hs, permutationMatrix_mul, mulVec_mulVec] }
    have : Finite ((Q → ZMod p) ⧸ W) := Finite.of_surjective _ (Submodule.mkQ_surjective W)
    have hr : finrank (ZMod p) W = k := by
      rw [finrank_span_eq_card hv, Fintype.card_fin]
    have hq : finrank (ZMod p) ((Q → ZMod p) ⧸ W) + k = Fintype.card Q := by
      rw [← hr, Submodule.finrank_quotient_add_finrank, finrank_fintype_fun_eq_card]
    have hd : p ∣ Nat.card ((Q → ZMod p) ⧸ W) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
      exact dvd_pow_self p (by omega)
    have h0 : (0 : (Q → ZMod p) ⧸ W) ∈ MulAction.fixedPoints Q ((Q → ZMod p) ⧸ W) := by
      intro u
      change W.mapQ W _ _ 0 = 0
      exact map_zero _
    obtain ⟨w, hw, hne⟩ :=
      hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point ((Q → ZMod p) ⧸ W) hd h0
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W w
    have hx : x ∉ W := fun h => hne ((Submodule.Quotient.mk_eq_zero W).mpr h).symm
    have hfix (u : Q) : permutationMatrix (ZMod p) u *ᵥ x - x ∈ W := by
      have h := hw u
      rw [hs] at h
      exact (Submodule.Quotient.eq W).mp h
    refine ⟨Fin.snoc (α := fun _ => Q → ZMod p) v x, hv.finSnoc hx, fun u j => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last]
      refine Submodule.span_mono ?_ (hfix u)
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, Fin.castSucc_lt_last i, Fin.snoc_castSucc ..⟩
    · rw [Fin.snoc_castSucc]
      refine Submodule.span_mono ?_ (hf u j)
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hi, Fin.snoc_castSucc ..⟩

theorem exists_unitriangular_conjugate (hQ : IsPGroup p Q) :
    ∃ T T' : Matrix Q Q (ZMod p), T' * T = 1 ∧ T * T' = 1 ∧ ∀ u a b,
      (Fintype.equivFin Q b < Fintype.equivFin Q a →
        (T' * permutationMatrix (ZMod p) u * T : Matrix Q Q (ZMod p)) a b = 0) ∧
      (T' * permutationMatrix (ZMod p) u * T : Matrix Q Q (ZMod p)) a a = 1 := by
  obtain ⟨v, hv, hf⟩ := exists_invariant_flag hQ
  let e := Fintype.equivFin Q
  let T : Matrix Q Q (ZMod p) := Matrix.of fun x a => v (e a) x
  have hT : IsUnit T := by
    rw [← Matrix.linearIndependent_col_iff_isUnit]
    have hc : T.col = v ∘ e := rfl
    rw [hc]
    exact hv.comp e e.injective
  have hd : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  refine ⟨T, T⁻¹, Matrix.nonsing_inv_mul T hd, Matrix.mul_nonsing_inv T hd, fun u => ?_⟩
  have hc (b : Q) : ∃ c : Q → ZMod p, (∀ a, e b < e a → c a = 0) ∧ c b = 1 ∧
      permutationMatrix (ZMod p) u *ᵥ v (e b) = T *ᵥ c := by
    obtain ⟨l, hl, hle⟩ := (Finsupp.mem_span_image_iff_linearCombination (ZMod p)).mp (hf u (e b))
    have hz (a : Q) (ha : ¬ e a < e b) : l (e a) = 0 := (Finsupp.mem_supported' _ _).mp hl _ ha
    refine ⟨fun a => l (e a) + if a = b then 1 else 0, ?_, ?_, ?_⟩
    · intro a hab
      have hne : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
      simp [hz a (not_lt.mpr hab.le), hne]
    · simp [hz b (lt_irrefl _)]
    · have hle' : Finsupp.linearCombination (ZMod p) v l + v (e b) =
          permutationMatrix (ZMod p) u *ᵥ v (e b) := by
        rw [hle, sub_add_cancel]
      have hlc (x : Q) : Finsupp.linearCombination (ZMod p) v l x = ∑ i, l i * v i x := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
        · simp [Finset.sum_apply]
        · simp
      rw [← hle']
      funext x
      rw [Pi.add_apply, hlc x]
      simp only [mulVec, dotProduct, T, Matrix.of_apply, mul_add, Finset.sum_add_distrib, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      congr 1
      rw [← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  choose c hc0 hc1 hcv using hc
  let W : Matrix Q Q (ZMod p) := Matrix.of fun a b => c b a
  have hPW : permutationMatrix (ZMod p) u * T = T * W := by
    refine Matrix.ext fun x b => ?_
    have h := congrFun (hcv b) x
    simpa [Matrix.mul_apply, mulVec, dotProduct, T, W] using h
  have hU : T⁻¹ * permutationMatrix (ZMod p) u * T = W := by
    rw [Matrix.mul_assoc, hPW, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul T hd, Matrix.one_mul]
  intro a b
  rw [hU]
  exact ⟨fun h => hc0 b a h, hc1 a⟩

end B0205.GroupRing
