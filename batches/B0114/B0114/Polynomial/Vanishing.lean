module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0114

open MvPolynomial Matrix

variable {F : Type*} [Field F] {σ : Type*}

def VanishesTo (f : MvPolynomial σ F) (c : ℕ) : Prop :=
  ∀ s ∈ f.support, c ≤ s.degree

noncomputable def translate (a : σ → F) : MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  aeval fun i => X i + C (a i)

theorem vanishesTo_zero_right (f : MvPolynomial σ F) : VanishesTo f 0 :=
  fun _ _ => Nat.zero_le _

theorem VanishesTo.mono {f : MvPolynomial σ F} {c c' : ℕ} (h : VanishesTo f c) (hc : c' ≤ c) :
    VanishesTo f c' := fun s hs => hc.trans (h s hs)

theorem VanishesTo.add {f g : MvPolynomial σ F} {c : ℕ} (hf : VanishesTo f c)
    (hg : VanishesTo g c) : VanishesTo (f + g) c := by
  classical
  intro s hs
  rcases Finset.mem_union.mp (support_add hs) with h | h
  exacts [hf s h, hg s h]

theorem vanishesTo_zero (c : ℕ) : VanishesTo (0 : MvPolynomial σ F) c := by
  intro s hs
  simp at hs

theorem VanishesTo.sum {ι : Type*} (t : Finset ι) (f : ι → MvPolynomial σ F) {c : ℕ}
    (h : ∀ i ∈ t, VanishesTo (f i) c) : VanishesTo (∑ i ∈ t, f i) c := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using vanishesTo_zero c
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem VanishesTo.mul {f g : MvPolynomial σ F} {c d : ℕ} (hf : VanishesTo f c)
    (hg : VanishesTo g d) : VanishesTo (f * g) (c + d) := by
  classical
  intro s hs
  obtain ⟨u, hu, w, hw, rfl⟩ := Finset.mem_add.mp (support_mul f g hs)
  rw [map_add]
  exact add_le_add (hf u hu) (hg w hw)

theorem vanishesTo_one : VanishesTo (1 : MvPolynomial σ F) 0 := vanishesTo_zero_right _

theorem VanishesTo.prod {ι : Type*} (t : Finset ι) (f : ι → MvPolynomial σ F) (c : ι → ℕ)
    (h : ∀ i ∈ t, VanishesTo (f i) (c i)) : VanishesTo (∏ i ∈ t, f i) (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using vanishesTo_one
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem VanishesTo.C_mul {f : MvPolynomial σ F} {c : ℕ} (hf : VanishesTo f c) (r : F) :
    VanishesTo (C r * f) c := by
  simpa using (vanishesTo_zero_right (C r)).mul hf

theorem VanishesTo.of_C_mul {f : MvPolynomial σ F} {c : ℕ} {r : F} (hr : r ≠ 0)
    (h : VanishesTo (C r * f) c) : VanishesTo f c := by
  have := h.C_mul r⁻¹
  rwa [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hr, C_1, one_mul] at this

theorem VanishesTo.zsmul {f : MvPolynomial σ F} {c : ℕ} (hf : VanishesTo f c) (n : ℤ) :
    VanishesTo (n • f) c := by
  rw [zsmul_eq_mul, show ((n : MvPolynomial σ F)) = C (n : F) by simp]
  exact hf.C_mul _

theorem vanishesTo_X (i : σ) : VanishesTo (X i : MvPolynomial σ F) 1 := by
  classical
  intro s hs
  rw [support_X, Finset.mem_singleton] at hs
  rw [hs, Finsupp.degree_single]

theorem vanishesTo_linear {ι : Type*} (t : Finset ι) (v : ι → σ) (l : ι → F) :
    VanishesTo (∑ i ∈ t, X (v i) * C (l i)) 1 :=
  VanishesTo.sum t _ fun i _ => by
    rw [mul_comm]
    exact (vanishesTo_X (v i)).C_mul (l i)

theorem translate_X (a : σ → F) (i : σ) : translate a (X i) = X i + C (a i) := by
  simp [translate]

theorem translate_C (a : σ → F) (r : F) : translate a (C r) = C r := by
  simp [translate]

noncomputable def affineMatrix {m ρ : ℕ} (H : Fin (m + 1) → Matrix (Fin ρ) (Fin ρ) F) :
    Matrix (Fin ρ) (Fin ρ) (MvPolynomial (Fin m) F) :=
  (H 0).map C + ∑ t : Fin m, (X t : MvPolynomial (Fin m) F) • (H t.succ).map C

def evalAffine {m ρ : ℕ} (H : Fin (m + 1) → Matrix (Fin ρ) (Fin ρ) F) (a : Fin m → F) :
    Matrix (Fin ρ) (Fin ρ) F :=
  H 0 + ∑ t : Fin m, a t • H t.succ

theorem vanishesTo_translate_det {m ρ : ℕ} (H : Fin (m + 1) → Matrix (Fin ρ) (Fin ρ) F)
    (a : Fin m → F) :
    VanishesTo (translate a (affineMatrix H).det) (ρ - (evalAffine H a).rank) := by
  classical
  set Ha := evalAffine H a
  have hmapA : (affineMatrix H).map (translate a) =
      Ha.map C + ∑ t : Fin m, (X t : MvPolynomial (Fin m) F) • (H t.succ).map C := by
    refine Matrix.ext fun i j => ?_
    simp only [affineMatrix, Ha, evalAffine, Matrix.map_apply, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sum, map_mul,
      translate_X, translate_C, Finset.sum_add_distrib, add_mul]
    ring
  obtain ⟨V, U, e, hV, hU, hVU⟩ := exists_rank_normal_form Ha
  set B : Matrix (Fin ρ) (Fin ρ) (MvPolynomial (Fin m) F) :=
    V.map C * (Ha.map C + ∑ t : Fin m, (X t : MvPolynomial (Fin m) F) • (H t.succ).map C) *
      U.map C
  have hB : B = ((fromBlocks 1 0 0 0).submatrix e e).map C +
      ∑ t : Fin m, (X t : MvPolynomial (Fin m) F) • (V * H t.succ * U).map C := by
    rw [← hVU]
    simp only [B, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.map_mul]
  have hrow : ∀ i j, (∃ k, e i = Sum.inr k) →
      B i j = ∑ t : Fin m, X t * C ((V * H t.succ * U) i j) := by
    rintro i j ⟨k, hk⟩
    rw [hB]
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.submatrix_apply, hk,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    cases h' : e j <;> simp
  have hdetB : VanishesTo B.det (ρ - Ha.rank) := by
    rw [det_apply]
    refine VanishesTo.sum _ _ fun τ _ => VanishesTo.zsmul ?_ _
    have hcount : ∑ i, Sum.elim (fun _ => (0 : ℕ)) (fun _ => 1) (e (τ i)) = ρ - Ha.rank := by
      have h1 := Equiv.sum_comp (τ.trans e) (Sum.elim (fun _ => (0 : ℕ)) fun _ => 1)
      simp only [Equiv.trans_apply] at h1
      rw [h1, Fintype.sum_sum_type]
      simp
    rw [← hcount]
    refine VanishesTo.prod _ _ _ fun i _ => ?_
    rcases h : e (τ i) with k | k
    · exact vanishesTo_zero_right _
    · rw [hrow _ _ ⟨k, h⟩]
      exact vanishesTo_linear _ _ _
  have hdet : B.det = C V.det * (Ha.map C + ∑ t : Fin m,
      (X t : MvPolynomial (Fin m) F) • (H t.succ).map C).det * C U.det := by
    simp only [B, det_mul, RingHom.map_det]
    rfl
  rw [hdet, mul_comm, ← mul_assoc, ← MvPolynomial.C_mul] at hdetB
  have hne : U.det * V.det ≠ 0 :=
    mul_ne_zero ((isUnit_iff_isUnit_det U).mp hU).ne_zero
      ((isUnit_iff_isUnit_det V).mp hV).ne_zero
  have htr : translate a (affineMatrix H).det = ((affineMatrix H).map (translate a)).det := by
    rw [AlgHom.map_det]
    rfl
  rw [htr, hmapA]
  exact VanishesTo.of_C_mul hne hdetB

end B0114
