module

public import B0034.Basic.Minor
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

namespace B0034

open Finset Matrix B0034.Statements

section CommRing

variable {R : Type*} [CommRing R]

theorem det_mul_eq_sum_fun {k n : ℕ} (X : Matrix (Fin k) (Fin n) R)
    (Y : Matrix (Fin n) (Fin k) R) :
    (X * Y).det = ∑ p : Fin k → Fin n, (∏ i, Y (p i) i) * (X.submatrix id p).det := by
  calc (X * Y).det = ∑ σ : Equiv.Perm (Fin k), ∑ p : Fin k → Fin n,
        ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, X (σ i) (p i) * Y (p i) i := by
        simp only [det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
    _ = ∑ p : Fin k → Fin n, (∏ i, Y (p i) i) * (X.submatrix id p).det := by
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [det_apply', mul_sum]
        refine sum_congr rfl fun σ _ => ?_
        simp only [Matrix.submatrix_apply, id_eq, prod_mul_distrib]
        ring

theorem det_submatrix_eq_zero_of_not_injective {k n : ℕ} (X : Matrix (Fin k) (Fin n) R)
    {p : Fin k → Fin n} (hp : ¬ Function.Injective p) : (X.submatrix id p).det = 0 := by
  unfold Function.Injective at hp
  push Not at hp
  obtain ⟨i, j, hij, hne⟩ := hp
  exact Matrix.det_zero_of_column_eq hne fun a => congrArg (X a) hij

theorem sum_fiber_image {k n : ℕ} (g : (Fin k → Fin n) → R) (T : Finset (Fin n))
    (hT : T.card = k) :
    ∑ p ∈ univ.filter (fun p : Fin k → Fin n => univ.image p = T), g p =
      ∑ τ : Equiv.Perm (Fin k), g (T.orderEmbOfFin hT ∘ τ) := by
  classical
  symm
  refine sum_bij (fun τ _ => T.orderEmbOfFin hT ∘ τ) (fun τ _ => ?_)
    (fun τ₁ _ τ₂ _ h => Equiv.ext fun a => (T.orderEmbOfFin hT).injective (congrFun h a))
    (fun p hp => ?_) (fun _ _ => rfl)
  · rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    ext x
    simp only [mem_image, mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨a, rfl⟩
      exact T.orderEmbOfFin_mem hT _
    · intro hx
      have h : x ∈ Set.range (T.orderEmbOfFin hT) := by
        rw [range_orderEmbOfFin]
        exact hx
      obtain ⟨b, rfl⟩ := h
      exact ⟨τ.symm b, by rw [Equiv.apply_symm_apply]⟩
  · rw [mem_filter] at hp
    have hinj : Function.Injective p := by
      have hc : (univ.image p).card = (univ : Finset (Fin k)).card := by
        rw [hp.2, hT, card_univ, Fintype.card_fin]
      have h := card_image_iff.mp hc
      exact fun a b hab => h (mem_coe.mpr (mem_univ a)) (mem_coe.mpr (mem_univ b)) hab
    have hmem : ∀ a, p a ∈ T := fun a => by
      rw [← hp.2]
      exact mem_image_of_mem p (mem_univ a)
    obtain ⟨f, hf⟩ : ∃ f : Fin k → Fin k, ∀ a, f a = (T.orderIsoOfFin hT).symm ⟨p a, hmem a⟩ :=
      ⟨fun a => (T.orderIsoOfFin hT).symm ⟨p a, hmem a⟩, fun _ => rfl⟩
    have hfinj : Function.Injective f := fun a b hab => by
      rw [hf, hf] at hab
      exact hinj (congrArg Subtype.val ((T.orderIsoOfFin hT).symm.injective hab))
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), mem_univ _, ?_⟩
    funext a
    rw [Function.comp_apply, Equiv.ofBijective_apply, hf, ← coe_orderIsoOfFin_apply,
      OrderIso.apply_symm_apply]

theorem det_mul_eq_sum {k n : ℕ} (X : Matrix (Fin k) (Fin n) R) (Y : Matrix (Fin n) (Fin k) R) :
    (X * Y).det = ∑ T : Finset (Fin n), if h : T.card = k then
      (X.submatrix id (T.orderEmbOfFin h)).det * (Y.submatrix (T.orderEmbOfFin h) id).det
      else 0 := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : (Fin k → Fin n) → R,
      ∀ p, g p = (∏ i, Y (p i) i) * (X.submatrix id p).det := ⟨_, fun _ => rfl⟩
  rw [det_mul_eq_sum_fun, sum_congr rfl fun p _ => (hg p).symm,
    ← sum_fiberwise univ (fun p : Fin k → Fin n => univ.image p) g]
  refine sum_congr rfl fun T _ => ?_
  by_cases hT : T.card = k
  · rw [dite_eq_left hT, sum_fiber_image g T hT, det_apply' (Y.submatrix _ id), mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    have hperm : (X.submatrix id (T.orderEmbOfFin hT ∘ τ)).det =
        ((Equiv.Perm.sign τ : ℤ) : R) * (X.submatrix id (T.orderEmbOfFin hT)).det :=
      Matrix.det_permute' τ (X.submatrix id (T.orderEmbOfFin hT))
    rw [hg, hperm]
    simp only [Matrix.submatrix_apply, id_eq, Function.comp_apply]
    ring
  · rw [dite_eq_right hT]
    refine sum_eq_zero fun p hp => ?_
    rw [mem_filter] at hp
    have hninj : ¬ Function.Injective p := fun hinj => hT (by
      rw [← hp.2, card_image_of_injective _ hinj, card_univ, Fintype.card_fin])
    rw [hg, det_submatrix_eq_zero_of_not_injective X hninj, mul_zero]

theorem det_one_add_eq_sum {m : Type*} [Fintype m] [DecidableEq m] (H : Matrix m m R) :
    (1 + H).det = ∑ s : Finset m, (H.submatrix ((↑) : s → m) ((↑) : s → m)).det := by
  have h := (Matrix.detRowAlternating : (m → R) [⋀^m]→ₗ[R] R).toMultilinearMap.map_add_univ
    H.row (Matrix.row 1)
  calc (1 + H).det = (Matrix.detRowAlternating : (m → R) [⋀^m]→ₗ[R] R).toMultilinearMap
        (H.row + Matrix.row 1) := by
        rw [add_comm]
        rfl
    _ = ∑ s : Finset m, (Matrix.detRowAlternating : (m → R) [⋀^m]→ₗ[R] R).toMultilinearMap
        (s.piecewise H.row (Matrix.row 1)) := h
    _ = ∑ s : Finset m, (H.submatrix ((↑) : s → m) ((↑) : s → m)).det := by
        refine sum_congr rfl fun s _ => ?_
        rw [← Matrix.det_piecewise_one_eq_submatrix_det]
        rfl

end CommRing

variable {n : ℕ}

theorem det_submatrix_coe_eq (H : Matrix (Fin n) (Fin n) ℂ) (s : Finset (Fin n)) :
    (H.submatrix ((↑) : s → Fin n) ((↑) : s → Fin n)).det =
      (H.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).det := by
  rw [submatrix_orderEmbOfFin H s s rfl rfl, Matrix.det_submatrix_equiv_self]

theorem det_one_add_conjTranspose_mul_self (M : Matrix (Fin n) (Fin n) ℂ) :
    (1 + Mᴴ * M).det =
      ((∑ p : Finset (Fin n) × Finset (Fin n), ‖minor M p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
  have hR : ((∑ p : Finset (Fin n) × Finset (Fin n), ‖minor M p.1 p.2‖ ^ 2 : ℝ) : ℂ) =
      ∑ s : Finset (Fin n), ∑ T : Finset (Fin n), ((‖minor M T s‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Fintype.sum_prod_type]
    exact sum_comm
  rw [det_one_add_eq_sum, hR]
  refine sum_congr rfl fun s _ => ?_
  rw [det_submatrix_coe_eq]
  have hgram : (Mᴴ * M).submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl) =
      (M.submatrix id (s.orderEmbOfFin rfl))ᴴ * M.submatrix id (s.orderEmbOfFin rfl) := by
    ext a b
    rfl
  rw [hgram, det_mul_eq_sum]
  refine sum_congr rfl fun T _ => ?_
  by_cases hT : T.card = s.card
  · rw [dite_eq_left hT]
    have h1 : ((M.submatrix id (s.orderEmbOfFin rfl))ᴴ.submatrix id (T.orderEmbOfFin hT)).det =
        star (minor M T s) := by
      rw [minor_eq_det M hT rfl]
      exact Matrix.det_conjTranspose _
    have h2 : ((M.submatrix id (s.orderEmbOfFin rfl)).submatrix (T.orderEmbOfFin hT) id).det =
        minor M T s := (minor_eq_det M hT rfl).symm
    rw [h1, h2, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  · rw [dite_eq_right hT, minor_eq_zero_of_card_ne M (Ne.symm hT)]
    simp

theorem re_det_one_add_conjTranspose_mul_self (M : Matrix (Fin n) (Fin n) ℂ) :
    ((1 + Mᴴ * M).det).re = ∑ p : Finset (Fin n) × Finset (Fin n), ‖minor M p.1 p.2‖ ^ 2 := by
  rw [det_one_add_conjTranspose_mul_self, Complex.ofReal_re]

end B0034
