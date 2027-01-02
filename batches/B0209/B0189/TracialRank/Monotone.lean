module

public import B0189.TracialRank.Basic
public import B0189.ProjectiveRank.Monotone

@[expose] public section

noncomputable section

namespace B0189

open Statements Module Matrix
open scoped ComplexOrder

attribute [local instance] matrixAlgebra

theorem exists_basis_fin {m : ℕ} {κ : Type} (L : κ → Submodule ℂ (EuclideanSpace ℂ (Fin m)))
    (hL : (⨆ y, L y) = ⊤) :
    ∃ (b : Fin m → EuclideanSpace ℂ (Fin m)) (c : Fin m → κ),
      LinearIndependent ℂ b ∧ ∀ i, b i ∈ L (c i) := by
  obtain ⟨γ, _, b, c, hli, hcard, hmem⟩ := exists_basis_of_iSup_eq_top L hL
  let e : Fin m ≃ γ := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨fun i => b (e i), fun i => c (e i), hli.comp e e.injective, fun i => hmem _⟩

theorem isUnit_of_linearIndependent {m : ℕ} {b : Fin m → EuclideanSpace ℂ (Fin m)}
    (hb : LinearIndependent ℂ b) : IsUnit (Matrix.of fun a i => b i a) := by
  apply Matrix.linearIndependent_col_iff_isUnit.1
  exact hb.map' (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).toLinearMap (LinearEquiv.ker _)

theorem diagonal_mul_map_mul_diagonal_eq_zero {A : Type} [CStarAlgebra A] {m : ℕ}
    (q q' : Fin m → A) (N : Matrix (Fin m) (Fin m) ℂ)
    (h : ∀ i j, N i j = 0 ∨ q i * q' j = 0) :
    diagonal q * N.map (algebraMap ℂ A) * diagonal q' = 0 := by
  ext i j
  rw [mul_diagonal, diagonal_mul, Matrix.map_apply, Matrix.zero_apply]
  rcases h i j with h' | h'
  · rw [h', map_zero, mul_zero, zero_mul]
  · rw [← Algebra.commutes, mul_assoc, h', mul_zero]

theorem tracialValues_subset {G H : Graph} (h : SubspaceCohomomorphism G H) :
    tracialValues H ⊆ tracialValues G := by
  obtain ⟨m, hm, L, hspan, horth⟩ := h
  rintro c ⟨hc, A, _, τ, Q, hQ, hH⟩
  have hb := fun v => exists_basis_fin (L v) (hspan v)
  choose b y hli hmem using hb
  let S : Fin G.n → Matrix (Fin m) (Fin m) ℂ := fun v => Matrix.of fun a i => b v i a
  have hdet : ∀ v, IsUnit (S v).det := fun v =>
    (isUnit_iff_isUnit_det _).1 (isUnit_of_linearIndependent (hli v))
  let ι := algebraMap ℂ A
  let D : Fin G.n → Matrix (Fin m) (Fin m) A := fun v => diagonal fun i => Q (y v i)
  let E : Fin G.n → Matrix (Fin m) (Fin m) A := fun v =>
    (S v).map ι * D v * (S v)⁻¹.map ι
  have hinv : ∀ v, (S v)⁻¹.map ι * (S v).map ι = 1 := fun v => by
    rw [← Matrix.map_mul, nonsing_inv_mul _ (hdet v), Matrix.map_one _ (map_zero ι) (map_one ι)]
  have hD : ∀ v, D v * D v = D v := fun v => by
    simp only [D, diagonal_mul_diagonal, (hQ _).1.isIdempotentElem.eq]
  have hsD : ∀ v, star (D v) = D v := fun v => by
    simp only [D, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext i
    exact (hQ _).1.isSelfAdjoint.star_eq
  have hEE : ∀ v, E v * E v = E v := fun v => by
    calc E v * E v = (S v).map ι * D v * ((S v)⁻¹.map ι * (S v).map ι) * D v * (S v)⁻¹.map ι := by
          simp only [E, mul_assoc]
      _ = (S v).map ι * (D v * D v) * (S v)⁻¹.map ι := by
          rw [hinv v, mul_one]
          simp only [mul_assoc]
      _ = E v := by rw [hD v]
  have hstar : ∀ v, star ((S v).map ι) = ((S v)ᴴ).map ι := fun v => by
    rw [star_eq_conjTranspose, conjTranspose_map _ (fun z => algebraMap_star_comm z)]
  have hzero : ∀ v w, ¬ G.rel v w → star (E v) * E w = 0 := fun v w hvw => by
    have hmid : D v * ((S v)ᴴ * S w).map ι * D w = 0 := by
      refine diagonal_mul_map_mul_diagonal_eq_zero _ _ _ fun i j => ?_
      by_cases hyz : H.rel (y v i) (y w j)
      · left
        have := (horth v w _ _ hvw hyz).inner_eq (hmem v i) (hmem w j)
        rw [EuclideanSpace.inner_eq_star_dotProduct] at this
        rw [← this, Matrix.mul_apply, dotProduct]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [S, mul_comm]
      · exact Or.inr (hH _ _ hyz)
    calc star (E v) * E w
        = star ((S v)⁻¹.map ι) * (D v * (star ((S v).map ι) * (S w).map ι) * D w) *
            (S w)⁻¹.map ι := by
          simp only [E, star_mul, hsD, mul_assoc]
      _ = 0 := by
          rw [hstar, ← Matrix.map_mul, hmid, mul_zero, zero_mul]
  let φ := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin m) (A := A)
  have he : ∀ v, IsIdempotentElem (φ (E v)) := fun v => IsIdempotentElem.map (hEE v) φ
  choose p hp hpe hep using fun v => exists_isStarProjection_of_isIdempotentElem (he v)
  refine ⟨hc, CStarMatrix (Fin m) (Fin m) A, inferInstance, matrixTracialState τ m hm, p,
    fun v => ⟨hp v, ?_⟩, fun v w hvw => ?_⟩
  · have h1 : (matrixTracialState τ m hm).toLinearMap (p v) =
        (matrixTracialState τ m hm).toLinearMap (φ (E v)) := by
      rw [← hep v, (matrixTracialState τ m hm).map_mul_comm, hpe v]
    have h2 : (matrixTracialState τ m hm).toLinearMap (φ (E v)) =
        (matrixTracialState τ m hm).toLinearMap (φ (D v)) := by
      have : E v = (S v).map ι * (D v * (S v)⁻¹.map ι) := by simp only [E, mul_assoc]
      rw [this, map_mul, (matrixTracialState τ m hm).map_mul_comm, ← map_mul, mul_assoc,
        hinv v, mul_one]
    rw [h1, h2, matrixTracialState_apply]
    have hdiag : ∀ i, (φ (D v)) i i = Q (y v i) := fun i => by
      change (D v) i i = Q (y v i)
      simp [D]
    simp only [hdiag, (hQ _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp
  · have hpv : p v = p v * star (φ (E v)) := by
      conv_lhs => rw [← (hp v).isSelfAdjoint.star_eq, ← hep v, star_mul,
        (hp v).isSelfAdjoint.star_eq]
    rw [hpv, ← hep w]
    calc p v * star (φ (E v)) * (φ (E w) * p w) =
        p v * φ (star (E v) * E w) * p w := by
          rw [map_mul φ (star (E v)) (E w), map_star]
          simp only [mul_assoc]
      _ = 0 := by rw [hzero v w hvw, map_zero, mul_zero, zero_mul]

theorem complementTracialRank_le_of_subspaceCohomomorphism {G H : Graph}
    (h : SubspaceCohomomorphism G H) :
    complementTracialRank G ≤ complementTracialRank H :=
  csInf_le_csInf (tracialValues_bddBelow G) (tracialValues_nonempty H) (tracialValues_subset h)

theorem complementTracialRankMonotone : ComplementTracialRankMonotone :=
  fun _ _ h => complementTracialRank_le_of_subspaceCohomomorphism h

end B0189

end
