module

public import B0189.Haemers.AuxiliaryGraph
public import B0189.Haemers.Pivots

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

open Polynomial PolynomialRank

variable {G : Graph} {m n h : ℕ}

theorem PolynomialRank.OrthogonalFamily.normalize (F : OrthogonalFamily G m n h m) :
    ∃ A : Fin m → Fin n → ℂ[X], ∀ a b, G.rel (F.p a) (F.p b) →
      ∃ q : ℂ[X], ∑ j, A a j * F.B b j = X ^ h * q ∧
        q.coeff 0 = if a = b then 1 else 0 := by
  choose d hd q hq h0 using F.diagonal
  let c := fun i => Polynomial.C (constantCoeff (q i))⁻¹
  let t := fun i => X ^ (h - d i) * c i
  refine ⟨fun i => t i • F.A i, fun a b hab => ?_⟩
  change ∃ p : ℂ[X], (t a • F.A a) ⬝ᵥ F.B b = X ^ h * p ∧
    p.coeff 0 = if a = b then 1 else 0
  rw [smul_dotProduct, smul_eq_mul]
  by_cases he : a = b
  · subst b
    refine ⟨c a * q a, ?_, ?_⟩
    · rw [hq, show t a = X ^ (h - d a) * c a from rfl, mul_mul_mul_comm,
        ← pow_add, Nat.sub_add_cancel (hd a)]
    · rw [ite_eq_left rfl]
      change constantCoeff (c a * q a) = 1
      rw [map_mul]
      have he : constantCoeff (c a) = (constantCoeff (q a))⁻¹ := Polynomial.coeff_C_zero
      rw [he, inv_mul_cancel₀ (h0 a)]
  · obtain ⟨u, hu⟩ := F.offDiagonal a b he hab
    refine ⟨X * (t a * u), ?_, ?_⟩
    · rw [hu, pow_succ]
      ring
    · rw [ite_eq_right he, Polynomial.coeff_X_mul_zero]

theorem exists_orthogonalFamily (hd : IsFittingPencilDegeneration G n m h) :
    Nonempty (OrthogonalFamily G m n h m) := by
  obtain ⟨U, V, W, hw, hs, he⟩ := hd
  have hD : HasDecomposition h 0 (pairing U V) := by
    refine ⟨Fin.elim0, Fin.elim0, W, 1, one_ne_zero, hw, fun i j => ?_⟩
    simp only [Finset.sum_of_isEmpty, add_zero]
    exact hs i j
  exact OrthogonalFamily.complete (G := G)
    ⟨U, V, Fin.elim0, Fin.elim0, Fin.elim0, hD, he, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

theorem auxiliaryGraph_of_degeneration (hd : IsFittingPencilDegeneration G n m h) (k : ℕ) :
    ∃ C : Graph, C.n = m ^ k ∧ haemersBound C ≤ (h * (k : ℝ) + 1) * (n : ℝ) ^ k ∧
      ClassicalCohomomorphism (edgeless (m ^ k)) (strongProduct (strongPower G k) C) ∧
      ∀ (H : Graph) (d : ℕ), MaximallyEntangledInDimension d G H →
        MaximallyEntangledInDimension (d ^ k) (edgeless (m ^ k))
          (strongProduct (strongPower H k) C) := by
  obtain ⟨F⟩ := exists_orthogonalFamily hd
  obtain ⟨A, hA⟩ := OrthogonalFamily.normalize F
  obtain ⟨C, hc, hh, hf⟩ := exists_auxiliaryGraph (G := G) F.p A F.B hA k
  refine ⟨C, hc, hh, hf, fun H d hGH => ?_⟩
  have hi := maximallyEntangledInDimension_of_classical one_pos
    (show ClassicalCohomomorphism C C from ⟨id, fun _ _ => id⟩)
  simpa only [mul_one] using ((hGH.power k).tensor hi).comp_classical hf

end B0189

end
