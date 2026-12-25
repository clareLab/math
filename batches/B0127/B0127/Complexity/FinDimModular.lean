module

public import B0127.Complexity.FinDimReal
public import B0127.Complexity.Enumeration
public import B0127.RealAlgebra.AlgebraicPoint
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

namespace B0127

open B0060.Statements Polynomial
open scoped Matrix

theorem mapMatrix_smul {R S : Type*} [CommRing R] [CommRing S] {N : ℕ} (f : R →+* S) (a : R)
    (A : Matrix (Fin N) (Fin N) R) : f.mapMatrix (a • A) = f a • f.mapMatrix A := by
  ext i j
  simp [map_mul]

theorem mapMatrix_transpose {R S : Type*} [CommRing R] [CommRing S] {N : ℕ} (f : R →+* S)
    (A : Matrix (Fin N) (Fin N) R) : f.mapMatrix Aᵀ = (f.mapMatrix A)ᵀ := by
  ext i j
  rfl

namespace Statements.StructCode

variable (c : StructCode)

def genIndex (g : Gen) : ℕ := c.genCodes.findIdx fun g' => decide (g' = g)

theorem genIndex_lt {g : Gen} (hg : c.IsGenCode g) : c.genIndex g < c.genCodes.length :=
  List.findIdx_lt_length_of_exists ⟨g, (c.mem_genCodes).mpr hg, by simp⟩

theorem getElem_genIndex {g : Gen} (hg : c.IsGenCode g) :
    c.genCodes[c.genIndex g]'(c.genIndex_lt hg) = g := by
  have he := List.findIdx_getElem (w := c.genIndex_lt hg)
  rw [decide_eq_true_iff] at he
  exact he

theorem genIndex_eq {g : Gen} (hg : ¬ c.IsGenCode g) : c.genIndex g = c.genCodes.length :=
  List.findIdx_eq_length_of_false fun g' hg' => by
    rw [decide_eq_false_iff_not]
    rintro rfl
    exact hg ((c.mem_genCodes).mp hg')

theorem exists_modular {orac : Bool} {N : ℕ} {Z : Gen → Matrix (Fin N) (Fin N) ℝ} {g₀ g₀' : Gen}
    (hZ : ∀ g, (Z g)ᵀ = Z g) (hZ0 : ∀ g, ¬ c.IsGenCode g → Z g = 0)
    (hrel : ∀ d, c.ValidDesc orac d → signedEval Z (c.relPoly d) = 0) {r₀ c₀ : Fin N}
    (hC : signedEval Z (commPoly g₀ g₀') r₀ c₀ ≠ 0) :
    ∃ (m : ℚ[X]) (l r : ℚ) (P : Gen → Matrix (Fin N) (Fin N) ℚ[X]) (w : ℚ[X]),
      m.eval l * m.eval r < 0 ∧ (∀ g, ¬ c.IsGenCode g → P g = 0) ∧
      (∀ g, (AdjoinRoot.mk m).mapMatrix (P g)ᵀ = (AdjoinRoot.mk m).mapMatrix (P g)) ∧
      (∀ d, c.ValidDesc orac d →
        (AdjoinRoot.mk m).mapMatrix (signedEval P (c.relPoly d)) = 0) ∧
      AdjoinRoot.mk m (w * signedEval P (commPoly g₀ g₀') r₀ c₀) = 1 := by
  classical
  let L := c.genCodes.length
  let ι := Fin L × Fin N × Fin N ⊕ Unit
  let x : ι → ℝ := Sum.elim (fun q => Z (c.genCodes.get q.1) q.2.1 q.2.2)
    fun _ => (signedEval Z (commPoly g₀ g₀') r₀ c₀)⁻¹
  let G : Gen → Matrix (Fin N) (Fin N) (MvPolynomial ι ℚ) := fun g => Matrix.of fun i j =>
    if h : c.genIndex g < L then MvPolynomial.X (Sum.inl (⟨c.genIndex g, h⟩, i, j)) else 0
  let Φx : MvPolynomial ι ℚ →+* ℝ := (MvPolynomial.aeval x).toRingHom
  have hGx : ∀ g, Φx.mapMatrix (G g) = Z g := fun g => by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    by_cases hg : c.IsGenCode g
    · have h := c.genIndex_lt hg
      simp only [G, Matrix.of_apply]
      rw [dite_eq_left h]
      show MvPolynomial.aeval x (MvPolynomial.X _) = _
      rw [MvPolynomial.aeval_X]
      show Z (c.genCodes.get ⟨c.genIndex g, h⟩) i j = Z g i j
      rw [List.get_eq_getElem, c.getElem_genIndex hg]
    · have h : ¬ c.genIndex g < L := by
        rw [c.genIndex_eq hg]
        exact lt_irrefl _
      simp only [G, Matrix.of_apply]
      rw [dite_eq_right h, map_zero, hZ0 g hg]
      rfl
  obtain ⟨m, p, l, r, hlr, hdiv⟩ := exists_sign_change_specialization x
  let Φp : MvPolynomial ι ℚ →+* ℚ[X] := (MvPolynomial.aeval p).toRingHom
  have hkerM : ∀ A : Matrix (Fin N) (Fin N) (MvPolynomial ι ℚ), Φx.mapMatrix A = 0 →
      (AdjoinRoot.mk m).mapMatrix (Φp.mapMatrix A) = 0 := fun A hA => by
    ext i j
    have h1 := congrFun (congrFun hA i) j
    exact AdjoinRoot.mk_eq_zero.mpr (hdiv _ h1)
  refine ⟨m, l, r, fun g => Φp.mapMatrix (G g), p (Sum.inr ()), hlr, fun g hg => ?_,
    fun g => ?_, fun d hd => ?_, ?_⟩
  · have h : ¬ c.genIndex g < L := by
      rw [c.genIndex_eq hg]
      exact lt_irrefl _
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, G, Matrix.of_apply]
    rw [dite_eq_right h, map_zero]
    rfl
  · have h := hkerM (G g - (G g)ᵀ) (by rw [map_sub, mapMatrix_transpose, hGx, hZ, sub_self])
    rw [map_sub, map_sub, mapMatrix_transpose, mapMatrix_transpose, sub_eq_zero] at h
    exact h.symm
  · have h := hkerM (signedEval G (c.relPoly d)) (by
      rw [map_signedEval]
      simp only [hGx]
      exact hrel d hd)
    rw [map_signedEval] at h
    exact h
  · have h2 : (Φx.mapMatrix (signedEval G (commPoly g₀ g₀'))) r₀ c₀ =
        signedEval Z (commPoly g₀ g₀') r₀ c₀ := by
      rw [map_signedEval]
      simp only [hGx]
    have h1 : Φx (MvPolynomial.X (Sum.inr ()) * signedEval G (commPoly g₀ g₀') r₀ c₀ - 1) =
        0 := by
      rw [map_sub, map_mul, map_one]
      rw [show Φx (signedEval G (commPoly g₀ g₀') r₀ c₀) =
        signedEval Z (commPoly g₀ g₀') r₀ c₀ from h2]
      simp only [Φx, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, x,
        Sum.elim_inr]
      rw [inv_mul_cancel₀ hC, sub_self]
    have h3 := AdjoinRoot.mk_eq_zero.mpr (hdiv _ h1)
    change AdjoinRoot.mk m (Φp _) = 0 at h3
    have h4 : (Φp.mapMatrix (signedEval G (commPoly g₀ g₀'))) r₀ c₀ =
        signedEval (fun g => Φp.mapMatrix (G g)) (commPoly g₀ g₀') r₀ c₀ := by
      rw [map_signedEval]
    rw [map_sub, map_mul, map_one] at h3
    rw [show Φp (signedEval G (commPoly g₀ g₀') r₀ c₀) =
      signedEval (fun g => Φp.mapMatrix (G g)) (commPoly g₀ g₀') r₀ c₀ from h4] at h3
    simp only [Φp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h3
    rw [map_sub, map_one, sub_eq_zero] at h3
    exact h3

end Statements.StructCode

end B0127
