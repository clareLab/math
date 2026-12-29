module

public import B0189.Haemers.PolynomialRank

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

open Polynomial

namespace PolynomialRank

variable {m n h r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Rows (ι : Type) (m n : ℕ) := ι → Fin m → Fin n → ℂ[X]

def pairing (U V : Rows ι m n) (v : ι) (i j : Fin m) : ℂ[X] := U v i ⬝ᵥ V v j

def eliminate (U : Rows ι m n) (v : ι) (a : Fin m) (q : ℂ[X]) (t : Fin m → ℂ[X]) :
    Rows ι m n := fun w i => q • U w i - (if w = v then t i else 0) • U w a

variable {U V : Rows ι m n} {v : ι} {a b : Fin m} {q : ℂ[X]} {t s : Fin m → ℂ[X]}

omit [Fintype ι] in
theorem eliminate_left {w : ι} {x : Fin n → ℂ[X]} {z : ℂ[X]}
    (hx : ∀ i, z ∣ U w i ⬝ᵥ x) (i : Fin m) : z ∣ eliminate U v a q t w i ⬝ᵥ x := by
  rw [eliminate, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  exact dvd_sub (dvd_mul_of_dvd_right (hx i) _) (dvd_mul_of_dvd_right (hx a) _)

omit [Fintype ι] in
theorem eliminate_right {w : ι} {x : Fin n → ℂ[X]} {z : ℂ[X]}
    (hx : ∀ i, z ∣ x ⬝ᵥ U w i) (i : Fin m) : z ∣ x ⬝ᵥ eliminate U v a q t w i := by
  rw [dotProduct_comm]
  exact eliminate_left (fun j => by rw [dotProduct_comm]; exact hx j) i

omit [Fintype ι] in
theorem eliminate_orthogonal {x : Fin n → ℂ[X]} {z : ℂ[X]}
    (hp : U v a ⬝ᵥ x = z * q) (ht : ∀ i, U v i ⬝ᵥ x = z * t i) (i : Fin m) :
    eliminate U v a q t v i ⬝ᵥ x = 0 := by
  rw [eliminate, ite_eq_left rfl, sub_dotProduct, smul_dotProduct, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, hp, ht]
  ring

theorem eliminate_decomposition {z : ℂ[X]} (hd : HasDecomposition h r (pairing U V))
    (hq : constantCoeff q ≠ 0) (hp : U v a ⬝ᵥ V v b = z * q)
    (ht : ∀ i, U v i ⬝ᵥ V v b = z * t i) (hs : ∀ j, U v a ⬝ᵥ V v j = z * s j) :
    HasDecomposition h (r + 1) (pairing (eliminate U v a q t) (eliminate V v b q s)) := by
  refine hd.step (q * q) (by rw [map_mul]; exact mul_ne_zero hq hq)
    (fun i => q * t i) (fun j => z * s j) ?_
  intro i j
  let D := pairing (eliminate U v a q t) (eliminate V v b q s)
  let f := fun w => if w = v then q * t i * (z * s j) else 0
  have he (w : ι) : D w i j + f w = q * q * pairing U V w i j := by
    by_cases hw : w = v
    · subst w
      simp only [D, f, pairing, eliminate, ↓reduceIte, sub_dotProduct, smul_dotProduct,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hp, ht, hs]
      ring
    · simp only [D, f, pairing, eliminate, ite_eq_right hw, zero_smul, sub_zero, add_zero,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
  have he' := Finset.sum_congr (s₁ := Finset.univ) rfl (fun w _ => he w)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at he'
  simpa only [f, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using he'

end PolynomialRank

end B0189

end
