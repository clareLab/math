module

public import B0181.Statements.Main
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

open B0178

namespace B0181

variable {m n k l : ℕ} {K : Type} [Field K]

namespace DifferencePolynomial

def rename (u : Fin m → Fin n) (v : Fin k → Fin l) :
    DifferencePolynomial m k → DifferencePolynomial n l
  | var i => var (u i)
  | const a => const a
  | add f g => add (rename u v f) (rename u v g)
  | mul f g => mul (rename u v f) (rename u v g)
  | neg f => neg (rename u v f)
  | apply j f => apply (v j) (rename u v f)

theorem eval_rename (u : Fin m → Fin n) (v : Fin k → Fin l)
    (σ : Fin l → K ≃+* K) (x : Fin n → K) (f : DifferencePolynomial m k) :
    (rename u v f).eval σ x = f.eval (σ ∘ v) (x ∘ u) := by
  induction f <;> simp_all [eval, rename]

def product : List (DifferencePolynomial m k) → DifferencePolynomial m k
  | [] => const 1
  | f :: fs => mul f (product fs)

theorem eval_product_ne_zero (σ : Fin k → K ≃+* K) (x : Fin m → K)
    (fs : List (DifferencePolynomial m k)) :
    (product fs).eval σ x ≠ 0 ↔ ∀ f ∈ fs, f.eval σ x ≠ 0 := by
  induction fs with
  | nil => simp [product, eval]
  | cons f fs ih =>
    rw [product, eval, mul_ne_zero_iff, ih, List.forall_mem_cons]

end DifferencePolynomial

namespace DifferenceSystem

open DifferencePolynomial

theorem mem_spectrum_mk {p : ℕ} (e d : List (DifferencePolynomial m k)) :
    p ∈ (DifferenceSystem.mk m k e d).spectrum ↔
      p.Prime ∧ ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p)
        (σ : Fin k → L ≃+* L) (x : Fin m → L),
        (∀ f ∈ e, f.eval σ x = 0) ∧ ∀ f ∈ d, f.eval σ x ≠ 0 := Iff.rfl

def inverseEquations (e d : List (DifferencePolynomial m k)) :
    List (DifferencePolynomial (m + 1) k) :=
  add (mul (var 0) (rename Fin.succ id (product d))) (const (-1)) ::
    e.map (rename Fin.succ id)

theorem eval_inverseEquations (e d : List (DifferencePolynomial m k))
    (σ : Fin k → K ≃+* K) (x : Fin (m + 1) → K) :
    (∀ f ∈ inverseEquations e d, f.eval σ x = 0) ↔
      x 0 * (product d).eval σ (x ∘ Fin.succ) = 1 ∧
        ∀ f ∈ e, f.eval σ (x ∘ Fin.succ) = 0 := by
  simp [inverseEquations, eval, eval_rename, ← sub_eq_add_neg, sub_eq_zero]

theorem spectrum_equations (e d : List (DifferencePolynomial m k)) :
    (DifferenceSystem.mk (m + 1) k (inverseEquations e d) []).spectrum =
      (DifferenceSystem.mk m k e d).spectrum := by
  ext p
  rw [mem_spectrum_mk, mem_spectrum_mk]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨L, _, _, _, σ, x, h, -⟩
    obtain ⟨h₁, he⟩ := (eval_inverseEquations e d σ x).mp h
    exact ⟨L, inferInstance, inferInstance, inferInstance, σ, x ∘ Fin.succ, he,
      (eval_product_ne_zero _ _ _).mp (right_ne_zero_of_mul_eq_one h₁)⟩
  · rintro ⟨L, _, _, _, σ, x, he, hd⟩
    let y := Fin.cons (α := fun _ : Fin (m + 1) => L) ((product d).eval σ x)⁻¹ x
    have hy : y ∘ Fin.succ = x := by ext i; simp [y]
    refine ⟨L, inferInstance, inferInstance, inferInstance, σ, y, ?_, by simp⟩
    rw [eval_inverseEquations, hy]
    exact ⟨inv_mul_cancel₀ ((eval_product_ne_zero _ _ _).mpr hd), he⟩

end DifferenceSystem

theorem IsExistentialSpectrum.exists_equations {s : Set ℕ} (h : IsExistentialSpectrum s) :
    ∃ (m k : ℕ) (e : List (DifferencePolynomial m k)),
      (DifferenceSystem.mk m k e []).spectrum = s := by
  obtain ⟨⟨m, k, e, d⟩, rfl⟩ := h
  exact ⟨_, _, _, DifferenceSystem.spectrum_equations e d⟩

end B0181
