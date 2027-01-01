module

public import B0204.Commutant
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

namespace B0204

open B0198.Arithmetic B0198.Twists NumberField

theorem trace_mul_self_pos {D : Type} [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    (hD : IsTotallyRealField D) {u : D} (hu : u ≠ 0) :
    0 < LinearMap.trace ℚ D (LinearMap.mulLeft ℚ (u * u)) := by
  let _ : Field D := { ‹DivisionRing D› with mul_comm := hD.1 }
  have h := trace_eq_sum_embeddings (K := ℚ) (L := D) (E := ℂ) (x := u * u)
  have hreal : ∀ σ : D →ₐ[ℚ] ℂ, σ u = ((σ u).re : ℂ) := fun σ =>
    Complex.ext (by simp) (by simpa using hD.2 σ.toRingHom u)
  have hsum : ((LinearMap.trace ℚ D (LinearMap.mulLeft ℚ (u * u)) : ℝ) : ℂ) =
      ((∑ σ : D →ₐ[ℚ] ℂ, (σ u).re ^ 2 : ℝ) : ℂ) := by
    have e1 : ((LinearMap.trace ℚ D (LinearMap.mulLeft ℚ (u * u)) : ℝ) : ℂ) =
        algebraMap ℚ ℂ (Algebra.trace ℚ D (u * u)) := by
      rw [eq_ratCast]
      rfl
    rw [e1, h]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    conv_lhs => rw [map_mul, hreal σ]
    ring
  have hreal' := Complex.ofReal_injective hsum
  have hcard : 0 < Fintype.card (D →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card ℚ D ℂ]
    exact Module.finrank_pos
  obtain ⟨σ⟩ := Fintype.card_pos_iff.mp hcard
  have hσ : (σ u).re ≠ 0 := by
    intro h0
    have : σ u = 0 := by rw [hreal σ, h0, Complex.ofReal_zero]
    exact hu ((map_eq_zero_iff σ σ.injective).mp this)
  have hpos : (0 : ℝ) < ∑ σ : D →ₐ[ℚ] ℂ, (σ u).re ^ 2 :=
    Finset.sum_pos' (fun τ _ => sq_nonneg _)
      ⟨σ, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hσ))⟩
  rw [← hreal'] at hpos
  exact_mod_cast hpos

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L)

theorem rosati_eq_self (hP : Polarisation A) (hF : Faltings A) (hR : RosatiPositive A)
    (hT : IsTotallyRealField A.Endomorphisms) (x : A.Endomorphisms) : A.rosati x = x := by
  have := finiteDimensional_endomorphisms A hR
  by_contra hx
  have hu : A.rosati (x - A.rosati x) = -(x - A.rosati x) := by
    rw [rosati_sub A hP hF, rosati_rosati A hP hF, neg_sub]
  have hu0 : x - A.rosati x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have h1 := hR _ hu0
  rw [hu, mul_neg] at h1
  have h2 := trace_mul_self_pos hT hu0
  have e1 : LinearMap.mulLeft ℚ (-((x - A.rosati x) * (x - A.rosati x))) =
      -LinearMap.mulLeft ℚ ((x - A.rosati x) * (x - A.rosati x)) :=
    LinearMap.ext fun y => by simp [mul_assoc]
  rw [e1, map_neg] at h1
  linarith

theorem weil_endSpan (hP : Polarisation A) (h : ∀ u, A.rosati u = u)
    {f : Module.End ℚ_[2] (Space (2 * A.dimension))} (hf : f ∈ endSpan A)
    (x y : Space (2 * A.dimension)) : A.weil (f x) y = A.weil x (f y) := by
  induction hf using Submodule.span_induction generalizing x y with
  | mem f hf =>
    obtain ⟨u, rfl⟩ := hf
    rw [hP.2.2.2.2, h]
  | zero => simp
  | add f f' _ _ h1 h2 => simp only [LinearMap.add_apply, map_add, h1, h2]
  | smul c f _ h1 => simp only [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, h1]

end B0204
