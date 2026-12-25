module

public import B0111.LocalFactor
public import B0111.MatrixEuler
public import B0072.Basic
public import SelbergOrthogonality.OffLine.Final
public import SelbergOrthogonality.FixedPoint.Assemble

@[expose] public section

noncomputable section

namespace B0111

open Complex Filter Topology Polynomial
open scoped ComplexConjugate

theorem matrixEulerCoeff_diagonal {d : ℕ} (α : ℕ → Fin d → ℂ) :
    matrixEulerCoeff (fun p => Matrix.diagonal (α p)) =
      Selberg.eulerCoeff fun p => Selberg.unitFactor (α p) := by
  have h : ∀ p, (((Matrix.diagonal (α p)).charpolyRev : PowerSeries ℂ))⁻¹ =
      Selberg.unitFactor (α p) := fun p => by
    rw [coe_charpolyRev_eq_prod (Matrix.charpoly_diagonal (α p)), Selberg.unitFactor]
  show Selberg.eulerCoeff (fun p => (((Matrix.diagonal (α p)).charpolyRev : PowerSeries ℂ))⁻¹) =
    _
  simp only [h]

theorem summable_of_sumAsymp {a : ArithmeticFunction ℂ}
    (h : Selberg.SumAsymp a a 0 Selberg.loglog) :
    Summable (fun p : Nat.Primes => ‖a p‖ ^ 2 / (p : ℝ)) := by
  obtain ⟨C, hC⟩ := h
  have hcorr : ∀ x : ℝ, Selberg.corr a a x =
      ((∑ p ∈ Selberg.primesTo x, ‖a p‖ ^ 2 / (p : ℝ) : ℝ) : ℂ) := fun x => by
    rw [Selberg.corr, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  refine summable_of_sum_le (c := C) (fun p => by positivity) fun u => ?_
  obtain ⟨x, hx1, hx2⟩ := ((eventually_ge_atTop
    ((u.sup fun p : Nat.Primes => (p : ℕ) : ℕ) : ℝ)).and hC).exists
  rw [zero_mul, sub_zero, hcorr, Complex.norm_real, Real.norm_of_nonneg
    (Finset.sum_nonneg fun p _ => by positivity)] at hx2
  refine le_trans ?_ hx2
  let e : Nat.Primes ↪ ℕ := ⟨fun p => (p : ℕ), Nat.Primes.coe_nat_injective⟩
  have himage : ∑ p ∈ u, ‖a p‖ ^ 2 / ((p : ℕ) : ℝ) = ∑ n ∈ u.map e, ‖a n‖ ^ 2 / (n : ℝ) := by
    rw [Finset.sum_map]
    rfl
  rw [himage]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
  intro n hn
  obtain ⟨p, hp, hpn⟩ := Finset.mem_map.mp hn
  subst hpn
  show (p : ℕ) ∈ Selberg.primesTo x
  have hle : (p : ℕ) ≤ u.sup fun p : Nat.Primes => (p : ℕ) :=
    Finset.le_sup (f := fun p : Nat.Primes => (p : ℕ)) hp
  rw [Selberg.primesTo, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨p.prop.one_lt.le, Nat.le_floor ?_⟩, p.prop⟩
  exact (Nat.cast_le.mpr hle).trans hx1

theorem tau_five : Selberg.tau 5 = 1 / 2000 := by
  rw [Selberg.tau]
  norm_num

theorem exists_diagonal_unitary_with_zeros_off_line :
    ∃ M : ℕ → Matrix (Fin 5) (Fin 5) ℂ,
      (∀ p : ℕ, p.Prime → M p ∈ Matrix.unitaryGroup (Fin 5) ℂ ∧
        ∃ α : Fin 5 → ℂ, Function.Injective α ∧ M p = Matrix.diagonal α) ∧
      B0072.IsPrimitive (matrixEulerCoeff M) ∧
      ∃ (G : B0072.GammaFactor) (g : ℂ → ℂ), G.degree = 5 ∧
        B0072.HasFunctionalEquation (matrixEulerCoeff M) G 0 g ∧
        Summable (fun p : Nat.Primes => ‖matrixEulerCoeff M p‖ ^ 2 / (p : ℝ)) ∧
        ∀ b : ℝ, b < 1 - 1 / 5 - 1 / 2000 →
          {ρ : ℂ | g ρ = 0 ∧ b < ρ.re ∧ ρ.re < 1}.Infinite := by
  have hM0 : (0 : Matrix (Fin 1) (Fin 1) ℂ) ∈ Selberg.rangeSet 5 1 := by
    apply subset_closedConvexHull
    exact ⟨0, fun j => by simp, by simp⟩
  obtain ⟨F, hreal, hfe, hextra⟩ := ((Selberg.density_of_main Selberg.main_signed).1 5 1
    le_rfl le_rfl 0 Matrix.isHermitian_zero).1 hM0
  obtain ⟨-, hprim, -, hunit, hasymp⟩ := hreal
  obtain ⟨α, hα, hαeq⟩ := hunit 0
  obtain ⟨A, hAdeg, hA⟩ := hfe
  obtain ⟨g, hg⟩ := hA 0
  obtain ⟨g', hg', hg's, -, hzeros, -⟩ := hextra 0
  set M : ℕ → Matrix (Fin 5) (Fin 5) ℂ := fun p => Matrix.diagonal (α p) with hMdef
  have hcoeff : matrixEulerCoeff M = F 0 := by
    rw [hαeq, hMdef, matrixEulerCoeff_diagonal]
  have hfe' : B0072.HasFunctionalEquation (matrixEulerCoeff M)
      (B0072.GammaFactor.ofArchimedean A) 0 g := by
    rw [hcoeff]
    exact B0072.hasFunctionalEquation_of_continuation hg
  have hgg : g = g' := by
    have h := B0072.eq_mul_pow_of_lSeriesHasSum (a := F 0) (m := 0) (n := 0)
      hg.entire hg' hg.series (fun s hs => by simpa using hg's s hs)
    funext z
    simpa using congrFun h z
  refine ⟨M, fun p hp => ⟨diagonal_mem_unitaryGroup (hα p hp).1, α p, (hα p hp).2, rfl⟩,
    ?_, B0072.GammaFactor.ofArchimedean A, g, ?_, hfe', ?_, fun b hb => ?_⟩
  · rw [hcoeff, B0072.isPrimitive_iff]
    exact hprim 0
  · change A.degree = 5
    rw [hAdeg]
    norm_num
  · rw [hcoeff]
    have h := hasymp 0 0
    simpa using summable_of_sumAsymp h
  · rw [hgg]
    refine hzeros b ?_
    rw [tau_five]
    push_cast
    linarith

end B0111
