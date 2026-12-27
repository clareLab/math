module

public import B0077.Entropy.Monotonicity
public import B0077.States.Complement
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace B0077

open Matrix Finset Filter Topology
open scoped Kronecker ComplexOrder

section PartialTrace

variable {κ γ δ : Type*} [Fintype γ]

theorem partialTrace_add (ρ σ : Matrix (κ × γ) (κ × γ) ℂ) :
    partialTrace (ρ + σ) = partialTrace ρ + partialTrace σ := by
  ext i j
  simp [partialTrace, Finset.sum_add_distrib]

theorem partialTrace_smul (c : ℝ) (ρ : Matrix (κ × γ) (κ × γ) ℂ) :
    partialTrace (c • ρ) = c • partialTrace ρ := by
  ext i j
  simp [partialTrace, Finset.smul_sum]

theorem partialTrace_one [DecidableEq κ] [DecidableEq γ] :
    partialTrace (1 : Matrix (κ × γ) (κ × γ) ℂ) = (Fintype.card γ : ℝ) • 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [partialTrace]
  · simp [partialTrace, h]

def reshape (N : Matrix (κ × γ) δ ℂ) : Matrix κ (γ × δ) ℂ :=
  Matrix.of fun i p => N (i, p.1) p.2

theorem partialTrace_mul_conjTranspose [Fintype δ] (N : Matrix (κ × γ) δ ℂ) :
    partialTrace (N * Nᴴ) = reshape N * (reshape N)ᴴ := by
  ext i j
  simp [partialTrace, reshape, Matrix.mul_apply, Fintype.sum_prod_type]

end PartialTrace

section Ampliation

variable {P Q R : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype R]
  [DecidableEq R]

def ampliationMap (e : P ≃ Q × R) (L : Matrix Q Q ℂ) : Matrix P P ℂ :=
  (L ⊗ₖ (1 : Matrix R R ℂ)).submatrix e e

def ampliation (e : P ≃ Q × R) : Matrix Q Q ℂ →ₐ[ℝ] Matrix P P ℂ where
  toFun := ampliationMap e
  map_one' := by rw [ampliationMap, one_kronecker_one, submatrix_one_equiv]
  map_mul' L L' := by
    rw [ampliationMap, ampliationMap, ampliationMap, submatrix_mul_equiv, ← mul_kronecker_mul,
      Matrix.one_mul]
  map_zero' := by
    rw [ampliationMap]
    simp
  map_add' L L' := by
    rw [ampliationMap, ampliationMap, ampliationMap, add_kronecker, submatrix_add, Pi.add_apply,
      Pi.add_apply]
  commutes' r := by
    rw [ampliationMap, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_kronecker, one_kronecker_one, submatrix_smul, Pi.smul_apply, Pi.smul_apply,
      submatrix_one_equiv]

theorem ampliation_apply (e : P ≃ Q × R) (L : Matrix Q Q ℂ) :
    ampliation e L = (L ⊗ₖ (1 : Matrix R R ℂ)).submatrix e e := rfl

theorem posDef_ampliation (e : P ≃ Q × R) {L : Matrix Q Q ℂ} (hL : L.PosDef) :
    (ampliation e L).PosDef := by
  rw [ampliation_apply]
  exact (hL.kronecker PosDef.one).submatrix e.injective

omit [DecidableEq P] [DecidableEq Q] in
theorem trace_mul_submatrix_equiv (e : P ≃ Q) (X : Matrix P P ℂ) (N : Matrix Q Q ℂ) :
    (X * N.submatrix e e).trace = (X.submatrix e.symm e.symm * N).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, submatrix_apply]
  refine Fintype.sum_equiv e _ _ fun p => ?_
  refine Fintype.sum_equiv e _ _ fun p' => ?_
  simp

theorem trace_mul_ampliation (e : P ≃ Q × R) (X : Matrix P P ℂ) (L : Matrix Q Q ℂ) :
    (X * ampliation e L).trace = (partialTrace (X.submatrix e.symm e.symm) * L).trace := by
  rw [ampliation_apply, trace_mul_submatrix_equiv, trace_mul_kronecker_one]

end Ampliation

section Regularisation

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem relativeEntropy_eq {X Y : Matrix n n ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    relativeEntropy hX hY =
      -∑ j, Real.negMulLog (hX.eigenvalues j) - (X * hY.cfc Real.log).trace.re := by
  have h := trace_cfc_mul_cfc hX hY (fun x => x) Real.log
  rw [cfc_id_eq] at h
  rw [h, Complex.re_sum, relativeEntropy]
  have h1 : ∀ j, ∑ l, eigenOverlap hX hY j l * hX.eigenvalues j * Real.log (hX.eigenvalues j) =
      -Real.negMulLog (hX.eigenvalues j) := by
    intro j
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_eigenOverlap_right, one_mul, Real.negMulLog,
      neg_mul, neg_neg]
  simp only [Complex.re_sum, Complex.ofReal_re, mul_sub, Finset.sum_sub_distrib, h1,
    Finset.sum_neg_distrib]

omit [Fintype n] in
theorem isHermitian_smul_one (t : ℝ) : (t • (1 : Matrix n n ℂ)).IsHermitian := by
  simp [IsHermitian, conjTranspose_smul]

omit [Fintype n] in
theorem smul_one_eq_diagonal (t : ℝ) :
    t • (1 : Matrix n n ℂ) = diagonal fun _ => (t : ℂ) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

omit [Fintype n] in
theorem posDef_smul_one {t : ℝ} (ht : 0 < t) : (t • (1 : Matrix n n ℂ)).PosDef := by
  rw [smul_one_eq_diagonal, posDef_diagonal_iff]
  exact fun _ => Complex.zero_lt_real.mpr ht

theorem cfc_add_smul_one {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ)
    (hB : (A + t • (1 : Matrix n n ℂ)).IsHermitian) (f : ℝ → ℝ) :
    hB.cfc f = hA.cfc (fun x => f (x + t)) := by
  obtain ⟨p, hp⟩ := exists_polynomial_eval_eq
    (Finset.univ.image hB.eigenvalues ∪ Finset.univ.image (fun k => hA.eigenvalues k + t)) f
  rw [cfc_eq_aeval _ hB (fun k => by simp) hp]
  rw [cfc_eq_aeval (Finset.univ.image hA.eigenvalues) hA (fun k => by simp)
    (p := p.comp (Polynomial.X + Polynomial.C t)) (fun x hx => ?_)]
  · rw [Polynomial.aeval_comp]
    simp [Algebra.algebraMap_eq_smul_one]
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Polynomial.eval_comp]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact hp _ (by simp)

theorem sum_eigenvalues_add_smul_one {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ)
    (hB : (A + t • (1 : Matrix n n ℂ)).IsHermitian) (f : ℝ → ℝ) :
    ∑ k, f (hB.eigenvalues k) = ∑ k, f (hA.eigenvalues k + t) := by
  rw [sum_eigenvalues_eq_re_trace, cfc_add_smul_one hA t hB, ← sum_eigenvalues_eq_re_trace]

theorem vonNeumannEntropy_add_smul_one {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ) :
    vonNeumannEntropy (A + t • (1 : Matrix n n ℂ)) =
      ∑ k, Real.negMulLog (hA.eigenvalues k + t) / Real.log 2 := by
  have hB := hA.add (isHermitian_smul_one (n := n) t)
  rw [vonNeumannEntropy_eq hB]
  exact sum_eigenvalues_add_smul_one hA t hB (fun x => Real.negMulLog x / Real.log 2)

theorem tendsto_vonNeumannEntropy_add_smul_one {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    Tendsto (fun ε : ℝ => vonNeumannEntropy (A + (c * ε) • (1 : Matrix n n ℂ))) (𝓝 0)
      (𝓝 (vonNeumannEntropy A)) := by
  have hcont : Continuous fun ε : ℝ =>
      ∑ k, Real.negMulLog (hA.eigenvalues k + c * ε) / Real.log 2 := by
    fun_prop
  have h := hcont.tendsto 0
  simp only [mul_zero, add_zero] at h
  rw [vonNeumannEntropy_eq hA]
  exact h.congr fun ε => (vonNeumannEntropy_add_smul_one hA (c * ε)).symm

end Regularisation

section Strong

variable {α β γ δ : Type*}

def partialTraceLeft [Fintype α] (ρ : Matrix ((α × β) × γ) ((α × β) × γ) ℂ) :
    Matrix (β × γ) (β × γ) ℂ :=
  fun p p' => ∑ a, ρ ((a, p.1), p.2) ((a, p'.1), p'.2)

def leftEquiv : (α × β) × γ ≃ (β × γ) × α :=
  (Equiv.prodAssoc α β γ).trans (Equiv.prodComm α (β × γ))

theorem partialTraceLeft_eq [Fintype α] (ρ : Matrix ((α × β) × γ) ((α × β) × γ) ℂ) :
    partialTraceLeft ρ = partialTrace (ρ.submatrix leftEquiv.symm leftEquiv.symm) := by
  ext p p'
  rfl

theorem partialTraceLeft_add [Fintype α] (ρ σ : Matrix ((α × β) × γ) ((α × β) × γ) ℂ) :
    partialTraceLeft (ρ + σ) = partialTraceLeft ρ + partialTraceLeft σ := by
  ext p p'
  simp [partialTraceLeft, Finset.sum_add_distrib]

theorem partialTraceLeft_smul_one [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (t : ℝ) : partialTraceLeft (t • (1 : Matrix ((α × β) × γ) ((α × β) × γ) ℂ)) =
      (Fintype.card α * t) • 1 := by
  rw [partialTraceLeft_eq, submatrix_smul, Pi.smul_apply, Pi.smul_apply, submatrix_one_equiv,
    partialTrace_smul, partialTrace_one, smul_smul, mul_comm]

theorem partialTrace_smul_one [Fintype γ] [DecidableEq α] [DecidableEq γ] (t : ℝ) :
    partialTrace (t • (1 : Matrix (α × γ) (α × γ) ℂ)) = (Fintype.card γ * t) • 1 := by
  rw [partialTrace_smul, partialTrace_one, smul_smul, mul_comm]

theorem partialTraceLeft_mul_conjTranspose [Fintype α] [Fintype δ]
    (N : Matrix ((α × β) × γ) δ ℂ) : partialTraceLeft (N * Nᴴ) =
      (Matrix.of fun (p : β × γ) (q : α × δ) => N ((q.1, p.1), p.2) q.2) *
        (Matrix.of fun (p : β × γ) (q : α × δ) => N ((q.1, p.1), p.2) q.2)ᴴ := by
  ext p p'
  simp [partialTraceLeft, Matrix.mul_apply, Fintype.sum_prod_type]

theorem partialTrace_ampliation [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (Z : Matrix (β × γ) (β × γ) ℂ) :
    partialTrace (ampliation (leftEquiv (α := α)) Z) =
      ampliation (Equiv.prodComm α β) (partialTrace Z) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  show ∑ c, Z (b, c) (b', c) * (1 : Matrix α α ℂ) a a' =
    (∑ c, Z (b, c) (b', c)) * (1 : Matrix α α ℂ) a a'
  exact (Finset.sum_mul _ _ _).symm

theorem partialTrace_submatrix_partialTrace [Fintype α] [Fintype γ]
    (ρ : Matrix ((α × β) × γ) ((α × β) × γ) ℂ) :
    partialTrace ((partialTrace ρ).submatrix (Equiv.prodComm α β).symm
      (Equiv.prodComm α β).symm) = partialTrace (partialTraceLeft ρ) := by
  ext b b'
  simp only [partialTrace, partialTraceLeft, submatrix_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.swap_prod_mk]
  exact Finset.sum_comm

theorem relativeEntropy_ampliation {P Q R : Type*} [Fintype P] [DecidableEq P] [Fintype Q]
    [DecidableEq Q] [Fintype R] [DecidableEq R] (e : P ≃ Q × R) {X : Matrix P P ℂ}
    {Z : Matrix Q Q ℂ} (hX : X.IsHermitian) (hZ : Z.IsHermitian) {Y : Matrix P P ℂ}
    (hY : Y.IsHermitian)
    (hYZ : Y = ampliation e Z) (hXZ : partialTrace (X.submatrix e.symm e.symm) = Z) :
    relativeEntropy hX hY = Real.log 2 * (vonNeumannEntropy Z - vonNeumannEntropy X) := by
  subst hYZ
  rw [relativeEntropy_eq, IsHermitian.cfc_map_algHom (ampliation e) hZ hY, trace_mul_ampliation,
    hXZ]
  have e1 : Z * hZ.cfc Real.log = hZ.cfc (fun x => x * Real.log x) := by
    have h := cfc_mul_cfc hZ (fun x => x) Real.log
    rw [cfc_id_eq] at h
    exact h
  have e2 : (Z * hZ.cfc Real.log).trace.re = -∑ k, Real.negMulLog (hZ.eigenvalues k) := by
    rw [e1, IsHermitian.trace_cfc, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_re, Real.negMulLog, neg_mul, neg_neg]
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [e2, vonNeumannEntropy_eq hZ, vonNeumannEntropy_eq hX, ← Finset.sum_div, ← Finset.sum_div]
  field_simp
  ring

theorem strongSubadditivity [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] [Fintype δ] [Nonempty α] [Nonempty γ] (N : Matrix ((α × β) × γ) δ ℂ) :
    vonNeumannEntropy (N * Nᴴ) + vonNeumannEntropy (partialTrace (partialTraceLeft (N * Nᴴ))) ≤
      vonNeumannEntropy (partialTrace (N * Nᴴ)) +
        vonNeumannEntropy (partialTraceLeft (N * Nᴴ)) := by
  set ρ := N * Nᴴ with hρdef
  have hρ : ρ.PosSemidef := posSemidef_self_mul_conjTranspose N
  have hAB : (partialTrace ρ).PosSemidef := by
    rw [hρdef, partialTrace_mul_conjTranspose]
    exact posSemidef_self_mul_conjTranspose _
  have hBC : (partialTraceLeft ρ).PosSemidef := by
    rw [hρdef, partialTraceLeft_mul_conjTranspose]
    exact posSemidef_self_mul_conjTranspose _
  have hB : (partialTrace (partialTraceLeft ρ)).PosSemidef := by
    rw [hρdef, partialTraceLeft_mul_conjTranspose, partialTrace_mul_conjTranspose]
    exact posSemidef_self_mul_conjTranspose _
  have cα : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have cγ : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.mpr Fintype.card_pos
  have key : ∀ ε : ℝ, 0 < ε →
      vonNeumannEntropy (ρ + (1 * ε) • 1) + vonNeumannEntropy (partialTrace (partialTraceLeft ρ) +
        ((Fintype.card γ : ℝ) * Fintype.card α * ε) • 1) ≤
      vonNeumannEntropy (partialTrace ρ + ((Fintype.card γ : ℝ) * ε) • 1) +
        vonNeumannEntropy (partialTraceLeft ρ + ((Fintype.card α : ℝ) * ε) • 1) := by
    intro ε hε
    rw [one_mul]
    set X := ρ + ε • (1 : Matrix ((α × β) × γ) ((α × β) × γ) ℂ) with hXdef
    have hX : X.PosDef := PosDef.posSemidef_add hρ (posDef_smul_one hε)
    have hpt : partialTrace X = partialTrace ρ + ((Fintype.card γ : ℝ) * ε) • 1 := by
      rw [hXdef, partialTrace_add, partialTrace_smul_one]
    have hptl : partialTraceLeft X = partialTraceLeft ρ + ((Fintype.card α : ℝ) * ε) • 1 := by
      rw [hXdef, partialTraceLeft_add, partialTraceLeft_smul_one]
    have hptb : partialTrace (partialTraceLeft X) = partialTrace (partialTraceLeft ρ) +
        ((Fintype.card γ : ℝ) * Fintype.card α * ε) • 1 := by
      rw [hptl, partialTrace_add, partialTrace_smul_one, mul_assoc]
    have hXAB : (partialTrace X).PosDef := by
      rw [hpt]
      exact PosDef.posSemidef_add hAB (posDef_smul_one (mul_pos cγ hε))
    have hXBC : (partialTraceLeft X).PosDef := by
      rw [hptl]
      exact PosDef.posSemidef_add hBC (posDef_smul_one (mul_pos cα hε))
    have hXB : (partialTrace (partialTraceLeft X)).PosDef := by
      rw [hptb]
      exact PosDef.posSemidef_add hB (posDef_smul_one (mul_pos (mul_pos cγ cα) hε))
    set σ := ampliation (leftEquiv (α := α) (β := β) (γ := γ)) (partialTraceLeft X) with hσdef
    have hσ : σ.PosDef := posDef_ampliation _ hXBC
    have hσ' : (partialTrace σ).PosDef := by
      rw [hσdef, partialTrace_ampliation]
      exact posDef_ampliation _ hXB
    have h := relativeEntropy_partialTrace_le hX hσ hXAB hσ'
    rw [relativeEntropy_ampliation (Equiv.prodComm α β) hXAB.1 hXB.1 hσ'.1
        (partialTrace_ampliation _) (partialTrace_submatrix_partialTrace X),
      relativeEntropy_ampliation leftEquiv hX.1 hXBC.1 hσ.1 rfl (partialTraceLeft_eq X).symm]
      at h
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h' := le_of_mul_le_mul_left h hl
    rw [hptb, hpt, hptl] at h'
    linarith
  have t1 := tendsto_vonNeumannEntropy_add_smul_one hρ.1 1
  have t2 := tendsto_vonNeumannEntropy_add_smul_one hB.1 ((Fintype.card γ : ℝ) * Fintype.card α)
  have t3 := tendsto_vonNeumannEntropy_add_smul_one hAB.1 (Fintype.card γ : ℝ)
  have t4 := tendsto_vonNeumannEntropy_add_smul_one hBC.1 (Fintype.card α : ℝ)
  exact le_of_tendsto_of_tendsto
    ((t1.add t2).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    ((t3.add t4).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

end Strong

end B0077
