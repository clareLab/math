module

public import B0110.QubitEmbedding
public import B0110.HermitianCoordinates

@[expose] public section

namespace B0110

open Matrix B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section Algebra

variable {W : Type} [Fintype W] [DecidableEq W]

omit [DecidableEq W] in
theorem trace_commutator_mul (A B C : Matrix W W ℂ) :
    ((A * B - B * A) * C).trace = (B * (C * A - A * C)).trace := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub, Matrix.mul_assoc]
  rw [trace_mul_comm A (B * C), Matrix.mul_assoc]

omit [Fintype W] in
theorem smul_rearrange (x y z : ℂ) (P Q : Matrix W W ℂ) :
    x • (1 - P) + y • (P + Q) + z • (P - Q) = (x • (1 - P) + y • P + z • P) + (y - z) • Q := by
  simp only [smul_add, smul_sub, sub_smul]
  abel

theorem commute_combination {P V : Matrix W W ℂ} (h : Commute P V) (x y z : ℂ) :
    Commute (x • (1 - P) + y • P + z • P) V :=
  ((((Commute.one_left V).sub_left h).smul_left x).add_left (h.smul_left y)).add_left
    (h.smul_left z)

omit [DecidableEq W] in
theorem commutator_of_commute {U V P Q : Matrix W W ℂ} (c m : ℂ) (h1 : Commute U V)
    (h2 : Commute U Q) (h3 : Commute V P) :
    (V + m • Q) * (U + c • P) - (U + c • P) * (V + m • Q) = (c * m) • (Q * P - P * Q) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  rw [← h1.eq, ← h2.eq, h3.eq]
  simp only [smul_sub, smul_add, smul_smul, mul_comm m c]
  abel

theorem posDef_smul_one {c : ℝ} (hc : 0 < c) : ((c : ℂ) • (1 : Matrix W W ℂ)).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
  · unfold IsHermitian
    rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  · rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq]
    have h := sqNorm_pos hx
    refine Complex.lt_def.2 ⟨?_, ?_⟩
    · simp only [Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      positivity
    · simp

end Algebra

section CubeLog

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

theorem commute_kroneckerProduct {A B : (i : κ) → Matrix (Fin (d i)) (Fin (d i)) ℂ}
    (h : ∀ i, A i * B i = B i * A i) : Commute (kroneckerProduct A) (kroneckerProduct B) := by
  unfold Commute SemiconjBy
  rw [kroneckerProduct_mul, kroneckerProduct_mul]
  exact congrArg kroneckerProduct (funext h)

theorem tensorOne_matrixLog_of_cube (S : Finset κ)
    (A : (i : κ) → Matrix (Fin (d i)) (Fin (d i)) ℂ) (hA : ∀ i, i ∉ S → A i = 1)
    (hH : ∀ i, (A i).IsHermitian) (h3 : ∀ i, A i * A i * A i = A i)
    {ρ : Matrix (Idx d) (Idx d) ℂ} {a b : ℝ} (hb : b ≠ 0)
    (hρ : reducedMatrix S ρ = (a : ℂ) • 1 + (b : ℂ) • kroneckerProductIn S A) :
    tensorOne S (matrixLog (reducedMatrix S ρ)) =
      (Real.log a : ℂ) • (1 - kroneckerProduct fun i => A i * A i) +
      ((Real.log (a + b) : ℂ) / 2) •
        ((kroneckerProduct fun i => A i * A i) + kroneckerProduct A) +
      ((Real.log (a - b) : ℂ) / 2) •
        ((kroneckerProduct fun i => A i * A i) - kroneckerProduct A) := by
  have hM : (kroneckerProductIn S A).IsHermitian := isHermitian_kroneckerProductIn S hH
  have hM3 : kroneckerProductIn S A * kroneckerProductIn S A * kroneckerProductIn S A =
      kroneckerProductIn S A := by
    rw [kroneckerProductIn_mul, kroneckerProductIn_mul]
    exact congrArg (kroneckerProductIn S) (funext h3)
  have hMM : kroneckerProductIn S A * kroneckerProductIn S A =
      kroneckerProductIn S fun i => A i * A i := kroneckerProductIn_mul S A A
  have hAA : ∀ i, i ∉ S → A i * A i = 1 := fun i hi => by rw [hA i hi, Matrix.one_mul]
  rw [hρ, matrixLog, matrixFunction_add_smul_of_cube _ hM hM3 a b hb, hMM]
  simp only [tensorOne_add, tensorOne_sub, tensorOne_smul, tensorOne_one,
    tensorOne_kroneckerProductIn S _ hAA, tensorOne_kroneckerProductIn S A hA]

end CubeLog

section PauliSum

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

def pauliSum (hd : ∀ i, 2 ≤ d i) (α β γ : κ) : Matrix (Idx d) (Idx d) ℂ :=
  kroneckerProduct (localFamily hd α β γ (some pauliZ) (some pauliZ) none) +
    kroneckerProduct (localFamily hd α β γ (some pauliX) none (some pauliX)) +
    kroneckerProduct (localFamily hd α β γ (some pauliY) (some pauliZ) (some pauliX))

def pauliState (hd : ∀ i, 2 ≤ d i) (α β γ : κ) (s : ℝ) : Matrix (Idx d) (Idx d) ℂ :=
  (((Fintype.card (Idx d) : ℝ)⁻¹ : ℝ) : ℂ) • (1 + (s : ℂ) • pauliSum hd α β γ)

def outDim (d : κ → ℕ) (S : Finset κ) : ℝ := ∏ i : {i // i ∉ S}, (d i.1 : ℝ)

theorem outDim_pos (hd : ∀ i, 2 ≤ d i) (S : Finset κ) : 0 < outDim d S :=
  Finset.prod_pos fun i _ => Nat.cast_pos.2 (by have := hd i.1; omega)

theorem card_idx_pos (hd : ∀ i, 2 ≤ d i) : 0 < (Fintype.card (Idx d) : ℝ) :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨fun i => ⟨0, by have := hd i; omega⟩⟩)

omit [Fintype κ] in
theorem localFamily_apply_second (hd : ∀ i, 2 ≤ d i) {α β γ : κ} (hαβ : α ≠ β)
    (a b c : Option (Matrix (Fin 2) (Fin 2) ℂ)) :
    localFamily hd α β γ a b c β = siteMatrix (d β) (hd β) b := by
  simp [localFamily, Ne.symm hαβ]

omit [Fintype κ] in
theorem localFamily_apply_third (hd : ∀ i, 2 ≤ d i) {α β γ : κ} (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (a b c : Option (Matrix (Fin 2) (Fin 2) ℂ)) :
    localFamily hd α β γ a b c γ = siteMatrix (d γ) (hd γ) c := by
  simp [localFamily, Ne.symm hαγ, Ne.symm hβγ]

omit [Fintype κ] in
theorem isHermitian_localFamily (hd : ∀ i, 2 ≤ d i) (α β γ : κ)
    {a b c : Option (Matrix (Fin 2) (Fin 2) ℂ)} (ha : ∀ M, a = some M → M.IsHermitian)
    (hb : ∀ M, b = some M → M.IsHermitian) (hc : ∀ M, c = some M → M.IsHermitian) (i : κ) :
    (localFamily hd α β γ a b c i).IsHermitian := by
  refine isHermitian_siteMatrix _ _ fun M hM => ?_
  split_ifs at hM
  · exact ha M hM
  · exact hb M hM
  · exact hc M hM

theorem hermitian_some_pauliX : ∀ M, some pauliX = some M → M.IsHermitian := fun M h => by
  cases h
  exact isHermitian_pauliX

theorem hermitian_some_pauliY : ∀ M, some pauliY = some M → M.IsHermitian := fun M h => by
  cases h
  exact isHermitian_pauliY

theorem hermitian_some_pauliZ : ∀ M, some pauliZ = some M → M.IsHermitian := fun M h => by
  cases h
  exact isHermitian_pauliZ

theorem hermitian_none : ∀ M, (none : Option (Matrix (Fin 2) (Fin 2) ℂ)) = some M →
    M.IsHermitian := fun M h => by
  cases h

theorem isHermitian_pauliSum (hd : ∀ i, 2 ≤ d i) (α β γ : κ) :
    (pauliSum hd α β γ).IsHermitian :=
  ((isHermitian_kroneckerProduct_localFamily hd α β γ hermitian_some_pauliZ
    hermitian_some_pauliZ hermitian_none).add
    (isHermitian_kroneckerProduct_localFamily hd α β γ hermitian_some_pauliX hermitian_none
      hermitian_some_pauliX)).add
    (isHermitian_kroneckerProduct_localFamily hd α β γ hermitian_some_pauliY
      hermitian_some_pauliZ hermitian_some_pauliX)

theorem isHermitian_pauliState (hd : ∀ i, 2 ≤ d i) (α β γ : κ) (s : ℝ) :
    (pauliState hd α β γ s).IsHermitian := by
  unfold IsHermitian pauliState
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    (isHermitian_pauliSum hd α β γ).eq]
  simp

theorem trace_pauliSum (hd : ∀ i, 2 ≤ d i) {α β γ : κ} (hαβ : α ≠ β) (hαγ : α ≠ γ)
    (hβγ : β ≠ γ) : (pauliSum hd α β γ).trace = 0 := by
  simp [pauliSum, trace_add, trace_kroneckerProduct_localFamily hd hαβ hαγ hβγ, siteTrace,
    trace_pauliZ, trace_pauliX, trace_pauliY]

theorem trace_pauliState (hd : ∀ i, 2 ≤ d i) {α β γ : κ} (hαβ : α ≠ β) (hαγ : α ≠ γ)
    (hβγ : β ≠ γ) (s : ℝ) : (pauliState hd α β γ s).trace = 1 := by
  have hN := card_idx_pos hd
  unfold pauliState
  rw [trace_smul, trace_add, trace_one, trace_smul, trace_pauliSum hd hαβ hαγ hβγ, smul_zero,
    add_zero, smul_eq_mul]
  push_cast
  have hc : (Fintype.card (Idx d) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

theorem reducedMatrix_pauliState (hd : ∀ i, 2 ≤ d i) (α β γ : κ) (S : Finset κ)
    (A : (i : κ) → Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (hG : reducedMatrix S (pauliSum hd α β γ) =
      ((outDim d S : ℝ) : ℂ) • kroneckerProductIn S A) (s : ℝ) :
    reducedMatrix S (pauliState hd α β γ s) =
      (((Fintype.card (Idx d) : ℝ)⁻¹ * outDim d S : ℝ) : ℂ) • 1 +
        (((Fintype.card (Idx d) : ℝ)⁻¹ * s * outDim d S : ℝ) : ℂ) • kroneckerProductIn S A := by
  have hD : (∏ i : {i // i ∉ S}, (d i.1 : ℂ)) = ((outDim d S : ℝ) : ℂ) := by
    unfold outDim
    push_cast
    rfl
  unfold pauliState
  rw [reducedMatrix_smul, reducedMatrix_add, reducedMatrix_one, reducedMatrix_smul, hG, hD,
    smul_add, smul_smul, smul_smul, smul_smul]
  congr 2 <;> push_cast <;> ring

theorem reducedMatrix_pauliSum_left (hd : ∀ i, 2 ≤ d i) {X : Finset κ} {α β γ : κ}
    (hαX : α ∈ X) (hβX : β ∈ X) (hγX : γ ∉ X) :
    reducedMatrix X (pauliSum hd α β γ) = ((outDim d X : ℝ) : ℂ) •
      kroneckerProductIn X (localFamily hd α β γ (some pauliZ) (some pauliZ) none) := by
  have hαγ : α ≠ γ := fun h => hγX (h ▸ hαX)
  have hβγ : β ≠ γ := fun h => hγX (h ▸ hβX)
  have h1 : ∀ i, i ∉ X → localFamily hd α β γ (some pauliZ) (some pauliZ) none i = 1 :=
    fun i hi => localFamily_eq_one hd (fun h => hi (h ▸ hαX)) (fun h => absurd (h ▸ hβX) hi)
      fun _ => rfl
  have h2 : ∀ a b, (localFamily hd α β γ a b (some pauliX) γ).trace = 0 := fun a b => by
    rw [localFamily_apply_third hd hαγ hβγ, trace_siteMatrix]
    exact trace_pauliX
  have hD : (∏ i : {i // i ∉ X}, (d i.1 : ℂ)) = ((outDim d X : ℝ) : ℂ) := by
    unfold outDim
    push_cast
    rfl
  unfold pauliSum
  rw [reducedMatrix_add, reducedMatrix_add, reducedMatrix_kroneckerProduct_of_eq_one X _ h1,
    reducedMatrix_kroneckerProduct_of_trace_eq_zero X _ hγX (h2 _ _),
    reducedMatrix_kroneckerProduct_of_trace_eq_zero X _ hγX (h2 _ _), add_zero, add_zero, hD]

theorem reducedMatrix_pauliSum_right (hd : ∀ i, 2 ≤ d i) {Y : Finset κ} {α β γ : κ}
    (hαY : α ∈ Y) (hβY : β ∉ Y) (hγY : γ ∈ Y) :
    reducedMatrix Y (pauliSum hd α β γ) = ((outDim d Y : ℝ) : ℂ) •
      kroneckerProductIn Y (localFamily hd α β γ (some pauliX) none (some pauliX)) := by
  have hαβ : α ≠ β := fun h => hβY (h ▸ hαY)
  have h1 : ∀ i, i ∉ Y → localFamily hd α β γ (some pauliX) none (some pauliX) i = 1 :=
    fun i hi => localFamily_eq_one hd (fun h => hi (h ▸ hαY)) (fun _ => rfl)
      fun h => absurd (h ▸ hγY) hi
  have h2 : ∀ a c, (localFamily hd α β γ a (some pauliZ) c β).trace = 0 := fun a c => by
    rw [localFamily_apply_second hd hαβ, trace_siteMatrix]
    exact trace_pauliZ
  have hD : (∏ i : {i // i ∉ Y}, (d i.1 : ℂ)) = ((outDim d Y : ℝ) : ℂ) := by
    unfold outDim
    push_cast
    rfl
  unfold pauliSum
  rw [reducedMatrix_add, reducedMatrix_add,
    reducedMatrix_kroneckerProduct_of_trace_eq_zero Y _ hβY (h2 _ _),
    reducedMatrix_kroneckerProduct_of_eq_one Y _ h1,
    reducedMatrix_kroneckerProduct_of_trace_eq_zero Y _ hβY (h2 _ _), zero_add, add_zero, hD]

theorem trace_pauliSum_mul_commutator (hd : ∀ i, 2 ≤ d i) {α β γ : κ} (hαβ : α ≠ β)
    (hαγ : α ≠ γ) (hβγ : β ≠ γ) :
    (pauliSum hd α β γ *
      (kroneckerProduct (localFamily hd α β γ (some pauliX) none (some pauliX)) *
          kroneckerProduct (localFamily hd α β γ (some pauliZ) (some pauliZ) none) -
        kroneckerProduct (localFamily hd α β γ (some pauliZ) (some pauliZ) none) *
          kroneckerProduct (localFamily hd α β γ (some pauliX) none (some pauliX)))).trace =
      -16 * Complex.I * ∏ i ∈ ((Finset.univ.erase α).erase β).erase γ, (d i : ℂ) := by
  simp only [pauliSum, kroneckerProduct_localFamily_mul, Matrix.mul_sub, Matrix.add_mul,
    trace_sub, trace_add, trace_kroneckerProduct_localFamily hd hαβ hαγ hβγ, siteMul, siteTrace,
    trace_pauliX, trace_pauliZ, pauliX_mul_self, pauliZ_mul_self, trace_one, Fintype.card_fin,
    trace_pauliY_mul_pauliX_mul_pauliZ, trace_pauliY_mul_pauliZ_mul_pauliX, mul_zero, zero_mul]
  push_cast
  ring

omit [Fintype κ] in
theorem localFamily_cube (hd : ∀ i, 2 ≤ d i) (α β γ : κ)
    {a b c : Option (Matrix (Fin 2) (Fin 2) ℂ)} (ha : siteMul (siteMul a a) a = a)
    (hb : siteMul (siteMul b b) b = b) (hc : siteMul (siteMul c c) c = c) (i : κ) :
    localFamily hd α β γ a b c i * localFamily hd α β γ a b c i * localFamily hd α β γ a b c i =
      localFamily hd α β γ a b c i := by
  rw [localFamily_mul, localFamily_mul, ha, hb, hc]

theorem mixedModularCommutator_pauliState_ne_zero (hd : ∀ i, 2 ≤ d i) {X Y : Finset κ}
    {α β γ : κ} (hαX : α ∈ X) (hαY : α ∈ Y) (hβX : β ∈ X) (hβY : β ∉ Y) (hγX : γ ∉ X)
    (hγY : γ ∈ Y) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    mixedModularCommutator X Y (pauliState hd α β γ s) ≠ 0 := by
  have hαβ : α ≠ β := fun h => hβY (h ▸ hαY)
  have hαγ : α ≠ γ := fun h => hγX (h ▸ hαX)
  have hβγ : β ≠ γ := fun h => hγX (h ▸ hβX)
  set N : ℝ := (Fintype.card (Idx d) : ℝ) with hN_def
  have hN : 0 < N := card_idx_pos hd
  set FX := localFamily hd α β γ (some pauliZ) (some pauliZ) none with hFX
  set FY := localFamily hd α β γ (some pauliX) none (some pauliX) with hFY
  have hDX := outDim_pos hd X
  have hDY := outDim_pos hd Y
  set aX : ℝ := N⁻¹ * outDim d X
  set bX : ℝ := N⁻¹ * s * outDim d X
  set aY : ℝ := N⁻¹ * outDim d Y
  set bY : ℝ := N⁻¹ * s * outDim d Y
  have hbX : 0 < bX := by positivity
  have hbY : 0 < bY := by positivity
  have habX : 0 < aX - bX := by
    have : aX - bX = N⁻¹ * outDim d X * (1 - s) := by ring
    rw [this]
    have : 0 < 1 - s := by linarith
    positivity
  have habY : 0 < aY - bY := by
    have : aY - bY = N⁻¹ * outDim d Y * (1 - s) := by ring
    rw [this]
    have : 0 < 1 - s := by linarith
    positivity
  have hX1 : ∀ i, i ∉ X → FX i = 1 :=
    fun i hi => localFamily_eq_one hd (fun h => hi (h ▸ hαX)) (fun h => absurd (h ▸ hβX) hi)
      fun _ => rfl
  have hY1 : ∀ i, i ∉ Y → FY i = 1 :=
    fun i hi => localFamily_eq_one hd (fun h => hi (h ▸ hαY)) (fun _ => rfl)
      fun h => absurd (h ▸ hγY) hi
  have hXH := isHermitian_localFamily hd α β γ hermitian_some_pauliZ hermitian_some_pauliZ
    hermitian_none
  have hYH := isHermitian_localFamily hd α β γ hermitian_some_pauliX hermitian_none
    hermitian_some_pauliX
  have hX3 : ∀ i, FX i * FX i * FX i = FX i :=
    localFamily_cube hd α β γ (by simp [siteMul, pauliZ_mul_self])
      (by simp [siteMul, pauliZ_mul_self]) rfl
  have hY3 : ∀ i, FY i * FY i * FY i = FY i :=
    localFamily_cube hd α β γ (by simp [siteMul, pauliX_mul_self]) rfl
      (by simp [siteMul, pauliX_mul_self])
  have hΛX := tensorOne_matrixLog_of_cube X FX hX1 hXH hX3 hbX.ne'
    (reducedMatrix_pauliState hd α β γ X FX (reducedMatrix_pauliSum_left hd hαX hβX hγX) s)
  have hΛY := tensorOne_matrixLog_of_cube Y FY hY1 hYH hY3 hbY.ne'
    (reducedMatrix_pauliState hd α β γ Y FY (reducedMatrix_pauliSum_right hd hαY hβY hγY) s)
  have hP1Q1 : Commute (kroneckerProduct fun i => FX i * FX i)
      (kroneckerProduct fun i => FY i * FY i) := commute_kroneckerProduct fun i => by
    simp only [hFX, hFY, localFamily_mul, siteMul, pauliZ_mul_self, pauliX_mul_self,
      Matrix.mul_one]
  have hP1Q2 : Commute (kroneckerProduct fun i => FX i * FX i) (kroneckerProduct FY) :=
    commute_kroneckerProduct fun i => by
      simp only [hFX, hFY, localFamily_mul, siteMul, pauliZ_mul_self, Matrix.one_mul,
        Matrix.mul_one]
  have hQ1P2 : Commute (kroneckerProduct fun i => FY i * FY i) (kroneckerProduct FX) :=
    commute_kroneckerProduct fun i => by
      simp only [hFX, hFY, localFamily_mul, siteMul, pauliX_mul_self, Matrix.one_mul,
        Matrix.mul_one]
  have hUY := fun x y z : ℂ => commute_combination hQ1P2 x y z
  have hUXQ := fun x y z : ℂ => commute_combination hP1Q2 x y z
  have hUXUY : ∀ x y z x' y' z' : ℂ, Commute
      (x • (1 - kroneckerProduct fun i => FX i * FX i) +
        y • (kroneckerProduct fun i => FX i * FX i) +
        z • (kroneckerProduct fun i => FX i * FX i))
      (x' • (1 - kroneckerProduct fun i => FY i * FY i) +
        y' • (kroneckerProduct fun i => FY i * FY i) +
        z' • (kroneckerProduct fun i => FY i * FY i)) := fun x y z x' y' z' =>
    commute_combination (commute_combination hP1Q1.symm x' y' z').symm x y z
  have hD0 : (kroneckerProduct FY * kroneckerProduct FX -
      kroneckerProduct FX * kroneckerProduct FY).trace = 0 := by
    rw [trace_sub, trace_mul_comm, sub_self]
  have htr := trace_pauliSum_mul_commutator hd hαβ hαγ hβγ
  have hcX : ((Real.log (aX + bX) : ℂ) / 2 - (Real.log (aX - bX) : ℂ) / 2) ≠ 0 := by
    intro h
    have h' : ((Real.log (aX + bX) : ℝ) : ℂ) = ((Real.log (aX - bX) : ℝ) : ℂ) := by
      linear_combination 2 * h
    have := Complex.ofReal_injective h'
    linarith [Real.log_lt_log habX (by linarith : aX - bX < aX + bX)]
  have hcY : ((Real.log (aY + bY) : ℂ) / 2 - (Real.log (aY - bY) : ℂ) / 2) ≠ 0 := by
    intro h
    have h' : ((Real.log (aY + bY) : ℝ) : ℂ) = ((Real.log (aY - bY) : ℝ) : ℂ) := by
      linear_combination 2 * h
    have := Complex.ofReal_injective h'
    linarith [Real.log_lt_log habY (by linarith : aY - bY < aY + bY)]
  have hrest : ∏ i ∈ ((Finset.univ.erase α).erase β).erase γ, (d i : ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (by have := hd i; omega)
  unfold mixedModularCommutator
  rw [hΛX, hΛY, smul_rearrange, smul_rearrange, trace_commutator_mul,
    commutator_of_commute _ _ (hUXUY _ _ _ _ _ _) (hUXQ _ _ _) (hUY _ _ _), Matrix.mul_smul,
    trace_smul, smul_eq_mul]
  unfold pauliState
  rw [Matrix.smul_mul, trace_smul, Matrix.add_mul, Matrix.one_mul, trace_add, hD0,
    Matrix.smul_mul, trace_smul, htr, smul_eq_mul, smul_eq_mul, zero_add]
  have hN' : (((N⁻¹ : ℝ) : ℂ)) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  refine mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (mul_ne_zero (mul_ne_zero hcX hcY)
    (mul_ne_zero hN' (mul_ne_zero hs' (mul_ne_zero (mul_ne_zero (by norm_num)
      Complex.I_ne_zero) hrest))))

theorem exists_pauliState_posDef (hd : ∀ i, 2 ≤ d i) (α β γ : κ) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (pauliState hd α β γ s).PosDef := by
  set G := pauliSum hd α β γ
  set N : ℝ := (Fintype.card (Idx d) : ℝ)
  have hN : 0 < N := card_idx_pos hd
  have hN1 : 1 ≤ N := by
    have : 0 < Fintype.card (Idx d) := Nat.cast_pos.1 hN
    exact Nat.one_le_cast.2 this
  have hNinv : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  have hA := posDef_smul_one (W := Idx d) (inv_pos.2 hN)
  obtain ⟨ε, hε, hnear⟩ := posDef_of_near hA
  set C : ℝ := ∑ x, ∑ y, ‖G x y‖
  have hC : ∀ x y, ‖G x y‖ ≤ C := fun x y =>
    (Finset.single_le_sum (f := fun y => ‖G x y‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ y)).trans
    (Finset.single_le_sum (f := fun x => ∑ y, ‖G x y‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ x))
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  set s : ℝ := min (1 / 2) (ε / (C + 1))
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  refine ⟨s, hs, (min_le_left _ _).trans_lt (by norm_num), hnear _
    (isHermitian_pauliState hd α β γ s) fun i j => ?_⟩
  have h1 : pauliState hd α β γ s i j - (((N⁻¹ : ℝ) : ℂ) • (1 : Matrix (Idx d) (Idx d) ℂ)) i j =
      ((N⁻¹ : ℝ) : ℂ) * (s : ℂ) * G i j := by
    simp only [pauliState, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [h1, norm_mul, norm_mul, Complex.norm_of_nonneg (inv_pos.2 hN).le,
    Complex.norm_of_nonneg hs.le]
  have e1 : N⁻¹ * s * ‖G i j‖ ≤ s * ‖G i j‖ := by
    rw [mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hNinv
  have e2 : s * ‖G i j‖ ≤ s * C := mul_le_mul_of_nonneg_left (hC i j) hs.le
  have e3 : s * C ≤ ε / (C + 1) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC0
  have e4 : ε / (C + 1) * C ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem exists_posDef_mixedModularCommutator_ne_zero (hd : ∀ i, 2 ≤ d i) {X Y : Finset κ}
    (hXY : (X \ Y).Nonempty) (hXiY : (X ∩ Y).Nonempty) (hYX : (Y \ X).Nonempty) :
    ∃ ρ : Matrix (Idx d) (Idx d) ℂ, ρ.PosDef ∧ ρ.trace = 1 ∧
      mixedModularCommutator X Y ρ ≠ 0 := by
  obtain ⟨β, hβ⟩ := hXY
  obtain ⟨α, hα⟩ := hXiY
  obtain ⟨γ, hγ⟩ := hYX
  rw [Finset.mem_sdiff] at hβ hγ
  rw [Finset.mem_inter] at hα
  have hαβ : α ≠ β := fun h => hβ.2 (h ▸ hα.2)
  have hαγ : α ≠ γ := fun h => hγ.2 (h ▸ hα.1)
  have hβγ : β ≠ γ := fun h => hγ.2 (h ▸ hβ.1)
  obtain ⟨s, hs, hs1, hpd⟩ := exists_pauliState_posDef hd α β γ
  exact ⟨_, hpd, trace_pauliState hd hαβ hαγ hβγ s,
    mixedModularCommutator_pauliState_ne_zero hd hα.1 hα.2 hβ.1 hβ.2 hγ.2 hγ.1 hs hs1⟩

end PauliSum

end

end B0110
