module

public import B0173.Classification.EntangledRangeUpperBound
public import B0173.Qubit.EntangledDecomposition
public import B0173.Sparsification.BipartiteOperators
public import B0173.Sparsification.Bipartition

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder Kronecker

noncomputable section

def BiasedBipartiteSparsification : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ m : ℕ, ∃ C : ℝ, C = weightClassConstant K m ∧ 0 < C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ (L : Finset (Fin n))
    (α β : Fin m → ℝ), (∀ ν, 1 ≤ α ν ∧ α ν ≤ K ∧ 1 ≤ β ν ∧ β ν ≤ K) →
    ∀ w : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ w i j) → (∀ i j, w i j ≠ 0 → i ∈ L ∧ j ∉ L) →
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ w' : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ w' i j) ∧
      (∀ i j, w i j = 0 → w' i j = 0) ∧
      (supportCount w' : ℝ) ≤ C * n * Real.log (2 * n) ^ 7 / ε ^ 2 ∧
      ∀ ν ψ, (1 - ε) * bipartiteEnergy (sideField L (α ν) (β ν)) w ψ ≤
          bipartiteEnergy (sideField L (α ν) (β ν)) w' ψ ∧
        bipartiteEnergy (sideField L (α ν) (β ν)) w' ψ ≤
          (1 + ε) * bipartiteEnergy (sideField L (α ν) (β ν)) w ψ

variable {n : ℕ}

theorem hamiltonian_sum_matrix {ι : Type} (s : Finset ι) (N : ι → TwoQubitMatrix)
    (w : Matrix (Fin n) (Fin n) ℝ) :
    hamiltonian (∑ ν ∈ s, N ν) w = ∑ ν ∈ s, hamiltonian (N ν) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    unfold hamiltonian
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    have h0 : pairOperator (0 : TwoQubitMatrix) i j = 0 := by
      funext c c'
      simp [pairOperator]
    split_ifs <;> simp [h0]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]
    have := hamiltonian_sub (N a + ∑ ν ∈ s, N ν) (∑ ν ∈ s, N ν) w
    rw [add_sub_cancel_right] at this
    rw [this, sub_add_cancel]

theorem isHermitian_hamiltonian_sub {M : TwoQubitMatrix} (hM : M.PosSemidef)
    {w w' : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j) (hw' : ∀ i j, 0 ≤ w' i j) (r : ℝ) :
    (hamiltonian M w' - (r : ℂ) • hamiltonian M w).IsHermitian := by
  have h1 := (posSemidef_hamiltonian hM hw').1
  have h2 := (posSemidef_hamiltonian hM hw).1
  refine h1.sub ?_
  unfold IsHermitian at h2 ⊢
  rw [conjTranspose_smul, h2, Complex.star_def, Complex.conj_ofReal]

theorem cut_isSparsifier {m : ℕ} {u : Fin m → Fin 2 × Fin 2 → ℂ}
    {U V : Fin m → Matrix (Fin 2) (Fin 2) ℂ} {a b : Fin m → ℝ}
    (hU1 : ∀ ν, U ν * (U ν)ᴴ = 1) (hU2 : ∀ ν, (U ν)ᴴ * U ν = 1)
    (hV1 : ∀ ν, V ν * (V ν)ᴴ = 1) (hV2 : ∀ ν, (V ν)ᴴ * V ν = 1)
    (_hab : ∀ ν, 0 < a ν ∧ 0 < b ν)
    (huv : ∀ ν, (U ν ⊗ₖ V ν) *ᵥ u ν = -biasedVector (a ν) (b ν)) {μ : Fin m → ℝ}
    (hμ : ∀ ν, μ ν ≠ 0) {L : Finset (Fin n)} {ε : ℝ} {v v' : Matrix (Fin n) (Fin n) ℝ}
    (hv0 : ∀ i j, 0 ≤ v i j) (hv'0 : ∀ i j, 0 ≤ v' i j)
    (hv : ∀ i j, v i j ≠ 0 → i ∈ L ∧ j ∉ L) (hvv : ∀ i j, v i j = 0 → v' i j = 0)
    (hE : ∀ ν ψ, (1 - ε) * bipartiteEnergy (sideField L (a ν / μ ν) (b ν / μ ν)) v ψ ≤
          bipartiteEnergy (sideField L (a ν / μ ν) (b ν / μ ν)) v' ψ ∧
        bipartiteEnergy (sideField L (a ν / μ ν) (b ν / μ ν)) v' ψ ≤
          (1 + ε) * bipartiteEnergy (sideField L (a ν / μ ν) (b ν / μ ν)) v ψ) :
    (hamiltonian (∑ ν, vecMulVec (u ν) (star (u ν))) v' -
        ((1 - ε : ℝ) : ℂ) • hamiltonian (∑ ν, vecMulVec (u ν) (star (u ν))) v).PosSemidef ∧
      (((1 + ε : ℝ) : ℂ) • hamiltonian (∑ ν, vecMulVec (u ν) (star (u ν))) v -
        hamiltonian (∑ ν, vecMulVec (u ν) (star (u ν))) v').PosSemidef := by
  have hM : (∑ ν, vecMulVec (u ν) (star (u ν))).PosSemidef :=
    posSemidef_sum _ fun ν _ => posSemidef_vecMulVec_self_star _
  have hv' : ∀ i j, v' i j ≠ 0 → i ∈ L ∧ j ∉ L := fun i j h =>
    hv i j fun h0 => h (hvv i j h0)
  have hq : ∀ (x : Matrix (Fin n) (Fin n) ℝ), (∀ i j, x i j ≠ 0 → i ∈ L ∧ j ∉ L) →
      ∀ ψ, star ψ ⬝ᵥ (hamiltonian (∑ ν, vecMulVec (u ν) (star (u ν))) x *ᵥ ψ) =
        ((∑ ν, μ ν ^ 2 * bipartiteEnergy (sideField L (a ν / μ ν) (b ν / μ ν)) x
          (productOperator (sideUnitary L (U ν) (V ν)) *ᵥ ψ) : ℝ) : ℂ) := by
    intro x hx ψ
    rw [hamiltonian_sum_matrix, sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun ν _ => ?_
    rw [dotProduct_mulVec_hamiltonian_schmidt (hU1 ν) (hU2 ν) (hV1 ν) (hV2 ν) (huv ν) hx,
      bipartiteEnergy_sideField L (hμ ν)]
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_hamiltonian_sub hM hv0 hv'0 _)
    fun ψ => ?_, PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun ψ => ?_⟩
  · rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, hq v' hv' ψ, hq v hv ψ,
      smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.zero_le_real, mul_sum,
      ← sum_sub_distrib]
    refine sum_nonneg fun ν _ => ?_
    have := (hE ν (productOperator (sideUnitary L (U ν) (V ν)) *ᵥ ψ)).1
    nlinarith [sq_nonneg (μ ν)]
  · have h1 := (posSemidef_hamiltonian hM hv'0).1
    have h2 := (posSemidef_hamiltonian hM hv0).1
    refine IsHermitian.sub ?_ h1
    unfold IsHermitian at h2 ⊢
    rw [conjTranspose_smul, h2, Complex.star_def, Complex.conj_ofReal]
  · rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, hq v' hv' ψ, hq v hv ψ,
      smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.zero_le_real, mul_sum,
      ← sum_sub_distrib]
    refine sum_nonneg fun ν _ => ?_
    have := (hE ν (productOperator (sideUnitary L (U ν) (V ν)) *ᵥ ψ)).2
    nlinarith [sq_nonneg (μ ν)]

theorem entangledRangeUpperBound_of_biasedBipartite (h : BiasedBipartiteSparsification) :
    EntangledRangeUpperBound := by
  intro M hM hM0 _ hprod
  obtain ⟨m, u, hdet, hMsum⟩ := exists_entangled_decomposition hM hM0 hprod
  choose U V a b hU1 hU2 hV1 hV2 ha hb huv using fun ν => exists_schmidt (hdet ν)
  set μ : Fin m → ℝ := fun ν => min (a ν) (b ν) with hμdef
  have hμ : ∀ ν, 0 < μ ν := fun ν => lt_min (ha ν) (hb ν)
  set K : ℝ := 1 + ∑ ν, (a ν / μ ν + b ν / μ ν) with hK
  have hterm : ∀ ν, 0 ≤ a ν / μ ν + b ν / μ ν := fun ν =>
    add_nonneg (div_pos (ha ν) (hμ ν)).le (div_pos (hb ν) (hμ ν)).le
  have hK1 : 1 ≤ K := by
    have := sum_nonneg fun ν (_ : ν ∈ univ) => hterm ν
    linarith
  have hαβ : ∀ ν, 1 ≤ a ν / μ ν ∧ a ν / μ ν ≤ K ∧ 1 ≤ b ν / μ ν ∧ b ν / μ ν ≤ K := by
    intro ν
    have hs := single_le_sum (f := fun ν => a ν / μ ν + b ν / μ ν) (fun ν _ => hterm ν)
      (mem_univ ν)
    have h1 : 1 ≤ a ν / μ ν := (one_le_div (hμ ν)).2 (min_le_left _ _)
    have h2 : 1 ≤ b ν / μ ν := (one_le_div (hμ ν)).2 (min_le_right _ _)
    refine ⟨h1, ?_, h2, ?_⟩ <;> linarith
  obtain ⟨C, _, hC, hCb⟩ := h K hK1 m
  refine ⟨4 * C, by positivity, fun ε hε hε1 n hn => ?_⟩
  set ℓ := Nat.log 2 n + 1 with hℓ
  have hℓn : n ≤ 2 ^ ℓ := (Nat.lt_pow_succ_log_self one_lt_two n).le
  set B := C * n * Real.log (2 * n) ^ 7 / ε ^ 2 with hB
  have hB0 : 0 ≤ B := by
    have := log_pow_nonneg n
    have h7 : 0 ≤ Real.log (2 * n) ^ 7 := pow_nonneg (by
      have := one_le_log_two_mul hn
      linarith) 7
    positivity
  have hbound : (ℓ : ℝ) * 2 * B ≤ 4 * C * n * Real.log (2 * n) ^ 8 / ε ^ 2 := by
    have hl := natLog_add_one_le (n := n) (by omega)
    rw [← hℓ] at hl
    have hL1 := one_le_log_two_mul hn
    have e : 4 * C * n * Real.log (2 * n) ^ 8 / ε ^ 2 = 2 * (2 * Real.log (2 * n)) * B := by
      rw [hB]
      ring
    rw [e]
    nlinarith
  have hmain : ∀ w : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ w i j) →
      ∃ w', IsSparsifier M ε w w' ∧ (supportCount w' : ℝ) ≤ ℓ * 2 * B := by
    intro w hw
    have hcut := fun p : Fin ℓ × Bool => hCb n hn (cutSide n p.1 p.2)
      (fun ν => a ν / μ ν) (fun ν => b ν / μ ν) hαβ (cutWeight w p.1 p.2)
      (cutWeight_nonneg hw p.1 p.2) (fun i j h => mem_cutSide_of_cutWeight_ne_zero h) ε hε
      hε1
    choose w' hw'0 hw'z hw'c hw'E using hcut
    refine ⟨∑ b, w' b, ⟨fun i j => ?_, fun i j hij h0 => ?_, ?_, ?_⟩, ?_⟩
    · rw [Matrix.sum_apply]
      exact sum_nonneg fun b _ => hw'0 b i j
    · rw [Matrix.sum_apply]
      exact sum_eq_zero fun b _ => hw'z b i j (cutWeight_eq_zero h0 b.1 b.2)
    · rw [hMsum, hamiltonian_sum, hamiltonian_eq_sum_cut _ w hℓn, smul_sum, ← sum_sub_distrib]
      refine posSemidef_sum _ fun b _ => ?_
      exact (cut_isSparsifier hU1 hU2 hV1 hV2 (fun ν => ⟨ha ν, hb ν⟩) huv
        (fun ν => (hμ ν).ne') (cutWeight_nonneg hw b.1 b.2) (hw'0 b)
        (fun i j h => mem_cutSide_of_cutWeight_ne_zero h) (hw'z b) (hw'E b)).1
    · rw [hMsum, hamiltonian_sum, hamiltonian_eq_sum_cut _ w hℓn, smul_sum, ← sum_sub_distrib]
      refine posSemidef_sum _ fun b _ => ?_
      exact (cut_isSparsifier hU1 hU2 hV1 hV2 (fun ν => ⟨ha ν, hb ν⟩) huv
        (fun ν => (hμ ν).ne') (cutWeight_nonneg hw b.1 b.2) (hw'0 b)
        (fun i j h => mem_cutSide_of_cutWeight_ne_zero h) (hw'z b) (hw'E b)).2
    · have h1 := supportCount_sum_le (univ : Finset (Fin ℓ × Bool)) hw'0
      have h2 : ((∑ b : Fin ℓ × Bool, supportCount (w' b) : ℕ) : ℝ) ≤
          ∑ _b : Fin ℓ × Bool, B := by
        push_cast
        exact sum_le_sum fun b _ => hw'c b
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        nsmul_eq_mul] at h2
      push_cast at h2
      calc (supportCount (∑ b, w' b) : ℝ) ≤ ((∑ b : Fin ℓ × Bool, supportCount (w' b) : ℕ) : ℝ) :=
            by exact_mod_cast h1
        _ ≤ ℓ * 2 * B := by push_cast; exact h2
  have hfloor : sparsificationNumber M n ε ≤ ⌊(ℓ : ℝ) * 2 * B⌋₊ := by
    refine sparsificationNumber_le_of_forall fun w hw => ?_
    obtain ⟨w', hsp, hc⟩ := hmain w hw
    refine (Nat.sInf_le ?_).trans (Nat.le_floor hc)
    exact ⟨w', hsp, rfl⟩
  calc (sparsificationNumber M n ε : ℝ) ≤ ⌊(ℓ : ℝ) * 2 * B⌋₊ := by exact_mod_cast hfloor
    _ ≤ (ℓ : ℝ) * 2 * B := Nat.floor_le (by positivity)
    _ ≤ _ := hbound

end

end B0173
