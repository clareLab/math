module

public import B0208.Controlled.Construction
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0208

open Finset Matrix Equiv B0077
open scoped ComplexOrder

section Contraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem star_dotProduct_self_eq_ofReal (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq]

theorem posSemidef_one_sub_of_sum_norm_sq_le {G : Matrix ι ι ℂ}
    (h : ∀ v : ι → ℂ, ∑ i, ‖(G *ᵥ v) i‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2) :
    (1 - Gᴴ * G).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_one.sub (isHermitian_conjTranspose_mul_self G)) fun v => ?_
  rw [sub_mulVec, one_mulVec, dotProduct_sub, ← star_mulVec_dotProduct_mulVec,
    star_dotProduct_self_eq_ofReal, star_dotProduct_self_eq_ofReal, ← Complex.ofReal_sub]
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr (h v))

theorem posSemidef_one_sub_mul {A B : Matrix ι ι ℂ} (hA : (1 - Aᴴ * A).PosSemidef)
    (hB : (1 - Bᴴ * B).PosSemidef) : (1 - (A * B)ᴴ * (A * B)).PosSemidef :=
  posSemidef_one_sub_of_sum_norm_sq_le fun v => by
    rw [← mulVec_mulVec]
    exact (sum_norm_sq_mulVec_le hA _).trans (sum_norm_sq_mulVec_le hB v)

theorem posSemidef_one_sub_zero : (1 - (0 : Matrix ι ι ℂ)ᴴ * 0).PosSemidef :=
  posSemidef_one_sub_of_sum_norm_sq_le fun v => by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [zero_mulVec, Pi.zero_apply, norm_zero]
    exact pow_le_pow_left₀ le_rfl (norm_nonneg _) 2

theorem posSemidef_one_sub_diagonal_indicator :
    (1 - (diagonal fun b : Fin 2 => if b = 0 then (1 : ℂ) else 0)ᴴ *
      diagonal fun b : Fin 2 => if b = 0 then (1 : ℂ) else 0).PosSemidef :=
  posSemidef_one_sub_of_sum_norm_sq_le fun v => by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mulVec_diagonal]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul, norm_zero]
      exact pow_le_pow_left₀ le_rfl (norm_nonneg _) 2

end Contraction

section Compression

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def rightEquiv (σ : Perm (α ⊕ β)) :
    {j : β // (σ (Sum.inr j)).isRight} ≃ {o : β // (σ.symm (Sum.inr o)).isRight} where
  toFun j := ⟨(σ (Sum.inr j.1)).getRight j.2, by simp⟩
  invFun o := ⟨(σ.symm (Sum.inr o.1)).getRight o.2, by simp⟩
  left_inv j := by
    ext
    simp
  right_inv o := by
    ext
    simp

noncomputable def inducedPermutation (σ : Perm (α ⊕ β)) : Perm β :=
  (rightEquiv σ).extendSubtype

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem inr_inducedPermutation {σ : Perm (α ⊕ β)} {j : β} (hj : (σ (Sum.inr j)).isRight) :
    Sum.inr (inducedPermutation σ j) = σ (Sum.inr j) := by
  rw [inducedPermutation, extendSubtype_apply_of_mem (rightEquiv σ) j hj]
  simp [rightEquiv]

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem not_isRight_symm_inducedPermutation {σ : Perm (α ⊕ β)} {j : β}
    (hj : ¬(σ (Sum.inr j)).isRight) :
    ¬(σ.symm (Sum.inr (inducedPermutation σ j))).isRight :=
  extendSubtype_not_mem (rightEquiv σ) j hj

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem isRight_symm_inducedPermutation_iff (σ : Perm (α ⊕ β)) (j : β) :
    (σ.symm (Sum.inr (inducedPermutation σ j))).isRight ↔ (σ (Sum.inr j)).isRight := by
  constructor
  · intro h
    by_contra h'
    exact not_isRight_symm_inducedPermutation h' h
  · intro h
    rw [inr_inducedPermutation h, Equiv.symm_apply_apply]
    rfl

def controlMatrix (H : α ⊕ β → Matrix (Fin 2) (Fin 2) ℂ) (s : α ⊕ β) : Matrix (Fin 2) (Fin 2) ℂ :=
  Sum.elim (fun i => H (Sum.inl i)) (fun _ => 0) s

noncomputable def compressionFactor (σ : Perm (α ⊕ β)) (H : α ⊕ β → Matrix (Fin 2) (Fin 2) ℂ)
    (j : β) : Matrix (Fin 2) (Fin 2) ℂ :=
  if (σ (Sum.inr j)).isRight then H (Sum.inr j) else
    controlMatrix H (σ.symm (Sum.inr (inducedPermutation σ j))) *
      diagonal (fun b : Fin 2 => if b = 0 then (1 : ℂ) else 0) * H (Sum.inr j)

def compressionScalar (σ : Perm (α ⊕ β)) (H : α ⊕ β → Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∏ i : α, Sum.elim (fun _ => H (Sum.inl i) 0 0) (fun _ => 1) (σ (Sum.inl i))

variable {H : α ⊕ β → Matrix (Fin 2) (Fin 2) ℂ}

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem posSemidef_controlMatrix (hH : ∀ s, (1 - (H s)ᴴ * H s).PosSemidef) (s : α ⊕ β) :
    (1 - (controlMatrix H s)ᴴ * controlMatrix H s).PosSemidef := by
  cases s with
  | inl i => exact hH _
  | inr o => exact posSemidef_one_sub_zero

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem posSemidef_compressionFactor (σ : Perm (α ⊕ β))
    (hH : ∀ s, (1 - (H s)ᴴ * H s).PosSemidef) (j : β) :
    (1 - (compressionFactor σ H j)ᴴ * compressionFactor σ H j).PosSemidef := by
  unfold compressionFactor
  split_ifs
  · exact hH _
  · exact posSemidef_one_sub_mul (posSemidef_one_sub_mul (posSemidef_controlMatrix hH _)
      posSemidef_one_sub_diagonal_indicator) (hH _)

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem norm_compressionScalar_le (σ : Perm (α ⊕ β))
    (hH : ∀ s, (1 - (H s)ᴴ * H s).PosSemidef) : ‖compressionScalar σ H‖ ≤ 1 := by
  rw [compressionScalar, norm_prod]
  refine Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rcases h : σ (Sum.inl i) with a | b
  · exact norm_apply_le_one_of_sum_norm_sq_row_le
      (sum_norm_sq_row_le_of_posSemidef (hH (Sum.inl i))) 0 0
  · simp

omit [DecidableEq α] [DecidableEq β] in
theorem prod_apply_eq_compressionScalar_mul (σ : Perm (α ⊕ β)) (y x : β → Fin 2) :
    ∏ s, H s (Sum.elim (fun _ => 0) y (σ s)) (Sum.elim (fun _ => 0) x s) =
      compressionScalar σ H *
        ∏ j, compressionFactor σ H j (y (inducedPermutation σ j)) (x j) := by
  have hsys : ∀ j, compressionFactor σ H j (y (inducedPermutation σ j)) (x j) =
      (if (σ (Sum.inr j)).isRight then 1 else
          controlMatrix H (σ.symm (Sum.inr (inducedPermutation σ j)))
            (y (inducedPermutation σ j)) 0) *
        H (Sum.inr j) (Sum.elim (fun _ => 0) y (σ (Sum.inr j))) (x j) := by
    intro j
    by_cases hj : (σ (Sum.inr j)).isRight
    · rw [compressionFactor, ite_eq_left hj, ite_eq_left hj, one_mul, ← inr_inducedPermutation hj]
      rfl
    · have h0 : Sum.elim (fun _ => (0 : Fin 2)) y (σ (Sum.inr j)) = 0 := by
        rcases h : σ (Sum.inr j) with a | b
        · rfl
        · rw [h] at hj
          exact absurd rfl hj
      rw [compressionFactor, ite_eq_right hj, ite_eq_right hj, h0]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hcontrol : ∀ i, H (Sum.inl i) (Sum.elim (fun _ => 0) y (σ (Sum.inl i))) 0 =
      Sum.elim (fun _ => H (Sum.inl i) 0 0) (fun _ => 1) (σ (Sum.inl i)) *
        Sum.elim (fun _ => (1 : ℂ)) (fun o => H (Sum.inl i) (y o) 0) (σ (Sum.inl i)) := by
    intro i
    rcases h : σ (Sum.inl i) with a | b <;> simp
  set θ : α ⊕ β → ℂ := fun s => Sum.elim
    (fun i => Sum.elim (fun _ => (1 : ℂ)) (fun o => H (Sum.inl i) (y o) 0) (σ (Sum.inl i)))
    (fun _ => 1) s with hθdef
  have hθ : ∀ t, θ (σ.symm t) = Sum.elim (fun _ => (1 : ℂ))
      (fun o => if (σ.symm (Sum.inr o)).isRight then 1 else
        controlMatrix H (σ.symm (Sum.inr o)) (y o) 0) t := by
    intro t
    rcases t with i | o
    · rcases h : σ.symm (Sum.inl i) with a | b
      · have h' : σ (Sum.inl a) = Sum.inl i := by
          rw [← h, Equiv.apply_symm_apply]
        simp [hθdef, h']
      · simp [hθdef]
    · rcases h : σ.symm (Sum.inr o) with a | b
      · have h' : σ (Sum.inl a) = Sum.inr o := by
          rw [← h, Equiv.apply_symm_apply]
        simp [hθdef, h', h, controlMatrix]
      · simp [hθdef, h]
  have hstar : ∏ i : α, Sum.elim (fun _ => (1 : ℂ)) (fun o => H (Sum.inl i) (y o) 0)
        (σ (Sum.inl i)) =
      ∏ j, (if (σ (Sum.inr j)).isRight then 1 else
        controlMatrix H (σ.symm (Sum.inr (inducedPermutation σ j)))
          (y (inducedPermutation σ j)) 0) := by
    calc ∏ i : α, Sum.elim (fun _ => (1 : ℂ)) (fun o => H (Sum.inl i) (y o) 0)
          (σ (Sum.inl i)) = ∏ s, θ s := by
          rw [Fintype.prod_sum_type]
          simp [hθdef]
      _ = ∏ t, θ (σ.symm t) := (Equiv.prod_comp σ.symm θ).symm
      _ = ∏ t, Sum.elim (fun _ => (1 : ℂ))
          (fun o => if (σ.symm (Sum.inr o)).isRight then 1 else
            controlMatrix H (σ.symm (Sum.inr o)) (y o) 0) t :=
          Finset.prod_congr rfl fun t _ => hθ t
      _ = ∏ o, (if (σ.symm (Sum.inr o)).isRight then 1 else
            controlMatrix H (σ.symm (Sum.inr o)) (y o) 0) := by
          rw [Fintype.prod_sum_type]
          simp
      _ = _ := by
          symm
          refine Fintype.prod_equiv (inducedPermutation σ) _ _ fun j => ?_
          by_cases h : (σ (Sum.inr j)).isRight
          · rw [ite_eq_left h, ite_eq_left ((isRight_symm_inducedPermutation_iff σ j).mpr h)]
          · rw [ite_eq_right h,
              ite_eq_right (fun h' => h ((isRight_symm_inducedPermutation_iff σ j).mp h'))]
  have hL : ∏ s, H s (Sum.elim (fun _ => 0) y (σ s)) (Sum.elim (fun _ => 0) x s) =
      compressionScalar σ H * (∏ i : α, Sum.elim (fun _ => (1 : ℂ))
        (fun o => H (Sum.inl i) (y o) 0) (σ (Sum.inl i))) *
        ∏ j, H (Sum.inr j) (Sum.elim (fun _ => 0) y (σ (Sum.inr j))) (x j) := by
    rw [Fintype.prod_sum_type, compressionScalar, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => hcontrol i
  have hR : ∏ j, compressionFactor σ H j (y (inducedPermutation σ j)) (x j) =
      (∏ j, (if (σ (Sum.inr j)).isRight then 1 else
        controlMatrix H (σ.symm (Sum.inr (inducedPermutation σ j)))
          (y (inducedPermutation σ j)) 0)) *
        ∏ j, H (Sum.inr j) (Sum.elim (fun _ => 0) y (σ (Sum.inr j))) (x j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => hsys j
  rw [hL, hR, hstar]
  ring

end Compression

section Control

variable {k N : ℕ}

theorem controlSplitEquiv_symm_apply_finSumFinEquiv (y : Fin N → Fin 2) (f : Fin k → Fin 2)
    (s : Fin k ⊕ Fin N) :
    (controlSplitEquiv k N).symm (y, f) (finSumFinEquiv s) = Sum.elim f y s := by
  rcases s with a | b <;> simp [controlSplitEquiv]

theorem controlSplitEquiv_symm_zero_injective :
    Function.Injective fun y : Fin N → Fin 2 => (controlSplitEquiv k N).symm (y, 0) := by
  intro y y' h
  have h' := congrArg (controlSplitEquiv k N) h
  simp only [Equiv.apply_symm_apply, Prod.mk.injEq, and_true] at h'
  exact h'

theorem compression_permutationOperator_mul_productOperator (π : Perm (Fin (k + N)))
    {G : Fin (k + N) → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ i, (1 - (G i)ᴴ * G i).PosSemidef) :
    ∃ (c : ℂ) (τ : Perm (Fin N)) (R : Fin N → Matrix (Fin 2) (Fin 2) ℂ),
      ‖c‖ ≤ 1 ∧ (∀ j, (1 - (R j)ᴴ * R j).PosSemidef) ∧
      ∀ y x : Fin N → Fin 2,
        (permutationOperator (q := 2) π * productOperator G) ((controlSplitEquiv k N).symm (y, 0))
          ((controlSplitEquiv k N).symm (x, 0)) =
          c * (permutationOperator (q := 2) τ * productOperator R) y x := by
  refine ⟨compressionScalar ((finSumFinEquiv.trans π).trans finSumFinEquiv.symm)
      (fun s => G (finSumFinEquiv s)),
    inducedPermutation ((finSumFinEquiv.trans π).trans finSumFinEquiv.symm),
    compressionFactor ((finSumFinEquiv.trans π).trans finSumFinEquiv.symm)
      (fun s => G (finSumFinEquiv s)),
    norm_compressionScalar_le _ (fun s => hG _),
    posSemidef_compressionFactor _ (fun s => hG _), fun y x => ?_⟩
  rw [permutationOperator_mul_productOperator_apply, permutationOperator_mul_productOperator_apply,
    ← prod_apply_eq_compressionScalar_mul]
  symm
  refine Fintype.prod_equiv finSumFinEquiv _ _ fun s => ?_
  have h1 : ∀ (z : Fin N → Fin 2) (t : Fin k ⊕ Fin N),
      (controlSplitEquiv k N).symm (z, 0) (finSumFinEquiv t) =
        Sum.elim (fun _ => (0 : Fin 2)) z t :=
    fun z t => controlSplitEquiv_symm_apply_finSumFinEquiv z 0 t
  have h2 : π (finSumFinEquiv s) =
      finSumFinEquiv (((finSumFinEquiv.trans π).trans finSumFinEquiv.symm) s) := by
    simp
  rw [h2, h1, h1]

end Control

section Norms

theorem sum_comp_le_of_injective {ν ν' : Type*} [Fintype ν] [Fintype ν'] {f : ν → ν'}
    (hf : Function.Injective f) {g : ν' → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ x, g (f x) ≤ ∑ x, g x := by
  have h := Finset.sum_map univ ⟨f, hf⟩ g
  simp only [Function.Embedding.coeFn_mk] at h
  rw [← h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hg x

theorem frobeniusNorm_le_of_apply_eq {κ μ κ' μ' : Type*} [Fintype κ] [Fintype μ] [Fintype κ']
    [Fintype μ'] {A : Matrix κ μ ℂ} {B : Matrix κ' μ' ℂ} {e : κ → κ'} {f : μ → μ'}
    (he : Function.Injective e) (hf : Function.Injective f) (h : ∀ y x, A y x = B (e y) (f x)) :
    frobeniusNorm A ≤ frobeniusNorm B := by
  rw [frobeniusNorm, frobeniusNorm]
  apply Real.sqrt_le_sqrt
  calc ∑ y, ∑ x, ‖A y x‖ ^ 2 = ∑ y, ∑ x, ‖B (e y) (f x)‖ ^ 2 := by simp only [h]
    _ ≤ ∑ y, ∑ x, ‖B (e y) x‖ ^ 2 :=
        Finset.sum_le_sum fun y _ => sum_comp_le_of_injective (g := fun x' => ‖B (e y) x'‖ ^ 2)
          hf fun x => sq_nonneg _
    _ ≤ ∑ y, ∑ x, ‖B y x‖ ^ 2 :=
        sum_comp_le_of_injective (g := fun y' => ∑ x, ‖B y' x‖ ^ 2) he
          fun y => Finset.sum_nonneg fun x _ => sq_nonneg _

theorem pow_ten_tolerance_le {r : ℕ} (hr : 2 ≤ r) :
    ((r : ℝ) + 1) ^ 2 / (2 * (r : ℝ) ^ 10) ≤ 9 / 2048 := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : ((r : ℝ) + 1) ^ 2 ≤ 9 / 4 * (r : ℝ) ^ 2 := by nlinarith
  have h2 : (256 : ℝ) ≤ (r : ℝ) ^ 8 :=
    calc (256 : ℝ) = 2 ^ 8 := by norm_num
      _ ≤ (r : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hr2 8
  have hpos : (0 : ℝ) < 2 * (r : ℝ) ^ 10 := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num)]
  have e : (r : ℝ) ^ 10 = (r : ℝ) ^ 2 * (r : ℝ) ^ 8 := by ring
  rw [e]
  have h3 := mul_nonneg (sq_nonneg (r : ℝ)) (sub_nonneg.mpr h2)
  nlinarith

end Norms

section ControlledLowerBound

variable {r k : ℕ}

theorem exists_compression_expansion {k N m : ℕ} (U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
    (π : Fin m → Perm (Fin (k + N))) (c : Fin m → ℂ)
    {G : Fin m → Fin (k + N) → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ j i, (1 - (G j i)ᴴ * G j i).PosSemidef) {δ : ℝ}
    (hΦ : frobeniusNorm (controlledUnitary k U -
        ∑ j, c j • (permutationOperator (π j) * productOperator (G j))) /
      Real.sqrt (2 ^ (k + N)) ≤ Real.sqrt (1 / 2 ^ k) * δ) :
    ∃ (a : Fin m → ℂ) (τ : Fin m → Perm (Fin N)) (R : Fin m → Fin N → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ j, ‖a j‖ ≤ 1) ∧ (∀ j i, (1 - (R j i)ᴴ * R j i).PosSemidef) ∧
      frobeniusNorm (U - ∑ j, (c j * a j) • (permutationOperator (τ j) * productOperator (R j))) /
        Real.sqrt (2 ^ N) ≤ δ := by
  choose a τ R ha hR hC using fun j => compression_permutationOperator_mul_productOperator (π j)
    (hG j)
  refine ⟨a, τ, R, ha, hR, ?_⟩
  have hsub : ∀ y x : Fin N → Fin 2,
      (U - ∑ j, (c j * a j) • (permutationOperator (q := 2) (τ j) * productOperator (R j))) y x =
      (controlledUnitary k U -
          ∑ j, c j • (permutationOperator (q := 2) (π j) * productOperator (G j)))
          ((controlSplitEquiv k N).symm (y, 0)) ((controlSplitEquiv k N).symm (x, 0)) := by
    intro y x
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      controlledUnitary_apply_zero, hC, mul_assoc]
  have hfrob := frobeniusNorm_le_of_apply_eq controlSplitEquiv_symm_zero_injective
    controlSplitEquiv_symm_zero_injective hsub
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hNp : (0 : ℝ) < 2 ^ N := by positivity
  have hsk : Real.sqrt (1 / 2 ^ k) * Real.sqrt (2 ^ k) = 1 := by
    rw [← Real.sqrt_mul (by positivity), one_div, inv_mul_cancel₀ hk.ne', Real.sqrt_one]
  have hsplit : Real.sqrt (2 ^ (k + N)) = Real.sqrt (2 ^ k) * Real.sqrt (2 ^ N) := by
    rw [pow_add, Real.sqrt_mul hk.le]
  have hsN : 0 < Real.sqrt (2 ^ N) := Real.sqrt_pos.mpr hNp
  have hskp : 0 < Real.sqrt (2 ^ k) := Real.sqrt_pos.mpr hk
  rw [div_le_iff₀ (by rw [hsplit]; exact mul_pos hskp hsN), hsplit] at hΦ
  rw [div_le_iff₀ hsN]
  calc _ ≤ _ := hfrob
    _ ≤ Real.sqrt (1 / 2 ^ k) * δ * (Real.sqrt (2 ^ k) * Real.sqrt (2 ^ N)) := hΦ
    _ = Real.sqrt (1 / 2 ^ k) * Real.sqrt (2 ^ k) * δ * Real.sqrt (2 ^ N) := by ring
    _ = δ * Real.sqrt (2 ^ N) := by rw [hsk, one_mul]

theorem coefficient_sum_ge_of_controlledUnitary (hr : 2 ≤ r)
    (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1)) {m : ℕ}
    (π : Fin m → Perm (Fin (k + r ^ 10 * (r ^ 2 + 1)))) (c : Fin m → ℂ)
    {G : Fin m → Fin (k + r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ j i, (1 - (G j i)ᴴ * G j i).PosSemidef)
    (hΦ : frobeniusNorm (controlledUnitary k (determinantUnitary hn) -
        ∑ j, c j • (permutationOperator (π j) * productOperator (G j))) /
      Real.sqrt (2 ^ (k + r ^ 10 * (r ^ 2 + 1))) ≤ Real.sqrt (1 / 2 ^ k) / 3) :
    (2 / 3 - 9 / 2048) * Real.sqrt r.factorial /
      ((r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4)) ≤ ∑ j, ‖c j‖ := by
  rw [div_eq_mul_one_div (Real.sqrt (1 / 2 ^ k))] at hΦ
  obtain ⟨a, τ, R, ha, hR, hΦ'⟩ := exists_compression_expansion _ π c hG hΦ
  have hmain := coefficient_sum_ge hr hn τ (fun j => c j * a j) hR hΦ'
  have hnorm : ∑ j, ‖c j * a j‖ ≤ ∑ j, ‖c j‖ := Finset.sum_le_sum fun j _ => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (ha j)
  have hκ := pow_ten_tolerance_le hr
  have hF : (0 : ℝ) ≤ Real.sqrt r.factorial / ((r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4)) := by
    positivity
  calc (2 / 3 - 9 / 2048) * Real.sqrt r.factorial /
        ((r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4)) =
        (2 / 3 - 9 / 2048) * (Real.sqrt r.factorial /
          ((r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4))) := by ring
    _ ≤ (1 - ((r : ℝ) + 1) ^ 2 / (2 * (r : ℝ) ^ 10) - 1 / 3) * (Real.sqrt r.factorial /
          ((r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4))) :=
        mul_le_mul_of_nonneg_right (by linarith) hF
    _ = (1 - ((r : ℝ) + 1) ^ 2 / (2 * (r : ℝ) ^ 10) - 1 / 3) * Real.sqrt r.factorial /
          ((r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4)) := by ring
    _ ≤ _ := hmain
    _ ≤ _ := hnorm

theorem log_coefficient_bound_ge (hr : 64 ≤ r) :
    (r : ℝ) * Real.log r / 384 ≤ Real.log ((2 / 3 - 9 / 2048) * Real.sqrt r.factorial /
      ((r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4))) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr64 : (64 : ℝ) ≤ r := by exact_mod_cast hr
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hq : (0 : ℝ) < (9 / 8 : ℝ) ^ ((r : ℝ) / 4) := by positivity
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hℓ : 4 ≤ Real.log r := by
    have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_le_log (by norm_num) hr64
    linarith
  have hstir : (r : ℝ) * Real.log r - Real.log r.factorial ≤ r := by
    have h := Real.pow_div_factorial_le_exp (r : ℝ) hr0.le r
    have h' := Real.log_le_log (div_pos (pow_pos hr0 r) hfac) h
    rw [Real.log_exp, Real.log_div (pow_pos hr0 r).ne' hfac.ne', Real.log_pow] at h'
    exact h'
  have hc : (0 : ℝ) < 2 / 3 - 9 / 2048 := by norm_num
  have hsf : 0 < Real.sqrt r.factorial := Real.sqrt_pos.mpr hfac
  have h98 : Real.log (9 / 8 : ℝ) ≤ 1 / 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
    linarith
  have hc0 : -Real.log 2 ≤ Real.log (2 / 3 - 9 / 2048 : ℝ) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_div (mul_pos hc hsf).ne' (mul_pos (pow_pos hr0 5) hq).ne',
    Real.log_mul hc.ne' hsf.ne', Real.log_mul (pow_pos hr0 5).ne' hq.ne', Real.log_sqrt hfac.le,
    Real.log_pow, Real.log_rpow (by norm_num)]
  push_cast
  have hp1 : 4 * (r : ℝ) ≤ r * Real.log r := by nlinarith
  have hp2 : 64 * Real.log r ≤ r * Real.log r := by nlinarith
  have hp3 : (r : ℝ) / 4 * Real.log (9 / 8) ≤ r / 32 := by nlinarith
  linarith

theorem logb_cost_ge_of_controlledUnitary (hr : 2 ≤ r)
    (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1)) {m : ℕ}
    (π : Fin m → Perm (Fin (k + r ^ 10 * (r ^ 2 + 1)))) (c : Fin m → ℂ)
    {G : Fin m → Fin (k + r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ j i, (1 - (G j i)ᴴ * G j i).PosSemidef)
    (hΦ : frobeniusNorm (controlledUnitary k (determinantUnitary hn) -
        ∑ j, c j • (permutationOperator (π j) * productOperator (G j))) /
      Real.sqrt (2 ^ (k + r ^ 10 * (r ^ 2 + 1))) ≤ Real.sqrt (1 / 2 ^ k) / 3) :
    r * Real.logb 2 r / 384 ≤ Real.logb 2 (1 + m + ∑ j, ‖c j‖) := by
  have hS := coefficient_sum_ge_of_controlledUnitary hr hn π c hG hΦ
  have hU := controlledUnitary_mem_unitaryGroup k (determinantUnitary_mem_unitaryGroup hn)
  have hε : Real.sqrt (1 / 2 ^ k) ≤ 1 := by
    calc Real.sqrt (1 / 2 ^ k) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
      _ = 1 := Real.sqrt_one
  have h1 := one_sub_le_sum_norm hU π c hG hΦ
  have hS0 : 2 / 3 ≤ ∑ j, ‖c j‖ := by linarith
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      norm_num at hS0
    · exact h
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_cases hr64 : r < 64
  · have hlr : Real.logb 2 r ≤ 6 := by
      have h64 : Real.logb 2 (64 : ℝ) = 6 := by
        rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
        norm_num
      rw [← h64]
      exact Real.logb_le_logb_of_le one_lt_two hr0 (by exact_mod_cast hr64.le)
    have hlr0 : 0 ≤ Real.logb 2 r :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ r))
    have hr63 : (r : ℝ) ≤ 63 := by exact_mod_cast (by omega : r ≤ 63)
    have h2 : 1 ≤ Real.logb 2 (1 + m + ∑ j, ‖c j‖) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]
      linarith
    have h3 : (r : ℝ) * Real.logb 2 r ≤ 63 * 6 := mul_le_mul hr63 hlr hlr0 (by norm_num)
    linarith
  · have hr64' : 64 ≤ r := by omega
    have hb := log_coefficient_bound_ge hr64'
    have hbpos : 0 < (2 / 3 - 9 / 2048) * Real.sqrt r.factorial /
        ((r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4)) := by
      have : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
      positivity
    have hlogS := Real.log_le_log hbpos hS
    have hSle : ∑ j, ‖c j‖ ≤ 1 + m + ∑ j, ‖c j‖ := by linarith
    have hlogT := Real.log_le_log (by linarith) hSle
    rw [Real.logb, Real.logb, mul_div_assoc', div_div,
      div_le_div_iff₀ (mul_pos hlog2 (by norm_num)) hlog2]
    have hkey : (r : ℝ) * Real.log r ≤ 384 * Real.log (1 + m + ∑ j, ‖c j‖) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hkey hlog2.le]

end ControlledLowerBound

end B0208
