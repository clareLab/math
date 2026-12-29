module

public import B0179.Transport.Joint

@[expose] public noncomputable section

namespace B0179

open B0177

open PPFormula Matrix

universe u

namespace PPFormula

open B0177.PPFormula

variable {R : Type u} [Ring R] {n k : ℕ} (r : SylvesterRank R)

def layer (A U : RM R n n) (Y : Fin k → RM R n n) (a : Fin k → ℕ) : PPFormula R (Fin n) :=
  kerInf ((1 - A) :: List.ofFn fun i => Y i - U ^ a i)

variable {M : Type*} [AddCommGroup M] [Module R M]

theorem mem_layer_sol (A U : RM R n n) (Y : Fin k → RM R n n) (a : Fin k → ℕ)
    (x : Fin n → M) : x ∈ (layer A U Y a).sol M ↔
      smulVec A x = x ∧ ∀ i, smulVec (Y i) x = smulVec (U ^ a i) x := by
  rw [layer, mem_kerInf_sol, List.forall_mem_cons, List.forall_mem_ofFn_iff, sub_smulVec,
    one_smulVec, sub_eq_zero, eq_comm]
  simp only [sub_smulVec, sub_eq_zero]

theorem imageDim_congr (V : PPFormula R (Fin n)) {A B : RM R n n}
    (h : ∀ (M : Type u) [AddCommGroup M] [Module R M] (x : Fin n → M),
      x ∈ V.sol M → smulVec A x = smulVec B x) : imageDim r V A = imageDim r V B := by
  refine dim_eq_of_sol_eq r fun M _ _ => ?_
  ext z
  rw [mem_map_sol, mem_map_sol]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (h M x hx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, h M x hx⟩

variable (V : PPFormula R (Fin n))

theorem imageDim_le_of_eq_add (A B C : RM R n n)
    (h : ∀ (M : Type u) [AddCommGroup M] [Module R M] (x : Fin n → M),
      x ∈ V.sol M → smulVec A x = smulVec (B + C) x) :
    imageDim r V A ≤ r.rank B + r.rank C :=
  (imageDim_le_of_eq r V h).trans (r.rank_add_le _ _)

theorem imageDim_support_le (A B J : RM R n n) (hV : V.Implies (ker (1 - B))) :
    imageDim r V ((1 - A) * J) ≤ r.rank (J - A * J * B) := by
  refine imageDim_le_of_eq r V fun M _ _ x hx => ?_
  have hb := hV M hx
  rw [mem_ker_sol, sub_smulVec, one_smulVec, sub_eq_zero] at hb
  simp only [mul_smulVec, sub_smulVec, one_smulVec]
  rw [← hb]

theorem imageDim_inverse_le (B J L : RM R n n) (hV : V.Implies (ker (1 - B))) :
    imageDim r V (1 - L * J) ≤ r.rank (B - L * J) := by
  refine imageDim_le_of_eq r V fun M _ _ x hx => ?_
  have hb := hV M hx
  rw [mem_ker_sol, sub_smulVec, one_smulVec, sub_eq_zero] at hb
  rw [sub_smulVec, sub_smulVec, one_smulVec, ← hb]

theorem imageDim_init_le (U Y J : RM R n n) :
    imageDim r V ((Y - U ^ 0) * J) ≤ r.rank (Y * J - J) := by
  rw [pow_zero, Matrix.sub_mul, Matrix.one_mul]
  exact imageDim_le_rank r V _

theorem dim_le_branch (A B B' : RM R n n) (hV : V.Implies (ker (1 - A))) :
    V.dim r ≤ (V.inf (ker (1 - B))).dim r + r.rank (A - B - B') + imageDim r V B' := by
  have h₁ := dim_le_inf_ker_add r V (1 - B)
  have h₂ : imageDim r V (1 - B) = imageDim r V ((A - B - B') + B') :=
    imageDim_congr r V fun M _ _ x hx => by
      have ha := hV M hx
      rw [mem_ker_sol, sub_smulVec, one_smulVec, sub_eq_zero] at ha
      rw [sub_smulVec, one_smulVec, add_smulVec, sub_smulVec, sub_smulVec]
      nth_rewrite 1 [ha]
      abel
  have h₃ := imageDim_add r V (A - B - B') B'
  have h₄ := imageDim_le_rank r V (A - B - B')
  change V.dim r ≤ _ + imageDim r V (1 - B) at h₁
  linarith

theorem sum_dim_le_layer {σ : Type*} [Fintype σ] [DecidableEq σ]
    (V : σ → PPFormula R (Fin n)) (B J L : σ → RM R n n) (A U : RM R n n)
    (Y : Fin k → RM R n n) (a : Fin k → ℕ) {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hB : ∀ s, (V s).Implies (ker (1 - B s)))
    (hsupp : ∀ s, r.rank (J s - A * J s * B s) ≤ δ)
    (hinv : ∀ s, r.rank (B s - L s * J s) ≤ δ)
    (hoff : ∀ s t, s ≠ t → r.rank (L s * J t) ≤ δ)
    (htr : ∀ s i, imageDim r (V s) ((Y i - U ^ a i) * J s) ≤ ε) :
    ∑ s, (V s).dim r ≤ (layer A U Y a).dim r +
      Fintype.card σ * ((Fintype.card σ + 3) * δ + k * ε) := by
  have h := sum_dim_le r V J L ((1 - A) :: List.ofFn fun i => Y i - U ^ a i)
  rw [List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn] at h
  have e₁ : ∀ s, 2 * imageDim r (V s) (1 - L s * J s) +
      ∑ t ∈ Finset.univ.erase s, imageDim r (V t) (L s * J t) ≤
        (Fintype.card σ + 2) * δ := by
    intro s
    have h₁ := (imageDim_inverse_le r (V s) (B s) (J s) (L s) (hB s)).trans (hinv s)
    have h₂ : ∑ t ∈ Finset.univ.erase s, imageDim r (V t) (L s * J t) ≤
        ∑ t ∈ Finset.univ.erase s, δ :=
      Finset.sum_le_sum fun t ht =>
        ((imageDim_le_rank r (V t) _).trans (hoff s t (Finset.ne_of_mem_erase ht).symm))
    rw [Finset.sum_const, nsmul_eq_mul] at h₂
    have h₃ : ((Finset.univ.erase s).card : ℝ) ≤ Fintype.card σ := by
      exact_mod_cast (Finset.card_erase_le).trans (Finset.card_univ).le
    have h₄ := mul_le_mul_of_nonneg_right h₃ hδ
    linarith
  have e₂ : ∑ s, imageDim r (V s) ((1 - A) * J s) ≤ Fintype.card σ * δ := by
    have := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) =>
      (imageDim_support_le r (V s) A (B s) (J s) (hB s)).trans (hsupp s)
    rwa [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at this
  have e₃ : ∑ i, ∑ s, imageDim r (V s) ((Y i - U ^ a i) * J s) ≤
      k * (Fintype.card σ * ε) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => htr s i
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have e₄ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => e₁ s
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at e₄
  simp only [Function.comp_def] at h
  have hl : layer A U Y a = kerInf ((1 - A) :: List.ofFn fun i => Y i - U ^ a i) := rfl
  rw [hl]
  nlinarith

variable (U Y J : RM R n n) (a : ℕ) (hV : V.Implies (ker (Y - U ^ a)))

include hV

theorem imageDim_copy_le :
    imageDim r V ((Y - U ^ a) * J) ≤ r.rank (Y * J - J * Y) + a * r.rank (U * J - J * U) := by
  refine (imageDim_le_of_eq_add r V _ (Y * J - J * Y) (-(U ^ a * J - J * U ^ a))
    fun M _ _ x hx => ?_).trans ?_
  · have hy := hV M hx
    rw [mem_ker_sol, sub_smulVec, sub_eq_zero] at hy
    simp only [mul_smulVec, sub_smulVec, add_smulVec, neg_smulVec, hy]
    abel
  · rw [r.rank_neg]
    exact add_le_add le_rfl (SylvesterRank.rank_pow_commutator r U J a)

theorem imageDim_shift_le :
    imageDim r V ((Y - U ^ (a + 1)) * J) ≤
      r.rank (Y * J - J * U * Y) + (a + 1 : ℝ) * r.rank (U * J - J * U) := by
  refine (imageDim_le_of_eq_add r V _ (Y * J - J * U * Y) (-(U ^ (a + 1) * J - J * U ^ (a + 1)))
    fun M _ _ x hx => ?_).trans ?_
  · have hy := hV M hx
    rw [mem_ker_sol, sub_smulVec, sub_eq_zero] at hy
    simp only [pow_succ' U a, mul_smulVec, sub_smulVec, add_smulVec, neg_smulVec, hy]
    abel
  · rw [r.rank_neg]
    have := SylvesterRank.rank_pow_commutator r U J (a + 1)
    push_cast at this
    exact add_le_add le_rfl this

theorem imageDim_unshift_le (W : RM R n n) (c : ℕ) (hc : a = c + 1) :
    imageDim r V ((Y - U ^ c) * J) ≤
      r.rank (Y * J - J * W * Y) + r.rank (1 - W * U) + c * r.rank (U * J - J * U) := by
  subst hc
  have he : imageDim r V ((Y - U ^ c) * J) ≤
      r.rank (Y * J - J * W * Y + -(J * U ^ c - J * W * U * U ^ c)) +
        r.rank (-(U ^ c * J - J * U ^ c)) := by
    refine imageDim_le_of_eq_add r V _ _ _ fun M _ _ x hx => ?_
    have hy := hV M hx
    rw [mem_ker_sol, sub_smulVec, sub_eq_zero] at hy
    simp only [pow_succ' U c, mul_smulVec, sub_smulVec, add_smulVec, neg_smulVec, hy]
    abel
  rw [show J * U ^ c - J * W * U * U ^ c = J * (1 - W * U) * U ^ c by noncomm_ring] at he
  refine he.trans ?_
  rw [r.rank_neg]
  have h₁ := r.rank_add_le (Y * J - J * W * Y) (-(J * (1 - W * U) * U ^ c))
  rw [r.rank_neg] at h₁
  have h₂ := (r.rank_mul_le_left (J * (1 - W * U)) (U ^ c)).trans
    (r.rank_mul_le_right J (1 - W * U))
  have h₃ := SylvesterRank.rank_pow_commutator r U J c
  linarith

end PPFormula

end B0179
