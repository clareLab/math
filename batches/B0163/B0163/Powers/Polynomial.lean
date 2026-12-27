module

public import B0163.Subspace.MatrixAction
public import B0163.Subspace.Nested

@[expose] public section

namespace B0163

open Matrix Module

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

def powerAction (T : GL ι K) (g : Multiplicative ℤ) :
    ((ι → K) × (ι → K)) ≃ₗ[K] ((ι → K) × (ι → K)) :=
  (unitsToLinearEquiv (T ^ Multiplicative.toAdd g)).prodCongr
    (unitsToLinearEquiv (T ^ Multiplicative.toAdd g))

theorem powerAction_apply (T : GL ι K) (g : Multiplicative ℤ) (x : (ι → K) × (ι → K)) :
    powerAction T g x = (((T ^ Multiplicative.toAdd g : GL ι K) : Matrix ι ι K) *ᵥ x.1,
      ((T ^ Multiplicative.toAdd g : GL ι K) : Matrix ι ι K) *ᵥ x.2) :=
  rfl

theorem powerAction_proportional (T : GL ι K) (g h : Multiplicative ℤ) :
    ∃ c : K, c ≠ 0 ∧ ∀ x, powerAction T (g * h) x = c • powerAction T g (powerAction T h x) :=
  ⟨1, one_ne_zero, fun x => by simp [powerAction_apply, zpow_add, Matrix.mulVec_mulVec]⟩

abbrev powerSubspaceAction (T : GL ι K) (g : Multiplicative ℤ)
    (Y : Submodule K ((ι → K) × (ι → K))) : Submodule K ((ι → K) × (ι → K)) :=
  Y.map (powerAction T g : ((ι → K) × (ι → K)) →ₗ[K] ((ι → K) × (ι → K)))

theorem isSubspaceAction_power (T : GL ι K) : IsSubspaceAction (powerSubspaceAction T) :=
  isSubspaceAction_of_proportional (powerAction T) (powerAction_proportional T)

def powerSpan (T : GL ι K) (L : Submodule K ((ι → K) × (ι → K))) :
    ℕ → Submodule K ((ι → K) × (ι → K))
  | 0 => L
  | J + 1 => L ⊔ powerSubspaceAction T (Multiplicative.ofAdd 1) (powerSpan T L J)

theorem powerSpan_zero (T : GL ι K) (L : Submodule K ((ι → K) × (ι → K))) :
    powerSpan T L 0 = L :=
  rfl

theorem powerSpan_succ (T : GL ι K) (L : Submodule K ((ι → K) × (ι → K))) (J : ℕ) :
    powerSpan T L (J + 1) =
      L ⊔ powerSubspaceAction T (Multiplicative.ofAdd 1) (powerSpan T L J) :=
  rfl

theorem le_powerSpan (T : GL ι K) (L : Submodule K ((ι → K) × (ι → K))) (J : ℕ) :
    L ≤ powerSpan T L J := by
  cases J with
  | zero => exact le_rfl
  | succ J => exact le_sup_left

theorem finrank_powerSpan_succ (T : GL ι K) (L : Submodule K ((ι → K) × (ι → K))) (J : ℕ) :
    finrank K (powerSpan T L (J + 1)) +
        finrank K ↥(L ⊓ powerSubspaceAction T (Multiplicative.ofAdd 1) L) ≤
      finrank K L + finrank K (powerSpan T L J) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq L
    (powerSubspaceAction T (Multiplicative.ofAdd 1) (powerSpan T L J))
  have h2 : finrank K (powerSubspaceAction T (Multiplicative.ofAdd 1) (powerSpan T L J)) =
      finrank K (powerSpan T L J) := (isSubspaceAction_power T).finrank_eq _ _
  have h3 : L ⊓ powerSubspaceAction T (Multiplicative.ofAdd 1) L ≤
      L ⊓ powerSubspaceAction T (Multiplicative.ofAdd 1) (powerSpan T L J) :=
    inf_le_inf_left _ (Submodule.map_mono (le_powerSpan T L J))
  have h4 := Submodule.finrank_mono h3
  rw [powerSpan_succ]
  omega

theorem power_le_powerSpan (T : GL ι K) (L : Submodule K ((ι → K) × (ι → K))) (J : ℕ) :
    ∀ j ≤ J, powerSubspaceAction T (Multiplicative.ofAdd (j : ℤ)) L ≤ powerSpan T L J := by
  have ha := isSubspaceAction_power T
  induction J with
  | zero =>
    intro j hj
    rw [Nat.le_zero.1 hj, Nat.cast_zero, ofAdd_zero, ha.one]
    exact le_rfl
  | succ J ih =>
    intro j hj
    rcases j with _ | j
    · rw [Nat.cast_zero, ofAdd_zero, ha.one]
      exact le_powerSpan T L _
    · have e : Multiplicative.ofAdd ((j + 1 : ℕ) : ℤ) =
          Multiplicative.ofAdd 1 * Multiplicative.ofAdd (j : ℤ) := by
        rw [← ofAdd_add]
        push_cast
        ring_nf
      rw [e, ← ha.mul, powerSpan_succ]
      exact le_sup_of_le_right (Submodule.map_mono (ih j (by omega)))

omit [DecidableEq ι] in
theorem sum_smul_mulVec {s : Finset ℕ} (u : ℕ → K) (M : ℕ → Matrix ι ι K) (v : ι → K) :
    (∑ j ∈ s, u j • M j) *ᵥ v = ∑ j ∈ s, u j • (M j *ᵥ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, Matrix.smul_mulVec,
      ih]

theorem polynomial_map_le_powerSpan (T : GL ι K) (L : Submodule K ((ι → K) × (ι → K))) (J : ℕ)
    (u : ℕ → K) :
    L.map ((∑ j ∈ Finset.range (J + 1), u j • ((T ^ j : GL ι K) : Matrix ι ι K)).mulVecLin.prodMap
      (∑ j ∈ Finset.range (J + 1), u j • ((T ^ j : GL ι K) : Matrix ι ι K)).mulVecLin) ≤
      powerSpan T L J := by
  rintro _ ⟨x, hx, rfl⟩
  have key : ∀ s ⊆ Finset.range (J + 1),
      ((∑ j ∈ s, u j • ((T ^ j : GL ι K) : Matrix ι ι K)) *ᵥ x.1,
        (∑ j ∈ s, u j • ((T ^ j : GL ι K) : Matrix ι ι K)) *ᵥ x.2) ∈ powerSpan T L J := by
    intro s hs
    rw [sum_smul_mulVec, sum_smul_mulVec]
    have e : ((∑ j ∈ s, u j • (((T ^ j : GL ι K) : Matrix ι ι K) *ᵥ x.1)),
        (∑ j ∈ s, u j • (((T ^ j : GL ι K) : Matrix ι ι K) *ᵥ x.2))) =
        ∑ j ∈ s, u j • powerAction T (Multiplicative.ofAdd (j : ℤ)) x := by
      refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum, powerAction_apply]
    rw [e]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 (hs hj))
    exact power_le_powerSpan T L J j hjJ ⟨x, hx, rfl⟩
  exact key _ subset_rfl

theorem rank_commutator_polynomial_le (X : Matrix ι ι K) (T : GL ι K) (m h₀ : ℕ) (hm : 16 ≤ m)
    (hX : ∀ j < m, (X * ((T ^ j : GL ι K) : Matrix ι ι K) -
      ((T ^ j : GL ι K) : Matrix ι ι K) * X).rank ≤ h₀) (u : ℕ → K) :
    (X * (∑ j ∈ Finset.range (m + 1), u j • ((T ^ j : GL ι K) : Matrix ι ι K)) -
      (∑ j ∈ Finset.range (m + 1), u j • ((T ^ j : GL ι K) : Matrix ι ι K)) * X).rank ≤
        134 * h₀ := by
  classical
  set p := ∑ j ∈ Finset.range (m + 1), u j • ((T ^ j : GL ι K) : Matrix ι ι K) with hp
  have ha := isSubspaceAction_power T
  set W := X.mulVecLin.graph with hW
  set Q : Finset (Multiplicative ℤ) :=
    (Finset.range m).image fun j : ℕ => Multiplicative.ofAdd (j : ℤ) with hQ
  have hinj : Function.Injective fun j : ℕ => Multiplicative.ofAdd (j : ℤ) := fun a b h => by
    have : (a : ℤ) = b := Multiplicative.ofAdd.injective h
    exact_mod_cast this
  have hQcard : Q.card = m := by
    rw [hQ, Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hQne : Q.Nonempty := by
    rw [← Finset.card_pos, hQcard]
    omega
  have hρ : ∀ g ∈ Q, finrank K W ≤ finrank K ↥(W ⊓ powerSubspaceAction T g W) + h₀ := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hg
    have h1 := finrank_graph_le_inf_map X (T ^ Multiplicative.toAdd (Multiplicative.ofAdd (j : ℤ)))
    have h2 : ((((T ^ Multiplicative.toAdd (Multiplicative.ofAdd (j : ℤ)) : GL ι K)) :
        Matrix ι ι K) * X - X * ((T ^ Multiplicative.toAdd (Multiplicative.ofAdd (j : ℤ)) :
          GL ι K) : Matrix ι ι K)).rank ≤ h₀ := by
      rw [toAdd_ofAdd, zpow_natCast, rank_sub_comm]
      exact hX j (Finset.mem_range.1 hj)
    exact h1.trans (Nat.add_le_add_left h2 _)
  set P : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd 1} with hP
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hPQ : ∀ v ∈ P, (((Q.image (v * ·)) \ Q).card : ℝ) ≤ (1 / m : ℝ) * Q.card := by
    intro v hv
    rw [Finset.mem_singleton.1 hv, hQcard, one_div, inv_mul_cancel₀ hm0.ne']
    have hsub : (Q.image (Multiplicative.ofAdd 1 * ·)) \ Q ⊆
        {Multiplicative.ofAdd (m : ℤ)} := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx1
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
      have hjm := Finset.mem_range.1 hj
      rw [Finset.mem_singleton]
      by_cases hj1 : j + 1 < m
      · exfalso
        apply hx2
        refine Finset.mem_image.2 ⟨j + 1, Finset.mem_range.2 hj1, ?_⟩
        rw [← ofAdd_add]
        push_cast
        ring_nf
      · have hjm' : j + 1 = m := by omega
        rw [← ofAdd_add, ← hjm']
        push_cast
        ring_nf
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    exact_mod_cast this
  have hδ0 : (0 : ℝ) < 1 / m := by positivity
  have hδ1 : (1 / m : ℝ) ≤ 1 / 16 := by
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  obtain ⟨Lm, L, Lp, h1, h2, h3, h4, h5⟩ :=
    ha.exists_nested_triple W hQne h₀ hρ P hδ0 hδ1 hPQ
  obtain ⟨h3a, h3b⟩ := h3 (Multiplicative.ofAdd 1) (Finset.mem_singleton_self _)
  set TL := powerSubspaceAction T (Multiplicative.ofAdd 1) L with hTL
  have hTLr : finrank K TL = finrank K L := ha.finrank_eq _ _
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq L TL
  have hsupLp := Submodule.finrank_mono (sup_le h2 h3b)
  have hinfLm := Submodule.finrank_mono (le_inf h1 h3a)
  have hli : finrank K ↥(L ⊓ TL) ≤ finrank K L := Submodule.finrank_mono inf_le_left
  have hgrow : ∀ J, finrank K (powerSpan T L J) + J * finrank K ↥(L ⊓ TL) ≤
      finrank K L + J * finrank K L := by
    intro J
    induction J with
    | zero =>
      simp only [powerSpan_zero, zero_mul, add_zero]
      exact le_rfl
    | succ J ih =>
      have := finrank_powerSpan_succ T L J
      rw [add_mul, one_mul, add_mul, one_mul]
      linarith
  have hcomm := finrank_range_commutator_add_le X.mulVecLin p.mulVecLin L (powerSpan T L m)
    (le_powerSpan T L m) (polynomial_map_le_powerSpan T L m u)
  have hrange : finrank K (LinearMap.range (p.mulVecLin ∘ₗ X.mulVecLin - X.mulVecLin ∘ₗ
      p.mulVecLin)) = (X * p - p * X).rank := by
    rw [rank_sub_comm]
    unfold Matrix.rank
    rw [← mulVecLin_sub, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]
  rw [hrange, Module.finrank_fintype_fun_eq_card] at hcomm
  have hWr : finrank K W = Fintype.card ι := finrank_matrix_graph X
  rw [hWr] at h4
  have hg := hgrow m
  have hm5 := mul_le_mul_of_nonneg_left h5 hm0.le
  have e5 : (m : ℝ) * (256 * h₀ * (1 / m)) = 256 * h₀ := by field_simp
  rw [e5] at hm5
  have c1 : ((X * p - p * X).rank : ℝ) + 2 * finrank K ↥(W ⊓ L) ≤
      Fintype.card ι + finrank K (powerSpan T L m) := by exact_mod_cast hcomm
  have c2 : (finrank K (powerSpan T L m) : ℝ) + m * finrank K ↥(L ⊓ TL) ≤
      finrank K L + m * finrank K L := by exact_mod_cast hg
  have c3 : (finrank K ↥(L ⊔ TL) : ℝ) + finrank K ↥(L ⊓ TL) = finrank K L + finrank K L := by
    rw [hTLr] at hsup
    exact_mod_cast hsup
  have c4 : (finrank K ↥(L ⊔ TL) : ℝ) ≤ finrank K Lp := by exact_mod_cast hsupLp
  have c5 : (finrank K Lm : ℝ) ≤ finrank K ↥(L ⊓ TL) := by exact_mod_cast hinfLm
  have c6 : (m : ℝ) * (finrank K L - finrank K ↥(L ⊓ TL)) ≤ 128 * h₀ := by
    have : (m : ℝ) * (2 * (finrank K L - finrank K ↥(L ⊓ TL))) ≤
        (m : ℝ) * (finrank K Lp - finrank K Lm) :=
      mul_le_mul_of_nonneg_left (by linarith) hm0.le
    nlinarith
  have hfin : ((X * p - p * X).rank : ℝ) ≤ 134 * h₀ := by
    have hh0 : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg _
    nlinarith
  exact_mod_cast hfin

end B0163
