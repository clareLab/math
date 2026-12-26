module

public import B0139.Coupling.Main

@[expose] public section

namespace B0139

open Finset Real

section Law

variable {Ω β γ : Type*} [Fintype Ω] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

omit [Fintype γ] in
theorem law_comp (P : Ω → ℝ) (f : Ω → β) (φ : β → γ) (c : γ) :
    law P (fun ω => φ (f ω)) c = ∑ b ∈ univ.filter (fun b => φ b = c), law P f b := by
  unfold law
  have h : ∀ ω ∈ univ.filter (fun ω => φ (f ω) = c), f ω ∈ univ.filter (fun b => φ b = c) := by
    intro ω hω
    simpa using hω
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun b hb => ?_
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and] at hb ⊢
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨by rw [h]; exact hb, h⟩

theorem entropyNats_comp_eq (P : Ω → ℝ) (f : Ω → β) (Q : β → ℝ) (hQ : ∀ b, law P f b = Q b)
    (φ : β → γ) : entropyNats P (fun ω => φ (f ω)) = entropyNats Q φ := by
  unfold entropyNats
  refine sum_congr rfl fun c _ => ?_
  rw [law_comp]
  congr 1
  exact sum_congr rfl fun b _ => hQ b

theorem entropyNats_comp_injective (P : Ω → ℝ) (f : Ω → β) {φ : β → γ}
    (hφ : Function.Injective φ) : entropyNats P (fun ω => φ (f ω)) = entropyNats P f :=
  entropyNats_congr P fun _ _ => hφ.eq_iff

theorem entropyNats_add_le [Add β] {P : Ω → ℝ} (hP : IsLaw P) (f g : Ω → β) :
    entropyNats P (fun ω => f ω + g ω) ≤ entropyNats P f + entropyNats P g := by
  have h1 : entropyNats P (fun ω => f ω + g ω) ≤ entropyNats P (fun ω => (f ω, g ω)) :=
    entropyNats_le_of_determines hP.1 fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]
  exact h1.trans (entropyNats_pair_le hP f g)

theorem entropyNats_eq_zero_of_eq {P : Ω → ℝ} (hP : IsLaw P) (f : Ω → β) (b : β)
    (h : ∀ ω, 0 < P ω → f ω = b) : entropyNats P f = 0 := by
  have hl : ∀ ω, 0 < P ω → law P f (f ω) = 1 := by
    intro ω hω
    rw [h ω hω, ← hP.2]
    unfold law
    rw [sum_filter]
    refine sum_congr rfl fun ω' _ => ?_
    split_ifs with h'
    · rfl
    · rcases (hP.1 ω').eq_or_lt with h0 | h0
      · exact h0
      · exact absurd (h ω' h0) h'
  rw [entropyNats_of_law_eq hP f 1 hl, log_one, neg_zero]

theorem entropyNats_le_card_mul {P : Ω → ℝ} (hP : IsLaw P) {A : Type*} [Fintype A]
    [DecidableEq A] (f : Ω → A → Fin 2) : entropyNats P f ≤ Fintype.card A * log 2 := by
  have h := entropyNats_le_log_card hP f
  rwa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow, Nat.cast_ofNat] at h

end Law

section Marginal

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ]

omit [DecidableEq β] in
theorem law_fst_eq_sum (P : α × β → ℝ) (a : α) : law P Prod.fst a = ∑ b, P (a, b) := by
  unfold law
  rw [sum_filter, Fintype.sum_prod_type, sum_eq_single a]
  · simp
  · intro a' _ ha
    simp [ha]
  · simp

omit [DecidableEq γ] in
theorem law_fst_fst_eq_sum (P : α × β × γ → ℝ) (a : α) (b : β) :
    law P (fun ω => (ω.1, ω.2.1)) (a, b) = ∑ c, P (a, b, c) := by
  unfold law
  rw [sum_filter, Fintype.sum_prod_type, sum_eq_single a]
  · rw [Fintype.sum_prod_type, sum_eq_single b]
    · simp
    · intro b' _ hb
      simp [hb]
    · simp
  · intro a' _ ha
    simp [ha]
  · simp

omit [DecidableEq β] in
theorem law_fst_snd_eq_sum (P : α × β × γ → ℝ) (a : α) (c : γ) :
    law P (fun ω => (ω.1, ω.2.2)) (a, c) = ∑ b, P (a, b, c) := by
  unfold law
  rw [sum_filter, Fintype.sum_prod_type, sum_eq_single a]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_eq_single c]
    · simp
    · intro c' _ hc
      simp [hc]
    · simp
  · intro a' _ ha
    simp [ha]
  · simp

omit [DecidableEq α] in
theorem law_snd_eq_sum (P : α × β × γ → ℝ) (b : β) (c : γ) :
    law P (fun ω => (ω.2.1, ω.2.2)) (b, c) = ∑ a, P (a, b, c) := by
  unfold law
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (b, c)]
  · simp
  · rintro ⟨b', c'⟩ _ hp
    rw [ite_eq_right_iff]
    intro h
    exact absurd (by simpa using h) hp
  · simp

end Marginal

section Uniform

variable {n : ℕ}

noncomputable def uniformLaw (n : ℕ) : (Fin n → Fin 2) → ℝ := fun _ => 1 / 2 ^ n

theorem sum_one_div_two_pow : ∑ _x : Fin n → Fin 2, (1 : ℝ) / 2 ^ n = 1 := by
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

theorem isLaw_uniformLaw (n : ℕ) : IsLaw (uniformLaw n) :=
  ⟨fun _ => by unfold uniformLaw; positivity, sum_one_div_two_pow⟩

theorem entropyNats_uniformLaw (n : ℕ) : entropyNats (uniformLaw n) id = n * log 2 := by
  rw [entropyNats_of_law_eq (isLaw_uniformLaw n) _ (1 / 2 ^ n) (fun ω _ => ?_)]
  · rw [one_div, log_inv, neg_neg, log_pow]
  · unfold law uniformLaw
    rw [show (univ.filter fun ω' : Fin n → Fin 2 => id ω' = id ω) = {ω} by ext; simp,
      sum_singleton]

theorem fin_two_add_self (a : Fin 2) : a + a = 0 := by
  revert a
  decide

theorem bits_add_self (x : Fin n → Fin 2) : x + x = 0 :=
  funext fun i => fin_two_add_self (x i)

theorem bits_add_add (a b c : Fin n → Fin 2) : a + c = (a + b) + (b + c) := by
  funext i
  simp only [Pi.add_apply]
  generalize a i = p
  generalize b i = q
  generalize c i = r
  revert p q r
  decide

theorem bits_add_eq_add_add (a b c : Fin n → Fin 2) : a + b = (c + a) + (c + b) := by
  funext i
  simp only [Pi.add_apply]
  generalize a i = p
  generalize b i = q
  generalize c i = r
  revert p q r
  decide

theorem bits_add_eq_add_add_add (a b c d : Fin n → Fin 2) :
    c + d = ((c + a) + (a + b)) + (d + b) := by
  funext i
  simp only [Pi.add_apply]
  generalize a i = p
  generalize b i = q
  generalize c i = r
  generalize d i = s
  revert p q r s
  decide

theorem bits_add_eq_add_add_add' (a b c d : Fin n → Fin 2) :
    a + b = ((c + a) + (c + d)) + (d + b) := by
  funext i
  simp only [Pi.add_apply]
  generalize a i = p
  generalize b i = q
  generalize c i = r
  generalize d i = s
  revert p q r s
  decide

end Uniform

section Permutation

variable {n : ℕ}

def permuteCoords (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun j => x (σ.symm j)

theorem permuteCoords_one (x : Fin n → Fin 2) : permuteCoords 1 x = x := rfl

theorem permuteCoords_mul (σ τ : Equiv.Perm (Fin n)) (x : Fin n → Fin 2) :
    permuteCoords (σ * τ) x = permuteCoords σ (permuteCoords τ x) := by
  funext j
  simp [permuteCoords, Equiv.Perm.mul_def]

theorem permuteCoords_add (σ : Equiv.Perm (Fin n)) (x y : Fin n → Fin 2) :
    permuteCoords σ (x + y) = permuteCoords σ x + permuteCoords σ y := rfl

theorem permuteCoords_inv_apply (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin 2) :
    permuteCoords σ⁻¹ (permuteCoords σ x) = x := by
  rw [← permuteCoords_mul, inv_mul_cancel, permuteCoords_one]

theorem permuteCoords_apply_inv (σ : Equiv.Perm (Fin n)) (x : Fin n → Fin 2) :
    permuteCoords σ (permuteCoords σ⁻¹ x) = x := by
  rw [← permuteCoords_mul, mul_inv_cancel, permuteCoords_one]

def permuteCoordsEquiv (σ : Equiv.Perm (Fin n)) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun := permuteCoords σ
  invFun := permuteCoords σ⁻¹
  left_inv := permuteCoords_inv_apply σ
  right_inv := permuteCoords_apply_inv σ

theorem permuteCoords_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (permuteCoords σ) :=
  (permuteCoordsEquiv σ).injective

theorem exists_subset_separated (γ : Equiv.Perm (Fin n)) :
    ∀ R : Finset (Fin n), (∀ i ∈ R, γ i ≠ i) →
      ∃ A ⊆ R, (∀ a ∈ A, γ.symm a ∉ A) ∧ R.card ≤ 3 * A.card := by
  intro R
  induction R using Finset.strongInduction with
  | H R ih =>
  intro hR
  rcases R.eq_empty_or_nonempty with hR0 | ⟨a, ha⟩
  · exact ⟨∅, empty_subset _, by simp, by simp [hR0]⟩
  · set R' := ((R.erase a).erase (γ a)).erase (γ.symm a) with hR'
    have hmem : ∀ x, x ∈ R' ↔ x ≠ γ.symm a ∧ x ≠ γ a ∧ x ≠ a ∧ x ∈ R := by
      intro x
      simp [hR', mem_erase]
    have hsub : R' ⊆ R := fun x hx => ((hmem x).mp hx).2.2.2
    have hss : R' ⊂ R :=
      (ssubset_iff_of_subset hsub).mpr ⟨a, ha, fun h => ((hmem a).mp h).2.2.1 rfl⟩
    obtain ⟨A, hAR, hA, hc⟩ := ih R' hss fun i hi => hR i (hsub hi)
    have haA : a ∉ A := fun h => ((hmem a).mp (hAR h)).2.2.1 rfl
    refine ⟨insert a A, insert_subset ha (hAR.trans hsub), ?_, ?_⟩
    · intro b hb
      rcases mem_insert.mp hb with hba | hb
      · intro h
        rw [hba] at h
        rcases mem_insert.mp h with h | h
        · have h2 : a = γ a := by
            have := congrArg γ h
            rw [Equiv.apply_symm_apply] at this
            exact this
          exact hR a ha h2.symm
        · exact ((hmem _).mp (hAR h)).1 rfl
      · intro h
        rcases mem_insert.mp h with h | h
        · have h2 : b = γ a := by
            rw [← h, Equiv.apply_symm_apply]
          exact ((hmem b).mp (hAR hb)).2.1 h2
        · exact hA b hb h
    · have h1 : R.card - 1 ≤ (R.erase a).card := pred_card_le_card_erase
      have h2 : (R.erase a).card - 1 ≤ ((R.erase a).erase (γ a)).card := pred_card_le_card_erase
      have h3 : ((R.erase a).erase (γ a)).card - 1 ≤ R'.card := pred_card_le_card_erase
      rw [card_insert_of_notMem haA]
      omega

theorem entropyNats_permuteCoords_add_le (γ : Equiv.Perm (Fin n)) :
    entropyNats (uniformLaw n) (fun x => permuteCoords γ x + x) ≤
      (univ.filter fun i => γ i ≠ i).card * log 2 := by
  set M := univ.filter fun i => γ i ≠ i with hM
  have hP := isLaw_uniformLaw n
  have h1 : entropyNats (uniformLaw n) (fun x => permuteCoords γ x + x) ≤
      entropyNats (uniformLaw n) (fun x => fun j : M => (permuteCoords γ x + x) j) := by
    refine entropyNats_le_of_determines hP.1 fun x x' h => ?_
    funext j
    show (permuteCoords γ x + x) j = (permuteCoords γ x' + x') j
    by_cases hj : j ∈ M
    · exact congrFun h ⟨j, hj⟩
    · have hγ : γ.symm j = j := by
        simp only [hM, mem_filter, mem_univ, true_and, ne_eq, not_not] at hj
        exact γ.symm_apply_eq.mpr hj.symm
      simp only [Pi.add_apply, permuteCoords, hγ, fin_two_add_self]
  have h2 := entropyNats_le_card_mul hP (fun x => fun j : M => (permuteCoords γ x + x) j)
  rw [Fintype.card_coe] at h2
  exact h1.trans h2

theorem card_mul_le_entropyNats_permuteCoords_add (γ : Equiv.Perm (Fin n)) :
    ((univ.filter fun i => γ i ≠ i).card : ℝ) * log 2 ≤
      3 * entropyNats (uniformLaw n) (fun x => permuteCoords γ x + x) := by
  obtain ⟨A, -, hA, hcard⟩ := exists_subset_separated γ (univ.filter fun i => γ i ≠ i)
    fun i hi => (mem_filter.mp hi).2
  have hP := isLaw_uniformLaw n
  have h1 : entropyNats (uniformLaw n) id ≤ entropyNats (uniformLaw n)
      (fun x => (permuteCoords γ x + x, fun j : ↥(Aᶜ) => x j)) := by
    refine entropyNats_le_of_determines hP.1 fun x x' h => ?_
    simp only [Prod.mk.injEq] at h
    obtain ⟨e1, e2⟩ := h
    funext j
    show x j = x' j
    by_cases hj : j ∈ A
    · have hs : γ.symm j ∉ A := hA j hj
      have e3 := congrFun e1 j
      have e4 : x (γ.symm j) = x' (γ.symm j) := congrFun e2 ⟨γ.symm j, mem_compl.mpr hs⟩
      simp only [Pi.add_apply, permuteCoords, e4] at e3
      exact add_left_cancel e3
    · exact congrFun e2 ⟨j, mem_compl.mpr hj⟩
  have h2 := entropyNats_pair_le hP (fun x => permuteCoords γ x + x)
    (fun x => fun j : ↥(Aᶜ) => x j)
  have h3 := entropyNats_le_card_mul hP (fun x => fun j : ↥(Aᶜ) => x j)
  rw [Fintype.card_coe] at h3
  rw [entropyNats_uniformLaw] at h1
  have h4 : ((Aᶜ).card : ℝ) + A.card = n := by
    have := card_compl_add_card A
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h5 : ((univ.filter fun i => γ i ≠ i).card : ℝ) ≤ 3 * A.card := by exact_mod_cast hcard
  have hl : 0 < log 2 := log_pos one_lt_two
  nlinarith [mul_le_mul_of_nonneg_right h5 hl.le]

noncomputable def permEntropy (α β : Equiv.Perm (Fin n)) : ℝ :=
  entropyNats (uniformLaw n) (fun x => permuteCoords α x + permuteCoords β x)

theorem permEntropy_eq (α β : Equiv.Perm (Fin n)) :
    permEntropy α β = entropyNats (uniformLaw n) (fun x => permuteCoords (β⁻¹ * α) x + x) := by
  unfold permEntropy
  rw [← entropyNats_comp_injective (uniformLaw n)
    (fun x => permuteCoords α x + permuteCoords β x) (permuteCoords_injective β⁻¹)]
  refine congrArg (entropyNats (uniformLaw n)) (funext fun x => ?_)
  show permuteCoords β⁻¹ (permuteCoords α x + permuteCoords β x) = _
  rw [permuteCoords_add, ← permuteCoords_mul, ← permuteCoords_mul, inv_mul_cancel,
    permuteCoords_one]

theorem filter_mul_ne_eq (α β : Equiv.Perm (Fin n)) :
    (univ.filter fun i => (β⁻¹ * α) i ≠ i) = univ.filter fun i => α i ≠ β i := by
  refine filter_congr fun i _ => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, ne_eq, Equiv.symm_apply_eq]

theorem permEntropy_le (α β : Equiv.Perm (Fin n)) :
    permEntropy α β ≤ (univ.filter fun i => α i ≠ β i).card * log 2 := by
  rw [permEntropy_eq, ← filter_mul_ne_eq]
  exact entropyNats_permuteCoords_add_le _

theorem card_le_permEntropy (α β : Equiv.Perm (Fin n)) :
    ((univ.filter fun i => α i ≠ β i).card : ℝ) * log 2 ≤ 3 * permEntropy α β := by
  rw [permEntropy_eq, ← filter_mul_ne_eq]
  exact card_mul_le_entropyNats_permuteCoords_add _

end Permutation

end B0139
