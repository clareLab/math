module

public import B0139.Entropy.Pairing
public import B0139.Statements.Main

@[expose] public section

namespace B0139

open Finset Real Statements

variable {n q : ℕ} {P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ}

theorem entropy_eq {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β] (b : ℝ) (P : Ω → ℝ)
    (f : Ω → β) : Statements.entropy b P f = entropyNats P f / log b := rfl

theorem condEntropy_eq {Ω β γ : Type*} [Fintype Ω] [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] (b : ℝ) (P : Ω → ℝ) (f : Ω → β) (g : Ω → γ) :
    Statements.condEntropy b P f g =
      (entropyNats P (fun ω => (f ω, g ω)) - entropyNats P g) / log b := by
  rw [Statements.condEntropy, entropy_eq, entropy_eq, sub_div]

theorem isLaw_of_isUniformCoupling (hU : IsUniformCoupling q n P) (hq : 1 ≤ q) : IsLaw P := by
  refine ⟨hU.1, ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [hU.2.1]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  push_cast
  field_simp

theorem law_fst (hU : IsUniformCoupling q n P) (x : Fin n → Fin q) :
    law P Prod.fst x = 1 / (q : ℝ) ^ n := by
  rw [← hU.2.1 x]
  unfold law
  rw [sum_filter, Fintype.sum_prod_type, sum_eq_single x]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

theorem law_snd_perm (hU : IsUniformCoupling q n P) (σ : Equiv.Perm (Fin n))
    (y : Fin n → Fin q) : law P (fun ω => fun i => ω.2 (σ i)) y = 1 / (q : ℝ) ^ n := by
  rw [← hU.2.2 (fun j => y (σ.symm j))]
  unfold law
  rw [sum_filter, Fintype.sum_prod_type, sum_comm, sum_eq_single (fun j => y (σ.symm j))]
  · refine sum_congr rfl fun a _ => ?_
    have h : (fun i => (a, fun j => y (σ.symm j)).2 (σ i)) = y := by
      funext i
      simp
    simp only [h, ite_true]
  · intro b _ hb
    refine sum_eq_zero fun a _ => ite_eq_right_iff.mpr fun h => absurd (funext fun j => by
      simpa using congrFun h (σ.symm j)) hb
  · simp

def coupledFamily (σ : Equiv.Perm (Fin n)) (ω : (Fin n → Fin q) × (Fin n → Fin q)) :
    Fin n ⊕ Fin n → Fin q :=
  Sum.elim ω.1 fun i => ω.2 (σ i)

theorem restrict_coupledFamily_iff (σ : Equiv.Perm (Fin n)) (I J : Finset (Fin n))
    (ω ω' : (Fin n → Fin q) × (Fin n → Fin q)) :
    ((∀ i ∈ I, ω.1 i = ω'.1 i) ∧ ∀ j ∈ J, ω.2 (σ j) = ω'.2 (σ j)) ↔
      ∀ x ∈ I.disjSum J, coupledFamily σ ω x = coupledFamily σ ω' x := by
  constructor
  · rintro ⟨h1, h2⟩ x hx
    rcases x with a | b
    · exact h1 a (by simpa using hx)
    · exact h2 b (by simpa using hx)
  · intro h
    exact ⟨fun i hi => h (Sum.inl i) (by simpa using hi),
      fun j hj => h (Sum.inr j) (by simpa using hj)⟩

variable (hU : IsUniformCoupling q n P) (hq : 1 ≤ q)

include hU hq in
theorem setEntropy_left (σ : Equiv.Perm (Fin n)) (I : Finset (Fin n)) :
    setEntropy P (coupledFamily σ) (I.disjSum ∅) = I.card * log q := by
  have hP := isLaw_of_isUniformCoupling hU hq
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hK : setEntropy P (coupledFamily σ) (univ.disjSum ∅) =
      ((univ : Finset (Fin n)).disjSum (∅ : Finset (Fin n))).card * log (Fintype.card (Fin q)) := by
    unfold setEntropy
    rw [entropyNats_congr P
      (g := (Prod.fst : (Fin n → Fin q) × (Fin n → Fin q) → Fin n → Fin q)) fun ω ω' => by
      simp only [funext_iff, Subtype.forall]
      rw [← restrict_coupledFamily_iff]
      simp]
    rw [entropyNats_of_law_eq hP Prod.fst (1 / (q : ℝ) ^ n) fun ω _ => law_fst hU ω.1]
    rw [card_disjSum, card_univ, Fintype.card_fin, card_empty, add_zero, Fintype.card_fin,
      one_div, log_inv, log_pow, neg_neg]
  have h := setEntropy_eq_of_le (coupledFamily σ) hP _ hK
    (show I.disjSum ∅ ⊆ univ.disjSum ∅ from disjSum_mono (subset_univ _) subset_rfl)
  rw [h, card_disjSum, card_empty, add_zero, Fintype.card_fin]

include hU hq in
theorem setEntropy_right (σ : Equiv.Perm (Fin n)) (J : Finset (Fin n)) :
    setEntropy P (coupledFamily σ) ((∅ : Finset (Fin n)).disjSum J) = J.card * log q := by
  have hP := isLaw_of_isUniformCoupling hU hq
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hK : setEntropy P (coupledFamily σ) ((∅ : Finset (Fin n)).disjSum univ) =
      ((∅ : Finset (Fin n)).disjSum (univ : Finset (Fin n))).card * log (Fintype.card (Fin q)) := by
    unfold setEntropy
    rw [entropyNats_congr P
      (g := fun (ω : (Fin n → Fin q) × (Fin n → Fin q)) => fun i => ω.2 (σ i)) fun ω ω' => by
      simp only [funext_iff, Subtype.forall]
      rw [← restrict_coupledFamily_iff]
      simp]
    rw [entropyNats_of_law_eq hP _ (1 / (q : ℝ) ^ n) fun ω _ =>
      law_snd_perm hU σ (fun i => ω.2 (σ i))]
    rw [card_disjSum, card_univ, Fintype.card_fin, card_empty, zero_add, Fintype.card_fin,
      one_div, log_inv, log_pow, neg_neg]
  have h := setEntropy_eq_of_le (coupledFamily σ) hP _ hK
    (show (∅ : Finset (Fin n)).disjSum J ⊆ (∅ : Finset (Fin n)).disjSum univ from
      disjSum_mono subset_rfl (subset_univ _))
  rw [h, card_disjSum, card_empty, zero_add, Fintype.card_fin]

theorem entropyNats_pair_eq (σ : Equiv.Perm (Fin n)) (I J : Finset (Fin n)) :
    entropyNats P (fun ω => ((fun i : I => ω.1 i), (fun j : J => ω.2 (σ j)))) =
      setEntropy P (coupledFamily σ) (I.disjSum J) := by
  refine entropyNats_congr P fun ω ω' => ?_
  simp only [Prod.mk.injEq, funext_iff, Subtype.forall]
  exact restrict_coupledFamily_iff σ I J ω ω'

theorem entropyNats_pair_eq' (σ : Equiv.Perm (Fin n)) (I J : Finset (Fin n)) :
    entropyNats P (fun ω => ((fun j : J => ω.2 (σ j)), (fun i : I => ω.1 i))) =
      setEntropy P (coupledFamily σ) (I.disjSum J) := by
  rw [← entropyNats_pair_eq]
  refine entropyNats_congr P fun ω ω' => ?_
  rw [Prod.mk.injEq, Prod.mk.injEq]
  tauto

theorem entropyNats_left_eq (σ : Equiv.Perm (Fin n)) (I : Finset (Fin n)) :
    entropyNats P (fun ω => fun i : I => ω.1 i) =
      setEntropy P (coupledFamily σ) (I.disjSum ∅) := by
  refine entropyNats_congr P fun ω ω' => ?_
  simp only [funext_iff, Subtype.forall]
  rw [← restrict_coupledFamily_iff]
  simp

theorem entropyNats_right_eq (σ : Equiv.Perm (Fin n)) (J : Finset (Fin n)) :
    entropyNats P (fun ω => fun j : J => ω.2 (σ j)) =
      setEntropy P (coupledFamily σ) ((∅ : Finset (Fin n)).disjSum J) := by
  refine entropyNats_congr P fun ω ω' => ?_
  simp only [funext_iff, Subtype.forall]
  rw [← restrict_coupledFamily_iff]
  simp

theorem variationOfInformation_eq (I J : Finset (Fin n)) :
    variationOfInformation P I J =
      setDist (coupledFamily 1) P (I.disjSum ∅) ((∅ : Finset (Fin n)).disjSum J) / log 2 := by
  have h1 := entropyNats_pair_eq (P := P) 1 I J
  have h2 := entropyNats_pair_eq' (P := P) 1 I J
  have h3 := entropyNats_left_eq (P := P) 1 I
  have h4 := entropyNats_right_eq (P := P) 1 J
  simp only [Equiv.Perm.one_apply] at h1 h2 h4
  rw [variationOfInformation, condEntropy_eq, condEntropy_eq, h1, h2, h3, h4, setDist,
    disjSum_union_disjSum', union_empty, empty_union]
  ring

include hU hq in
theorem exists_perm_variationOfInformation_le (hq2 : 2 ≤ q) :
    ∃ ρ : Equiv.Perm (Fin n), ∀ I : Finset (Fin n),
      variationOfInformation P I (I.map ρ.toEmbedding) ≤ 312 * meanMinVariationOfInformation P := by
  have hP := isLaw_of_isUniformCoupling hU hq
  have hL : 0 < log q := log_pos (by exact_mod_cast hq2)
  have hl2 : 0 < log 2 := log_pos one_lt_two
  set D := entropicPairing (coupledFamily 1) hP hL (setEntropy_left hU hq 1)
    (setEntropy_right hU hq 1)
  have hd : ∀ I J, variationOfInformation P I J = D.d I J * (log q / log 2) := by
    intro I J
    rw [variationOfInformation_eq]
    change _ = setDist (coupledFamily 1) P (I.disjSum ∅) ((∅ : Finset (Fin n)).disjSum J) /
      log q * (log q / log 2)
    field_simp
  have hc : 0 < log q / log 2 := div_pos hL hl2
  have hinf : ∀ I, univ.inf' univ_nonempty (fun J => variationOfInformation P I J) =
      D.minDist I * (log q / log 2) := by
    intro I
    refine le_antisymm ?_ (le_inf' _ _ fun J _ => ?_)
    · rw [PairingDistance.minDist, ← hd]
      exact inf'_le _ (mem_univ _)
    · rw [hd]
      exact mul_le_mul_of_nonneg_right (D.nearest_le I J) hc.le
  have hmean : meanMinVariationOfInformation P = (∑ I, D.minDist I) / 2 ^ n * (log q / log 2) := by
    rw [meanMinVariationOfInformation, sum_congr rfl fun I _ => hinf I, ← sum_mul]
    ring
  obtain ⟨ρ, hρ⟩ := D.exists_perm
  refine ⟨ρ, fun I => ?_⟩
  rw [hd, hmean]
  have := mul_le_mul_of_nonneg_right (hρ I) hc.le
  linarith

end B0139
