module

public import B0139.Coupling.Bound

@[expose] public section

namespace B0139

open Finset Real Statements

theorem entropyNats_pair_le {Ω β γ : Type*} [Fintype Ω] [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] {P : Ω → ℝ} (hP : IsLaw P) (f : Ω → β) (g : Ω → γ) :
    entropyNats P (fun ω => (f ω, g ω)) ≤ entropyNats P f + entropyNats P g := by
  have h := entropyNats_triple_le hP f g (fun _ => ())
  have e1 : entropyNats P (fun ω => (f ω, g ω, ())) = entropyNats P (fun ω => (f ω, g ω)) :=
    entropyNats_congr P fun ω ω' => by simp
  have e2 : entropyNats P (fun ω => (f ω, ())) = entropyNats P f :=
    entropyNats_congr P fun ω ω' => by simp
  have e3 : entropyNats P (fun ω => (g ω, ())) = entropyNats P g :=
    entropyNats_congr P fun ω ω' => by simp
  rw [e1, e2, e3, entropyNats_const hP ()] at h
  linarith

theorem perm_fin_two_apply (τ : Equiv.Perm (Fin 2)) (a b : Fin 2) : τ a = b ↔ τ 0 = a + b := by
  have h01 : τ 1 ≠ τ 0 := fun h => absurd (τ.injective h) (by decide)
  have key : τ a = τ 0 + a := by
    have hc : ∀ c d : Fin 2, d ≠ c → d = c + 1 := by decide
    fin_cases a
    · simp
    · exact hc _ _ h01
  rw [key]
  clear key h01
  generalize τ 0 = c
  revert a b c
  decide

variable {n q : ℕ} {P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ}

theorem sum_neg_logb_eq (H : (Fin n → Fin q) → (Fin n → Fin q) → ℝ) :
    ∑ x, ∑ y, P (x, y) * -Real.logb 2 (H x y) =
      (∑ ω, P ω * -log (H ω.1 ω.2)) / log 2 := by
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [Real.logb]
  ring

theorem setEntropy_map (σ : Equiv.Perm (Fin n)) (I J : Finset (Fin n)) :
    setEntropy P (coupledFamily 1) (I.disjSum (J.map σ.toEmbedding)) =
      setEntropy P (coupledFamily σ) (I.disjSum J) := by
  unfold setEntropy
  refine entropyNats_congr P fun ω ω' => ?_
  rw [restrict_eq_iff, restrict_eq_iff, ← restrict_coupledFamily_iff,
    ← restrict_coupledFamily_iff, Finset.forall_mem_map]
  exact Iff.rfl

variable (hU : IsUniformCoupling q n P) (hq : 1 ≤ q)

include hU hq in
theorem condEntropyExcess_eq (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    condEntropyExcess P σ S =
      entropyNats P (fun ω => ((fun i : S => ω.2 (σ i)), (fun i : S => ω.1 i))) -
        entropyNats P (fun ω => fun i : S => ω.1 i) := by
  unfold condEntropyExcess blockEntropy
  rw [entropyNats_pair_eq', entropyNats_left_eq σ, setEntropy_left hU hq]

include hU hq in
theorem condEntropy_eq_condEntropyExcess (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Statements.condEntropy 2 P (fun ω => fun i : S => ω.2 (σ i)) (fun ω => fun i : S => ω.1 i) =
      condEntropyExcess P σ S / log 2 := by
  rw [condEntropy_eq, condEntropyExcess_eq hU hq]

include hU hq in
theorem variationOfInformation_map_eq (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    variationOfInformation P S (S.map σ.toEmbedding) = 2 * condEntropyExcess P σ S / log 2 := by
  rw [variationOfInformation_eq]
  unfold setDist condEntropyExcess blockEntropy
  rw [disjSum_union_disjSum', union_empty, empty_union, setEntropy_left hU hq,
    setEntropy_right hU hq, card_map, setEntropy_map]
  ring

include hU hq in
theorem condEntropyExcess_le_neg_log_matchMass (ρ : Equiv.Perm (Fin n))
    (Q : (Fin n → Equiv.Perm (Fin q)) → ℝ) (hQ : IsProbability Q)
    (hpos : ∀ x y, 0 < P (x, y) → 0 < matchMass ρ Q x y) (I : Finset (Fin n)) :
    condEntropyExcess P ρ I ≤ ∑ ω, P ω * -log (matchMass ρ Q ω.1 ω.2) := by
  have hP := isLaw_of_isUniformCoupling hU hq
  rw [condEntropyExcess_eq hU hq]
  set X : (Fin n → Fin q) × (Fin n → Fin q) → (I → Fin q) := fun ω => fun i : I => ω.1 i
  set Y : (Fin n → Fin q) × (Fin n → Fin q) → (I → Fin q) := fun ω => fun i : I => ω.2 (ρ i)
  set κ : (I → Fin q) → (I → Fin q) → ℝ := fun v u =>
    ∑ τ ∈ univ.filter (fun τ : Fin n → Equiv.Perm (Fin q) => ∀ i : I, τ i (u i) = v i), Q τ
  have hκ0 : ∀ v u, 0 ≤ κ v u := fun v u => sum_nonneg fun τ _ => hQ.1 τ
  have hκ1 : ∀ u, ∑ v, κ v u = 1 := by
    intro u
    rw [← hQ.2, ← sum_fiberwise univ (fun τ : Fin n → Equiv.Perm (Fin q) =>
      fun i : I => τ i (u i)) Q]
    refine sum_congr rfl fun v _ => ?_
    congr 1
  have hmatch : ∀ ω, matchMass ρ Q ω.1 ω.2 ≤ κ (Y ω) (X ω) := by
    intro ω
    refine sum_le_sum_of_subset_of_nonneg ?_ fun τ _ _ => hQ.1 τ
    intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    exact fun i => hτ i
  set qq : (I → Fin q) × (I → Fin q) → ℝ := fun z => κ z.1 z.2 * law P X z.2
  have hq0 : ∀ z, 0 ≤ qq z := fun z => mul_nonneg (hκ0 _ _) (law_nonneg hP.1 _ _)
  have hq1 : ∑ z, qq z ≤ 1 := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [qq, ← sum_mul, hκ1, one_mul]
    rw [sum_law]
    exact hP.2.le
  have hpos' : ∀ ω, 0 < P ω → 0 < matchMass ρ Q ω.1 ω.2 := fun ω h0 => hpos ω.1 ω.2 h0
  have hqpos : ∀ ω, 0 < P ω → 0 < qq (Y ω, X ω) := fun ω h0 =>
    mul_pos (lt_of_lt_of_le (hpos' ω h0) (hmatch ω)) (law_pos hP.1 X h0)
  have hG := entropyNats_le_gibbs hP (fun ω => (Y ω, X ω)) qq hq0 hq1 hqpos
  have hR : ∑ ω, P ω * -log (qq (Y ω, X ω)) ≤
      ∑ ω, P ω * -log (matchMass ρ Q ω.1 ω.2) + entropyNats P X := by
    rw [entropyNats_eq_sum P X, ← sum_add_distrib]
    refine sum_le_sum fun ω _ => ?_
    rcases (hP.1 ω).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · have a1 := hpos' ω h0
      have a2 := law_pos hP.1 X h0
      have a3 := lt_of_lt_of_le a1 (hmatch ω)
      change P ω * -log (κ (Y ω) (X ω) * law P X (X ω)) ≤ _
      rw [log_mul a3.ne' a2.ne']
      have := log_le_log a1 (hmatch ω)
      nlinarith
  change entropyNats P (fun ω => (Y ω, X ω)) - entropyNats P X ≤ _
  linarith

include hU hq in
theorem meanMin_le_of_condEntropyExcess_le (ρ : Equiv.Perm (Fin n)) (c : ℝ)
    (h : ∀ I : Finset (Fin n), condEntropyExcess P ρ I ≤ c) :
    meanMinVariationOfInformation P ≤ 2 * c / log 2 := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hI : ∀ I : Finset (Fin n), univ.inf' univ_nonempty (fun J => variationOfInformation P I J)
      ≤ 2 * c / log 2 := by
    intro I
    refine le_trans (inf'_le _ (mem_univ (I.map ρ.toEmbedding))) ?_
    rw [variationOfInformation_map_eq hU hq]
    exact div_le_div_of_nonneg_right (by linarith [h I]) hl2.le
  unfold meanMinVariationOfInformation
  rw [div_le_iff₀ (by positivity)]
  calc ∑ I : Finset (Fin n), univ.inf' univ_nonempty (fun J => variationOfInformation P I J)
      ≤ ∑ _I : Finset (Fin n), 2 * c / log 2 := sum_le_sum fun I _ => hI I
    _ = 2 * c / log 2 * 2 ^ n := by
      rw [B0034.sum_const_finset]
      ring

include hU hq in
theorem sum_condEntropyExcess_le_of_perm (ρ : Equiv.Perm (Fin n))
    (hρ : ∀ I : Finset (Fin n), variationOfInformation P I (I.map ρ.toEmbedding) ≤
      312 * meanMinVariationOfInformation P) :
    (∑ S, condEntropyExcess P ρ S) / 2 ^ n ≤ 156 * meanMinVariationOfInformation P * log 2 := by
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hS : ∀ S : Finset (Fin n),
      condEntropyExcess P ρ S ≤ 156 * meanMinVariationOfInformation P * log 2 := by
    intro S
    have h := hρ S
    rw [variationOfInformation_map_eq hU hq, div_le_iff₀ hl2] at h
    linarith
  rw [div_le_iff₀ (by positivity)]
  calc ∑ S, condEntropyExcess P ρ S
        ≤ ∑ _S : Finset (Fin n), 156 * meanMinVariationOfInformation P * log 2 :=
        sum_le_sum fun S _ => hS S
    _ = _ := by
      rw [B0034.sum_const_finset]
      ring

def UniformCouplingAlphabets : Prop :=
  ∀ (n q : ℕ) (P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ), 2 ≤ q → IsUniformCoupling q n P →
    let matchMass := fun (ρ : Equiv.Perm (Fin n)) (Q : (Fin n → Equiv.Perm (Fin q)) → ℝ)
      (x y : Fin n → Fin q) => ∑ τ ∈ univ.filter (fun τ => ∀ i, τ i (x i) = y (ρ i)), Q τ
    let L := fun ρ Q => ∑ x, ∑ y, P (x, y) * -Real.logb 2 (matchMass ρ Q x y)
    (∀ ρ Q, IsProbability Q → (∀ x y, 0 < P (x, y) → 0 < matchMass ρ Q x y) →
      meanMinVariationOfInformation P / 2 ≤ L ρ Q) ∧
    ∃ ρ Q, IsProbability Q ∧ (∀ x y, 0 < P (x, y) → 0 < matchMass ρ Q x y) ∧
      L ρ Q ≤ 1872 * meanMinVariationOfInformation P

def UniformCouplingBitStrings : Prop :=
  ∀ (n : ℕ) (P : (Fin n → Fin 2) × (Fin n → Fin 2) → ℝ), IsUniformCoupling 2 n P →
    (∀ σ : Equiv.Perm (Fin n),
      let hσ := (∑ S : Finset (Fin n), condEntropy 2 P (fun ω => fun i : S => ω.2 (σ i))
        (fun ω => fun i : S => ω.1 i)) / 2 ^ n
      hσ ≤ entropy 2 P (fun ω i => ω.1 i + ω.2 (σ i)) ∧
        entropy 2 P (fun ω i => ω.1 i + ω.2 (σ i)) ≤ 12 * hσ ∧
        meanMinVariationOfInformation P ≤ 2 * entropy 2 P (fun ω i => ω.1 i + ω.2 (σ i))) ∧
    ∃ ρ : Equiv.Perm (Fin n),
      (∀ I, variationOfInformation P I (I.map ρ.toEmbedding) ≤
        312 * meanMinVariationOfInformation P) ∧
      entropy 2 P (fun ω i => ω.1 i + ω.2 (ρ i)) ≤ 1872 * meanMinVariationOfInformation P

theorem uniformCouplingAlphabets : UniformCouplingAlphabets := by
  intro n q P hq2 hU
  have hq : 1 ≤ q := le_trans one_le_two hq2
  have hl2 : 0 < log 2 := log_pos one_lt_two
  dsimp only
  refine ⟨fun ρ Q hQ hpos => ?_, ?_⟩
  · change meanMinVariationOfInformation P / 2 ≤
      ∑ x, ∑ y, P (x, y) * -Real.logb 2 (matchMass ρ Q x y)
    rw [sum_neg_logb_eq]
    have h := meanMin_le_of_condEntropyExcess_le hU hq ρ _
      (condEntropyExcess_le_neg_log_matchMass hU hq ρ Q hQ hpos)
    rw [le_div_iff₀ hl2]
    rw [le_div_iff₀ hl2] at h
    linarith
  · obtain ⟨ρ, hρ⟩ := exists_perm_variationOfInformation_le hU hq hq2
    obtain ⟨Q, hQ, hpos, hb⟩ := exists_table_law P ρ hU hq
    refine ⟨ρ, Q, hQ, hpos, ?_⟩
    change ∑ x, ∑ y, P (x, y) * -Real.logb 2 (matchMass ρ Q x y) ≤ _
    rw [sum_neg_logb_eq, div_le_iff₀ hl2]
    have h := sum_condEntropyExcess_le_of_perm hU hq ρ hρ
    nlinarith

theorem uniformCouplingBitStrings : UniformCouplingBitStrings := by
  intro n P hU
  have hq : 1 ≤ 2 := one_le_two
  have hq2 : 2 ≤ 2 := le_rfl
  have hP := isLaw_of_isUniformCoupling hU hq
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hz : ∀ σ : Equiv.Perm (Fin n), ∀ S : Finset (Fin n),
      condEntropyExcess P σ S ≤ entropyNats P (fun ω (i : Fin n) => ω.1 i + ω.2 (σ i)) := by
    intro σ S
    rw [condEntropyExcess_eq hU hq]
    have h1 : entropyNats P (fun ω => ((fun i : S => ω.2 (σ i)), (fun i : S => ω.1 i))) ≤
        entropyNats P (fun ω => ((fun i : S => ω.1 i + ω.2 (σ i)), (fun i : S => ω.1 i))) := by
      refine entropyNats_le_of_determines hP.1 fun ω ω' h => ?_
      simp only [Prod.mk.injEq, funext_iff, Subtype.forall] at h ⊢
      refine ⟨fun i hi => ?_, h.2⟩
      have h1 := h.1 i hi
      rw [h.2 i hi] at h1
      exact add_left_cancel h1
    have h2 := entropyNats_pair_le hP (fun ω => fun i : S => ω.1 i + ω.2 (σ i))
      (fun ω => fun i : S => ω.1 i)
    have h3 : entropyNats P (fun ω => fun i : S => ω.1 i + ω.2 (σ i)) ≤
        entropyNats P (fun ω (i : Fin n) => ω.1 i + ω.2 (σ i)) := by
      refine entropyNats_le_of_determines hP.1 fun ω ω' h => ?_
      funext i
      exact congrFun h i.1
    linarith
  have hupper : ∀ σ : Equiv.Perm (Fin n),
      entropyNats P (fun ω (i : Fin n) => ω.1 i + ω.2 (σ i)) ≤
        12 * ((∑ S, condEntropyExcess P σ S) / 2 ^ n) := by
    intro σ
    obtain ⟨Q, hQ, hpos, hb⟩ := exists_table_law P σ hU hq
    set Q' : (Fin n → Fin 2) → ℝ := fun z =>
      ∑ τ ∈ univ.filter (fun τ : Fin n → Equiv.Perm (Fin 2) => ∀ i, τ i 0 = z i), Q τ
    have hQ' : ∀ ω : (Fin n → Fin 2) × (Fin n → Fin 2),
        matchMass σ Q ω.1 ω.2 = Q' (fun i => ω.1 i + ω.2 (σ i)) := by
      intro ω
      unfold matchMass
      simp only [Q']
      congr 1
      ext τ
      simp only [mem_filter, mem_univ, true_and]
      exact forall_congr' fun i => perm_fin_two_apply (τ i) (ω.1 i) (ω.2 (σ i))
    have hG := entropyNats_le_gibbs hP (fun ω (i : Fin n) => ω.1 i + ω.2 (σ i)) Q'
      (fun z => sum_nonneg fun τ _ => hQ.1 τ)
      (by
        rw [← hQ.2, ← sum_fiberwise univ (fun τ : Fin n → Equiv.Perm (Fin 2) => fun i => τ i 0) Q]
        refine le_of_eq (sum_congr rfl fun z _ => ?_)
        simp only [Q']
        congr 1
        ext τ
        simp [funext_iff])
      (fun ω h0 => by
        rw [← hQ' ω]
        exact hpos ω.1 ω.2 h0)
    simp_rw [← hQ'] at hG
    linarith
  refine ⟨fun σ => ?_, ?_⟩
  · dsimp only
    have hsum : (∑ S : Finset (Fin n), Statements.condEntropy 2 P
        (fun ω => fun i : S => ω.2 (σ i)) (fun ω => fun i : S => ω.1 i)) =
          (∑ S, condEntropyExcess P σ S) / log 2 := by
      rw [sum_div]
      exact sum_congr rfl fun S _ => condEntropy_eq_condEntropyExcess hU hq σ S
    rw [hsum, entropy_eq]
    refine ⟨?_, ?_, ?_⟩
    · have := sum_le_sum fun S (_ : S ∈ univ) => hz σ S
      rw [B0034.sum_const_finset] at this
      rw [div_div, div_le_div_iff₀ (by positivity) hl2]
      nlinarith [mul_le_mul_of_nonneg_right this hl2.le]
    · have h := hupper σ
      have e : 12 * ((∑ S, condEntropyExcess P σ S) / log 2 / 2 ^ n) =
          12 * ((∑ S, condEntropyExcess P σ S) / 2 ^ n) / log 2 := by ring
      rw [e]
      exact div_le_div_of_nonneg_right h hl2.le
    · have h := meanMin_le_of_condEntropyExcess_le hU hq σ _ (hz σ)
      calc meanMinVariationOfInformation P ≤ _ := h
        _ = 2 * (entropyNats P (fun ω (i : Fin n) => ω.1 i + ω.2 (σ i)) / log 2) := by ring
  · obtain ⟨ρ, hρ⟩ := exists_perm_variationOfInformation_le hU hq hq2
    refine ⟨ρ, hρ, ?_⟩
    rw [entropy_eq, div_le_iff₀ hl2]
    have h1 := hupper ρ
    have h2 := sum_condEntropyExcess_le_of_perm hU hq ρ hρ
    nlinarith

end B0139
