module

public import B0185.Arrays.Correction

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real Classical

theorem isLaw_uniformLaw {k : ℕ} (hk : 0 < k) : IsLaw (uniformLaw k) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  refine ⟨fun _ => by unfold uniformLaw; positivity, ?_⟩
  simp only [uniformLaw, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

def arrayWeight (k : ℕ) : Fin k × Fin k → ℝ := prodWeight (uniformLaw k) (uniformLaw k)

theorem isLaw_arrayWeight {k : ℕ} (hk : 0 < k) : IsLaw (arrayWeight k) :=
  isLaw_prodWeight (isLaw_uniformLaw hk) (isLaw_uniformLaw hk)

theorem sum_arrayWeight_fst {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ) :
    ∑ ω, arrayWeight k ω * f ω.1 = ∑ i, uniformLaw k i * f i := by
  unfold arrayWeight prodWeight
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_comm (uniformLaw k i), mul_assoc]
  rw [← sum_mul, (isLaw_uniformLaw hk).2, one_mul]

theorem sum_arrayWeight_snd {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ) :
    ∑ ω, arrayWeight k ω * f ω.2 = ∑ j, uniformLaw k j * f j := by
  unfold arrayWeight prodWeight
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  show ∑ x, uniformLaw k x * uniformLaw k j * f j = uniformLaw k j * f j
  rw [← sum_mul, ← sum_mul, (isLaw_uniformLaw hk).2, one_mul]

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

omit [Fintype A] [Fintype B] in
theorem law_arrayWeight {k : ℕ} (hk : 0 < k) {S : Type} (f : Fin k × Fin k → S) (s : S) :
    law (arrayWeight k) f s = empirical f s := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  unfold empirical
  rw [law_def]
  simp only [arrayWeight, prodWeight, uniformLaw, sum_const, nsmul_eq_mul, Fintype.card_prod,
    Fintype.card_fin]
  push_cast
  field_simp

omit [Fintype A] [Fintype B] in
theorem posterior_row {k : ℕ} (hk : 0 < k) (a : Grid A B k) (ω : Fin k × Fin k) :
    posterior (arrayWeight k) (fun ω => a ω.1 ω.2) Prod.fst ω = empirical (a ω.1) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  funext z
  unfold posterior empirical
  rw [law_given]
  have e1 : law (arrayWeight k) (fun i => (i.1, a i.1 i.2)) (ω.1, z) =
      ((univ.filter fun j => a ω.1 j = z).card : ℝ) * (1 / k * (1 / k)) := by
    rw [law_def, sum_filter, Fintype.sum_prod_type,
      sum_eq_single ω.1 (fun i _ hi => by simp [hi]) (by simp)]
    simp only [Prod.mk.injEq, true_and, arrayWeight, prodWeight, uniformLaw]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have e2 : law (arrayWeight k) Prod.fst ω.1 = 1 / k := by
    rw [law_def, sum_filter, Fintype.sum_prod_type,
      sum_eq_single ω.1 (fun i _ hi => by simp [hi]) (by simp)]
    simp only [↓reduceIte, arrayWeight, prodWeight, uniformLaw, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [e1, e2, Fintype.card_fin]
  field_simp
  congr

omit [Fintype A] [Fintype B] in
theorem posterior_col {k : ℕ} (hk : 0 < k) (a : Grid A B k) (ω : Fin k × Fin k) :
    posterior (arrayWeight k) (fun ω => a ω.1 ω.2) Prod.snd ω = empirical fun i => a i ω.2 := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  funext z
  unfold posterior empirical
  rw [law_given]
  have e1 : law (arrayWeight k) (fun i => (i.2, a i.1 i.2)) (ω.2, z) =
      ((univ.filter fun i => a i ω.2 = z).card : ℝ) * (1 / k * (1 / k)) := by
    rw [law_def, sum_filter, Fintype.sum_prod_type, sum_comm,
      sum_eq_single ω.2 (fun i _ hi => by simp [hi]) (by simp)]
    simp only [Prod.mk.injEq, true_and, arrayWeight, prodWeight, uniformLaw]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have e2 : law (arrayWeight k) Prod.snd ω.2 = 1 / k := by
    rw [law_def, sum_filter, Fintype.sum_prod_type, sum_comm,
      sum_eq_single ω.2 (fun i _ hi => by simp [hi]) (by simp)]
    simp only [↓reduceIte, arrayWeight, prodWeight, uniformLaw, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [e1, e2, Fintype.card_fin]
  field_simp

theorem productDistance_le (R : Table A B) :
    productDistance R ≤ √((cellCount R : ℝ) * productDefect R) / 2 :=
  tv_le_sqrt R _ le_rfl

theorem mean_sqrt_le {k : ℕ} (hk : 0 < k) (b : Fin k → ℝ) (hb : ∀ i, 0 ≤ b i) {c : ℝ}
    (hc : 0 ≤ c) :
    ∑ i, uniformLaw k i * (√(c * b i) / 2) ≤ √(c * ((∑ i, b i) / k)) / 2 := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hw := weighted_square (isLaw_uniformLaw hk) (fun i => √(c * b i))
  have e : ∑ i, uniformLaw k i * √(c * b i) ^ 2 = c * ((∑ i, b i) / k) := by
    simp only [Real.sq_sqrt (mul_nonneg hc (hb _)), uniformLaw, ← mul_sum]
    field_simp
  rw [e] at hw
  have h := Real.abs_le_sqrt hw
  have e2 : ∑ i, uniformLaw k i * (√(c * b i) / 2) = (∑ i, uniformLaw k i * √(c * b i)) / 2 := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [e2]
  linarith [le_abs_self (∑ i, uniformLaw k i * √(c * b i))]

theorem extension_of_discrepancy (hP : IsLaw P) {k : ℕ} (hk : 0 < k) {u : ℝ}
    (a : Grid A B k) (ha : arrayDistance P a ≤ u) :
    ∃ r : Extension P, mutualInfo r.μ r.C r.D = 0 ∧ r.cardC ≤ k ∧ r.cardD ≤ k ∧
      HasUniformLaw r.μ r.C k ∧ HasUniformLaw r.μ r.D k ∧
      r.costT ≤ 2 * entropyModulus (cellCount P) (2 * √((cellCount P : ℝ) * u)) := by
  have hU := isLaw_uniformLaw hk
  have hμ := isLaw_arrayWeight hk
  have hν := isLaw_corrected hμ (fun ω => a ω.1 ω.2) hP
  have hd0 : (0 : ℝ) ≤ cellCount P := Nat.cast_nonneg _
  unfold arrayDistance at ha
  have hb1 := sum_nonneg fun z (_ : z ∈ univ) =>
    sq_nonneg (empirical (fun ij : Fin k × Fin k => a ij.1 ij.2) z - P z)
  have hb2 : 0 ≤ (∑ i, productDefect (empirical (a i))) / k :=
    div_nonneg (sum_nonneg fun _ _ => productDefect_nonneg _) (Nat.cast_nonneg k)
  have hb3 : 0 ≤ (∑ j, productDefect (empirical fun i => a i j)) / k :=
    div_nonneg (sum_nonneg fun _ _ => productDefect_nonneg _) (Nat.cast_nonneg k)
  set s := √((cellCount P : ℝ) * u) with hs
  have hroot : ∀ x, x ≤ u → √((cellCount P : ℝ) * x) / 2 ≤ s / 2 := fun x hx => by
    have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx hd0)
    linarith
  have htv : tv (law (arrayWeight k) (fun ω => a ω.1 ω.2)) P ≤ s / 2 := by
    have e : law (arrayWeight k) (fun ω => a ω.1 ω.2) =
        empirical (fun ij : Fin k × Fin k => a ij.1 ij.2) :=
      funext fun z => law_arrayWeight hk _ z
    rw [e]
    exact (tv_le_sqrt _ P (le_refl (cellCount P))).trans (hroot _ (by linarith))
  have hrow : ∑ ω, arrayWeight k ω * productDistance
      (posterior (arrayWeight k) (fun ω => a ω.1 ω.2) Prod.fst ω) ≤ s / 2 := by
    simp only [posterior_row hk a]
    rw [sum_arrayWeight_fst hk (fun i => productDistance (empirical (a i)))]
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (productDistance_le _)
      (hU.1 i)).trans ?_
    exact (mean_sqrt_le hk _ (fun _ => productDefect_nonneg _) hd0).trans
      (hroot _ (by linarith))
  have hcol : ∑ ω, arrayWeight k ω * productDistance
      (posterior (arrayWeight k) (fun ω => a ω.1 ω.2) Prod.snd ω) ≤ s / 2 := by
    simp only [posterior_col hk a]
    rw [sum_arrayWeight_snd hk (fun j => productDistance (empirical fun i => a i j))]
    refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (productDistance_le _)
      (hU.1 j)).trans ?_
    exact (mean_sqrt_le hk _ (fun _ => productDefect_nonneg _) hd0).trans
      (hroot _ (by linarith))
  have hC := corrected_condInfo_le hμ (fun ω => a ω.1 ω.2) hP Prod.fst (le_refl (cellCount P))
  have hD := corrected_condInfo_le hμ (fun ω => a ω.1 ω.2) hP Prod.snd (le_refl (cellCount P))
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 := tv_nonneg (law (arrayWeight k) (fun ω => a ω.1 ω.2)) P
  have hm : ∀ F : Fin k × Fin k → Fin k,
      entropyModulus (cellCount P) (∑ ω, arrayWeight k ω * productDistance
        (posterior (arrayWeight k) (fun ω => a ω.1 ω.2) F ω) +
          3 * tv (law (arrayWeight k) (fun ω => a ω.1 ω.2)) P) ≤
      entropyModulus (cellCount P) (2 * s) ∨
      s / 2 < ∑ ω, arrayWeight k ω * productDistance
        (posterior (arrayWeight k) (fun ω => a ω.1 ω.2) F ω) := by
    intro F
    by_cases hF : ∑ ω, arrayWeight k ω * productDistance
        (posterior (arrayWeight k) (fun ω => a ω.1 ω.2) F ω) ≤ s / 2
    · left
      exact entropyModulus_mono (add_nonneg (sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω)
        (productDistance_nonneg _)) (by linarith)) (by linarith)
    · exact Or.inr (lt_of_not_ge hF)
  have mC := (hm Prod.fst).resolve_right (not_lt.mpr hrow)
  have mD := (hm Prod.snd).resolve_right (not_lt.mpr hcol)
  have hmi : ∀ {α β : Type} (f : Fin k → α) (g : Fin k → β),
      mutualInfo (corrected (arrayWeight k) (fun ω => a ω.1 ω.2) P) (fun p => f p.1.1)
        (fun p => g p.1.2) = 0 := by
    intro α β f g
    unfold mutualInfo
    rw [corrected_entropy hμ _ hP (fun ω => f ω.1), corrected_entropy hμ _ hP (fun ω => g ω.2),
      corrected_entropy hμ _ hP (fun ω => (f ω.1, g ω.2))]
    unfold arrayWeight
    rw [entropy_prodWeight_fst hU hU, entropy_prodWeight_snd hU hU,
      entropy_prodWeight_pair hU hU]
    ring
  refine ⟨Extension.ofRecords P (corrected (arrayWeight k) (fun ω => a ω.1 ω.2) P) hν
    (fun p => p.2.1) (fun p => p.2.2) (fun p => p.1.1) (fun p => p.1.2)
    (corrected_snd hμ _ hP), hmi code code, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Alphabet.card_record _ (fun p : (Fin k × Fin k) × (A × B) => p.1.1)).trans
      (by simp)
  · exact (Alphabet.card_record _ (fun p : (Fin k × Fin k) × (A × B) => p.1.2)).trans
      (by simp)
  · refine ⟨B0184.code, code_injective, funext fun x => ?_⟩
    exact (corrected_fst hμ (fun ω => a ω.1 ω.2) hP (fun ω => B0184.code ω.1) x).trans
      (law_prodWeight_fst hU B0184.code x)
  · refine ⟨B0184.code, code_injective, funext fun x => ?_⟩
    exact (corrected_fst hμ (fun ω => a ω.1 ω.2) hP (fun ω => B0184.code ω.2) x).trans
      (law_prodWeight_snd hU B0184.code x)
  · rw [Extension.ofRecords_costT]
    unfold costTOf
    rw [show mutualInfo (corrected (arrayWeight k) (fun ω => a ω.1 ω.2) P) (fun p => p.1.1)
      (fun p => p.1.2) = 0 from hmi id id]
    linarith

theorem array_extension (hP : IsLaw P) {k : ℕ} (hk : 0 < k) {u : ℝ}
    (h : ArrayPasses P k u) :
    ∃ r : Extension P, mutualInfo r.μ r.C r.D = 0 ∧ r.cardC ≤ k ∧ r.cardD ≤ k ∧
      r.costT ≤ 2 * entropyModulus (cellCount P) (2 * √((cellCount P : ℝ) * u)) := by
  obtain ⟨a, -, ha⟩ := h
  obtain ⟨r, hi, hc, hd, -, -, hb⟩ := extension_of_discrepancy hP hk a ha
  exact ⟨r, hi, hc, hd, hb⟩

end B0185
