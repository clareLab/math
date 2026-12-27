module

public import B0145.FourFactors.Classify
public import B0145.FourFactors.Checks.Small
public import B0145.FourFactors.Checks.Charts
public import B0145.FourFactors.Checks.CoverSix
public import B0145.FourFactors.Checks.CoverSeven0
public import B0145.FourFactors.Checks.CoverSeven1
public import B0145.FourFactors.Checks.CoverSeven2
public import B0145.FourFactors.Checks.CoverSeven3
public import B0145.FourFactors.Checks.CoverSeven4
public import B0145.FourFactors.Checks.Sevens0
public import B0145.FourFactors.Checks.Sevens1
public import B0145.FourFactors.Checks.Sevens2
public import B0145.FourFactors.Checks.Sevens3
public import B0145.FourFactors.Checks.Reps0
public import B0145.FourFactors.Checks.Reps1

@[expose] public section

namespace B0145.FourFactors

theorem allRange_iff {lo hi : ℕ} {p : ℕ → Bool} :
    allRange lo hi p = true ↔ ∀ i, lo ≤ i → i < hi → p i = true := by
  constructor
  · intro h i h1 h2
    exact of_allRange h h1 h2
  · intro h
    rw [allRange, allBelow_iff]
    intro i hi'
    exact h _ (by omega) (by omega)

theorem allRange_join {a b c : ℕ} {p : ℕ → Bool} (h1 : allRange a b p = true)
    (h2 : allRange b c p = true) : allRange a c p = true := by
  rw [allRange_iff] at h1 h2 ⊢
  intro i ha hc
  by_cases hb : i < b
  · exact h1 i ha hb
  · exact h2 i (by omega) hc

theorem coverSixAll : allRange 0 311 (fun x => coverValid 6 x) = true :=
  (allRange_join coverRange6_0 (allRange_join coverRange6_1 (allRange_join coverRange6_2 
    (allRange_join coverRange6_3 coverRange6_4))))

theorem coverSevenAll : allRange 0 1447 (fun x => coverValid 7 x) = true :=
  (allRange_join coverRange7_0 (allRange_join coverRange7_1 (allRange_join coverRange7_2 
    (allRange_join coverRange7_3 (allRange_join coverRange7_4 (allRange_join coverRange7_5 
    (allRange_join coverRange7_6 (allRange_join coverRange7_7 (allRange_join coverRange7_8 
    (allRange_join coverRange7_9 (allRange_join coverRange7_10 (allRange_join 
    coverRange7_11 (allRange_join coverRange7_12 (allRange_join coverRange7_13 
    (allRange_join coverRange7_14 (allRange_join coverRange7_15 (allRange_join 
    coverRange7_16 (allRange_join coverRange7_17 (allRange_join coverRange7_18 
    (allRange_join coverRange7_19 (allRange_join coverRange7_20 (allRange_join 
    coverRange7_21 coverRange7_22))))))))))))))))))))))

theorem chartsAll : allRange 0 1447 (fun r => chartValid (cochainWord 6 r) 6 r) = true :=
  (allRange_join chartRange_0 (allRange_join chartRange_1 (allRange_join chartRange_2 
    (allRange_join chartRange_3 (allRange_join chartRange_4 (allRange_join chartRange_5 
    (allRange_join chartRange_6 (allRange_join chartRange_7 (allRange_join chartRange_8 
    (allRange_join chartRange_9 (allRange_join chartRange_10 chartRange_11)))))))))))

theorem sevensAll : allRange 0 6924 sevenValid = true :=
  (allRange_join sevenRange_0 (allRange_join sevenRange_1 (allRange_join sevenRange_2 
    (allRange_join sevenRange_3 (allRange_join sevenRange_4 (allRange_join sevenRange_5 
    (allRange_join sevenRange_6 (allRange_join sevenRange_7 (allRange_join sevenRange_8 
    (allRange_join sevenRange_9 (allRange_join sevenRange_10 (allRange_join sevenRange_11 
    (allRange_join sevenRange_12 (allRange_join sevenRange_13 (allRange_join sevenRange_14 
    (allRange_join sevenRange_15 (allRange_join sevenRange_16 (allRange_join sevenRange_17 
    (allRange_join sevenRange_18 (allRange_join sevenRange_19 (allRange_join sevenRange_20 
    (allRange_join sevenRange_21 (allRange_join sevenRange_22 (allRange_join sevenRange_23 
    (allRange_join sevenRange_24 (allRange_join sevenRange_25 (allRange_join sevenRange_26 
    (allRange_join sevenRange_27 (allRange_join sevenRange_28 (allRange_join sevenRange_29 
    (allRange_join sevenRange_30 (allRange_join sevenRange_31 (allRange_join sevenRange_32 
    (allRange_join sevenRange_33 (allRange_join sevenRange_34 (allRange_join sevenRange_35 
    (allRange_join sevenRange_36 (allRange_join sevenRange_37 (allRange_join sevenRange_38 
    (allRange_join sevenRange_39 (allRange_join sevenRange_40 (allRange_join sevenRange_41 
    (allRange_join sevenRange_42 (allRange_join sevenRange_43 (allRange_join sevenRange_44 
    (allRange_join sevenRange_45 (allRange_join sevenRange_46 (allRange_join sevenRange_47 
    (allRange_join sevenRange_48 (allRange_join sevenRange_49 (allRange_join sevenRange_50 
    (allRange_join sevenRange_51 (allRange_join sevenRange_52 (allRange_join sevenRange_53 
    sevenRange_54))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem repsFiveAll : allRange 0 311 (fun r => repValid 5 r) = true :=
  (allRange_join repRange5_0 (allRange_join repRange5_1 repRange5_2))

theorem repsSixAll : allRange 0 1447 (fun r => repValid 6 r) = true :=
  (allRange_join repRange6_0 (allRange_join repRange6_1 (allRange_join repRange6_2 
    (allRange_join repRange6_3 (allRange_join repRange6_4 (allRange_join repRange6_5 
    (allRange_join repRange6_6 (allRange_join repRange6_7 (allRange_join repRange6_8 
    (allRange_join repRange6_9 (allRange_join repRange6_10 repRange6_11)))))))))))

theorem repsSevenAll : allRange 0 6924 (fun r => repValid 7 r) = true :=
  (allRange_join repRange7_0 (allRange_join repRange7_1 (allRange_join repRange7_2 
    (allRange_join repRange7_3 (allRange_join repRange7_4 (allRange_join repRange7_5 
    (allRange_join repRange7_6 (allRange_join repRange7_7 (allRange_join repRange7_8 
    (allRange_join repRange7_9 (allRange_join repRange7_10 (allRange_join repRange7_11 
    (allRange_join repRange7_12 (allRange_join repRange7_13 (allRange_join repRange7_14 
    (allRange_join repRange7_15 (allRange_join repRange7_16 (allRange_join repRange7_17 
    (allRange_join repRange7_18 (allRange_join repRange7_19 (allRange_join repRange7_20 
    (allRange_join repRange7_21 (allRange_join repRange7_22 (allRange_join repRange7_23 
    (allRange_join repRange7_24 (allRange_join repRange7_25 (allRange_join repRange7_26 
    (allRange_join repRange7_27 (allRange_join repRange7_28 (allRange_join repRange7_29 
    (allRange_join repRange7_30 (allRange_join repRange7_31 (allRange_join repRange7_32 
    (allRange_join repRange7_33 (allRange_join repRange7_34 (allRange_join repRange7_35 
    (allRange_join repRange7_36 (allRange_join repRange7_37 (allRange_join repRange7_38 
    (allRange_join repRange7_39 (allRange_join repRange7_40 (allRange_join repRange7_41 
    (allRange_join repRange7_42 (allRange_join repRange7_43 (allRange_join repRange7_44 
    (allRange_join repRange7_45 (allRange_join repRange7_46 (allRange_join repRange7_47 
    (allRange_join repRange7_48 (allRange_join repRange7_49 (allRange_join repRange7_50 
    (allRange_join repRange7_51 (allRange_join repRange7_52 (allRange_join repRange7_53 
    repRange7_54))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem certificateValid : CertificateValid where
  reps := by
    intro k hk r hr
    interval_cases k
    · exact of_allRange repRange0_0 (Nat.zero_le r) hr
    · exact of_allRange repRange1_0 (Nat.zero_le r) hr
    · exact of_allRange repRange2_0 (Nat.zero_le r) hr
    · exact of_allRange repRange3_0 (Nat.zero_le r) hr
    · exact of_allRange repRange4_0 (Nat.zero_le r) hr
    · exact of_allRange repsFiveAll (Nat.zero_le r) hr
    · exact of_allRange repsSixAll (Nat.zero_le r) hr
    · exact of_allRange repsSevenAll (Nat.zero_le r) hr
  cover := by
    intro k hk x hx
    interval_cases k
    · exact of_allRange coverRange1_0 (Nat.zero_le x) hx
    · exact of_allRange coverRange2_0 (Nat.zero_le x) hx
    · exact of_allRange coverRange3_0 (Nat.zero_le x) hx
    · exact of_allRange coverRange4_0 (Nat.zero_le x) hx
    · exact of_allRange coverRange5_0 (Nat.zero_le x) hx
    · exact of_allRange coverSixAll (Nat.zero_le x) hx
    · exact of_allRange coverSevenAll (Nat.zero_le x) hx
  charts := fun r hr => of_allRange chartsAll (Nat.zero_le r) hr
  sevens := fun r hr => of_allRange sevensAll (Nat.zero_le r) hr

end B0145.FourFactors
