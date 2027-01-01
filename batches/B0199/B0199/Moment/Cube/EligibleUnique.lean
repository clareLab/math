module

public import B0199.Moment.Cube.WindowFacts

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset

variable {D : Datum}

def LargeSplitAt (d : LowDatum D) (m : ℕ) (H : ℝ) (q : PrimeIdeal D.F) : Prop :=
  Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q ∧ IsSplitIn (Kprime d m) q

def InWindowAt (m : ℕ) (H : ℝ) (s : Position m) (q : PrimeIdeal D.F) : Prop :=
  (window m s (Real.log (Real.log H))).1 ≤ cellLevel H (cellOf H q) ∧
    cellLevel H (cellOf H q) < (window m s (Real.log (Real.log H))).2

def PrefixEligibleAt (d : LowDatum D) (m : ℕ) (H : ℝ) (χ : PChar D.p D.F D.L)
    (τ : Gal(D.L/D.F) → Residue D d.lattice 2) (i : Fin (m - 2)) (q : PrimeIdeal D.F) : Prop :=
  q ∈ supportSet D.p D.L (enlargedSet D) χ ∧ LargeSplitAt d m H q ∧
    inertiaLabel D d.lattice 2 τ χ q = 0 ∧ InWindowAt m H (.inl i) q

def EndEligibleAt (d : LowDatum D) (m : ℕ) (H : ℝ) (χ : PChar D.p D.F D.L)
    (τ : Gal(D.L/D.F) → Residue D d.lattice 2) (q q' : PrimeIdeal D.F) : Prop :=
  q ∈ supportSet D.p D.L (enlargedSet D) χ ∧ q' ∈ supportSet D.p D.L (enlargedSet D) χ ∧
    LargeSplitAt d m H q ∧ LargeSplitAt d m H q' ∧ InWindowAt m H (posA m) q ∧
    InWindowAt m H (posB m) q' ∧
    residueForm D d.lattice (inertiaLabel D d.lattice 2 τ χ q)
      (inertiaLabel D d.lattice 2 τ χ q') ≠ 0

def IsFirstEligibleAt (d : LowDatum D) (m : ℕ) (H : ℝ) (χ : PChar D.p D.F D.L)
    (τ : Gal(D.L/D.F) → Residue D d.lattice 2) (x : ActiveTuple m D.F) : Prop :=
  (∀ i, PrefixEligibleAt d m H χ τ i (x (.inl i)) ∧
    ∀ q, PrefixEligibleAt d m H χ τ i q → cellOf H (x (.inl i)) ≤ cellOf H q) ∧
  EndEligibleAt d m H χ τ (x (posA m)) (x (posB m)) ∧
  (∀ q q', EndEligibleAt d m H χ τ q q' → cellOf H (x (posA m)) ≤ cellOf H q) ∧
  ∀ q', EndEligibleAt d m H χ τ (x (posA m)) q' → cellOf H (x (posB m)) ≤ cellOf H q'

theorem eq_of_cellOf {m : ℕ} {H : ℝ} {χ : PChar D.p D.F D.L} {c : ℝ × ℝ}
    (hreg : Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m) c.1 c.2 H χ)
    {q q' : PrimeIdeal D.F} (hq : q ∈ supportSet D.p D.L (enlargedSet D) χ)
    (hqZ : Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q)
    (hq' : q' ∈ supportSet D.p D.L (enlargedSet D) χ)
    (hqZ' : Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q')
    (hc : cellOf H q = cellOf H q') : q = q' := by
  by_contra hne
  exact hreg.2.2.2.1 q ⟨hq, hqZ⟩ q' ⟨hq', hqZ'⟩ hne hc

theorem eq_of_isFirstEligibleAt {d : LowDatum D} {m : ℕ} {H : ℝ} {χ : PChar D.p D.F D.L}
    {τ : Gal(D.L/D.F) → Residue D d.lattice 2} {c : ℝ × ℝ}
    (hreg : Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m) c.1 c.2 H χ)
    {x x' : ActiveTuple m D.F} (h : IsFirstEligibleAt d m H χ τ x)
    (h' : IsFirstEligibleAt d m H χ τ x') : x = x' := by
  obtain ⟨hp, hAB, hA, hB⟩ := h
  obtain ⟨hp', hAB', hA', hB'⟩ := h'
  have eA : x (posA m) = x' (posA m) :=
    eq_of_cellOf hreg hAB.1 hAB.2.2.1.1 hAB'.1 hAB'.2.2.1.1
      (le_antisymm (hA _ _ hAB') (hA' _ _ hAB))
  have eB : x (posB m) = x' (posB m) := by
    have hAB'' : EndEligibleAt d m H χ τ (x (posA m)) (x' (posB m)) := by rw [eA]; exact hAB'
    have hAB''' : EndEligibleAt d m H χ τ (x' (posA m)) (x (posB m)) := by rw [← eA]; exact hAB
    exact eq_of_cellOf hreg hAB.2.1 hAB.2.2.2.1.1 hAB'.2.1 hAB'.2.2.2.1.1
      (le_antisymm (hB _ hAB'') (hB' _ hAB'''))
  funext s
  rcases s with i | ⟨_ | _ | j, hj⟩
  · exact eq_of_cellOf hreg (hp i).1.1 (hp i).1.2.1.1 (hp' i).1.1 (hp' i).1.2.1.1
      (le_antisymm ((hp i).2 _ (hp' i).1) ((hp' i).2 _ (hp i).1))
  · exact eA
  · exact eB
  · omega

namespace Shape

variable {d : LowDatum D} {m : ℕ} {fr : Shape D d m}

theorem positionCell_eq {x : ActiveTuple m D.F} (hadm : fr.IsAdmissible x)
    (P : fr.TablePosition) : fr.positionCell P = cellOf fr.H (fr.primeAt x P) := by
  rcases P with w | s
  · rfl
  · exact (hadm.1 s).2.2.2.1.symm

theorem largeSplit_iff {x : ActiveTuple m D.F} (hadm : fr.IsAdmissible x)
    (P : fr.TablePosition) :
    fr.PositionLargeSplit P ↔ LargeSplitAt d m fr.H (fr.primeAt x P) := by
  rcases P with w | s
  · exact Iff.rfl
  · have hmem : Kprime d m ∈ levelFields D m := by
      unfold levelFields
      exact List.mem_map.mpr ⟨d, by simp, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    have hc := (hadm.1 s).2.2.2.2
    change RecordSplits d (fr.record s) ↔ _
    constructor
    · rintro ⟨j, hj, hb⟩
      refine ⟨(hadm.1 s).2.2.1, ?_⟩
      have := (hc j).mpr hb
      rw [hj] at this
      exact this
    · rintro ⟨-, hsp⟩
      refine ⟨i, hi, (hc i).mp ?_⟩
      rw [hi]
      exact hsp

theorem inWindow_iff {x : ActiveTuple m D.F} (hadm : fr.IsAdmissible x) (s : Position m)
    (P : fr.TablePosition) : fr.InWindow s P ↔ InWindowAt m fr.H s (fr.primeAt x P) := by
  unfold InWindow InWindowAt
  rw [positionCell_eq hadm]

theorem positionLabel_eq (hS : Arith.EnlargedSetSpec) (hT : Local.TameGeneratorP)
    (hζ : Main.ZetaSpec) (hcf : Arith.CharacterFibres)
    (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d)) {x : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) (τ : Gal(D.L/D.F) → Residue D d.lattice 2)
    (P : fr.TablePosition) :
    fr.positionLabel (fr.strictLabel 2 x τ) P =
      inertiaLabel D d.lattice 2 τ (fr.twistAt x) (fr.primeAt x P) := by
  obtain ⟨hq, -, hχ, -⟩ := fr.position_spec hS hT hζ hcf hsec hadm P
  have hval : fr.positionValue (fr.strictLabel 2 x τ) P = τ (selTau D (fr.primeAt x P)) := by
    rcases P with ⟨w, hw⟩ | s
    · have hpw : (D.p : 𝓞 D.F) ∉ w.asIdeal := fun h => hq ((hS D).2.1 w h)
      have hτd : selTau D w ∈ decomposition D.L (.inl w) :=
        inertia_le_decomposition w (hT D w hpw).1.1
      have hv : IsOld (enlargedSet D) (.inl w) ∨
          ∃ q ∈ fr.inactive, (.inl w : Place D.F) = .inl q := Or.inr ⟨w, hw, rfl⟩
      simp only [positionValue, strictLabel, dite_eq_left_of_eq_true (eq_true hτd),
        ite_eq_left_of_eq_true _ _ (eq_true hv)]
      rfl
    · rfl
  unfold positionLabel levelOneLabel inertiaLabel
  rw [hval, hχ]

theorem prefixEligible_iff (hS : Arith.EnlargedSetSpec) (hT : Local.TameGeneratorP)
    (hζ : Main.ZetaSpec) (hcf : Arith.CharacterFibres)
    (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d)) {x : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) (τ : Gal(D.L/D.F) → Residue D d.lattice 2) (i : Fin (m - 2))
    (P : fr.TablePosition) :
    fr.PrefixEligible (fr.strictLabel 2 x τ) i P ↔
      PrefixEligibleAt d m fr.H (fr.twistAt x) τ i (fr.primeAt x P) := by
  have hsupp : fr.primeAt x P ∈ supportSet D.p D.L (enlargedSet D) (fr.twistAt x) := by
    rw [fr.supportSet_twistAt hsec hT hS hadm]
    rcases P with w | s
    · exact Or.inl w.2
    · exact Or.inr ⟨s, rfl⟩
  unfold PrefixEligible PrefixEligibleAt
  rw [largeSplit_iff hadm, inWindow_iff hadm, positionLabel_eq hS hT hζ hcf hsec hadm]
  exact ⟨fun h => ⟨hsupp, h⟩, fun h => h.2⟩

theorem endpointEligible_iff (hS : Arith.EnlargedSetSpec) (hT : Local.TameGeneratorP)
    (hζ : Main.ZetaSpec) (hcf : Arith.CharacterFibres)
    (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d)) {x : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) (τ : Gal(D.L/D.F) → Residue D d.lattice 2)
    (P Q : fr.TablePosition) :
    fr.EndpointEligible (fr.strictLabel 2 x τ) P Q ↔
      EndEligibleAt d m fr.H (fr.twistAt x) τ (fr.primeAt x P) (fr.primeAt x Q) := by
  have hsupp : ∀ P, fr.primeAt x P ∈ supportSet D.p D.L (enlargedSet D) (fr.twistAt x) := by
    intro P
    rw [fr.supportSet_twistAt hsec hT hS hadm]
    rcases P with w | s
    · exact Or.inl w.2
    · exact Or.inr ⟨s, rfl⟩
  unfold EndpointEligible EndEligibleAt
  rw [largeSplit_iff hadm, largeSplit_iff hadm, inWindow_iff hadm, inWindow_iff hadm,
    positionLabel_eq hS hT hζ hcf hsec hadm, positionLabel_eq hS hT hζ hcf hsec hadm]
  exact ⟨fun h => ⟨hsupp P, hsupp Q, h⟩, fun h => h.2.2⟩

theorem exists_primeAt (hS : Arith.EnlargedSetSpec) (hT : Local.TameGeneratorP)
    (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d)) {x : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) {q : PrimeIdeal D.F}
    (hq : q ∈ supportSet D.p D.L (enlargedSet D) (fr.twistAt x)) :
    ∃ P, fr.primeAt x P = q := by
  rw [fr.supportSet_twistAt hsec hT hS hadm] at hq
  rcases hq with hw | ⟨s, rfl⟩
  · exact ⟨.inl ⟨q, hw⟩, rfl⟩
  · exact ⟨.inr s, rfl⟩

theorem isFirstEligibleAt_of (hS : Arith.EnlargedSetSpec) (hT : Local.TameGeneratorP)
    (hζ : Main.ZetaSpec) (hcf : Arith.CharacterFibres)
    (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d)) {x : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) (τ : Gal(D.L/D.F) → Residue D d.lattice 2)
    (h : fr.IsFirstEligible (fr.strictLabel 2 x τ)) :
    IsFirstEligibleAt d m fr.H (fr.twistAt x) τ x := by
  obtain ⟨hp, hAB, hA, hB⟩ := h
  have hpe := prefixEligible_iff hS hT hζ hcf hsec hadm τ
  have hee := endpointEligible_iff hS hT hζ hcf hsec hadm τ
  have hcell := positionCell_eq hadm (fr := fr) (x := x)
  refine ⟨fun i => ⟨(hpe i _).mp (hp i).1, fun q hq => ?_⟩, (hee _ _).mp hAB,
    fun q q' hqq' => ?_, fun q' hq' => ?_⟩
  · obtain ⟨P, rfl⟩ := exists_primeAt hS hT hsec hadm hq.1
    have := (hp i).2 P ((hpe i P).mpr hq)
    rwa [hcell, hcell] at this
  · obtain ⟨P, rfl⟩ := exists_primeAt hS hT hsec hadm hqq'.1
    obtain ⟨Q, rfl⟩ := exists_primeAt hS hT hsec hadm hqq'.2.1
    have := hA P Q ((hee P Q).mpr hqq')
    rwa [hcell, hcell] at this
  · obtain ⟨Q, rfl⟩ := exists_primeAt hS hT hsec hadm hq'.2.1
    have := hB Q ((hee (.inr (posA m)) Q).mpr hq')
    rwa [hcell, hcell] at this

theorem isFirstEligible_of (hS : Arith.EnlargedSetSpec) (hT : Local.TameGeneratorP)
    (hζ : Main.ZetaSpec) (hcf : Arith.CharacterFibres)
    (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d)) {x : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) (τ : Gal(D.L/D.F) → Residue D d.lattice 2)
    (h : IsFirstEligibleAt d m fr.H (fr.twistAt x) τ x) :
    fr.IsFirstEligible (fr.strictLabel 2 x τ) := by
  obtain ⟨hp, hAB, hA, hB⟩ := h
  have hpe := prefixEligible_iff hS hT hζ hcf hsec hadm τ
  have hee := endpointEligible_iff hS hT hζ hcf hsec hadm τ
  have hcell := positionCell_eq hadm (fr := fr) (x := x)
  refine ⟨fun i => ⟨(hpe i _).mpr (hp i).1, fun P hP => ?_⟩, (hee _ _).mpr hAB,
    fun P Q hPQ => ?_, fun Q hQ => ?_⟩
  · rw [hcell, hcell]
    exact (hp i).2 _ ((hpe i P).mp hP)
  · rw [hcell, hcell]
    exact hA _ _ ((hee P Q).mp hPQ)
  · rw [hcell, hcell]
    exact hB _ ((hee _ Q).mp hQ)

end Shape

end B0199.Moment.Cube
