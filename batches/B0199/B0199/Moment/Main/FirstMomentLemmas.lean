module

public import B0199.Moment.Main.FirstMomentCore
public import B0199.Moment.Main.Windows

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

def RepresentativesFiniteP : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (k : ℕ) (χ : PChar D.p D.F D.L),
    (representatives D d.lattice k χ).Finite

def AllowedCountBoundP : Prop :=
  ∀ D : Datum, ∃ N : ℕ, ∀ (d : LowDatum D) (H : ℝ) (χ : PChar D.p D.F D.L),
    0 < fullCount d H χ → allowedCount D d.lattice χ ≤ D.p ^ N * fullCount d H χ

def FirstMomentP : Prop :=
  ∀ (D : Datum) (d : LowDatum D), ∃ C : ℝ, ∀ᶠ H in atTop,
    ∑ᶠ χ ∈ {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∈ LowGood D H},
      (fullCount d H χ : ℝ) ≤ C * sc D H

def GeneratingColumnsP : Prop :=
  ∀ D : Datum, ∀ᶠ H in atTop, ∀ χ, χ ∈ LowGood D H →
    IsGeneratingP D.p D.L D.ρ D.Z D.S D.C χ → ∃ d : LowDatum D, liftableGenerating d H χ ∧
      (D.p : ℝ) ^ ((selmerRankP D.p D.L D.ρ D.Z D.S D.C χ : ℝ) / (D.p - 1)) ≤
        allowedCount D d.lattice χ

def LowGoodMassP : Prop :=
  ∀ (D : Datum) (M : ℕ), ∃ C : ℝ, ∀ᶠ H in atTop,
    ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ LowGood D H}.ncard : ℝ) *
      Real.log (Real.log H) ^ M ≤ C * sc D H

def RequiredMassP : Prop :=
  ∀ (D : Datum) (m : ℕ), 3 ≤ m → ∀ M : ℕ, ∃ C : ℝ, ∀ᶠ H in atTop,
    ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∈ LowGood D H ∧
      Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m) (regConstK D m).1
        (regConstK D m).2 H χ ∧ ¬ Req D m H χ}.ncard : ℝ) *
      Real.log (Real.log H) ^ M ≤ C * sc D H

def LevelFieldsP : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (m : ℕ), FiniteDimensional D.F (Kprime d m) ∧
    IsGalois D.F (Kprime d m) ∧ ∀ x : D.L, x ^ D.p = 1 → x ∈ Kprime d m

theorem sc_pos (D : Datum) {H : ℝ} (hH : 1 < H) : 0 < sc D H :=
  mul_pos (by linarith) (Real.rpow_pos_of_pos (Real.log_pos hH) _)

theorem fullSet_finite (hfin : RepresentativesFiniteP) {D : Datum} (d : LowDatum D) (H : ℝ)
    (χ : PChar D.p D.F D.L) : (fullSet d H χ).Finite :=
  (hfin D d 2 χ).subset fun _ h => h.1

theorem fullCount_pos_of_liftable (hfin : RepresentativesFiniteP) {D : Datum} (d : LowDatum D)
    {H : ℝ} {χ : PChar D.p D.F D.L} (h : liftableGenerating d H χ) : 0 < fullCount d H χ := by
  obtain ⟨-, -, c, hc, hfull, hcol, -⟩ := h
  rw [fullCount_eq]
  exact (Set.ncard_pos (fullSet_finite hfin d H χ)).2 ⟨c, hc, hcol, hfull⟩

theorem ncard_le_sum_mul (D : Datum) (d : LowDatum D) (H : ℝ)
    (hS : (charSample D.p D.L (enlargedSet D) H).Finite) (E : Set (PChar D.p D.F D.L))
    (hE : E ⊆ {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∈ LowGood D H}) (c : ℝ)
    (hc : 0 ≤ c) (h1 : ∀ χ ∈ E, 1 ≤ c * fullCount d H χ) :
    (E.ncard : ℝ) ≤ c * ∑ᶠ χ ∈ {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∈ LowGood D H},
      (fullCount d H χ : ℝ) := by
  have hG : {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∈ LowGood D H}.Finite :=
    hS.subset fun _ h => h.1
  have hEf : E.Finite := hG.subset hE
  rw [finsum_mem_eq_finite_toFinset_sum _ hG, Finset.mul_sum, Set.ncard_eq_toFinset_card _ hEf]
  calc ((hEf.toFinset.card : ℕ) : ℝ) = ∑ _χ ∈ hEf.toFinset, (1 : ℝ) := by simp
    _ ≤ ∑ χ ∈ hEf.toFinset, c * (fullCount d H χ : ℝ) :=
        Finset.sum_le_sum fun χ hχ => h1 χ ((Set.Finite.mem_toFinset hEf).1 hχ)
    _ ≤ ∑ χ ∈ hG.toFinset, c * (fullCount d H χ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_subset_toFinset.2 hE)
          fun _ _ _ => mul_nonneg hc (Nat.cast_nonneg _)

theorem liftable_le (hfin : RepresentativesFiniteP) {D : Datum} (d : LowDatum D) (N : ℕ)
    (hN : ∀ H χ, 0 < fullCount d H χ → allowedCount D d.lattice χ ≤ D.p ^ N * fullCount d H χ)
    (R : ℕ) (hR : 1 ≤ R) (j : ℕ) (hj : 2 ≤ j) (H : ℝ)
    (hS : (charSample D.p D.L (enlargedSet D) H).Finite) :
    ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ liftableGenerating d H χ}.ncard : ℝ) ≤
      (liftSet d R j H).ncard + (1 + (D.p : ℝ) ^ N) / R *
        ∑ᶠ χ ∈ {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∈ LowGood D H},
          (fullCount d H χ : ℝ) := by
  set A := {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ liftableGenerating d H χ}
  set B := {χ | χ ∈ A ∧ fullCount d H χ ≤ R ∧ allowedCount D d.lattice χ ≤ R}
  set E := {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∈ LowGood D H ∧
    0 < fullCount d H χ ∧ (R < fullCount d H χ ∨ R < allowedCount D d.lattice χ)}
  have hAB : A ⊆ B ∪ E := by
    intro χ hχ
    by_cases h : fullCount d H χ ≤ R ∧ allowedCount D d.lattice χ ≤ R
    · exact Or.inl ⟨hχ, h⟩
    · refine Or.inr ⟨hχ.1, hχ.2.1, fullCount_pos_of_liftable hfin d hχ.2, ?_⟩
      rcases not_and_or.1 h with h' | h'
      · exact Or.inl (not_le.1 h')
      · exact Or.inr (not_le.1 h')
  have hBimg : B ⊆ (fun i : liftCarrier d H => i.1.1) '' liftSet d R j H := by
    intro χ hχ
    obtain ⟨⟨hcs, hlift⟩, hf, ha⟩ := hχ
    obtain ⟨hlow, -, c, hc, hfull, hcol, hlifts⟩ := hlift
    refine ⟨⟨⟨χ, hcs⟩, ⟨c, hc⟩⟩, ⟨hlow, ?_, hf, ha, hfull, hcol, hlifts j hj⟩, rfl⟩
    rw [fullCount_eq]
    exact (Set.ncard_pos (fullSet_finite hfin d H χ)).2 ⟨c, hc, hcol, hfull⟩
  have hLf := liftSet_finite d R j H hS
  have hB : B.ncard ≤ (liftSet d R j H).ncard :=
    (Set.ncard_le_ncard hBimg (hLf.image _)).trans (Set.ncard_image_le hLf)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hp0 : (0 : ℝ) ≤ (D.p : ℝ) ^ N := by positivity
  have hE : (E.ncard : ℝ) ≤ (1 + (D.p : ℝ) ^ N) / R *
      ∑ᶠ χ ∈ {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∈ LowGood D H},
        (fullCount d H χ : ℝ) := by
    refine ncard_le_sum_mul D d H hS E (fun _ h => ⟨h.1, h.2.1⟩) _ (by positivity) ?_
    intro χ hχ
    obtain ⟨-, -, hpos, hor⟩ := hχ
    rw [div_mul_eq_mul_div, le_div_iff₀ hRpos, one_mul]
    have hf0 : (0 : ℝ) ≤ fullCount d H χ := Nat.cast_nonneg _
    rcases hor with h | h
    · have : (R : ℝ) ≤ fullCount d H χ := by exact_mod_cast h.le
      nlinarith
    · have h2 := hN H χ hpos
      have : (R : ℝ) ≤ (D.p : ℝ) ^ N * fullCount d H χ := by
        have : R ≤ D.p ^ N * fullCount d H χ := h.le.trans h2
        exact_mod_cast this
      nlinarith
  have hfinBE : (B ∪ E).Finite := hS.subset (by
    rintro χ (h | h)
    · exact h.1.1
    · exact h.1)
  have hA : A.ncard ≤ B.ncard + E.ncard :=
    (Set.ncard_le_ncard hAB hfinBE).trans (Set.ncard_union_le B E)
  have hA' : (A.ncard : ℝ) ≤ B.ncard + E.ncard := by exact_mod_cast hA
  have hB' : (B.ncard : ℝ) ≤ (liftSet d R j H).ncard := by exact_mod_cast hB
  linarith

theorem truncation_of_lemmas (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (hfin : RepresentativesFiniteP) (hfm : FirstMomentP) (hac : AllowedCountBoundP)
    (D : Datum) (d : LowDatum D) : ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ j, 2 ≤ j →
      Algebra.upperBoundR (fun H =>
        ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ liftableGenerating d H χ}.ncard : ℝ) /
          sc D H - ((liftSet d R j H).ncard : ℝ) / sc D H) (C / R) := by
  obtain ⟨C₁, hC₁⟩ := hfm D d
  obtain ⟨N, hN⟩ := hac D
  refine ⟨(1 + (D.p : ℝ) ^ N) * C₁, fun R hR j hj ε hε => ?_⟩
  filter_upwards [hC₁, eventually_gt_atTop (1 : ℝ)] with H hH hH1
  have hsc := sc_pos D hH1
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hl := liftable_le hfin d N (hN d) R hR j hj H (charSample_finite hfib hbig D H)
  have hc0 : 0 ≤ (1 + (D.p : ℝ) ^ N) / R := by positivity
  have h2 : (1 + (D.p : ℝ) ^ N) / R *
      ∑ᶠ χ ∈ {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∈ LowGood D H},
        (fullCount d H χ : ℝ) ≤ (1 + (D.p : ℝ) ^ N) / R * (C₁ * sc D H) :=
    mul_le_mul_of_nonneg_left hH hc0
  rw [← sub_div, div_le_iff₀ hsc]
  have e : ((1 + (D.p : ℝ) ^ N) * C₁ / R + ε) * sc D H =
      (1 + (D.p : ℝ) ^ N) / R * (C₁ * sc D H) + ε * sc D H := by ring
  rw [e]
  have hεs := mul_pos hε hsc
  linarith

open scoped Classical in
theorem exponentialMoment_of_lemmas (hfib : Arith.CharacterFibres)
    (hbig : Arith.EnlargedSetSpec) (hfin : RepresentativesFiniteP) (hfm : FirstMomentP)
    (hac : AllowedCountBoundP) (hgen : GeneratingColumnsP) (D : Datum) :
    ∃ C : ℝ, ∀ᶠ H in atTop, (∑ᶠ χ ∈ charSample D.p D.L (enlargedSet D) H,
      if χ ∈ LowGood D H ∧ IsGeneratingP D.p D.L D.ρ D.Z D.S D.C χ then
        (D.p : ℝ) ^ ((selmerRankP D.p D.L D.ρ D.Z D.S D.C χ : ℝ) / (D.p - 1)) else 0) ≤
        C * sc D H := by
  choose C hC using hfm D
  obtain ⟨N, hN⟩ := hac D
  refine ⟨∑ d : LowDatum D, (D.p : ℝ) ^ N * C d, ?_⟩
  have hall : ∀ᶠ H in atTop, ∀ d : LowDatum D, ∑ᶠ χ ∈ {χ | χ ∈ charSample D.p D.L
      (enlargedSet D) H ∧ χ ∈ LowGood D H}, (fullCount d H χ : ℝ) ≤ C d * sc D H :=
    Filter.eventually_all.2 hC
  filter_upwards [hall, hgen D] with H hH hgH
  have hS := charSample_finite hfib hbig D H
  set s := hS.toFinset
  set g : LowDatum D → PChar D.p D.F D.L → ℝ := fun d χ =>
    if χ ∈ LowGood D H then (D.p : ℝ) ^ N * fullCount d H χ else 0
  have hg0 : ∀ d χ, 0 ≤ g d χ := fun d χ => by
    simp only [g]
    split_ifs
    · positivity
    · exact le_rfl
  have hterm : ∀ χ ∈ s, (if χ ∈ LowGood D H ∧ IsGeneratingP D.p D.L D.ρ D.Z D.S D.C χ then
      (D.p : ℝ) ^ ((selmerRankP D.p D.L D.ρ D.Z D.S D.C χ : ℝ) / (D.p - 1)) else 0) ≤
      ∑ d, g d χ := by
    intro χ _
    split_ifs with h
    · obtain ⟨d₀, hl, hr⟩ := hgH χ h.1 h.2
      have hpos := fullCount_pos_of_liftable hfin d₀ hl
      have h2 : (allowedCount D d₀.lattice χ : ℝ) ≤ (D.p : ℝ) ^ N * fullCount d₀ H χ := by
        exact_mod_cast hN d₀ H χ hpos
      have h3 : g d₀ χ = (D.p : ℝ) ^ N * fullCount d₀ H χ := by simp [g, h.1]
      calc _ ≤ (allowedCount D d₀.lattice χ : ℝ) := hr
        _ ≤ g d₀ χ := by rw [h3]; exact h2
        _ ≤ ∑ d, g d χ := Finset.single_le_sum (fun d _ => hg0 d χ) (Finset.mem_univ d₀)
    · exact Finset.sum_nonneg fun d _ => hg0 d χ
  have hG : {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∈ LowGood D H}.Finite :=
    hS.subset fun _ h => h.1
  have hfilter : s.filter (· ∈ LowGood D H) = hG.toFinset := by
    ext χ
    simp [s]
  have hinner : ∀ d, ∑ χ ∈ s, g d χ ≤ (D.p : ℝ) ^ N * C d * sc D H := by
    intro d
    have e : ∑ χ ∈ s, g d χ = (D.p : ℝ) ^ N * ∑ᶠ χ ∈ {χ | χ ∈ charSample D.p D.L
        (enlargedSet D) H ∧ χ ∈ LowGood D H}, (fullCount d H χ : ℝ) := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hG, ← hfilter, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      simp only [g]
      split_ifs <;> simp
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hH d) (by positivity)
  rw [finsum_mem_eq_finite_toFinset_sum _ hS]
  calc _ ≤ ∑ χ ∈ s, ∑ d, g d χ := Finset.sum_le_sum hterm
    _ = ∑ d, ∑ χ ∈ s, g d χ := Finset.sum_comm
    _ ≤ ∑ d : LowDatum D, (D.p : ℝ) ^ N * C d * sc D H := Finset.sum_le_sum fun d _ => hinner d
    _ = (∑ d : LowDatum D, (D.p : ℝ) ^ N * C d) * sc D H := by rw [Finset.sum_mul]

theorem regConstK_spec (hbig : Arith.EnlargedSetSpec) (hsm : Arith.SupportMomentsP)
    (hlf : LevelFieldsP) (D : Datum) (m : ℕ) :
    IsRegularityConstant D (levelFields D m) (windowList m) (regConstK D m) := by
  apply Classical.epsilon_spec (p := IsRegularityConstant D (levelFields D m) (windowList m))
  have hK : ∀ K ∈ levelFields D m, FiniteDimensional D.F K ∧ IsGalois D.F K ∧
      ∀ x : D.L, x ^ D.p = 1 → x ∈ K := by
    intro K hK
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hK
    exact hlf D d m
  obtain ⟨C₀, w, hC₀, hw, h, -⟩ := hsm D.p D.F D.L (enlargedSet D) (hbig D).2.1
    (levelFields D m) hK (windowList m) (1 / ((m : ℝ) + 1)) (by positivity) (windowList_spec m)
  exact ⟨(C₀, w), hC₀, hw, h⟩

theorem goodComplement_of_lemmas (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (hsm : Arith.SupportMomentsP) (hlf : LevelFieldsP) (hlow : LowGoodMassP)
    (hreq : RequiredMassP) (D : Datum) (m : ℕ) (hm : 3 ≤ m) (M : ℕ) : ∃ C : ℝ,
    ∀ᶠ H in atTop,
      ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ Good D m H}.ncard : ℝ) *
        Real.log (Real.log H) ^ M ≤ C * sc D H := by
  obtain ⟨-, -, hreg⟩ := regConstK_spec hbig hsm hlf D m
  obtain ⟨C₁, h₁⟩ := hlow D M
  obtain ⟨C₂, h₂⟩ := hreg M
  obtain ⟨C₃, h₃⟩ := hreq D m hm M
  refine ⟨C₁ + C₂ + C₃, ?_⟩
  filter_upwards [h₁, h₂, h₃, eventually_ge_atTop (Real.exp 1)] with H e₁ e₂ e₃ hH
  have hb : 0 ≤ Real.log (Real.log H) ^ M := by
    have h1 : 1 ≤ Real.log H := by
      rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hH)]
      exact hH
    exact pow_nonneg (Real.log_nonneg h1) M
  have hS := charSample_finite hfib hbig D H
  set X := {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ LowGood D H}
  set Y := {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
    ¬ Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m) (regConstK D m).1
      (regConstK D m).2 H χ}
  set W := {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∈ LowGood D H ∧
    Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m) (regConstK D m).1
      (regConstK D m).2 H χ ∧ ¬ Req D m H χ}
  have hsub : {χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ Good D m H} ⊆ X ∪ Y ∪ W := by
    rintro χ ⟨hcs, hng⟩
    by_cases h1 : χ ∈ LowGood D H
    · by_cases h2 : Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m)
          (regConstK D m).1 (regConstK D m).2 H χ
      · exact Or.inr ⟨hcs, h1, h2, fun h3 => hng ⟨h1, h2, h3⟩⟩
      · exact Or.inl (Or.inr ⟨hcs, h2⟩)
    · exact Or.inl (Or.inl ⟨hcs, h1⟩)
  have hfin : (X ∪ Y ∪ W).Finite := hS.subset (by
    rintro χ ((h | h) | h)
    · exact h.1
    · exact h.1
    · exact h.1)
  have hc : ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧ χ ∉ Good D m H}.ncard : ℝ) ≤
      X.ncard + Y.ncard + W.ncard := by
    have := (Set.ncard_le_ncard hsub hfin).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le X Y) _))
    exact_mod_cast this
  have e₂' : (Y.ncard : ℝ) * Real.log (Real.log H) ^ M ≤ C₂ * sc D H := e₂
  calc _ ≤ ((X.ncard : ℝ) + Y.ncard + W.ncard) * Real.log (Real.log H) ^ M :=
        mul_le_mul_of_nonneg_right hc hb
    _ = (X.ncard : ℝ) * Real.log (Real.log H) ^ M + Y.ncard * Real.log (Real.log H) ^ M +
        W.ncard * Real.log (Real.log H) ^ M := by ring
    _ ≤ C₁ * sc D H + C₂ * sc D H + C₃ * sc D H := by linarith
    _ = (C₁ + C₂ + C₃) * sc D H := by ring

theorem firstMomentCore_of_lemmas (hfib : Arith.CharacterFibres)
    (hbig : Arith.EnlargedSetSpec) (hsm : Arith.SupportMomentsP) (hfin : RepresentativesFiniteP)
    (hac : AllowedCountBoundP) (hfm : FirstMomentP) (hgen : GeneratingColumnsP)
    (hlf : LevelFieldsP) (hlow : LowGoodMassP) (hreq : RequiredMassP) : FirstMomentCoreP :=
  ⟨fun D d => truncation_of_lemmas hfib hbig hfin hfm hac D d,
    fun D m hm M => goodComplement_of_lemmas hfib hbig hsm hlf hlow hreq D m hm M,
    fun D => exponentialMoment_of_lemmas hfib hbig hfin hfm hac hgen D,
    fun D => by
      filter_upwards [hgen D] with H hH χ hlow hg
      obtain ⟨d, hd, -⟩ := hH χ hlow hg
      exact ⟨d, hd⟩⟩

theorem firstMomentBounds_of_lemmas (hfib : Arith.CharacterFibres)
    (hbig : Arith.EnlargedSetSpec) (hsm : Arith.SupportMomentsP) (hfin : RepresentativesFiniteP)
    (hac : AllowedCountBoundP) (hfm : FirstMomentP) (hgen : GeneratingColumnsP)
    (hlf : LevelFieldsP) (hlow : LowGoodMassP) (hreq : RequiredMassP) : FirstMomentBoundsP :=
  firstMomentBounds_of_core hfib hbig
    (firstMomentCore_of_lemmas hfib hbig hsm hfin hac hfm hgen hlf hlow hreq)

end B0199.Moment.Main
