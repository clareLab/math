module

public import B0199.Moment.Means.RestrictedMean
public import B0199.Moment.Means.BoxReduction
public import B0199.Moment.Means.ShapeGrid
public import Mathlib.Data.List.GetD

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Filter Topology
open scoped ComplexConjugate BigOperators

variable {D : Datum} {d : LowDatum D} {m : ℕ}

def ColouredFactorisation : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (m : ℕ), 3 ≤ m → (-1 : ℤˣ) ^ m = levelSign D d.lattice →
    ∀ C₀ : ℝ, ∃ C₁ : ℝ, ∀ᶠ H : ℝ in atTop, ∀ (fr : Shape D d m) (spec : fr.Specification)
      (c₀ : (ZMod D.p)ˣ)
      (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
      (c : ZMod D.p), Local.RelationErrorCharacter D c₀ F₀ → c ≠ 0 → fr.H = H →
      (fr.inactive.card : ℝ) ≤ C₀ * (1 + Real.log (Real.log H)) →
      fr.IsFirstEligible spec.column →
      ∃ (C E : Type) (_ : Fintype C) (_ : Fintype E) (_ : Nonempty C) (_ : Nonempty E)
        (col : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → C)
        (col' : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisB.carrier → E)
        (S : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier →
          fr.axisB.carrier → ℂ)
        (G : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier →
          fr.axisB.carrier → Prop)
        (K : Points fr.prefixAxes → Points fr.prefixAxes → Points fr.prefixAxes → ℝ),
        (Fintype.card (C × E) : ℝ) ≤ Real.exp (C₁ * (1 + Real.log (Real.log H))) ∧
        (∀ x y a b, ‖S x y a b‖ ≤ 1) ∧
        (∀ x y a r b s, apart fr.prefixAxes x y → a ≠ r → b ≠ s →
          col x y a = col x y r → col' x y b = col' x y s →
          boundary fr.prefixAxes (fr.specifiedFixed spec) x y a r b s →
          fr.specifiedFixed spec x a b →
          (G x y a b ∧ G x y a s ∧ G x y r b ∧ G x y r s) ∧
          box (derivative fr.prefixAxes (specifiedPhase fr spec F₀ c) x y) a r b s =
            S x y a b * conj (S x y r b) * conj (S x y a s) * S x y r s) ∧
        (∀ y x z, 0 ≤ K y x z) ∧
        (∀ y x z, apart fr.prefixAxes x y → apart fr.prefixAxes z y →
          apart fr.prefixAxes x z →
          majorant (derivative fr.prefixAxes
            (fun x' a b => restrictedValue (G x' y a b) (S x' y a b)) x z) (K y x z)) ∧
        (𝔼 y, 𝔼 x, 𝔼 z, K y x z) ≤ Real.exp (-Real.exp (Real.log (Real.log H) ^ (0.35 : ℝ)))

theorem length_axisList : (n : ℕ) → (ax : Fin n → Axis) → (axisList n ax).length = n
  | 0, _ => rfl
  | n + 1, ax => by
    show (axisList n fun i => ax i.succ).length + 1 = n + 1
    rw [length_axisList n]

theorem inverseSizeSum_axisList : (n : ℕ) → (ax : Fin n → Axis) →
    inverseSizeSum (axisList n ax) = ∑ i, inverseSize (ax i).carrier
  | 0, _ => by simp [inverseSizeSum, axisList]
  | n + 1, ax => by
    rw [Fin.sum_univ_succ, ← inverseSizeSum_axisList n (fun i => ax i.succ)]
    simp [inverseSizeSum, axisList]

theorem window_mem (hm : 3 ≤ m) (s : Position m) : window m s ∈ windowList m := by
  have hlen : (windowList m).length = m := by
    simp [windowList]
    omega
  unfold window
  rcases s with i | j
  · dsimp only
    rw [List.getD_eq_getElem _ _ (show (i : ℕ) < (windowList m).length by rw [hlen]; omega)]
    exact List.getElem_mem _
  · dsimp only
    rw [List.getD_eq_getElem _ _
      (show m - 2 + (j : ℕ) < (windowList m).length by rw [hlen]; omega)]
    exact List.getElem_mem _

theorem nonneg_cell_of_candP {H : ℝ} {e : GridRecord D m} {q : PrimeIdeal D.F}
    (h : q ∈ candP D m H e) : 0 ≤ e.1 := by
  obtain ⟨-, -, hZ, hc, -⟩ := h
  rw [← hc]
  apply Int.floor_nonneg.2
  have hZ0 : 0 < Real.exp (Real.log (Real.log H) ^ 8) := Real.exp_pos _
  have hθ : 1 < 1 + Real.exp (-Real.log (Real.log H) ^ 2) := by
    linarith [Real.exp_pos (-Real.log (Real.log H) ^ 2)]
  refine div_nonneg (Real.log_nonneg ?_) (Real.log_pos hθ).le
  rw [le_div_iff₀ hZ0, one_mul]
  exact hZ.le

theorem exp_le_paddedLength {H : ℝ} (hb : 1 ≤ Real.log (Real.log H)) {k : ℤ} (hk : 0 ≤ k)
    (hw : Real.log (Real.log H) ^ (0.35 : ℝ) ≤ cellLevel H k) :
    Real.exp (Real.exp (Real.log (Real.log H) ^ (0.35 : ℝ))) ≤ (paddedLength D H k : ℝ) := by
  set b := Real.log (Real.log H)
  set θ := 1 + Real.exp (-b ^ 2)
  have hθ : 1 ≤ θ := by linarith [Real.exp_pos (-b ^ 2)]
  set y := Real.exp (b ^ 8) * θ ^ k
  have hZ : Real.exp 1 ≤ Real.exp (b ^ 8) :=
    Real.exp_le_exp.2 (one_le_pow₀ hb)
  have hy : Real.exp (b ^ 8) ≤ y := le_mul_of_one_le_right (Real.exp_pos _).le (one_le_zpow₀ hθ hk)
  have hy1 : Real.exp 1 ≤ y := hZ.trans hy
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy1
  have hlog1 : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hy0]
    exact hy1
  have hcell : cellLevel H k = Real.log (Real.log y) := rfl
  rw [hcell] at hw
  have h1 : Real.exp (b ^ (0.35 : ℝ)) ≤ Real.log y :=
    (Real.le_log_iff_exp_le (by linarith)).1 hw
  have h2 : Real.exp (Real.exp (b ^ (0.35 : ℝ))) ≤ y := (Real.le_log_iff_exp_le hy0).1 h1
  refine h2.trans ?_
  rw [paddedLength_eq]
  refine le_trans ?_ (Int.le_ceil _)
  have hf : (1 : ℝ) ≤ Module.finrank ℚ D.F := by exact_mod_cast Module.finrank_pos
  have hθk : θ ^ k ≤ θ ^ (k + 1) := zpow_le_zpow_right₀ hθ (by omega)
  have hpos : 0 ≤ Real.exp (b ^ 8) * θ ^ (k + 1) :=
    mul_nonneg (Real.exp_pos _).le (zpow_nonneg (by linarith) _)
  show Real.exp (b ^ 8) * θ ^ k ≤
    2 * (Module.finrank ℚ D.F : ℝ) * gridZ H * (1 + Real.exp (-gridB H ^ 2)) ^ (k + 1)
  have e : 2 * (Module.finrank ℚ D.F : ℝ) * gridZ H * (1 + Real.exp (-gridB H ^ 2)) ^ (k + 1) =
      (2 * (Module.finrank ℚ D.F : ℝ)) * (Real.exp (b ^ 8) * θ ^ (k + 1)) := by
    unfold gridZ gridB
    ring
  rw [e]
  calc Real.exp (b ^ 8) * θ ^ k ≤ Real.exp (b ^ 8) * θ ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hθk (Real.exp_pos _).le
    _ ≤ (2 * (Module.finrank ℚ D.F : ℝ)) * (Real.exp (b ^ 8) * θ ^ (k + 1)) :=
        le_mul_of_one_le_left hpos (by linarith)

theorem inverseSize_le {H : ℝ} (hb : 1 ≤ Real.log (Real.log H)) {k : ℤ} (hk : 0 ≤ k)
    (hw : Real.log (Real.log H) ^ (0.35 : ℝ) ≤ cellLevel H k) :
    inverseSize (paddedAxis D H k).carrier ≤
      Real.exp (-Real.exp (Real.log (Real.log H) ^ (0.35 : ℝ))) := by
  unfold inverseSize
  rw [card_paddedAxis, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (exp_le_paddedLength hb hk hw)

theorem specifiedPhase_zero {fr : Shape D d m} {spec : fr.Specification}
    {F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle}
    {c : ZMod D.p} {x : Points fr.prefixAxes} {a : fr.axisA.carrier} {b : fr.axisB.carrier}
    (h : ¬ fr.specifiedFixed spec x a b) : specifiedPhase fr spec F₀ c x a b = 0 := by
  unfold specifiedPhase
  rcases ht : fr.tupleAt x a b with _ | t
  · rfl
  · have hs : ¬ fr.SatisfiesFixed spec t := fun hs => h ⟨t, ht, hs⟩
    simp [hs]

theorem norm_specifiedPhase_le (fr : Shape D d m) (spec : fr.Specification)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (c : ZMod D.p) (x : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier) :
    ‖specifiedPhase fr spec F₀ c x a b‖ ≤ 1 := by
  unfold specifiedPhase
  rcases fr.tupleAt x a b with _ | t
  · simp
  · by_cases hs : fr.SatisfiesFixed spec t
    · simp [hs, norm_toComplex]
    · simp [hs]

theorem paddedMeanBound_of (hfac : ColouredFactorisation) (hclose : MissingCornerClosureP) :
    PaddedMeanBound := by
  intro D d m hm hsign C₀
  obtain ⟨C₁, hC₁⟩ := hfac D d m hm hsign C₀
  have hwin : ∀ᶠ H : ℝ in atTop, ∀ I ∈ windowList m,
      Real.log (Real.log H) ^ (0.35 : ℝ) ≤ (I (Real.log (Real.log H))).1 := by
    have h := (Filter.eventually_all_finite (I := {I | I ∈ windowList m})
      (List.finite_toSet _)).2 fun I hI => windowList_bounds m hm I hI
    filter_upwards [tendsto_loglog.eventually h] with H hH I hI
    exact (hH I hI).1
  set α : ℝ := 3 * m with hα
  have hα1 : 1 ≤ α := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  filter_upwards [hC₁, hwin, tendsto_loglog.eventually_ge_atTop 1,
    eventually_exp_gap (m - 2) 1 (Real.log (2 * α) + 3 * |C₁|)] with H hfacH hwinH hb hgap
  intro fr spec c₀ F₀ c hrel hc hH hin
  set b := Real.log (Real.log H) with hbdef
  set E := Real.exp (b ^ (0.35 : ℝ)) with hE
  by_cases hex : ∃ x a b', fr.specifiedFixed spec x a b'
  swap
  · have h0 : ∀ x a b', specifiedPhase fr spec F₀ c x a b' = 0 := fun x a b' =>
      specifiedPhase_zero fun h => hex ⟨x, a, b', h⟩
    have hz : mean fr.prefixAxes (specifiedPhase fr spec F₀ c) = 0 := by simp [mean, h0]
    rw [hz, norm_zero]
    exact (Real.exp_pos _).le
  obtain ⟨x₀, a₀, b₀, t₀, -, hsat⟩ := hex
  have hfirst : fr.IsFirstEligible spec.column := hsat.2.2.2.2.2.2.1
  obtain ⟨C, E', _, _, _, _, col, col', S, G, K, hcard, hS, hbox, hK0, hK, hKmean⟩ :=
    hfacH fr spec c₀ F₀ c hrel hc hH hin hfirst
  have hcell : ∀ s, 0 ≤ (fr.record s).1 := fun s => nonneg_cell_of_candP (hsat.1.1 s)
  have hwins : ∀ s, (window m s b).1 ≤ cellLevel H (fr.record s).1 := by
    intro s
    rcases s with i | j
    · have h := (hfirst.1 i).1.2.2.1
      rw [hH] at h
      exact h
    · fin_cases j
      · have h := hfirst.2.1.2.2.1.1
        rw [hH] at h
        exact h
      · have h := hfirst.2.1.2.2.2.1.1
        rw [hH] at h
        exact h
  have hlev : ∀ s, b ^ (0.35 : ℝ) ≤ cellLevel H (fr.record s).1 := fun s =>
    (hwinH (window m s) (window_mem hm s)).trans (hwins s)
  have hinv : ∀ s, inverseSize (paddedAxis D H (fr.record s).1).carrier ≤ Real.exp (-E) :=
    fun s => inverseSize_le hb (hcell s) (hlev s)
  have hsizel : inverseSizeSum fr.prefixAxes ≤ (m - 2 : ℕ) * Real.exp (-E) := by
    unfold Shape.prefixAxes
    rw [inverseSizeSum_axisList, hH]
    calc ∑ i, inverseSize (paddedAxis D H (fr.prefixRecords i).1).carrier
        ≤ ∑ _i : Fin (m - 2), Real.exp (-E) := Finset.sum_le_sum fun i _ => hinv (.inl i)
      _ = (m - 2 : ℕ) * Real.exp (-E) := by simp
  have hA : inverseSize fr.axisA.carrier ≤ Real.exp (-E) := by
    have h := hinv (posA m)
    have e : fr.record (posA m) = fr.recordA := by simp [Shape.record, posA]
    rw [e] at h
    unfold Shape.axisA
    rw [hH]
    exact h
  have hB : inverseSize fr.axisB.carrier ≤ Real.exp (-E) := by
    have h := hinv (posB m)
    have e : fr.record (posB m) = fr.recordB := by simp [Shape.record, posB]
    rw [e] at h
    unfold Shape.axisB
    rw [hH]
    exact h
  have hm2 : ((m - 2 : ℕ) : ℝ) + 2 = m := by
    have : 2 ≤ m := by omega
    push_cast [Nat.cast_sub this]
    ring
  have hβ : 0 ≤ C₁ * (1 + b) := by
    have h1 : (1 : ℝ) ≤ Fintype.card (C × E') := by exact_mod_cast Fintype.card_pos
    exact Real.one_le_exp_iff.1 (h1.trans hcard)
  have he := (Real.exp_pos (-E)).le
  have key : ((m - 2 : ℕ) : ℝ) * Real.exp (-E) + 2 * Real.exp (-E) = m * Real.exp (-E) := by
    rw [← hm2]
    ring
  have hαe : α * Real.exp (-E) = 3 * (m * Real.exp (-E)) := by
    rw [hα]
    ring
  have hme : 0 ≤ (m : ℝ) * Real.exp (-E) := mul_nonneg (Nat.cast_nonneg _) he
  have hmean : (𝔼 y, 𝔼 x, 𝔼 z, K y x z) + 3 * inverseSizeSum fr.prefixAxes ≤ α * Real.exp (-E) := by
    linarith [hKmean, hsizel, key, hαe]
  have hsize : inverseSizeSum fr.prefixAxes + inverseSize fr.axisA.carrier +
      inverseSize fr.axisB.carrier ≤ α * Real.exp (-E) := by
    linarith [hsizel, hA, hB, key, hαe]
  have hdec := restricted_mean_decay fr.prefixAxes fr.axisA.carrier fr.axisB.carrier C E'
    (specifiedPhase fr spec F₀ c) (fr.specifiedFixed spec) col col' S G K
    (norm_specifiedPhase_le fr spec F₀ c) (fun x a b' h => specifiedPhase_zero h) hS
    (fun x y a r b' s hxy har hbs _ _ hbd => hclose D d m fr spec hm x y a r b' s hxy har hbs hbd)
    hbox hK0 hK hα1 (Real.exp_pos _).le hβ hcard hmean hsize
  have hlen : fr.prefixAxes.length = m - 2 := length_axisList _ _
  rw [hlen] at hdec
  refine hdec.trans (decay_le_of_gap (m - 2) (by linarith) ?_)
  have hlog : 0 ≤ Real.log (2 * α) := Real.log_nonneg (by linarith)
  have hb0 : 0 ≤ b := by linarith
  rw [pow_one] at hgap
  have h1 : Real.log (2 * α) ≤ Real.log (2 * α) * (1 + b) := by nlinarith
  have h2 : C₁ * (1 + b) ≤ |C₁| * (1 + b) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have h3 : (Real.log (2 * α) + 3 * |C₁|) * (1 + b) =
      Real.log (2 * α) * (1 + b) + 3 * (|C₁| * (1 + b)) := by ring
  rw [← hE]
  linarith

end B0199.Moment.Means
