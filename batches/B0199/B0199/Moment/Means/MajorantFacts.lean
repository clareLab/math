module

public import B0199.Moment.Means.RowDistinct
public import B0199.Moment.Means.CellBounds
public import B0199.Moment.Means.CubeControl
public import B0199.Moment.Arith.Conditions

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset
open B0198.Moment.Means (vertex flips)

theorem norm_toComplex' (t : B0198.Cohomology.Circle) : ‖toComplex t‖ = 1 := by
  simp [toComplex, Complex.norm_exp]

theorem charValue_ofAdd (p : ℕ) [NeZero p] (v : ZMod p) :
    Arith.charValue p (Multiplicative.ofAdd v) = toComplex (zmodCircle p v) := by
  rw [zmodCircle_apply, toComplex_eq_base, B0198.Moment.Means.toComplex_coe]
  unfold Arith.charValue
  congr 1
  simp only [toAdd_ofAdd]
  push_cast
  ring

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem mem_candP_of_padding {H : ℝ} {e : GridRecord D m} {n : Fin (paddedLength D H e.1)}
    {q : PrimeIdeal D.F} (h : padding D m H e n = some q) : q ∈ candP D m H e :=
  (padding_spec H e).1 n q h

theorem cell_eq_of_candP {H : ℝ} {e e' : GridRecord D m} {q : PrimeIdeal D.F}
    (hq : q ∈ candP D m H e) (hq' : q ∈ candP D m H e') : e.1 = e'.1 :=
  (cellOf_of_candP hq).symm.trans (cellOf_of_candP hq')

theorem cells_distinct {fr : Shape D d m} {ℓ : fr.StrictLabel 2} (hfirst : fr.IsFirstEligible ℓ)
    (hb : 1 < Real.log (Real.log fr.H)) :
    (∀ i j, i ≠ j → (fr.prefixRecords i).1 ≠ (fr.prefixRecords j).1) ∧
    (∀ i, (fr.prefixRecords i).1 ≠ fr.recordA.1 ∧ (fr.prefixRecords i).1 ≠ fr.recordB.1) ∧
    fr.recordA.1 ≠ fr.recordB.1 := by
  obtain ⟨hP, ⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩ := firstEligible_levels hfirst
  set b := Real.log (Real.log fr.H) with hbdef
  have r3545 : b ^ (0.35 : ℝ) ≤ b ^ (0.45 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hb.le (by norm_num)
  have r4572 : b ^ (0.45 : ℝ) < b ^ (0.72 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num)
  have r7684 : b ^ (0.76 : ℝ) < b ^ (0.84 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num)
  set δ := (b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / ((m - 2 : ℕ) : ℝ) with hδ
  have hδ0 : 0 ≤ δ := div_nonneg (sub_nonneg.mpr r3545) (Nat.cast_nonneg _)
  have hup : ∀ i : Fin (m - 2), cellLevel fr.H (fr.prefixRecords i).1 < b ^ (0.45 : ℝ) := by
    intro i
    have hm : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by exact_mod_cast Fin.pos i
    have hi : ((i : ℕ) : ℝ) + 1 ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast i.isLt
    have e1 : ((m - 2 : ℕ) : ℝ) * δ = b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ) := by
      rw [hδ]
      field_simp
    have h2 : (((i : ℕ) : ℝ) + 1) * δ ≤ ((m - 2 : ℕ) : ℝ) * δ :=
      mul_le_mul_of_nonneg_right hi hδ0
    linarith [(hP i).2]
  refine ⟨fun i j hij h => ?_, fun i => ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · have hL : cellLevel fr.H (fr.prefixRecords i).1 = cellLevel fr.H (fr.prefixRecords j).1 := by
      rw [h]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have h1 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
      have h2 : (((i : ℕ) : ℝ) + 1) * δ ≤ (j : ℕ) * δ := mul_le_mul_of_nonneg_right h1 hδ0
      linarith [(hP i).2, (hP j).1]
    · have h1 : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hlt
      have h2 : (((j : ℕ) : ℝ) + 1) * δ ≤ (i : ℕ) * δ := mul_le_mul_of_nonneg_right h1 hδ0
      linarith [(hP j).2, (hP i).1]
  · have hL : cellLevel fr.H (fr.prefixRecords i).1 = cellLevel fr.H fr.recordA.1 := by rw [h]
    linarith [hup i]
  · have hL : cellLevel fr.H (fr.prefixRecords i).1 = cellLevel fr.H fr.recordB.1 := by rw [h]
    have r4584 : b ^ (0.45 : ℝ) < b ^ (0.84 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num)
    linarith [hup i]
  · have hL : cellLevel fr.H fr.recordA.1 = cellLevel fr.H fr.recordB.1 := by rw [h]
    linarith

variable {fr : Shape D d m}

theorem prime_ne_of_apart {x y : Points fr.prefixAxes} (hxy : apart fr.prefixAxes x y)
    {Px Py : Fin (m - 2) → PrimeIdeal D.F} (hx : prefixPrimes fr x = some Px)
    (hy : prefixPrimes fr y = some Py) (i : Fin (m - 2)) : Px i ≠ Py i := by
  intro h
  have hne := (apart_axisList_iff (m - 2) _ x y).mp hxy i
  have e₀ := prefixEntry_of_prefixPrimes hx i
  have e₁ := prefixEntry_of_prefixPrimes hy i
  rw [h] at e₀
  exact hne (padding_injective e₀ e₁)

theorem prefixPrimes_mem {x : Points fr.prefixAxes} {P : Fin (m - 2) → PrimeIdeal D.F}
    (hx : prefixPrimes fr x = some P) (i : Fin (m - 2)) :
    P i ∈ candP D m fr.H (fr.prefixRecords i) :=
  mem_candP_of_padding (prefixEntry_of_prefixPrimes hx i)

theorem mem_pointPrimes_iff {x : Points fr.prefixAxes} {P : Fin (m - 2) → PrimeIdeal D.F}
    (hx : prefixPrimes fr x = some P) {q : PrimeIdeal D.F} :
    q ∈ pointPrimes fr x ↔ ∃ i, P i = q := by
  classical
  unfold pointPrimes
  rw [hx]
  simp

theorem card_bases_le {J : ℕ} (hJ : ClassBound fr J) {x' y : Points fr.prefixAxes}
    {P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F} (hx : prefixPrimes fr x' = some P₀)
    (hy : prefixPrimes fr y = some P₁) (hc : IsControlConfiguration fr P₀ P₁) :
    (by classical exact univ.biUnion fun a'' : fr.axisA.carrier =>
      (basePoint fr x' y a'').toFinset : Finset (PrimeIdeal D.F)).card ≤ J := by
  classical
  have := hc.finiteDimensional
  have : NumberField (controlField fr P₀ P₁) := NumberField.of_module_finite D.F _
  let Q := ClassGroup (𝓞 (controlField fr P₀ P₁)) ⧸
    (powMonoidHom D.p : ClassGroup (𝓞 (controlField fr P₀ P₁)) →* _).range
  let _ : Fintype Q := Fintype.ofFinite Q
  let g : Q → Finset (PrimeIdeal D.F) := fun c =>
    ((if h : (baseCandidates fr P₀ P₁ fr.recordA c).Nonempty then some (Finset.min' _ h)
      else none).bind (padding D m fr.H fr.recordA)).toFinset
  have hsub : (univ.biUnion fun a'' : fr.axisA.carrier => (basePoint fr x' y a'').toFinset) ⊆
      univ.biUnion g := by
    intro q hq
    obtain ⟨a'', -, hq⟩ := mem_biUnion.mp hq
    rcases he : padding D m fr.H fr.recordA a'' with _ | e
    · unfold basePoint at hq
      simp [hx, hy, he] at hq
    · rw [basePoint_eq hx hy he, configBase_eq hc] at hq
      exact mem_biUnion.mpr ⟨endpointClass (controlField fr P₀ P₁) e, mem_univ _, hq⟩
  have hg : ∀ c, (g c).card ≤ 1 := fun c => by
    simp only [g]
    rcases (if h : (baseCandidates fr P₀ P₁ fr.recordA c).Nonempty then
      some (Finset.min' _ h) else none).bind (padding D m fr.H fr.recordA) with _ | e <;> simp
  calc _ ≤ (univ.biUnion g).card := card_le_card hsub
    _ ≤ ∑ c, (g c).card := card_biUnion_le
    _ ≤ ∑ _c : Q, 1 := sum_le_sum fun c _ => hg c
    _ = Nat.card Q := by rw [sum_const, card_univ, smul_eq_mul, mul_one, Nat.card_eq_fintype_card]
    _ ≤ J := hJ P₀ P₁ hc

end B0199.Moment.Means
