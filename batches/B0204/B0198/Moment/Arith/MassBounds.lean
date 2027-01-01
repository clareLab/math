module

public import B0198.Moment.Arith.SupportCounts
public import B0198.Moment.Arith.Density

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField Finset Filter
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

def RapidlyDecreasing (Q : ℕ → SquareClass F → Prop) : Prop :=
  ∀ M : ℕ, ∃ A : ℝ, ∀ᶠ X : ℕ in atTop,
    ({a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ Q X a}.ncard : ℝ) *
      Real.log (Real.log X) ^ M ≤ A * X

theorem sample_filter_finite (X : ℕ) (P : SquareClass F → Prop) :
    {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ P a}.Finite :=
  (sample_finite X).subset fun _ h => h.1

theorem loglog_nonneg {X : ℕ} (hX : 3 ≤ X) : 0 ≤ Real.log (Real.log X) := by
  have hX' : (3 : ℝ) ≤ X := by exact_mod_cast hX
  apply Real.log_nonneg
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem RapidlyDecreasing.mono {Q Q' : ℕ → SquareClass F → Prop} (h : RapidlyDecreasing Q)
    (hQ : ∀ᶠ X : ℕ in atTop, ∀ a, a ∈ sample (Set.univ : Set (SquareClass F)) X →
      Q' X a → Q X a) :
    RapidlyDecreasing Q' := by
  intro M
  obtain ⟨A, hA⟩ := h M
  refine ⟨A, ?_⟩
  filter_upwards [hA, hQ, eventually_ge_atTop 3] with X hX hX' h3
  have hb := pow_nonneg (loglog_nonneg h3) M
  have hsub : {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ Q' X a} ⊆
      {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ Q X a} :=
    fun a ha => ⟨ha.1, hX' a ha.1 ha.2⟩
  have hle := Set.ncard_le_ncard hsub (sample_filter_finite X _)
  calc _ ≤ ({a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ Q X a}.ncard : ℝ) *
        Real.log (Real.log X) ^ M := mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hb
    _ ≤ A * X := hX

theorem RapidlyDecreasing.or {Q Q' : ℕ → SquareClass F → Prop} (h : RapidlyDecreasing Q)
    (h' : RapidlyDecreasing Q') : RapidlyDecreasing fun X a => Q X a ∨ Q' X a := by
  intro M
  obtain ⟨A, hA⟩ := h M
  obtain ⟨A', hA'⟩ := h' M
  refine ⟨A + A', ?_⟩
  filter_upwards [hA, hA', eventually_ge_atTop 3] with X hX hX' h3
  have hb := pow_nonneg (loglog_nonneg h3) M
  have hset : {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ (Q X a ∨ Q' X a)} =
      {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ Q X a} ∪
        {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ Q' X a} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_union, and_or_left]
  have hle := Set.ncard_union_le {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ Q X a}
    {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ Q' X a}
  rw [hset]
  calc _ ≤ (({a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ Q X a}.ncard : ℝ) +
        {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ Q' X a}.ncard) *
          Real.log (Real.log X) ^ M := mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hb
    _ = ({a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ Q X a}.ncard : ℝ) *
          Real.log (Real.log X) ^ M +
        ({a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ Q' X a}.ncard : ℝ) *
          Real.log (Real.log X) ^ M := add_mul _ _ _
    _ ≤ A * X + A' * X := add_le_add hX hX'
    _ = (A + A') * X := by ring

theorem RapidlyDecreasing.exists_mem {ι : Type*} (l : List ι)
    {Q : ι → ℕ → SquareClass F → Prop} (h : ∀ i ∈ l, RapidlyDecreasing (Q i)) :
    RapidlyDecreasing fun X a => ∃ i ∈ l, Q i X a := by
  induction l with
  | nil =>
    intro M
    refine ⟨0, Eventually.of_forall fun X => ?_⟩
    have he : {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ ∃ i ∈ ([] : List ι),
        Q i X a} = ∅ := by
      ext a
      simp
    rw [he, Set.ncard_empty]
    simp
  | cons i l ih =>
    have h1 := h i List.mem_cons_self
    have h2 := ih fun j hj => h j (List.mem_cons_of_mem i hj)
    refine (h1.or h2).mono (Eventually.of_forall fun X a _ ha => ?_)
    obtain ⟨j, hj, hq⟩ := ha
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inl hq
    · exact Or.inr ⟨j, hj, hq⟩

theorem mass_eq_ncard (P : SquareClass F → Prop) (X : ℕ) :
    mass Set.univ P X = ({a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ P a}.ncard : ℝ) /
      Nat.card (sample (Set.univ : Set (SquareClass F)) X) := by
  unfold mass average
  congr 1
  rw [finsum_mem_eq_finite_toFinset_sum _ (sample_finite X)]
  have hset : {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ P a} =
      ↑((sample_finite (F := F) X).toFinset.filter P) := by
    ext a
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
  rw [hset, Set.ncard_coe_finset]
  simp only [B0198.Sums.indicator]
  rw [Finset.sum_boole]

theorem mass_mul_le (Q : ℕ → SquareClass F → Prop) (h : RapidlyDecreasing Q) (M : ℕ) :
    ∃ D : ℝ, ∀ᶠ X : ℕ in atTop, mass Set.univ (Q X) X * Real.log (Real.log X) ^ M ≤ D := by
  obtain ⟨A, hA⟩ := h M
  obtain ⟨c, C, hc, -, hbd⟩ := sample_card_bounds F
  refine ⟨A / c, ?_⟩
  filter_upwards [hA, hbd, eventually_ge_atTop 3] with X hX hN h3
  have hX0 : (0 : ℝ) < X := by
    have : (3 : ℝ) ≤ X := by exact_mod_cast h3
    linarith
  have hb := pow_nonneg (loglog_nonneg h3) M
  have hN0 : (0 : ℝ) < Nat.card (sample (Set.univ : Set (SquareClass F)) X) :=
    lt_of_lt_of_le (mul_pos hc hX0) hN.1
  have hA0 : 0 ≤ A := by
    have h0 : (0 : ℝ) ≤ ({a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ Q X a}.ncard : ℝ) *
        Real.log (Real.log X) ^ M := mul_nonneg (Nat.cast_nonneg _) hb
    by_contra hneg
    have : A * X < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hX0
    linarith
  rw [mass_eq_ncard, div_mul_eq_mul_div, div_le_iff₀ hN0]
  calc _ ≤ A * X := hX
    _ = A / c * (c * X) := by field_simp
    _ ≤ A / c * Nat.card (sample (Set.univ : Set (SquareClass F)) X) :=
        mul_le_mul_of_nonneg_left hN.1 (div_nonneg hA0 hc.le)

end B0198.Moment.Arith
