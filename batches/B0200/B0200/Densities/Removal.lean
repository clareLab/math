module

public import B0200.Statements.Main
public import B0198.Arithmetic.Valuations
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Prime.Infinite

public section

namespace B0200

open B0198.Arithmetic B0198.Twists Filter Topology

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem tendsto_averageBy_diff_singleton {N : SquareClass F → ℕ} {U : Set (SquareClass F)}
    {a₀ : SquareClass F} (ha₀ : a₀ ∈ U) (hfin : ∀ X, (sampleBy N U X).Finite)
    (hcard : Tendsto (fun X => (Nat.card (sampleBy N U X) : ℝ)) atTop atTop)
    {f : SquareClass F → ℝ} {L : ℝ} (h : Tendsto (averageBy N U f) atTop (𝓝 L)) :
    Tendsto (averageBy N (U \ {a₀}) f) atTop (𝓝 L) := by
  have hev : ∀ᶠ X in atTop, averageBy N U f X + (averageBy N U f X - f a₀) *
      ((Nat.card (sampleBy N U X) : ℝ) - 1)⁻¹ = averageBy N (U \ {a₀}) f X := by
    filter_upwards [eventually_ge_atTop (N a₀), hcard.eventually_ge_atTop 2] with X hX hn
    set s := sampleBy N U X
    have hmem : a₀ ∈ s := ⟨ha₀, hX⟩
    have hS : sampleBy N (U \ {a₀}) X = s \ {a₀} := by
      ext a
      simp only [s, sampleBy, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      tauto
    have hins : s = insert a₀ (s \ {a₀}) := by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hmem]
    have hnot : a₀ ∉ s \ {a₀} := fun h => h.2 rfl
    have hd : (s \ {a₀}).Finite := (hfin X).sdiff
    have hsum : ∑ᶠ a ∈ s, f a = f a₀ + ∑ᶠ a ∈ s \ {a₀}, f a := by
      conv_lhs => rw [hins]
      exact finsum_mem_insert f hnot hd
    have hc : (Nat.card s : ℝ) = (Nat.card (s \ {a₀} : Set (SquareClass F)) : ℝ) + 1 := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      conv_lhs => rw [hins]
      rw [Set.ncard_insert_of_notMem hnot hd]
      push_cast
      ring
    have hm : (Nat.card (s \ {a₀} : Set (SquareClass F)) : ℝ) ≠ 0 := by
      intro h0
      rw [h0] at hc
      linarith
    unfold averageBy
    rw [hS, hsum, hc, add_sub_cancel_right]
    field_simp
    ring
  have hsub : Tendsto (fun X => (Nat.card (sampleBy N U X) : ℝ) - 1) atTop atTop := by
    have h' := tendsto_atTop_add_const_right atTop (-1 : ℝ) hcard
    simpa [sub_eq_add_neg] using h'
  have h1 := tendsto_inv_atTop_zero.comp hsub
  have h2 : Tendsto (fun X => averageBy N U f X + (averageBy N U f X - f a₀) *
      ((Nat.card (sampleBy N U X) : ℝ) - 1)⁻¹) atTop (𝓝 (L + (L - f a₀) * 0)) :=
    h.add ((h.sub tendsto_const_nhds).mul h1)
  rw [mul_zero, add_zero] at h2
  exact h2.congr' hev

theorem tendsto_card_sublevel {α : Type*} [Infinite α] (N : α → ℕ)
    (hfin : ∀ X, {a | N a ≤ X}.Finite) :
    Tendsto (fun X => (Nat.card {a | N a ≤ X} : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun M => ?_)
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq α M
  refine eventually_atTop.mpr ⟨s.sup N, fun X hX => ?_⟩
  rw [Nat.card_coe_set_eq, ← hs, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun a ha => (Finset.le_sup (f := N) ha).trans hX) (hfin X)

theorem injective_primes_squareClass :
    Function.Injective fun p : Nat.Primes =>
      (QuotientGroup.mk (Units.mk0 (p.val : ℚ) (by exact_mod_cast p.2.ne_zero)) :
        SquareClass ℚ) := by
  intro p q hpq
  obtain ⟨g, hg⟩ := (squareClass_eq _ _).mp hpq
  have hg' : (q.val : ℚ) = p.val * (g.val) ^ 2 := by
    simpa using congrArg Units.val hg
  have : Fact p.val.Prime := ⟨p.2⟩
  have : Fact q.val.Prime := ⟨q.2⟩
  by_contra hne
  have hne' : p.val ≠ q.val := fun h => hne (Subtype.ext h)
  have hv := congrArg (padicValRat p.val) hg'
  rw [padicValRat.mul (by exact_mod_cast p.2.ne_zero) (pow_ne_zero 2 g.ne_zero),
    padicValRat.pow, padicValRat.self p.2.one_lt, padicValRat.of_nat,
    multiplicity_primes hne'] at hv
  push_cast at hv
  omega

instance : Infinite (SquareClass ℚ) :=
  have : Infinite Nat.Primes := Nat.infinite_setOfPred_prime.to_subtype
  Infinite.of_injective _ injective_primes_squareClass

end B0200
