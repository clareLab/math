-- Changed for B0095: ported to Lean v4.36.0 and Mathlib fc4f59e5.
module

public import SelbergDefinitions.Statement.ShortPrimes
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section

open Finset Real ArithmeticFunction MeasureTheory Chebyshev

namespace Selberg.ShortPrimes

theorem natSet_eq_filter {J : Set ℝ} {B : ℝ} (hJ : J ⊆ Set.Icc 0 B)
    [DecidablePred fun n : ℕ => (n : ℝ) ∈ J] :
    {n : ℕ | (n : ℝ) ∈ J} = ↑((range (⌊B⌋₊ + 1)).filter fun n : ℕ => (n : ℝ) ∈ J) := by
  ext n
  simp only [Set.mem_ofPred_eq, coe_filter, mem_range]
  constructor
  · intro h
    refine ⟨Nat.lt_succ_of_le (Nat.le_floor (hJ h).2), h⟩
  · exact fun h => h.2

theorem delta_eq_sum {J : Set ℝ} {B : ℝ} (hJ : J ⊆ Set.Icc 0 B)
    [DecidablePred fun n : ℕ => (n : ℝ) ∈ J] :
    Delta J = ∑ n ∈ (range (⌊B⌋₊ + 1)).filter (fun n : ℕ => (n : ℝ) ∈ J), Λ n - volume.real J := by
  rw [Delta, natSet_eq_filter hJ, finsum_mem_coe_finset]

theorem sum_Ioc_eq_psi_sub {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    [DecidablePred fun n : ℕ => (n : ℝ) ∈ Set.Ioc x y] :
    ∑ n ∈ (range (⌊y⌋₊ + 1)).filter (fun n : ℕ => (n : ℝ) ∈ Set.Ioc x y), Λ n = ψ y - ψ x := by
  have hs : (range (⌊y⌋₊ + 1)).filter (fun n : ℕ => (n : ℝ) ∈ Set.Ioc x y) = Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    ext n
    simp only [mem_filter, mem_range, Set.mem_Ioc, mem_Ioc]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨(Nat.floor_lt hx).mpr h1, Nat.le_floor h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Nat.lt_succ_of_le h2, (Nat.floor_lt hx).mp h1, ?_⟩
      exact (Nat.le_floor_iff (hx.trans hxy)).mp h2
  rw [hs, psi, psi, ← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_le_floor hxy)]
  ring

theorem delta_Ioc {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Delta (Set.Ioc x y) = ψ y - ψ x - (y - x) := by
  rw [delta_eq_sum (B := y) (fun t (ht : t ∈ Set.Ioc x y) => ⟨hx.trans ht.1.le, ht.2⟩),
    sum_Ioc_eq_psi_sub hx hxy,
    volume_real_Ioc_of_le hxy]

theorem sum_filter_le_of_subset {s : Finset ℕ} {J J' : Set ℝ} (h : J ⊆ J')
    [DecidablePred fun n : ℕ => (n : ℝ) ∈ J] [DecidablePred fun n : ℕ => (n : ℝ) ∈ J'] :
    ∑ n ∈ s.filter (fun n : ℕ => (n : ℝ) ∈ J), Λ n ≤ ∑ n ∈ s.filter (fun n : ℕ => (n : ℝ) ∈ J'), Λ n :=
  sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun _ _ hn => h hn)
    fun _ _ _ => vonMangoldt_nonneg

theorem vonMangoldt_le_of_mem_range {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (hn : n ∈ range (⌊B⌋₊ + 1)) :
    Λ n ≤ Real.log (B + 1) := by
  refine vonMangoldt_le_log.trans ?_
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp only [Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by linarith)
  · have h1 : (n : ℝ) ≤ B := (Nat.le_floor_iff hB).mp (Nat.lt_succ_iff.mp (mem_range.mp hn))
    exact Real.log_le_log (by exact_mod_cast h) (by linarith)

theorem sum_filter_eq_le {s : Finset ℕ} {B u : ℝ} (hB : 0 ≤ B) (hs : s = range (⌊B⌋₊ + 1)) :
    ∑ n ∈ s.filter (fun n : ℕ => (n : ℝ) = u), Λ n ≤ Real.log (B + 1) := by
  have hcard : (s.filter (fun n : ℕ => (n : ℝ) = u)).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    have := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    exact_mod_cast this
  calc ∑ n ∈ s.filter (fun n : ℕ => (n : ℝ) = u), Λ n
      ≤ ∑ n ∈ s.filter (fun n : ℕ => (n : ℝ) = u), Real.log (B + 1) :=
        sum_le_sum fun n hn => vonMangoldt_le_of_mem_range hB (hs ▸ (mem_filter.mp hn).1)
    _ = (s.filter (fun n : ℕ => (n : ℝ) = u)).card * Real.log (B + 1) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 1 * Real.log (B + 1) := by
        gcongr
        · exact Real.log_nonneg (by linarith)
        · exact_mod_cast hcard
    _ = Real.log (B + 1) := one_mul _

theorem sum_Icc_sub_Ioo_le {u v B : ℝ} (hB : 0 ≤ B) :
    ∑ n ∈ (range (⌊B⌋₊ + 1)).filter (fun n : ℕ => (n : ℝ) ∈ Set.Icc u v), Λ n -
      ∑ n ∈ (range (⌊B⌋₊ + 1)).filter (fun n : ℕ => (n : ℝ) ∈ Set.Ioo u v), Λ n ≤
        2 * Real.log (B + 1) := by
  set s := range (⌊B⌋₊ + 1) with hs
  have hsub : s.filter (fun n : ℕ => (n : ℝ) ∈ Set.Ioo u v) ⊆
      s.filter (fun n : ℕ => (n : ℝ) ∈ Set.Icc u v) :=
    monotone_filter_right _ fun _ _ hn => Set.Ioo_subset_Icc_self hn
  rw [← sum_sdiff hsub, add_sub_cancel_right]
  have hsd : s.filter (fun n : ℕ => (n : ℝ) ∈ Set.Icc u v) \
      s.filter (fun n : ℕ => (n : ℝ) ∈ Set.Ioo u v) ⊆
        s.filter (fun n : ℕ => (n : ℝ) = u) ∪ s.filter (fun n : ℕ => (n : ℝ) = v) := by
    intro n hn
    simp only [mem_sdiff, mem_filter, Set.mem_Icc, Set.mem_Ioo, not_and, not_lt] at hn
    simp only [mem_union, mem_filter]
    obtain ⟨⟨hn, h1, h2⟩, h3⟩ := hn
    by_cases hu : (n : ℝ) = u
    · exact Or.inl ⟨hn, hu⟩
    · exact Or.inr ⟨hn, le_antisymm h2 (h3 hn (lt_of_le_of_ne h1 (Ne.symm hu)))⟩
  calc _ ≤ ∑ n ∈ s.filter (fun n : ℕ => (n : ℝ) = u) ∪ s.filter (fun n : ℕ => (n : ℝ) = v), Λ n :=
        sum_le_sum_of_subset_of_nonneg hsd fun _ _ _ => vonMangoldt_nonneg
    _ ≤ ∑ n ∈ s.filter (fun n : ℕ => (n : ℝ) = u), Λ n +
          ∑ n ∈ s.filter (fun n : ℕ => (n : ℝ) = v), Λ n := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ => vonMangoldt_nonneg)
    _ ≤ 2 * Real.log (B + 1) := by
        linarith [sum_filter_eq_le (u := u) hB hs, sum_filter_eq_le (u := v) hB hs]

theorem abs_delta_sub_le {J : Set ℝ} {u v B : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hvB : v ≤ B)
    (h1 : Set.Ioo u v ⊆ J) (h2 : J ⊆ Set.Icc u v) :
    |Delta J - Delta (Set.Ioc u v)| ≤ 2 * Real.log (B + 1) := by
  classical
  have hB : 0 ≤ B := hu.trans (huv.trans hvB)
  have hJ : J ⊆ Set.Icc 0 B := fun t ht => ⟨hu.trans (h2 ht).1, (h2 ht).2.trans hvB⟩
  have hI : Set.Ioc u v ⊆ Set.Icc 0 B := fun t ht => ⟨hu.trans ht.1.le, ht.2.trans hvB⟩
  have hvol : volume.real J = v - u := by
    apply le_antisymm
    · rw [← volume_real_Icc_of_le huv]
      exact measureReal_mono h2 measure_Icc_lt_top.ne
    · rw [← Real.volume_real_Ioo_of_le huv]
      exact measureReal_mono h1 ((measure_mono h2).trans_lt measure_Icc_lt_top).ne
  rw [delta_eq_sum hJ, delta_eq_sum hI, hvol, volume_real_Ioc_of_le huv]
  have a1 := sum_filter_le_of_subset (s := range (⌊B⌋₊ + 1)) h1
  have a2 := sum_filter_le_of_subset (s := range (⌊B⌋₊ + 1)) h2
  have a3 := sum_filter_le_of_subset (s := range (⌊B⌋₊ + 1)) (Set.Ioo_subset_Ioc_self : Set.Ioo u v ⊆ Set.Ioc u v)
  have a4 := sum_filter_le_of_subset (s := range (⌊B⌋₊ + 1)) (Set.Ioc_subset_Icc_self : Set.Ioc u v ⊆ Set.Icc u v)
  have a5 := sum_Icc_sub_Ioo_le (u := u) (v := v) hB
  rw [abs_le]
  constructor <;> linarith

theorem ordConnected_bounds {J : Set ℝ} (hJ : J.OrdConnected) (hne : J.Nonempty) {a b : ℝ}
    (hsub : J ⊆ Set.Icc a b) :
    Set.Ioo (sInf J) (sSup J) ⊆ J ∧ J ⊆ Set.Icc (sInf J) (sSup J) ∧
      a ≤ sInf J ∧ sInf J ≤ sSup J ∧ sSup J ≤ b := by
  have hbdd : BddAbove J := ⟨b, fun t ht => (hsub ht).2⟩
  have hbdd' : BddBelow J := ⟨a, fun t ht => (hsub ht).1⟩
  refine ⟨?_, fun t ht => ⟨csInf_le hbdd' ht, le_csSup hbdd ht⟩, ?_, ?_, ?_⟩
  · exact (show IsConnected J from ⟨hne, hJ.isPreconnected⟩).Ioo_csInf_csSup_subset hbdd' hbdd
  · exact le_csInf hne fun t ht => (hsub ht).1
  · obtain ⟨t, ht⟩ := hne
    exact (csInf_le hbdd' ht).trans (le_csSup hbdd ht)
  · exact csSup_le hne fun t ht => (hsub ht).2

end Selberg.ShortPrimes
