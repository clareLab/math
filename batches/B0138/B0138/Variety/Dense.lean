module

public import B0138.Variety.Approximation
public import B0138.Variety.Fibre
public import B0138.Variety.Lines
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0138

open Finset B0055 Function

open scoped Classical

def denseStep (k C : ℕ) : ℕ :=
  2 ^ (k + 1) * ((k + 1) * (2 ^ k * (k + 3 + 2 * k * C) + 2 * k * C) + 1) + 2 * (k + 1) * C

def denseConst : ℕ → ℕ
  | 0 => 0
  | k + 1 => denseStep k (denseConst k)

namespace MultilinearSystem

def DenseVarietyBound (K W : Type) [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [Fintype W] (k C : ℕ) : Prop :=
  ∀ (Γ : MultilinearSystem K W k) (ρ : ℝ), 0 ≤ ρ →
    (Fintype.card W : ℝ) ^ k ≤ (Fintype.card K : ℝ) ^ ρ * #(univ.filter fun x => x ∈ Γ.variety) →
    ∃ Γ' : MultilinearSystem K W k, Γ'.variety ⊆ Γ.variety ∧ (0 : Fin k → W) ∈ Γ'.variety ∧
      (Γ'.size : ℝ) ≤ C * (ρ + 1)

variable {K W : Type} [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Fintype W]

theorem two_le_card_field : (2 : ℝ) ≤ Fintype.card K := by
  have h : 1 < Fintype.card K := Fintype.one_lt_card
  have h2 : 2 ≤ Fintype.card K := h
  exact_mod_cast h2

theorem exists_dense_fibres {k C : ℕ} (hk : DenseVarietyBound K W k C)
    (Γ : MultilinearSystem K W (k + 1)) (i : Fin (k + 1)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hV : (Fintype.card W : ℝ) ^ (k + 1) ≤
      (Fintype.card K : ℝ) ^ ρ * #(univ.filter fun z => z ∈ Γ.variety)) :
    ∃ U : MultilinearSystem K W k, U.size ≤ ⌊2 * C * (ρ + 1)⌋₊ ∧ (0 : Fin k → W) ∈ U.variety ∧
      ∀ x ∈ U.variety, (Fintype.card W : ℝ) ≤
        ((Fintype.card K : ℝ) ^ (ρ + (k + 3) + k * ⌊2 * C * (ρ + 1)⌋₊)) ^ 2 ^ k *
          #(univ.filter fun u => i.insertNth u x ∈ Γ.variety) := by
  obtain ⟨fib, hfib⟩ : ∃ f : (Fin k → W) → Finset W,
      ∀ x, f x = univ.filter fun u => i.insertNth u x ∈ Γ.variety := ⟨_, fun _ => rfl⟩
  obtain ⟨sl, hsl⟩ : ∃ f : W → Finset (Fin k → W),
      ∀ y, f y = univ.filter fun x => i.insertNth y x ∈ Γ.variety := ⟨_, fun _ => rfl⟩
  have hsum_sl : ∑ y, #(sl y) = #(univ.filter fun z => z ∈ Γ.variety) := by
    have h := sum_card_filter_comm (fun (x : Fin k → W) (u : W) => i.insertNth u x ∈ Γ.variety)
    rw [card_filter_variety_eq_sum Γ i, h]
    exact sum_congr rfl fun y _ => by rw [hsl]
  set q : ℝ := (Fintype.card K : ℝ) with hq
  set N : ℝ := (Fintype.card W : ℝ) with hN
  set r : ℕ := ⌊2 * C * (ρ + 1)⌋₊ with hr
  set Q : ℝ := q ^ ρ with hQ
  set E : ℝ := q ^ (ρ + (k + 3) + k * r) with hE
  have hq2 : (2 : ℝ) ≤ q := two_le_card_field
  have hq0 : 0 < q := by linarith
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hq0 _
  have hE0 : 0 < E := Real.rpow_pos_of_pos hq0 _
  have hEQ : E = Q * q ^ (k + 3) * q ^ (k * r) := by
    have h1 : (k : ℝ) + 3 = ((k + 3 : ℕ) : ℝ) := by norm_num
    have h2 : (k : ℝ) * r = ((k * r : ℕ) : ℝ) := by norm_num
    rw [hE, Real.rpow_add hq0, Real.rpow_add hq0, h1, h2, Real.rpow_natCast, Real.rpow_natCast]
  have hcardk : (Fintype.card (Fin k → W) : ℝ) = N ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hsl_le : ∀ y, (#(sl y) : ℝ) ≤ N ^ k := fun y => by
    rw [← hcardk]
    exact_mod_cast card_le_univ _
  have hB : E * ∑ y, (#((sl y).filter fun x => E * #(fib x) < N) : ℝ) ≤ N * N ^ k := by
    have h1 : ∑ y, #((sl y).filter fun x => E * #(fib x) < N) =
        ∑ x, #(univ.filter fun y => i.insertNth y x ∈ Γ.variety ∧ E * #(fib x) < N) := by
      have h := sum_card_filter_comm
        (fun (y : W) (x : Fin k → W) => i.insertNth y x ∈ Γ.variety ∧ E * #(fib x) < N)
      rw [← h]
      refine sum_congr rfl fun y _ => ?_
      rw [hsl, filter_filter]
    have h1' : ∑ y, (#((sl y).filter fun x => E * #(fib x) < N) : ℝ) =
        ∑ x, (#(univ.filter fun y => i.insertNth y x ∈ Γ.variety ∧ E * #(fib x) < N) : ℝ) := by
      exact_mod_cast h1
    have h2 : ∀ x, E * (#(univ.filter fun y => i.insertNth y x ∈ Γ.variety ∧
        E * #(fib x) < N) : ℝ) ≤ N := by
      intro x
      by_cases hx : E * #(fib x) < N
      · have h3 : (univ.filter fun y => i.insertNth y x ∈ Γ.variety ∧ E * #(fib x) < N) =
            fib x := by
          exact (filter_congr fun y _ => ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩).trans (hfib x).symm
        rw [h3]
        exact hx.le
      · have h3 : (univ.filter fun y => i.insertNth y x ∈ Γ.variety ∧ E * #(fib x) < N) = ∅ :=
          filter_eq_empty_iff.2 fun y _ h => hx h.2
        rw [h3, card_empty, Nat.cast_zero, mul_zero]
        exact hN0.le
    rw [h1', mul_sum]
    calc _ ≤ ∑ _x : Fin k → W, N := sum_le_sum fun x _ => h2 x
      _ = N * N ^ k := by rw [sum_const, card_univ, nsmul_eq_mul, hcardk, mul_comm]
  set Y1 := univ.filter fun y : W => N ^ k ≤ 2 * Q * #(sl y) with hY1
  set Y2 := univ.filter fun y : W =>
    4 * Q * N ^ k < E * #((sl y).filter fun x => E * #(fib x) < N) with hY2
  have hY2c : 4 * Q * N ^ k * #Y2 ≤ N * N ^ k := by
    calc 4 * Q * N ^ k * #Y2 = ∑ _y ∈ Y2, 4 * Q * N ^ k := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ Y2, E * (#((sl y).filter fun x => E * #(fib x) < N) : ℝ) :=
          sum_le_sum fun y hy => (mem_filter.1 hy).2.le
      _ ≤ ∑ y, E * (#((sl y).filter fun x => E * #(fib x) < N) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = E * ∑ y, (#((sl y).filter fun x => E * #(fib x) < N) : ℝ) := by rw [mul_sum]
      _ ≤ N * N ^ k := hB
  have hY1c : N * N ^ k ≤ 2 * Q * N ^ k * #Y1 := by
    have hVr : N ^ (k + 1) ≤ Q * ∑ y, (#(sl y) : ℝ) := by
      have h : (∑ y, (#(sl y) : ℝ)) = #(univ.filter fun z => z ∈ Γ.variety) := by
        exact_mod_cast hsum_sl
      rw [h]
      exact hV
    have hpt : ∀ y, Q * #(sl y) ≤ (if y ∈ Y1 then Q * N ^ k else 0) + N ^ k / 2 := by
      intro y
      by_cases hy : y ∈ Y1
      · simp only [hy, ↓reduceIte]
        have h := mul_le_mul_of_nonneg_left (hsl_le y) hQ0.le
        have h' : 0 ≤ N ^ k := by positivity
        linarith
      · simp only [hy, ↓reduceIte]
        have h : ¬ (N ^ k ≤ 2 * Q * #(sl y)) := fun h => hy (mem_filter.2 ⟨mem_univ _, h⟩)
        push Not at h
        linarith
    have hsum : Q * ∑ y, (#(sl y) : ℝ) ≤ Q * N ^ k * #Y1 + N * (N ^ k / 2) := by
      rw [mul_sum]
      calc ∑ y, Q * (#(sl y) : ℝ) ≤
            ∑ y, ((if y ∈ Y1 then Q * N ^ k else 0) + N ^ k / 2) := sum_le_sum fun y _ => hpt y
        _ = Q * N ^ k * #Y1 + N * (N ^ k / 2) := by
          rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ,
            nsmul_eq_mul, nsmul_eq_mul]
          ring
    rw [pow_succ] at hVr
    nlinarith
  have hlt : #Y2 < #Y1 := by
    have hpos : 0 < 4 * Q * N ^ k := by positivity
    have hNN : 0 < N * N ^ k := by positivity
    have h : (#Y2 : ℝ) * (4 * Q * N ^ k) < #Y1 * (4 * Q * N ^ k) := by nlinarith
    exact_mod_cast lt_of_mul_lt_mul_right h hpos.le
  obtain ⟨y, hy1, hy2⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hy1' : N ^ k ≤ 2 * Q * #(sl y) := (mem_filter.1 hy1).2
  have hy2' : E * #((sl y).filter fun x => E * #(fib x) < N) ≤ 4 * Q * N ^ k := by
    have h : ¬ (4 * Q * N ^ k < E * #((sl y).filter fun x => E * #(fib x) < N)) :=
      fun h => hy2 (mem_filter.2 ⟨mem_univ _, h⟩)
    push Not at h
    exact h
  have hslice : (univ.filter fun x => x ∈ (Γ.slice i y).variety) = sl y := by
    rw [hsl]
    exact filter_congr fun x _ => mem_variety_slice
  obtain ⟨Δ, hΔsub, hΔ0, hΔsize⟩ := hk (Γ.slice i y) (ρ + 1) (by linarith) (by
    rw [hslice, Real.rpow_add hq0, Real.rpow_one]
    have h := mul_nonneg (sub_nonneg.2 hq2) (mul_nonneg hQ0.le (Nat.cast_nonneg (#(sl y))))
    nlinarith)
  have hr_size : Δ.size ≤ r := by
    refine Nat.le_floor ?_
    have h := mul_nonneg (Nat.cast_nonneg C : (0 : ℝ) ≤ C) hρ
    linarith
  have hfibcard : ∀ x ∈ Δ.variety, #(fib x) = Nat.card (Γ.fibre (i.insertNth y x) i) := by
    intro x hx
    have hz : i.insertNth y x ∈ Γ.variety := hΔsub hx
    rw [← card_filter_update_eq hz i, hfib]
    congr 1
    exact filter_congr fun u _ => by rw [Fin.update_insertNth]
  set S : ℕ → Finset (Fin k → W) := fun j =>
    (univ.filter fun x => x ∈ Δ.variety).filter fun x => E ^ 2 ^ j * #(fib x) < N with hS
  have hstep : ∀ (j : ℕ) (hj : j < k), ∀ x ∈ S (j + 1),
      N / (2 * q ^ r) ≤ #(univ.filter fun u => update x ⟨j, hj⟩ u ∈ S j) := by
    intro j hj x hx
    set c : Fin k := ⟨j, hj⟩ with hc
    simp only [hS, mem_filter, mem_univ, true_and] at hx
    obtain ⟨hxΔ, hxlt⟩ := hx
    by_contra hcon
    push Not at hcon
    set F := Δ.fibre x c with hF
    have hFcard : N ≤ Nat.card F * q ^ r := by
      have h1 := card_le_card_fibre_mul_size Δ x c
      have h2 : Fintype.card K ^ Δ.size ≤ Fintype.card K ^ r :=
        Nat.pow_le_pow_right Fintype.card_pos hr_size
      have h3 : Fintype.card W ≤ Nat.card F * Fintype.card K ^ r :=
        h1.trans (Nat.mul_le_mul_left _ h2)
      rw [hN, hq]
      exact_mod_cast h3
    set Ff := univ.filter fun u => u ∈ F with hFfdef
    have hFf : (#Ff : ℝ) = Nat.card F := by
      rw [hFfdef, Nat.card_eq_fintype_card, Fintype.card_subtype]
    set exc := Ff.filter fun u => ¬ (N ≤ E ^ 2 ^ j * #(fib (update x c u))) with hexcdef
    set exc' := Ff.filter fun u => ¬ (N ≤ E ^ 2 ^ j * #(fib (update x c (x c - u))))
      with hexc'def
    have hxc : x c ∈ F := (mem_fibre_iff hxΔ).2 (by rw [update_eq_self]; exact hxΔ)
    have hexc : exc ⊆ univ.filter fun u => update x c u ∈ S j := by
      intro u hu
      simp only [hexcdef, hFfdef, mem_filter, mem_univ, true_and] at hu
      simp only [hS, mem_filter, mem_univ, true_and]
      exact ⟨(mem_fibre_iff hxΔ).1 hu.1, lt_of_not_ge hu.2⟩
    have hexc' : #exc' = #exc := by
      refine card_nbij' (fun u => x c - u) (fun u => x c - u) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [hexcdef, hexc'def, hFfdef, coe_filter, mem_filter, mem_univ, true_and,
          Set.mem_ofPred_eq] at hu ⊢
        exact ⟨F.sub_mem hxc hu.1, hu.2⟩
      · intro u hu
        simp only [hexcdef, hexc'def, hFfdef, coe_filter, mem_filter, mem_univ, true_and,
          Set.mem_ofPred_eq] at hu ⊢
        refine ⟨F.sub_mem hxc hu.1, ?_⟩
        rw [sub_sub_cancel]
        exact hu.2
      · intro u _
        simp only [sub_sub_cancel]
      · intro u _
        simp only [sub_sub_cancel]
    have hlt2 : #(exc ∪ exc') < #Ff := by
      have h1 : (#exc : ℝ) < N / (2 * q ^ r) :=
        lt_of_le_of_lt (by exact_mod_cast card_le_card hexc) hcon
      have hqr : 0 < q ^ r := by positivity
      have h2 : N / (2 * q ^ r) ≤ #Ff / 2 := by
        rw [hFf, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have h3 : (#(exc ∪ exc') : ℝ) ≤ #exc + #exc' := by exact_mod_cast card_union_le _ _
      rw [hexc'] at h3
      have h4 : (#(exc ∪ exc') : ℝ) < #Ff := by linarith
      exact_mod_cast h4
    obtain ⟨u, huF, hu⟩ := exists_mem_notMem_of_card_lt_card hlt2
    have huF' : u ∈ F := by
      simp only [hFfdef, mem_filter, mem_univ, true_and] at huF
      exact huF
    rw [mem_union, not_or] at hu
    obtain ⟨hua, hub⟩ := hu
    have hga : N ≤ E ^ 2 ^ j * #(fib (update x c u)) := by
      by_contra h
      exact hua (mem_filter.2 ⟨huF, h⟩)
    have hgb : N ≤ E ^ 2 ^ j * #(fib (update x c (x c - u))) := by
      by_contra h
      exact hub (mem_filter.2 ⟨huF, h⟩)
    have hua_mem : update x c u ∈ Δ.variety := (mem_fibre_iff hxΔ).1 huF'
    have hub_mem : update x c (x c - u) ∈ Δ.variety :=
      (mem_fibre_iff hxΔ).1 (F.sub_mem hxc huF')
    rw [hfibcard _ hua_mem] at hga
    rw [hfibcard _ hub_mem] at hgb
    rw [hfibcard _ hxΔ] at hxlt
    have hinc : Γ.fibre (i.insertNth y (update x c u)) i ⊓
        Γ.fibre (i.insertNth y (update x c (x c - u))) i ≤ Γ.fibre (i.insertNth y x) i := by
      have h := fibre_inf_le_fibre Γ (i.insertNth y x) (Fin.succAbove_ne i c) u
      rwa [Fin.insertNth_apply_succAbove, ← Fin.insertNth_update, ← Fin.insertNth_update] at h
    have hcard : (Nat.card (Γ.fibre (i.insertNth y (update x c u)) i) : ℝ) *
        Nat.card (Γ.fibre (i.insertNth y (update x c (x c - u))) i) ≤
          Nat.card (Γ.fibre (i.insertNth y x) i) * N := by
      have h1 := card_mul_card_le_card_inf_mul (Γ.fibre (i.insertNth y (update x c u)) i)
        (Γ.fibre (i.insertNth y (update x c (x c - u))) i)
      have h2 := Nat.card_le_card_of_injective (Submodule.inclusion hinc)
        (Submodule.inclusion_injective hinc)
      have h3 := h1.trans (Nat.mul_le_mul_right (Fintype.card W) h2)
      rw [hN]
      exact_mod_cast h3
    have hpow : E ^ 2 ^ (j + 1) = (E ^ 2 ^ j) ^ 2 := by rw [pow_succ, pow_mul]
    rw [hpow] at hxlt
    set e := E ^ 2 ^ j with he
    have he0 : 0 < e := by positivity
    set a : ℝ := (Nat.card (Γ.fibre (i.insertNth y (update x c u)) i) : ℝ)
    set b : ℝ := (Nat.card (Γ.fibre (i.insertNth y (update x c (x c - u))) i) : ℝ)
    set X : ℝ := (Nat.card (Γ.fibre (i.insertNth y x) i) : ℝ)
    have ha0 : 0 ≤ a := Nat.cast_nonneg _
    have h1 : N * N ≤ (e * a) * (e * b) := mul_le_mul hga hgb hN0.le (by positivity)
    have h3 : e ^ 2 * (a * b) ≤ e ^ 2 * (X * N) := mul_le_mul_of_nonneg_left hcard (by positivity)
    have h4 : e ^ 2 * X * N < N * N := mul_lt_mul_of_pos_right hxlt hN0
    have h5 : (e * a) * (e * b) = e ^ 2 * (a * b) := by ring
    have h6 : e ^ 2 * (X * N) = e ^ 2 * X * N := by ring
    linarith
  have hSk : ∀ x ∈ Δ.variety, N ≤ E ^ 2 ^ k * #(fib x) := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxS : x ∈ S k := by
      simp only [hS, mem_filter, mem_univ, true_and]
      exact ⟨hx, hcon⟩
    have hlines := pow_le_card_of_lines S (by positivity) hstep hxS
    have hS0 : S 0 ⊆ (sl y).filter fun x => E * #(fib x) < N := by
      intro x' hx'
      simp only [hS, mem_filter, mem_univ, true_and, pow_zero, pow_one] at hx'
      rw [hsl]
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hΔsub hx'.1, hx'.2⟩
    have h1 : (#(S 0) : ℝ) ≤ #((sl y).filter fun x => E * #(fib x) < N) := by
      exact_mod_cast card_le_card hS0
    have h2 : E * (N / (2 * q ^ r)) ^ k ≤ 4 * Q * N ^ k := by
      calc _ ≤ E * #(S 0) := mul_le_mul_of_nonneg_left hlines hE0.le
        _ ≤ E * #((sl y).filter fun x => E * #(fib x) < N) :=
            mul_le_mul_of_nonneg_left h1 hE0.le
        _ ≤ 4 * Q * N ^ k := hy2'
    have ht : N / (2 * q ^ r) * (2 * q ^ r) = N := div_mul_cancel₀ _ (by positivity)
    have h3 : E * N ^ k ≤ 4 * Q * N ^ k * (2 * q ^ r) ^ k := by
      calc E * N ^ k = E * (N / (2 * q ^ r)) ^ k * (2 * q ^ r) ^ k := by
            rw [mul_assoc, ← mul_pow, ht]
        _ ≤ 4 * Q * N ^ k * (2 * q ^ r) ^ k := mul_le_mul_of_nonneg_right h2 (by positivity)
    rw [hEQ, mul_pow, ← pow_mul, mul_comm k r] at h3
    have h4 : (2 : ℝ) ^ (k + 3) ≤ q ^ (k + 3) := pow_le_pow_left₀ (by norm_num) hq2 _
    have hA : 0 < Q * q ^ (r * k) * N ^ k := by positivity
    have h5 : q ^ (k + 3) * (Q * q ^ (r * k) * N ^ k) ≤
        (4 * 2 ^ k) * (Q * q ^ (r * k) * N ^ k) := by
      nlinarith
    have h6 := le_of_mul_le_mul_right h5 hA
    have h7 : (2 : ℝ) ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; norm_num; ring
    have h8 : (0 : ℝ) < 2 ^ k := by positivity
    linarith
  refine ⟨Δ, hr_size, hΔ0, fun x hx => ?_⟩
  rw [← hfib x]
  exact hSk x hx

theorem denseVarietyBound_zero : DenseVarietyBound K W 0 0 := by
  intro Γ ρ _ hV
  have hne : (univ.filter fun x => x ∈ Γ.variety).Nonempty := by
    rw [← card_pos]
    by_contra h
    push Not at h
    have h0 : #(univ.filter fun x => x ∈ Γ.variety) = 0 := by omega
    rw [h0, pow_zero, Nat.cast_zero, mul_zero] at hV
    linarith
  obtain ⟨x0, hx0⟩ := hne
  refine ⟨⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0⟩, fun x _ => ?_, fun j => j.elim0, by simp⟩
  rw [Subsingleton.elim x x0]
  exact (mem_filter.1 hx0).2

theorem denseVarietyBound_succ {k C : ℕ} (hk : DenseVarietyBound K W k C) :
    DenseVarietyBound K W (k + 1) (denseStep k C) := by
  intro Γ ρ hρ hV
  choose U hU using fun c : Fin (k + 1) => exists_dense_fibres hk Γ c hρ hV
  set q : ℝ := (Fintype.card K : ℝ) with hq
  set N : ℝ := (Fintype.card W : ℝ) with hN
  set r : ℕ := ⌊2 * C * (ρ + 1)⌋₊ with hr
  set E : ℝ := q ^ (ρ + (k + 3) + k * r) with hE
  set ρ₂ : ℝ := (ρ + (k + 3) + k * r) * 2 ^ k + k * r with hρ₂
  set s : ℕ := ⌊(k + 1) * ρ₂⌋₊ + 1 with hs
  have hq2 : (2 : ℝ) ≤ q := two_le_card_field
  have hq0 : 0 < q := by linarith
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hE0 : 0 < E := Real.rpow_pos_of_pos hq0 _
  have hρ₂0 : 0 ≤ ρ₂ := by positivity
  have hEq : q ^ ρ₂ = E ^ 2 ^ k * q ^ (k * r) := by
    have h1 : ((2 : ℝ) ^ k) = ((2 ^ k : ℕ) : ℝ) := by norm_num
    have h2 : ((k : ℝ) * r) = ((k * r : ℕ) : ℝ) := by norm_num
    rw [hρ₂, Real.rpow_add hq0, Real.rpow_mul hq0.le, ← hE, h1, h2, Real.rpow_natCast,
      Real.rpow_natCast]
  set L := sigma fun c => (U c).lift c with hL
  obtain ⟨A, hAsize, hAsub, hAcount⟩ := exists_outer_system Γ s
  have hV0 : (0 : Fin (k + 1) → W) ∈ Γ.variety := by
    have hne : (univ.filter fun z => z ∈ Γ.variety).Nonempty := by
      rw [← card_pos]
      by_contra h
      push Not at h
      have h0 : #(univ.filter fun z => z ∈ Γ.variety) = 0 := by omega
      rw [h0, Nat.cast_zero, mul_zero] at hV
      have : 0 < N ^ (k + 1) := by positivity
      linarith
    obtain ⟨z, hz⟩ := hne
    exact zero_mem_variety_of_mem (mem_filter.1 hz).2
  refine ⟨A.append L, ?_, ?_, ?_⟩
  pick_goal 2
  · rw [mem_variety_append, hL, mem_variety_sigma]
    exact ⟨hAsub hV0, fun c => mem_variety_lift.2 (hU c).2.1⟩
  · intro z hz
    rw [mem_variety_append] at hz
    obtain ⟨hzA, hzL⟩ := hz
    by_contra hzV
    set Sset := univ.filter fun z => z ∈ A.variety ∧ z ∈ L.variety ∧ z ∉ Γ.variety with hSset
    have hzS : z ∈ Sset := by
      simp only [hSset, mem_filter, mem_univ, true_and]
      exact ⟨hzA, hzL, hzV⟩
    have hdir : ∀ (j : ℕ) (hj : j < k + 1), ∀ z ∈ Sset,
        N / q ^ ρ₂ ≤ #(univ.filter fun u => update z ⟨j, hj⟩ u ∈ Sset) := by
      intro j hj z hz
      set c : Fin (k + 1) := ⟨j, hj⟩ with hc
      simp only [hSset, mem_filter, mem_univ, true_and] at hz
      obtain ⟨hzA, hzL, hzV⟩ := hz
      have hxU : c.removeNth z ∈ (U c).variety := by
        rw [hL, mem_variety_sigma] at hzL
        exact mem_variety_lift.1 (hzL c)
      have hfib := (hU c).2.2 _ hxU
      simp only [Fin.insertNth_removeNth] at hfib
      have hpos : 0 < #(univ.filter fun u => update z c u ∈ Γ.variety) := by
        by_contra h0
        push Not at h0
        have h0' : #(univ.filter fun u => update z c u ∈ Γ.variety) = 0 := by omega
        rw [h0', Nat.cast_zero, mul_zero] at hfib
        linarith
      obtain ⟨u0, hu0⟩ := card_pos.1 hpos
      have hz0 : update z c u0 ∈ Γ.variety := (mem_filter.1 hu0).2
      set P := Γ.fibre z c with hPdef
      have hP : P = Γ.fibre (update z c u0) c := (fibre_update Γ z c u0).symm
      have hPcard : #(univ.filter fun u => update z c u ∈ Γ.variety) = Nat.card P := by
        rw [hP, ← card_filter_update_eq hz0 c]
        congr 1
        exact filter_congr fun u _ => by rw [update_idem]
      have hmemP : ∀ v, v ∈ P ↔ update z c v ∈ Γ.variety := fun v => by
        rw [hP, mem_fibre_iff hz0, update_idem]
      set M := P ⊓ L.fibre z c with hM
      have hMcard : Nat.card P ≤ Nat.card M * Fintype.card K ^ (k * r) := by
        refine (card_le_card_inf_fibre_mul P L z c).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos ?_))
        rw [hL, card_filter_support_sigma, ← sum_erase_add _ _ (mem_univ c),
          card_filter_support_lift_eq_zero, add_zero]
        calc _ ≤ ∑ _i ∈ univ.erase c, r := sum_le_sum fun i _ =>
              (card_filter_support_le_size _ _).trans (by rw [size_lift]; exact (hU i).1)
          _ = k * r := by
              rw [sum_const, card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin,
                smul_eq_mul, Nat.add_sub_cancel]
      have hinj : Nat.card M ≤ #(univ.filter fun u => update z c u ∈ Sset) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have himg : (univ.filter fun m => m ∈ M).image (fun m => z c + m) ⊆
            univ.filter fun u => update z c u ∈ Sset := by
          intro u hu
          obtain ⟨m, hm, rfl⟩ := mem_image.1 hu
          simp only [mem_filter, mem_univ, true_and] at hm
          obtain ⟨hmP, hmL⟩ := hm
          have hmV : update z c m ∈ Γ.variety := (hmemP m).1 hmP
          have hzcA : z c ∈ A.fibre z c := (mem_fibre_iff hzA).2 (by rw [update_eq_self]; exact hzA)
          have hmA : m ∈ A.fibre z c := (mem_fibre_iff hzA).2 (hAsub hmV)
          have hzcL : z c ∈ L.fibre z c := (mem_fibre_iff hzL).2 (by rw [update_eq_self]; exact hzL)
          simp only [hSset, mem_filter, mem_univ, true_and]
          refine ⟨(mem_fibre_iff hzA).1 ((A.fibre z c).add_mem hzcA hmA),
            (mem_fibre_iff hzL).1 ((L.fibre z c).add_mem hzcL hmL), fun h => hzV ?_⟩
          have h1 : z c + m ∈ P := (hmemP _).2 h
          have h2 : z c ∈ P := by
            have h3 := P.sub_mem h1 hmP
            rwa [add_sub_cancel_right] at h3
          have h4 := (hmemP _).1 h2
          rwa [update_eq_self] at h4
        calc _ = #((univ.filter fun m => m ∈ M).image fun m => z c + m) :=
              (card_image_of_injective _ fun m m' h => add_left_cancel h).symm
          _ ≤ _ := card_le_card himg
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hq0 _), hEq]
      have h1 : (Nat.card P : ℝ) ≤ Nat.card M * q ^ (k * r) := by
        rw [hq]
        exact_mod_cast hMcard
      have h2 : (Nat.card M : ℝ) ≤ #(univ.filter fun u => update z c u ∈ Sset) := by
        exact_mod_cast hinj
      rw [hPcard] at hfib
      have hE2 : 0 ≤ E ^ 2 ^ k := by positivity
      calc N ≤ E ^ 2 ^ k * Nat.card P := hfib
        _ ≤ E ^ 2 ^ k * (Nat.card M * q ^ (k * r)) := mul_le_mul_of_nonneg_left h1 hE2
        _ ≤ E ^ 2 ^ k * (#(univ.filter fun u => update z c u ∈ Sset) * q ^ (k * r)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) hE2
        _ = _ := by ring
    have hlines := pow_le_card_of_lines (fun _ => Sset) (by positivity) hdir hzS
    have hS_le : #Sset ≤ #(univ.filter fun x => x ∈ A.variety ∧ x ∉ Γ.variety) := by
      refine card_le_card fun x hx => ?_
      simp only [hSset, mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, hx.2.2⟩
    have h1 : (N / q ^ ρ₂) ^ (k + 1) * q ^ s ≤ N ^ (k + 1) := by
      have h' : (#(univ.filter fun x => x ∈ A.variety ∧ x ∉ Γ.variety) : ℝ) * q ^ s ≤
          N ^ (k + 1) := by
        rw [hq, hN]
        exact_mod_cast hAcount
      have h'' : (#Sset : ℝ) ≤ #(univ.filter fun x => x ∈ A.variety ∧ x ∉ Γ.variety) := by
        exact_mod_cast hS_le
      calc _ ≤ (#Sset : ℝ) * q ^ s := mul_le_mul_of_nonneg_right hlines (by positivity)
        _ ≤ (#(univ.filter fun x => x ∈ A.variety ∧ x ∉ Γ.variety) : ℝ) * q ^ s :=
            mul_le_mul_of_nonneg_right h'' (by positivity)
        _ ≤ N ^ (k + 1) := h'
    have hqρ : (q ^ ρ₂) ^ (k + 1) = q ^ (((k : ℝ) + 1) * ρ₂) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
      congr 1
      push_cast
      ring
    have hlt : q ^ (((k : ℝ) + 1) * ρ₂) < q ^ (s : ℝ) := by
      refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
      rw [hs]
      push_cast
      exact Nat.lt_floor_add_one _
    rw [Real.rpow_natCast] at hlt
    rw [div_pow, hqρ] at h1
    have hNk : 0 < N ^ (k + 1) := by positivity
    have hX : 0 < q ^ (((k : ℝ) + 1) * ρ₂) := Real.rpow_pos_of_pos hq0 _
    rw [div_mul_eq_mul_div, div_le_iff₀ hX] at h1
    have h2 := le_of_mul_le_mul_left h1 hNk
    linarith
  · have hsize : (A.append L).size ≤ 2 ^ (k + 1) * s + (k + 1) * r := by
      rw [size_append, hAsize, hL, size_sigma]
      refine Nat.add_le_add_left ?_ _
      calc _ ≤ ∑ _c : Fin (k + 1), r := sum_le_sum fun c _ => by rw [size_lift]; exact (hU c).1
        _ = (k + 1) * r := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hr' : (r : ℝ) ≤ 2 * C * (ρ + 1) := Nat.floor_le (by positivity)
    have hs' : (s : ℝ) ≤ (k + 1) * ρ₂ + 1 := by
      rw [hs]
      push_cast
      have := Nat.floor_le (show 0 ≤ ((k : ℝ) + 1) * ρ₂ by positivity)
      linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    have ha0 : (0 : ℝ) ≤ 2 ^ k := by positivity
    have hkr : (k : ℝ) * r ≤ 2 * k * C * (ρ + 1) := by
      have := mul_le_mul_of_nonneg_left hr' hk0
      linarith
    have hρ' : ρ + (k + 3) + k * r ≤ (k + 3 + 2 * k * C) * (ρ + 1) := by
      have := mul_nonneg hk0 hρ
      nlinarith
    have hρ₂' : ρ₂ ≤ ((2 : ℝ) ^ k * (k + 3 + 2 * k * C) + 2 * k * C) * (ρ + 1) := by
      have := mul_le_mul_of_nonneg_right hρ' ha0
      rw [hρ₂]
      nlinarith
    have hs2 : (s : ℝ) ≤
        ((k + 1) * ((2 : ℝ) ^ k * (k + 3 + 2 * k * C) + 2 * k * C) + 1) * (ρ + 1) := by
      have := mul_le_mul_of_nonneg_left hρ₂' (by positivity : (0 : ℝ) ≤ k + 1)
      nlinarith
    have hs3 : (2 : ℝ) ^ (k + 1) * s ≤ (2 : ℝ) ^ (k + 1) *
        (((k + 1) * ((2 : ℝ) ^ k * (k + 3 + 2 * k * C) + 2 * k * C) + 1) * (ρ + 1)) :=
      mul_le_mul_of_nonneg_left hs2 (by positivity)
    have hr3 : ((k : ℝ) + 1) * r ≤ ((k : ℝ) + 1) * (2 * C * (ρ + 1)) :=
      mul_le_mul_of_nonneg_left hr' (by positivity)
    calc ((A.append L).size : ℝ) ≤ ((2 ^ (k + 1) * s + (k + 1) * r : ℕ) : ℝ) := by
          exact_mod_cast hsize
      _ ≤ (denseStep k C : ℝ) * (ρ + 1) := by
          simp only [denseStep]
          push_cast
          nlinarith

theorem denseVarietyBound : ∀ k, DenseVarietyBound K W k (denseConst k)
  | 0 => denseVarietyBound_zero
  | k + 1 => denseVarietyBound_succ (denseVarietyBound k)

end MultilinearSystem

end B0138
