module

public import B0173.Sparsification.Block
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

namespace B0173

open B0167

open Finset B0118

noncomputable section

variable {n : ℕ}

def heavyGraph (w : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (τ ≤ w i j ∨ τ ≤ w j i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem sq_sub_le_length_mul_sum {G : SimpleGraph (Fin n)} (g : Fin n → ℝ) :
    ∀ {x y : Fin n} (p : G.Walk x y),
      (g x - g y) ^ 2 ≤ p.length * (p.darts.map fun d => (g d.fst - g d.snd) ^ 2).sum
  | _, _, SimpleGraph.Walk.nil => by simp
  | x, y, SimpleGraph.Walk.cons (v := z) h p => by
    have ih := sq_sub_le_length_mul_sum g p
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.darts_cons, List.map_cons,
      List.sum_cons]
    set S := (p.darts.map fun d => (g d.fst - g d.snd) ^ 2).sum
    have hS : 0 ≤ S := List.sum_nonneg fun a ha => by
      obtain ⟨d, _, rfl⟩ := List.mem_map.1 ha
      exact sq_nonneg _
    set r : ℝ := (p.length : ℝ)
    have hr : 0 ≤ r := Nat.cast_nonneg _
    have e : g x - g y = (g x - g z) + (g z - g y) := by ring
    rw [e]
    push_cast
    set a := g x - g z
    set b := g z - g y
    rcases eq_or_lt_of_le hr with h0 | hpos
    · rw [← h0, zero_mul] at ih
      have hb : b = 0 := by nlinarith [sq_nonneg b]
      rw [hb]
      have hr' : (0 : ℝ) ≤ p.length := Nat.cast_nonneg _
      nlinarith [sq_nonneg a, mul_nonneg hr' hS, mul_nonneg hr' (sq_nonneg a)]
    · show (a + b) ^ 2 ≤ (r + 1) * (a ^ 2 + S)
      nlinarith [sq_nonneg (r * a - b), mul_nonneg hr hS, mul_le_mul_of_nonneg_left ih hr]

theorem biasedEnergy_le_of_reachable {K : ℝ} (hK : 1 ≤ K) {s : Fin n → ℝ}
    (hs : ∀ i, 1 ≤ s i ∧ s i ≤ K) {w : Matrix (Fin n) (Fin n) ℝ} (hw0 : ∀ i j, 0 ≤ w i j)
    (hd : ∀ i, w i i = 0) {τ : ℝ} (hτ : 0 < τ) {x y : Fin n} (hxy : (heavyGraph w τ).Reachable x y)
    (ψ : (Fin n → Fin 2) → ℂ) :
    biasedEnergy s ψ x y ≤ 2 * comparisonConstant K * n / τ * bipartiteEnergy s w ψ := by
  have hC1 := one_le_comparisonConstant K
  have hE0 : 0 ≤ bipartiteEnergy s w ψ :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hw0 i j) (biasedEnergy_nonneg _ _ _ _)
  by_cases hxy' : x = y
  · subst hxy'
    have : biasedEnergy s ψ x x = 0 := by
      unfold biasedEnergy
      refine sum_eq_zero fun c _ => ?_
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      rw [h1] at h2
      exact absurd h2 (by decide)
    rw [this]
    positivity
  obtain ⟨q⟩ := hxy
  set p := q.toPath
  have hpath : p.1.IsPath := p.2
  have hlen : p.1.length < n := by
    have := hpath.length_lt
    rwa [Fintype.card_fin] at this
  have hnodup : (p.1.darts.map SimpleGraph.Dart.toProd).Nodup :=
    (SimpleGraph.Walk.darts_nodup_of_support_nodup hpath.support_nodup).map
      SimpleGraph.Dart.toProd_injective
  have hC := fieldComparison_of_le hK s hs
  set c : ℝ := 2 * n / τ with hc
  set w₂ := c • symmetrizeWeight w with hw₂
  have hW : IsWeight (symmetrizeWeight w) := isWeight_symmetrizeWeight hw0 hd
  have hW₂ : IsWeight w₂ := ⟨by rw [hw₂]; exact hW.1.smul _, fun i => by
    simp [hw₂, hW.2.1 i], fun i j => mul_nonneg (by positivity) (hW.2.2 i j)⟩
  have hdir : ∀ g, dirichletEnergy (edgeWeight x y) g ≤ dirichletEnergy w₂ g := by
    intro g
    rw [dirichletEnergy_edgeWeight hxy']
    have e2 : dirichletEnergy w₂ g = c * dirichletEnergy (symmetrizeWeight w) g := by
      unfold dirichletEnergy
      simp only [hw₂, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
      ring
    rw [e2, dirichletEnergy_symmetrize]
    have h1 := sq_sub_le_length_mul_sum g p.1
    set F : Fin n × Fin n → ℝ := fun e => (w e.1 e.2 + w e.2 e.1) * (g e.1 - g e.2) ^ 2 / τ
    have hF0 : ∀ e, 0 ≤ F e := fun e => by
      have := hw0 e.1 e.2
      have := hw0 e.2 e.1
      positivity
    have h2 : (p.1.darts.map fun d => (g d.fst - g d.snd) ^ 2).sum ≤
        ((p.1.darts.map SimpleGraph.Dart.toProd).map F).sum := by
      rw [List.map_map]
      refine List.sum_le_sum fun d hd => ?_
      have hadj := d.adj
      simp only [Function.comp_apply, F]
      rw [le_div_iff₀ hτ]
      have hw1 := hw0 d.fst d.snd
      have hw2 := hw0 d.snd d.fst
      have hsq := sq_nonneg (g d.fst - g d.snd)
      rcases hadj.2 with h | h <;> nlinarith
    have h3 : ((p.1.darts.map SimpleGraph.Dart.toProd).map F).sum ≤ ∑ e, F e := by
      rw [← List.sum_toFinset _ hnodup]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => hF0 e
    have h4 : ∑ e, F e = 2 / τ * ∑ i, ∑ j, w i j * (g i - g j) ^ 2 := by
      simp only [F, Fintype.sum_prod_type]
      have e3 : ∑ i, ∑ j, w j i * (g i - g j) ^ 2 = ∑ i, ∑ j, w i j * (g i - g j) ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      calc ∑ i, ∑ j, (w i j + w j i) * (g i - g j) ^ 2 / τ =
            (∑ i, ∑ j, w i j * (g i - g j) ^ 2 + ∑ i, ∑ j, w j i * (g i - g j) ^ 2) / τ := by
            rw [← sum_add_distrib, sum_div]
            refine sum_congr rfl fun i _ => ?_
            rw [← sum_add_distrib, sum_div]
            exact sum_congr rfl fun j _ => by ring
        _ = _ := by
            rw [e3]
            ring
    have hD : 0 ≤ ∑ i, ∑ j, w i j * (g i - g j) ^ 2 :=
      sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hw0 i j) (sq_nonneg _)
    have hlenR : (p.1.length : ℝ) ≤ n := by exact_mod_cast hlen.le
    have h5 : (g x - g y) ^ 2 ≤ n * (2 / τ * ∑ i, ∑ j, w i j * (g i - g j) ^ 2) := by
      have hS0 : 0 ≤ (p.1.darts.map fun d => (g d.fst - g d.snd) ^ 2).sum :=
        List.sum_nonneg fun a ha => by
          obtain ⟨d, _, rfl⟩ := List.mem_map.1 ha
          exact sq_nonneg _
      calc (g x - g y) ^ 2 ≤ p.1.length * (p.1.darts.map fun d => (g d.fst - g d.snd) ^ 2).sum :=
            h1
        _ ≤ n * (p.1.darts.map fun d => (g d.fst - g d.snd) ^ 2).sum :=
            mul_le_mul_of_nonneg_right hlenR hS0
        _ ≤ n * (2 / τ * ∑ i, ∑ j, w i j * (g i - g j) ^ 2) := by
            rw [← h4]
            exact mul_le_mul_of_nonneg_left (h2.trans h3) (Nat.cast_nonneg _)
    calc (g x - g y) ^ 2 ≤ n * (2 / τ * ∑ i, ∑ j, w i j * (g i - g j) ^ 2) := h5
      _ = c * ∑ i, ∑ j, w i j * (g i - g j) ^ 2 := by rw [hc]; ring
  have h := hC _ _ (isWeight_edgeWeight hxy') hW₂ hdir ψ
  have hE := weightedPairSum_edgeWeight hxy' (biasedEnergy s ψ) (biasedEnergy_comm s ψ x y)
  rw [hE] at h
  have e3 : weightedPairSum w₂ (biasedEnergy s ψ) =
      c * weightedPairSum (symmetrizeWeight w) (biasedEnergy s ψ) := by
    unfold weightedPairSum
    simp only [hw₂, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
  rw [e3, weightedPairSum_symmetrize] at h
  have : 2 * comparisonConstant K * n / τ * bipartiteEnergy s w ψ =
      comparisonConstant K * (c * (2 * bipartiteEnergy s w ψ)) / 2 := by
    rw [hc]
    ring
  rw [this]
  linarith

end

end B0173
