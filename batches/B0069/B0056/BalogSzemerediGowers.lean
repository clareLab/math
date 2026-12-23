module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0056

open Finset
open scoped Pointwise

variable {Z : Type*} [AddCommGroup Z] [DecidableEq Z]

def additiveEnergy (Λ : Finset Z) : ℕ :=
  #{q ∈ (Λ ×ˢ Λ) ×ˢ (Λ ×ˢ Λ) | q.1.1 - q.1.2 = q.2.1 - q.2.2}

def diffCount (Λ : Finset Z) (d : Z) : ℕ := #{p ∈ Λ ×ˢ Λ | p.1 - p.2 = d}

def neighborhood (Λ D : Finset Z) (b : Z) : Finset Z := {a ∈ Λ | a - b ∈ D}

def codegree (Λ D : Finset Z) (x y : Z) : ℕ := #{b ∈ Λ | x - b ∈ D ∧ y - b ∈ D}

theorem codegree_comm (Λ D : Finset Z) (x y : Z) : codegree Λ D x y = codegree Λ D y x := by
  simp only [codegree, and_comm]

theorem additiveEnergy_eq (Λ : Finset Z) :
    additiveEnergy Λ = ∑ d ∈ Λ - Λ, diffCount Λ d ^ 2 := by
  rw [additiveEnergy, card_eq_sum_card_fiberwise (f := fun q : (Z × Z) × (Z × Z) => q.1.1 - q.1.2)
    (t := Λ - Λ)]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [sq, diffCount, ← card_product]
    congr 1
    ext q
    simp only [mem_filter, mem_product]
    constructor
    · intro h
      exact ⟨⟨h.1.1.1, h.2⟩, h.1.1.2, h.1.2.symm.trans h.2⟩
    · intro h
      exact ⟨⟨⟨h.1.1, h.2.1⟩, h.1.2.trans h.2.2.symm⟩, h.1.2⟩
  · intro q hq
    rw [mem_coe, mem_filter, mem_product, mem_product, mem_product] at hq
    exact mem_coe.2 (sub_mem_sub hq.1.1.1 hq.1.1.2)

theorem sum_diffCount (Λ : Finset Z) : ∑ d ∈ Λ - Λ, diffCount Λ d = #Λ ^ 2 := by
  rw [sq, ← card_product, card_eq_sum_card_fiberwise (f := fun p : Z × Z => p.1 - p.2)
    (t := Λ - Λ)]
  · rfl
  · intro p hp
    rw [mem_coe, mem_product] at hp
    exact mem_coe.2 (sub_mem_sub hp.1 hp.2)

theorem diffCount_le (Λ : Finset Z) (d : Z) : diffCount Λ d ≤ #Λ := by
  refine card_le_card_of_injOn (fun p => p.1) (fun p hp => ?_) (fun p hp q hq h => ?_)
  · rw [mem_coe, mem_filter, mem_product] at hp
    exact mem_coe.2 hp.1.1
  · rw [mem_coe, mem_filter] at hp hq
    have h1 : p.1 = q.1 := h
    have h2 : p.2 = q.2 := by
      have := hp.2.trans hq.2.symm
      rw [h1] at this
      exact sub_right_injective this
    exact Prod.ext h1 h2

theorem card_filter_sub_mem (Λ D : Finset Z) :
    #{p ∈ Λ ×ˢ Λ | p.1 - p.2 ∈ D} = ∑ d ∈ D, diffCount Λ d := by
  rw [← sum_card_fiberwise_eq_card_filter]
  rfl

theorem sum_card_neighborhood (Λ D : Finset Z) :
    ∑ b ∈ Λ, #(neighborhood Λ D b) = #{p ∈ Λ ×ˢ Λ | p.1 - p.2 ∈ D} := by
  rw [card_filter, sum_product_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [neighborhood, card_filter]

theorem card_neighborhood_pairs (Λ D : Finset Z) (b : Z) (P : Z → Z → Prop)
    [DecidableRel P] :
    #{p ∈ neighborhood Λ D b ×ˢ neighborhood Λ D b | P p.1 p.2} =
      ∑ p ∈ Λ ×ˢ Λ, if (p.1 - b ∈ D ∧ p.2 - b ∈ D) ∧ P p.1 p.2 then 1 else 0 := by
  rw [← card_filter]
  congr 1
  ext p
  simp only [neighborhood, mem_filter, mem_product]
  tauto

theorem sum_card_bad_pairs_le (Λ D : Finset Z) (θ : ℝ) (hθ : 0 ≤ θ) :
    (∑ b ∈ Λ, (#{p ∈ neighborhood Λ D b ×ˢ neighborhood Λ D b |
      (codegree Λ D p.1 p.2 : ℝ) < θ} : ℝ)) ≤ #Λ ^ 2 * θ := by
  have h : ∀ p ∈ Λ ×ˢ Λ, ((∑ b ∈ Λ, if (p.1 - b ∈ D ∧ p.2 - b ∈ D) ∧
      (codegree Λ D p.1 p.2 : ℝ) < θ then 1 else 0 : ℕ) : ℝ) ≤ θ := by
    intro p _
    by_cases hp : (codegree Λ D p.1 p.2 : ℝ) < θ
    · simp only [hp, and_true]
      rw [← card_filter]
      exact hp.le
    · rw [Finset.sum_eq_zero (fun b _ => ite_eq_right_iff.2 (fun h => absurd h.2 hp))]
      simpa using hθ
  have h2 : (∑ b ∈ Λ, (#{p ∈ neighborhood Λ D b ×ˢ neighborhood Λ D b |
      (codegree Λ D p.1 p.2 : ℝ) < θ} : ℝ)) = ∑ p ∈ Λ ×ˢ Λ, ((∑ b ∈ Λ,
        if (p.1 - b ∈ D ∧ p.2 - b ∈ D) ∧ (codegree Λ D p.1 p.2 : ℝ) < θ then 1 else 0 : ℕ) :
          ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ =>
      card_neighborhood_pairs Λ D b (fun x y => (codegree Λ D x y : ℝ) < θ)
  rw [h2]
  calc _ ≤ ∑ _p ∈ Λ ×ˢ Λ, θ := Finset.sum_le_sum h
    _ = #Λ ^ 2 * θ := by rw [sum_const, card_product, nsmul_eq_mul]; push_cast; ring

theorem exists_popular_differences (Λ : Finset Z) (N : ℕ) (η : ℝ) (hN : 0 < N) (hη : 0 < η)
    (hΛ : #Λ ≤ N) (hE : η * N ^ 3 ≤ additiveEnergy Λ) :
    ∃ D ⊆ Λ - Λ, (#D : ℝ) ≤ 2 * N / η ∧
      η * N ^ 2 / 2 ≤ (#{p ∈ Λ ×ˢ Λ | p.1 - p.2 ∈ D} : ℝ) := by
  set D := {d ∈ Λ - Λ | η * N / 2 ≤ (diffCount Λ d : ℝ)} with hD
  have hDs : D ⊆ Λ - Λ := filter_subset _ _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hL : (#Λ : ℝ) ≤ N := by exact_mod_cast hΛ
  have hr : ∀ d, (diffCount Λ d : ℝ) ≤ N := fun d =>
    (Nat.cast_le.2 (diffCount_le Λ d)).trans hL
  have hsum : (∑ d ∈ Λ - Λ, (diffCount Λ d : ℝ)) ≤ N ^ 2 := by
    have h2 : (∑ d ∈ Λ - Λ, (diffCount Λ d : ℝ)) = (#Λ : ℝ) ^ 2 := by
      exact_mod_cast sum_diffCount Λ
    rw [h2]
    gcongr
  have hsumD : (∑ d ∈ D, (diffCount Λ d : ℝ)) ≤ N ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hDs fun _ _ _ => Nat.cast_nonneg _).trans hsum
  refine ⟨D, hDs, ?_, ?_⟩
  · have h1 : (#D : ℝ) * (η * N / 2) ≤ ∑ d ∈ D, (diffCount Λ d : ℝ) := by
      have := Finset.card_nsmul_le_sum D (fun d => (diffCount Λ d : ℝ)) (η * N / 2)
        (fun d hd => (mem_filter.1 hd).2)
      rwa [nsmul_eq_mul] at this
    have h2 : (#D * η) * N ≤ (2 * N) * N := by nlinarith
    rw [le_div_iff₀ hη]
    exact le_of_mul_le_mul_right h2 hNr
  · rw [card_filter_sub_mem Λ D]
    push_cast
    have hEr : η * N ^ 3 ≤ ∑ d ∈ Λ - Λ, (diffCount Λ d : ℝ) ^ 2 := by
      rw [additiveEnergy_eq] at hE
      exact_mod_cast hE
    rw [← Finset.sum_filter_add_sum_filter_not (Λ - Λ)
      (fun d => η * N / 2 ≤ (diffCount Λ d : ℝ))] at hEr
    have hnot : ∑ d ∈ (Λ - Λ).filter (fun d => ¬ η * N / 2 ≤ (diffCount Λ d : ℝ)),
        (diffCount Λ d : ℝ) ^ 2 ≤ η * N ^ 3 / 2 := by
      calc _ ≤ ∑ d ∈ (Λ - Λ).filter (fun d => ¬ η * N / 2 ≤ (diffCount Λ d : ℝ)),
            η * N / 2 * (diffCount Λ d : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have := not_le.1 (mem_filter.1 hd).2
            rw [sq]
            exact mul_le_mul_of_nonneg_right this.le (Nat.cast_nonneg _)
        _ = η * N / 2 * ∑ d ∈ (Λ - Λ).filter (fun d => ¬ η * N / 2 ≤ (diffCount Λ d : ℝ)),
            (diffCount Λ d : ℝ) := by rw [Finset.mul_sum]
        _ ≤ η * N / 2 * N ^ 2 := by
            gcongr
            exact (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              fun _ _ _ => Nat.cast_nonneg _).trans hsum
        _ = η * N ^ 3 / 2 := by ring
    have hsq : ∑ d ∈ D, (diffCount Λ d : ℝ) ^ 2 ≤ N * ∑ d ∈ D, (diffCount Λ d : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hr d) (Nat.cast_nonneg _)
    have hDsq : η * N ^ 3 / 2 ≤ ∑ d ∈ D, (diffCount Λ d : ℝ) ^ 2 := by
      rw [hD]
      linarith
    have h3 : N * (η * N ^ 2 / 2) ≤ N * ∑ d ∈ D, (diffCount Λ d : ℝ) := by
      have := hDsq.trans hsq
      linarith
    exact le_of_mul_le_mul_left h3 hNr

theorem exists_dense_neighborhood (Λ D : Finset Z) (N : ℕ) (η : ℝ) (hN : 0 < N) (hη : 0 < η)
    (hΛ : #Λ ≤ N) (he : η * N ^ 2 / 2 ≤ (#{p ∈ Λ ×ˢ Λ | p.1 - p.2 ∈ D} : ℝ)) :
    ∃ b ∈ Λ, η ^ 2 * N ^ 2 / 8 ≤ (#(neighborhood Λ D b) : ℝ) ^ 2 -
      16 * #{p ∈ neighborhood Λ D b ×ˢ neighborhood Λ D b |
        (codegree Λ D p.1 p.2 : ℝ) < η ^ 2 * N / 128} := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hL : (#Λ : ℝ) ≤ N := by exact_mod_cast hΛ
  have hΛne : Λ.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at he
    nlinarith [pow_pos hNr 2]
  have hLpos : (0 : ℝ) < #Λ := by exact_mod_cast hΛne.card_pos
  have hsum : (∑ b ∈ Λ, (#(neighborhood Λ D b) : ℝ)) =
      (#{p ∈ Λ ×ˢ Λ | p.1 - p.2 ∈ D} : ℝ) := by
    exact_mod_cast sum_card_neighborhood Λ D
  have hcs := sq_sum_le_card_mul_sum_sq (s := Λ) (f := fun b => (#(neighborhood Λ D b) : ℝ))
  rw [hsum] at hcs
  have hsq : η ^ 2 * N ^ 3 / 4 ≤ ∑ b ∈ Λ, (#(neighborhood Λ D b) : ℝ) ^ 2 := by
    have h1 : (η * N ^ 2 / 2) ^ 2 ≤ N * ∑ b ∈ Λ, (#(neighborhood Λ D b) : ℝ) ^ 2 := by
      calc (η * N ^ 2 / 2) ^ 2 ≤ (#{p ∈ Λ ×ˢ Λ | p.1 - p.2 ∈ D} : ℝ) ^ 2 := by gcongr
        _ ≤ #Λ * ∑ b ∈ Λ, (#(neighborhood Λ D b) : ℝ) ^ 2 := hcs
        _ ≤ N * ∑ b ∈ Λ, (#(neighborhood Λ D b) : ℝ) ^ 2 := by gcongr
    have h2 : (η * N ^ 2 / 2) ^ 2 = N * (η ^ 2 * N ^ 3 / 4) := by ring
    rw [h2] at h1
    exact le_of_mul_le_mul_left h1 hNr
  have hbad := sum_card_bad_pairs_le Λ D (η ^ 2 * N / 128) (by positivity)
  by_contra hcon'
  have hcon : ∀ b ∈ Λ, (#(neighborhood Λ D b) : ℝ) ^ 2 -
      16 * #{p ∈ neighborhood Λ D b ×ˢ neighborhood Λ D b |
        (codegree Λ D p.1 p.2 : ℝ) < η ^ 2 * N / 128} < η ^ 2 * N ^ 2 / 8 :=
    fun b hb => not_le.1 fun h => hcon' ⟨b, hb, h⟩
  have hlt : ∑ b ∈ Λ, ((#(neighborhood Λ D b) : ℝ) ^ 2 -
      16 * #{p ∈ neighborhood Λ D b ×ˢ neighborhood Λ D b |
        (codegree Λ D p.1 p.2 : ℝ) < η ^ 2 * N / 128}) < ∑ _b ∈ Λ, η ^ 2 * N ^ 2 / 8 :=
    Finset.sum_lt_sum_of_nonempty hΛne hcon
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul] at hlt
  have h3 : (#Λ : ℝ) ^ 2 * (η ^ 2 * N / 128) ≤ N ^ 2 * (η ^ 2 * N / 128) := by
    gcongr
  have h4 : (#Λ : ℝ) * (η ^ 2 * N ^ 2 / 8) ≤ N * (η ^ 2 * N ^ 2 / 8) := by
    gcongr
  nlinarith

omit [AddCommGroup Z] [DecidableEq Z] in
theorem card_filter_product_eq_sum (S : Finset Z) (Q : Z → Z → Prop) [DecidableRel Q] :
    #{p ∈ S ×ˢ S | Q p.1 p.2} = ∑ x ∈ S, #{y ∈ S | Q x y} := by
  rw [card_filter, sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [card_filter]

omit [AddCommGroup Z] in
theorem card_le_card_add_card_filter_add_card_filter (S W : Finset Z) (Q : Z → Z → Prop)
    [DecidableRel Q] (hQ : ∀ x y, Q x y ↔ Q y x) (x x' : Z)
    (hW : W = {w ∈ S | ¬ Q x w ∧ ¬ Q w x'}) :
    #S ≤ #W + #{y ∈ S | Q x y} + #{y ∈ S | Q x' y} := by
  calc #S ≤ #(W ∪ {y ∈ S | Q x y} ∪ {y ∈ S | Q x' y}) := by
        refine card_le_card fun w hw => ?_
        simp only [hW, mem_union, mem_filter]
        by_cases h1 : Q x w
        · exact Or.inl (Or.inr ⟨hw, h1⟩)
        · by_cases h2 : Q w x'
          · exact Or.inr ⟨hw, (hQ w x').1 h2⟩
          · exact Or.inl (Or.inl ⟨hw, h1, h2⟩)
    _ ≤ #(W ∪ {y ∈ S | Q x y}) + #{y ∈ S | Q x' y} := card_union_le _ _
    _ ≤ #W + #{y ∈ S | Q x y} + #{y ∈ S | Q x' y} := by
        gcongr
        exact card_union_le _ _

def alternatingSum (q : Z × Z × Z × Z) : Z := q.1 - q.2.1 + q.2.2.1 - q.2.2.2

theorem card_paths_le (Λ D W : Finset Z) (x x' : Z) (θ : ℝ) (hθ : 0 ≤ θ)
    (hW : ∀ w ∈ W, θ ≤ codegree Λ D x w ∧ θ ≤ codegree Λ D w x') :
    (#W : ℝ) * θ ^ 2 ≤
      #{q ∈ D ×ˢ D ×ˢ D ×ˢ D | alternatingSum q = x - x'} := by
  set T := (W ×ˢ (Λ ×ˢ Λ)).filter (fun t : Z × Z × Z =>
    (x - t.2.1 ∈ D ∧ t.1 - t.2.1 ∈ D) ∧ (t.1 - t.2.2 ∈ D ∧ x' - t.2.2 ∈ D)) with hT
  have hcard : (#T : ℝ) = ∑ w ∈ W, (codegree Λ D x w : ℝ) * codegree Λ D w x' := by
    rw [hT, card_filter, sum_product]
    push_cast
    refine Finset.sum_congr rfl fun w _ => ?_
    have := Finset.filter_product (s := Λ) (t := Λ)
      (fun y => x - y ∈ D ∧ w - y ∈ D) (fun y => w - y ∈ D ∧ x' - y ∈ D)
    have h2 := congrArg Finset.card this
    rw [card_filter, card_product] at h2
    rw [codegree, codegree]
    exact_mod_cast h2
  have hlow : (#W : ℝ) * θ ^ 2 ≤ #T := by
    rw [hcard, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum W _ _ fun w hw => ?_
    rw [sq]
    exact mul_le_mul (hW w hw).1 (hW w hw).2 hθ (Nat.cast_nonneg _)
  refine hlow.trans ?_
  have hmap : ∀ t ∈ T, (x - t.2.1, t.1 - t.2.1, t.1 - t.2.2, x' - t.2.2) ∈
      {q ∈ D ×ˢ D ×ˢ D ×ˢ D | alternatingSum q = x - x'} := by
    intro t ht
    rw [hT, mem_filter] at ht
    rw [mem_filter]
    refine ⟨?_, ?_⟩
    · simp only [mem_product]
      exact ⟨ht.2.1.1, ht.2.1.2, ht.2.2.1, ht.2.2.2⟩
    · simp only [alternatingSum]
      abel
  have hinj : Set.InjOn (fun t : Z × Z × Z => (x - t.2.1, t.1 - t.2.1, t.1 - t.2.2, x' - t.2.2))
      T := by
    intro t _ t' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, -⟩ := h
    have e1 : t.2.1 = t'.2.1 := sub_right_injective h1
    have e2 : t.1 = t'.1 := by rw [e1] at h2; exact sub_left_injective h2
    have e3 : t.2.2 = t'.2.2 := by rw [e2] at h3; exact sub_right_injective h3
    exact Prod.ext e2 (Prod.ext e1 e3)
  exact_mod_cast card_le_card_of_injOn _ hmap hinj

theorem exists_subset_card_sub_le (Λ D S : Finset Z) (Q : Z → Z → Prop) [DecidableRel Q]
    (θ c : ℝ) (hθ : 0 ≤ θ) (hc : 0 < c) (hQs : ∀ x y, Q x y ↔ Q y x)
    (hQ : ∀ x y, ¬ Q x y → θ ≤ codegree Λ D x y)
    (hS : c ≤ (#S : ℝ) ^ 2 - 16 * #{p ∈ S ×ˢ S | Q p.1 p.2}) :
    ∃ P ⊆ S, 3 * (#S : ℝ) / 4 ≤ #P ∧ (#(P - P) : ℝ) * ((#S : ℝ) / 2 * θ ^ 2) ≤ (#D : ℝ) ^ 4 := by
  have hbp0 : (0 : ℝ) ≤ #{p ∈ S ×ˢ S | Q p.1 p.2} := Nat.cast_nonneg _
  have hσ0 : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  have hσpos : (0 : ℝ) < #S := by
    by_contra h
    have h0 : (#S : ℝ) = 0 := le_antisymm (not_lt.1 h) hσ0
    rw [h0] at hS
    linarith
  have hbp : (#{p ∈ S ×ˢ S | Q p.1 p.2} : ℝ) ≤ (#S : ℝ) ^ 2 / 16 := by linarith
  have hsumbd : ∑ x ∈ S, (#{y ∈ S | Q x y} : ℝ) = #{p ∈ S ×ˢ S | Q p.1 p.2} := by
    exact_mod_cast (card_filter_product_eq_sum S Q).symm
  obtain ⟨P, hPdef⟩ : ∃ P, P = S.filter (fun x => (#{y ∈ S | Q x y} : ℝ) ≤ #S / 4) := ⟨_, rfl⟩
  have hPS : P ⊆ S := hPdef ▸ filter_subset _ _
  have hPmem : ∀ x ∈ P, (#{y ∈ S | Q x y} : ℝ) ≤ #S / 4 := by
    intro x hx
    rw [hPdef] at hx
    exact (mem_filter.1 hx).2
  refine ⟨P, hPS, ?_, ?_⟩
  · have hsplit := card_filter_add_card_filter_not (s := S)
      (fun x => (#{y ∈ S | Q x y} : ℝ) ≤ #S / 4)
    rw [← hPdef] at hsplit
    have hsplit' : (#P : ℝ) + #(S.filter fun x => ¬ (#{y ∈ S | Q x y} : ℝ) ≤ #S / 4) = #S := by
      exact_mod_cast hsplit
    have h1 := Finset.card_nsmul_le_sum (S.filter fun x => ¬ (#{y ∈ S | Q x y} : ℝ) ≤ #S / 4)
      (fun x => (#{y ∈ S | Q x y} : ℝ)) (#S / 4) (fun x hx => (not_le.1 (mem_filter.1 hx).2).le)
    rw [nsmul_eq_mul] at h1
    have h2 : ∑ x ∈ S.filter (fun x => ¬ (#{y ∈ S | Q x y} : ℝ) ≤ #S / 4),
        (#{y ∈ S | Q x y} : ℝ) ≤ ∑ x ∈ S, (#{y ∈ S | Q x y} : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have h4 : (#(S.filter fun x => ¬ (#{y ∈ S | Q x y} : ℝ) ≤ #S / 4) : ℝ) * (#S / 4) ≤
        #S / 4 * (#S / 4) := by nlinarith
    have h3 := le_of_mul_le_mul_right h4 (by positivity)
    linarith
  · have hpair : ∀ x ∈ P, ∀ x' ∈ P,
        (#S : ℝ) / 2 * θ ^ 2 ≤ #{q ∈ D ×ˢ D ×ˢ D ×ˢ D | alternatingSum q = x - x'} := by
      intro x hx x' hx'
      obtain ⟨W, hW⟩ : ∃ W, W = S.filter (fun w => ¬ Q x w ∧ ¬ Q w x') := ⟨_, rfl⟩
      have h1 := card_le_card_add_card_filter_add_card_filter S W Q hQs x x' hW
      have h2 : (#S : ℝ) ≤ #W + (#{y ∈ S | Q x y} : ℝ) + #{y ∈ S | Q x' y} := by
        exact_mod_cast h1
      have hx1 := hPmem x hx
      have hx2 := hPmem x' hx'
      have h3 := card_paths_le Λ D W x x' θ hθ (fun w hw => by
        rw [hW, mem_filter] at hw
        exact ⟨hQ _ _ hw.2.1, hQ _ _ hw.2.2⟩)
      calc (#S : ℝ) / 2 * θ ^ 2 ≤ #W * θ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ ≤ _ := h3
    have h1 := Finset.card_nsmul_le_sum (P - P)
      (fun z => (#{q ∈ D ×ˢ D ×ˢ D ×ˢ D | alternatingSum q = z} : ℝ)) ((#S : ℝ) / 2 * θ ^ 2)
      (fun z hz => by
        obtain ⟨x, hx, x', hx', rfl⟩ := mem_sub.1 hz
        exact hpair x hx x' hx')
    rw [nsmul_eq_mul] at h1
    have h3 : ∑ z ∈ P - P, #{q ∈ D ×ˢ D ×ˢ D ×ˢ D | alternatingSum q = z} ≤ #D ^ 4 := by
      rw [sum_card_fiberwise_eq_card_filter]
      refine (card_filter_le _ _).trans (le_of_eq ?_)
      simp only [card_product]
      ring
    have h2 : (∑ z ∈ P - P, (#{q ∈ D ×ˢ D ×ˢ D ×ˢ D | alternatingSum q = z} : ℝ)) ≤
        (#D : ℝ) ^ 4 := by exact_mod_cast h3
    linarith

theorem balog_szemeredi_gowers (Λ : Finset Z) (N : ℕ) (η : ℝ) (hN : 0 < N) (hη : 0 < η)
    (hΛ : #Λ ≤ N) (hE : η * N ^ 3 ≤ additiveEnergy Λ) :
    ∃ P ⊆ Λ, η * N / 8 ≤ #P ∧ (#(P - P) : ℝ) ≤ 2 ^ 21 / η ^ 9 * N := by
  obtain ⟨D, -, hD, he⟩ := exists_popular_differences Λ N η hN hη hΛ hE
  obtain ⟨b, -, hS⟩ := exists_dense_neighborhood Λ D N η hN hη hΛ he
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hθ0 : (0 : ℝ) ≤ η ^ 2 * N / 128 := by positivity
  obtain ⟨P, hPS, hP, hPP⟩ := exists_subset_card_sub_le Λ D (neighborhood Λ D b)
    (fun x y => (codegree Λ D x y : ℝ) < η ^ 2 * N / 128) (η ^ 2 * N / 128)
    (η ^ 2 * N ^ 2 / 8) hθ0 (by positivity)
    (fun x y => by simp only [codegree_comm]) (fun x y h => not_lt.1 h) hS
  have hbp0 : (0 : ℝ) ≤ #{p ∈ neighborhood Λ D b ×ˢ neighborhood Λ D b |
      (codegree Λ D p.1 p.2 : ℝ) < η ^ 2 * N / 128} := Nat.cast_nonneg _
  have hσ0 : (0 : ℝ) ≤ #(neighborhood Λ D b) := Nat.cast_nonneg _
  have hσ : η * N / 4 ≤ #(neighborhood Λ D b) := by nlinarith
  refine ⟨P, hPS.trans (filter_subset _ _), by linarith, ?_⟩
  have hD4 : (#D : ℝ) ^ 4 ≤ (2 * N / η) ^ 4 := by gcongr
  have hlow : η * N / 8 * (η ^ 2 * N / 128) ^ 2 ≤
      (#(neighborhood Λ D b) : ℝ) / 2 * (η ^ 2 * N / 128) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hpos : 0 < η * N / 8 * (η ^ 2 * N / 128) ^ 2 := by positivity
  have hfin : (#(P - P) : ℝ) * (η * N / 8 * (η ^ 2 * N / 128) ^ 2) ≤ (2 * N / η) ^ 4 := by
    have := mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (#(P - P)))
    linarith
  calc (#(P - P) : ℝ) ≤ (2 * N / η) ^ 4 / (η * N / 8 * (η ^ 2 * N / 128) ^ 2) := by
        rw [le_div_iff₀ hpos]
        exact hfin
    _ = 2 ^ 21 / η ^ 9 * N := by
        field_simp
        ring

end B0056
