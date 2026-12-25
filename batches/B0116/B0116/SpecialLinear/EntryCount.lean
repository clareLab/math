module

public import B0116.SpecialLinear.Elementary
public import B0116.SpecialLinear.HeightCount
public import B0116.SpecialLinear.Upper

@[expose] public section

namespace B0116

open Finset Matrix

noncomputable section

theorem card_filter_mul_left {G : Type*} [Group G] [Fintype G] (u : G) (φ : G → Prop)
    [DecidablePred φ] : #(univ.filter fun g => φ (u * g)) = #(univ.filter φ) :=
  card_nbij' (u * ·) (u⁻¹ * ·) (fun g hg => by simpa using hg)
    (fun g hg => by simpa using hg) (fun g _ => by simp) fun g _ => by simp

variable {p : ℕ} [hp : Fact p.Prime]

local notation "SL₃" => SpecialLinearGroup (Fin 3) (ZMod p)

local notation "mat" g => ((g : SpecialLinearGroup (Fin 3) (ZMod p)) :
  Matrix (Fin 3) (Fin 3) (ZMod p))

theorem elementary_mul_neg (i j : Fin 3) (t : ZMod p) :
    elementary i j t * elementary i j (-t) = 1 := by
  refine ext_entries fun a b => ?_
  rw [elementary_mul_apply, SpecialLinearGroup.coe_one, Matrix.one_apply]
  simp only [elementary_apply]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp

theorem card_filter_add_mul_le (a b c : ZMod p) (hb : b ≠ 0) :
    #(univ.filter fun t : ZMod p => c + t * b = a) ≤ 1 := by
  refine card_le_one.2 fun s hs t ht => ?_
  rw [mem_filter] at hs ht
  have h : s * b = t * b := by linear_combination hs.2 - ht.2
  exact mul_right_cancel₀ hb h

theorem card_entry_le (i j b : Fin 3) (hij : i ≠ j) (c : ZMod p) (ψ : SL₃ → Prop)
    [DecidablePred ψ] (hψ : ∀ t g, ψ (elementary i j t * g) ↔ ψ g) :
    p * #(univ.filter fun g : SL₃ => (mat g) i b = c ∧ ψ g) ≤
      Fintype.card SL₃ +
        p * #(univ.filter fun g : SL₃ => (mat g) j b = 0 ∧ (mat g) i b = c ∧ ψ g) := by
  classical
  have e : ∀ t : ZMod p,
      #(univ.filter fun g : SL₃ => (mat g) i b + t * (mat g) j b = c ∧ ψ g) =
        #(univ.filter fun g : SL₃ => (mat g) i b = c ∧ ψ g) := by
    intro t
    rw [← card_filter_mul_left (elementary i j t) fun g : SL₃ => (mat g) i b = c ∧ ψ g]
    exact congrArg card (filter_congr fun g _ => by
      simp only [elementary_mul_apply_row i j b hij, hψ])
  have h2 : ∀ g : SL₃,
      #(univ.filter fun t : ZMod p => (mat g) i b + t * (mat g) j b = c ∧ ψ g) ≤
        1 + if (mat g) j b = 0 ∧ (mat g) i b = c ∧ ψ g then p else 0 := by
    intro g
    by_cases h0 : (mat g) j b = 0
    · by_cases hc : (mat g) i b = c ∧ ψ g
      · rw [ite_eq_left ⟨h0, hc⟩]
        calc _ ≤ #(univ : Finset (ZMod p)) := card_le_card (filter_subset _ _)
          _ = p := by rw [card_univ, ZMod.card]
          _ ≤ 1 + p := Nat.le_add_left _ _
      · rw [ite_eq_right fun h => hc h.2]
        have hempty : univ.filter (fun t : ZMod p =>
            (mat g) i b + t * (mat g) j b = c ∧ ψ g) = ∅ := by
          refine filter_false_of_mem fun t _ h => hc ?_
          rw [h0, mul_zero, add_zero] at h
          exact h
        rw [hempty, card_empty]
        omega
    · rw [ite_eq_right fun h => h0 h.1, add_zero]
      refine (card_le_card fun t ht => ?_).trans
        (card_filter_add_mul_le c ((mat g) j b) ((mat g) i b) h0)
      rw [mem_filter] at ht ⊢
      exact ⟨ht.1, ht.2.1⟩
  calc p * #(univ.filter fun g : SL₃ => (mat g) i b = c ∧ ψ g)
      = ∑ t : ZMod p,
          #(univ.filter fun g : SL₃ => (mat g) i b + t * (mat g) j b = c ∧ ψ g) := by
        rw [sum_congr rfl fun t _ => e t, sum_const, card_univ, ZMod.card, smul_eq_mul]
    _ = ∑ t : ZMod p, ∑ g : SL₃,
          if (mat g) i b + t * (mat g) j b = c ∧ ψ g then 1 else 0 := by
        simp only [card_filter]
    _ = ∑ g : SL₃, ∑ t : ZMod p,
          if (mat g) i b + t * (mat g) j b = c ∧ ψ g then 1 else 0 := sum_comm
    _ = ∑ g : SL₃,
          #(univ.filter fun t : ZMod p => (mat g) i b + t * (mat g) j b = c ∧ ψ g) := by
        simp only [card_filter]
    _ ≤ ∑ g : SL₃, (1 + if (mat g) j b = 0 ∧ (mat g) i b = c ∧ ψ g then p else 0) :=
        sum_le_sum fun g _ => h2 g
    _ = Fintype.card SL₃ +
          p * #(univ.filter fun g : SL₃ => (mat g) j b = 0 ∧ (mat g) i b = c ∧ ψ g) := by
        rw [sum_add_distrib, card_filter, mul_sum]
        simp only [sum_const, card_univ, smul_eq_mul, mul_one, mul_ite, mul_zero]

theorem not_column_zero (g : SL₃) :
    ¬ ((mat g) 0 0 = 0 ∧ (mat g) 1 0 = 0 ∧ (mat g) 2 0 = 0) := by
  rintro ⟨h0, h1, h2⟩
  have hdet : (mat g).det = 1 := g.2
  simp only [det_fin_three, h0, h1, h2] at hdet
  simp at hdet

theorem card_entry_eq_le (c : ZMod p) :
    p * #(univ.filter fun g : SL₃ => (mat g) 0 0 = c) ≤ 3 * Fintype.card SL₃ := by
  classical
  have A := card_entry_le (p := p) 1 0 0 (by decide) 0 (fun g => (mat g) 2 0 = 0)
    fun t g => by simp only [elementary_mul_apply_of_ne 1 0 2 0 (by decide)]
  have A0 : #(univ.filter fun g : SL₃ =>
      (mat g) 0 0 = 0 ∧ (mat g) 1 0 = 0 ∧ (mat g) 2 0 = 0) = 0 :=
    card_eq_zero.2 (filter_false_of_mem fun g _ => not_column_zero g)
  have B2 := card_entry_le (p := p) 0 2 0 (by decide) c (fun g => (mat g) 1 0 = 0)
    fun t g => by simp only [elementary_mul_apply_of_ne 0 2 1 0 (by decide)]
  have B2' : #(univ.filter fun g : SL₃ => (mat g) 2 0 = 0 ∧ (mat g) 0 0 = c ∧ (mat g) 1 0 = 0)
      ≤ #(univ.filter fun g : SL₃ => (mat g) 1 0 = 0 ∧ (mat g) 2 0 = 0) :=
    card_le_card fun g hg => by
      rw [mem_filter] at hg ⊢
      exact ⟨hg.1, hg.2.2.2, hg.2.1⟩
  have B1 := card_entry_le (p := p) 0 1 0 (by decide) c (fun _ => True) fun _ _ => Iff.rfl
  have B1' : #(univ.filter fun g : SL₃ => (mat g) 1 0 = 0 ∧ (mat g) 0 0 = c ∧ True)
      ≤ #(univ.filter fun g : SL₃ => (mat g) 0 0 = c ∧ (mat g) 1 0 = 0) :=
    card_le_card fun g hg => by
      rw [mem_filter] at hg ⊢
      exact ⟨hg.1, hg.2.2.1, hg.2.1⟩
  have E : #(univ.filter fun g : SL₃ => (mat g) 0 0 = c) =
      #(univ.filter fun g : SL₃ => (mat g) 0 0 = c ∧ True) := by
    simp only [and_true]
  rw [A0, mul_zero, add_zero] at A
  have m1 := Nat.mul_le_mul_left p B1'
  have m2 := Nat.mul_le_mul_left p B2'
  rw [E]
  linarith

theorem card_matrixHeight_lt_le (T : ℕ) :
    p * #(univ.filter fun k : SL₃ => matrixHeight p 3 k < T) ≤
      3 * (2 * T + 1) ^ 2 * Fintype.card SL₃ := by
  classical
  set S := univ.filter fun a : ZMod p => rationalHeight p a < T
  have hsub : (univ.filter fun k : SL₃ => matrixHeight p 3 k < T) ⊆
      S.biUnion fun a => univ.filter fun k : SL₃ => (mat k) 0 0 = a := by
    intro k hk
    rw [mem_filter] at hk
    refine mem_biUnion.2 ⟨(mat k) 0 0, ?_, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    exact mem_filter.2 ⟨mem_univ _, (rationalHeight_le_matrixHeight k 0 0).trans_lt hk.2⟩
  calc p * #(univ.filter fun k : SL₃ => matrixHeight p 3 k < T)
      ≤ p * ∑ a ∈ S, #(univ.filter fun k : SL₃ => (mat k) 0 0 = a) :=
        Nat.mul_le_mul_left p ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ a ∈ S, p * #(univ.filter fun k : SL₃ => (mat k) 0 0 = a) := by rw [mul_sum]
    _ ≤ ∑ _a ∈ S, 3 * Fintype.card SL₃ := sum_le_sum fun a _ => card_entry_eq_le a
    _ = #S * (3 * Fintype.card SL₃) := by rw [sum_const, smul_eq_mul]
    _ ≤ (2 * T + 1) ^ 2 * (3 * Fintype.card SL₃) :=
        Nat.mul_le_mul_right _ (card_rationalHeight_lt_le T)
    _ = 3 * (2 * T + 1) ^ 2 * Fintype.card SL₃ := by ring

end

end B0116
