module

public import B0186.IncidentEdges

public section

namespace B0186

open Statements

universe u

variable {V : Type} {G : SimpleGraph V} {v a b : V}

theorem rational_examples (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b)
    (δ : ℝ) (hd : 0 < δ) (N : ℕ) :
    ∃ (n : ℕ) (A : V → UnitMat ℚ n), N < n ∧
      ∀ (F : Type u) [Field F] [CharZero F],
        let C := mapped (algebraMap ℚ F) A
        defectLt (rels G) C δ ∧
        ∀ (m : ℕ) (B : V → Mat F m), B v * B a = B a * B v → B v * B b = B b * B v →
          ∃ i, rankGap * n ≤ (dist (C i).val (B i) : ℝ) := by
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (⌈2 / (11 * δ)⌉₊ + N + 5)
  obtain ⟨A, -, -, -, -, -, -, h⟩ :=
    incident_edges.{u} V G v a b ha hb hab p hp' (by omega)
  have hn : N < 11 * (p - 1) * (p ^ 2 + p) :=
    lt_of_lt_of_le (show N < p ^ 2 + p by omega)
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (by omega)))
  refine ⟨_, A, hn, ?_⟩
  intro F _ _
  obtain ⟨hr, hf⟩ := h F
  constructor
  · rintro _ ⟨i, j, -, rfl⟩
    change (relRank (mapped (algebraMap ℚ F) A) (commutatorWord i j) : ℝ) < _
    rw [commutator_rank, hr i j]
    have hdiv : 2 / (11 * δ) < (p : ℝ) - 1 := by
      have hl := Nat.le_ceil (2 / (11 * δ))
      have hu : ((⌈2 / (11 * δ)⌉₊ : ℕ) : ℝ) + 5 ≤ p := by
        exact_mod_cast (show ⌈2 / (11 * δ)⌉₊ + 5 ≤ p by omega)
      linarith
    have hg := (div_lt_iff₀ (by positivity : 0 < 11 * δ)).mp hdiv
    have hm : 0 < (p : ℝ) ^ 2 + p := by have := hp'.pos; positivity
    split
    · push_cast [Nat.cast_sub hp'.one_le]
      nlinarith [mul_lt_mul_of_pos_right hg hm]
    · have hpos : 0 < 11 * (p - 1) * (p ^ 2 + p) := Nat.zero_lt_of_lt hn
      rw [Nat.cast_zero]
      exact mul_pos hd (Nat.cast_pos.mpr hpos)
  · intro m B ht hx
    have hl := hf m (B v) (B a) (B b) ht hx
    rw [Nat.cast_max, Nat.cast_max] at hl
    rcases le_max_iff.mp hl with hv | h'
    · exact ⟨v, hv⟩
    rcases le_max_iff.mp h' with ha' | hb'
    · exact ⟨a, ha'⟩
    · exact ⟨b, hb'⟩

theorem graph_examples (hG : ¬ matching G) (δ : ℝ) (hd : 0 < δ) (N : ℕ) :
    ∃ (n : ℕ) (A : V → UnitMat ℚ n), N < n ∧
      ∀ (F : Type u) [Field F] [CharZero F],
        defectLt (rels G) (mapped (algebraMap ℚ F) A) δ ∧
        edgeFar G (mapped (algebraMap ℚ F) A) rankGap := by
  unfold matching at hG
  push Not at hG
  obtain ⟨v, a, b, ha, hb, hab⟩ := hG
  obtain ⟨n, A, hn, h⟩ := rational_examples.{u} ha hb hab δ hd N
  refine ⟨n, A, hn, ?_⟩
  intro F _ _
  exact ⟨(h F).1, fun m B he => (h F).2 m B (he v a ha) (he v b hb)⟩

end B0186
