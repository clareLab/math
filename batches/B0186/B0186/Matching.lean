module

public import B0186.Statements.Main
public import B0174.Abelian.Presentation
public import B0145.Modulus.Main
public import Mathlib.SetTheory.Cardinal.Order

public section

namespace B0186

open Statements

universe u

variable {V : Type} {G : SimpleGraph V} {F : Type*} [Field F] {n : ℕ}

@[expose] def commutatorWord (v w : V) : FreeGroup V :=
  FreeGroup.of v * FreeGroup.of w * (FreeGroup.of v)⁻¹ * (FreeGroup.of w)⁻¹

theorem finite_rels [Fintype V] (G : SimpleGraph V) : (rels G).Finite := by
  apply (Set.finite_range (fun p : V × V => commutatorWord p.1 p.2)).subset
  rintro _ ⟨v, w, -, rfl⟩
  exact ⟨(v, w), rfl⟩

theorem commutator_rank (A : V → UnitMat F n) (v w : V) :
    relRank A (commutatorWord v w) =
      ((A v).val * (A w).val - (A w).val * (A v).val).rank := by
  have e : FreeGroup.lift A (commutatorWord v w) * (A w * A v) = A v * A w := by
    simp [commutatorWord, mul_assoc]
  unfold relRank
  rw [← B0174.rank_mul_unit _ (A w * A v), sub_mul, one_mul, ← Units.val_mul, e]
  rfl

theorem exact_edges (A : V → UnitMat F n) :
    exactOn (rels G) A ↔ edgeExact G (fun v => (A v).val) := by
  have e (v w : V) : FreeGroup.lift A (commutatorWord v w) = 1 ↔
      (A v).val * (A w).val = (A w).val * (A v).val := by
    rw [← mul_left_inj (A w * A v), one_mul,
      show FreeGroup.lift A (commutatorWord v w) * (A w * A v) = A v * A w by
        simp [commutatorWord, mul_assoc]]
    exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩
  constructor
  · exact fun h v w hvw => (e v w).mp (h _ ⟨v, w, hvw, rfl⟩)
  · rintro h _ ⟨v, w, hvw, rfl⟩
    exact (e v w).mpr (h v w hvw)

theorem repair_edges (hG : matching G) {ε δ : ℝ} (he : 0 < ε)
    (hn : 0 < n) (A : V → Mat F n)
    (hA : ∀ v w, G.Adj v w → ((A v * A w - A w * A v).rank : ℝ) < δ * n)
    (pair : ∀ X Y : Mat F n, ((X * Y - Y * X).rank : ℝ) < δ * n →
      ∃ U W : Mat F n, U * W = W * U ∧ ((X - U).rank : ℝ) < ε * n ∧
        ((Y - W).rank : ℝ) < ε * n ∧ (IsUnit X → IsUnit U) ∧ (IsUnit Y → IsUnit W)) :
    ∃ B : V → Mat F n, edgeExact G B ∧
      (∀ v, (¬ ∃ w, G.Adj v w) → B v = A v) ∧
      ∀ v, ((A v - B v).rank : ℝ) < ε * n ∧ (IsUnit (A v) → IsUnit (B v)) := by
  classical
  let good := fun v (X : Mat F n) =>
    ((A v - X).rank : ℝ) < ε * n ∧ (IsUnit (A v) → IsUnit X)
  have ex (v w : V) : ∃ U W : Mat F n, G.Adj v w →
      U * W = W * U ∧ good v U ∧ good w W := by
    by_cases h : G.Adj v w
    · obtain ⟨U, W, e, a, b, u, t⟩ := pair _ _ (hA v w h)
      exact ⟨U, W, fun _ => ⟨e, ⟨a, u⟩, b, t⟩⟩
    · exact ⟨0, 0, fun h' => (h h').elim⟩
  choose U W hp using ex
  let f : V ↪ Cardinal := embeddingToCardinal
  let C := fun v w => if f v < f w then U v w else W w v
  let B := fun v => if h : ∃ w, G.Adj v w then C v h.choose else A v
  have eq (v w : V) (h : G.Adj v w) : B v = C v w := by
    have hv : ∃ w, G.Adj v w := ⟨w, h⟩
    simp only [B, dite_eq_left hv, hG v _ w hv.choose_spec h]
  refine ⟨B, ?_, fun v hv => by simp [B, hv], ?_⟩
  · intro v w h
    rw [eq v w h, eq w v h.symm]
    rcases lt_or_gt_of_ne (f.injective.ne h.ne) with e | e
    · simpa only [C, ite_eq_left e, ite_eq_right (not_lt.mpr e.le)] using (hp v w h).1
    · simpa only [C, ite_eq_left e, ite_eq_right (not_lt.mpr e.le)] using (hp w v h.symm).1.symm
  · intro v
    by_cases hv : ∃ w, G.Adj v w
    · obtain ⟨w, h⟩ := hv
      rw [eq v w h]
      unfold C
      split
      · exact (hp v w h).2.1
      · exact (hp w v h.symm).2.2
    · simp [B, hv, mul_pos he (Nat.cast_pos.mpr hn)]

theorem repair_units (hG : matching G) {ε δ : ℝ} (he : 0 < ε)
    (pair : ∀ (k : ℕ) (X Y : Mat F k), ((X * Y - Y * X).rank : ℝ) < δ * k →
      ∃ U W : Mat F k, U * W = W * U ∧ ((X - U).rank : ℝ) < ε * k ∧
        ((Y - W).rank : ℝ) < ε * k ∧ (IsUnit X → IsUnit U) ∧ (IsUnit Y → IsUnit W)) :
    admissible F (rels G) false ε δ := by
  intro k hk A hA
  have h (v w : V) (hv : G.Adj v w) :
      (((A v).val * (A w).val - (A w).val * (A v).val).rank : ℝ) < δ * k := by
    rw [← commutator_rank]
    exact hA _ ⟨v, w, hv, rfl⟩
  obtain ⟨B, hB, -, hd⟩ := repair_edges hG he hk (fun v => (A v).val) h (pair k)
  let C := fun v => ((hd v).2 (A v).isUnit).unit
  refine ⟨k, C, hk, Or.inr rfl, (exact_edges C).mpr hB, fun v => ?_⟩
  rw [Statements.dist, B0174.Statements.padDist, max_self, B0174.pad_self, B0174.pad_self]
  exact (hd v).1

theorem matching_repair : MatchingRepair.{u} := by
  intro ε he
  refine ⟨by unfold pairModulus; positivity, ?_⟩
  intro W H h k _
  have hp := B0145.Modulus.explicitModulus ε he k
  exact ⟨repair_units h he hp, fun n hn A hA => repair_edges h he hn A hA (hp n)⟩

end B0186
