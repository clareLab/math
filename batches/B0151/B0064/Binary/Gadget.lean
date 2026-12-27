module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace B0064

open scoped commutatorElement

variable {H : Type*} [Group H]

def gadgetValues (A B Z : H) (a : Fin 8 → H) : Fin 7 → List H :=
  ![[A, a 0, a 2], [B, a 1, a 3], [A, a 1, a 4], [a 0, B, a 5], [a 2, a 3, a 6],
    [a 4, a 5, a 7], [a 7, a 6, Z]]

theorem commute_of_pairwise {α M : Type*} [Monoid M] (f : α → M) {l : List α}
    (h : l.Pairwise fun a b => Commute (f a) (f b)) : ∀ a ∈ l, ∀ b ∈ l, Commute (f a) (f b) := by
  induction h with
  | nil => simp
  | @cons a l ha _ ih =>
    intro x hx y hy
    rcases List.mem_cons.mp hx with hx | hx <;> rcases List.mem_cons.mp hy with hy | hy
    · rw [hx, hy]
    · rw [hx]
      exact ha y hy
    · rw [hy]
      exact (ha x hx).symm
    · exact ih x hx y hy

theorem triple_iff {x y z : H} :
    ((∀ a ∈ [x, y, z], ∀ b ∈ [x, y, z], Commute a b) ∧ [x, y, z].prod = 1) ↔
      (Commute x y ∧ Commute y z ∧ Commute x z ∧ x * y * z = 1) := by
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨h x (by simp) y (by simp), h y (by simp) z (by simp), h x (by simp) z (by simp), ?_⟩
    simpa [mul_assoc] using hp
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨commute_of_pairwise id (List.pairwise_cons.2 ⟨List.forall_mem_cons.2 ⟨h1,
      List.forall_mem_singleton.2 h3⟩, List.pairwise_pair.2 h2⟩), by simpa [mul_assoc] using h4⟩

theorem inv_eq_self_of_sq {x : H} (h : x ^ 2 = 1) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact h)

theorem eq_mul_of_triple {x y z : H} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (h : Commute x y ∧ Commute y z ∧ Commute x z ∧ x * y * z = 1) : z = x * y := by
  have e : z = (x * y)⁻¹ := eq_inv_of_mul_eq_one_right h.2.2.2
  rw [e, mul_inv_rev, inv_eq_self_of_sq hx, inv_eq_self_of_sq hy, h.1.eq]

theorem commutator_of_gadget {A B Z : H} (a : Fin 8 → H) (hA : A ^ 2 = 1) (hB : B ^ 2 = 1)
    (ha : ∀ i, a i ^ 2 = 1)
    (h : ∀ t, (∀ x ∈ gadgetValues A B Z a t, ∀ y ∈ gadgetValues A B Z a t, Commute x y) ∧
      (gadgetValues A B Z a t).prod = 1) : Z = ⁅A, B⁆ := by
  have r0 := triple_iff.mp (h 0)
  have r1 := triple_iff.mp (h 1)
  have r2 := triple_iff.mp (h 2)
  have r3 := triple_iff.mp (h 3)
  have r4 := triple_iff.mp (h 4)
  have r5 := triple_iff.mp (h 5)
  have r6 := triple_iff.mp (h 6)
  have e2 := eq_mul_of_triple hA (ha 0) r0
  have e3 := eq_mul_of_triple hB (ha 1) r1
  have e4 := eq_mul_of_triple hA (ha 1) r2
  have e5 := eq_mul_of_triple (ha 0) hB r3
  have e6 := eq_mul_of_triple (ha 2) (ha 3) r4
  have e7 := eq_mul_of_triple (ha 4) (ha 5) r5
  have eZ := eq_mul_of_triple (ha 7) (ha 6) r6
  have h6 : a 6 = B * A * a 1 * a 0 := by
    rw [e6, r4.1.eq, e2, e3]
    calc B * a 1 * (A * a 0) = B * (A * a 1) * a 0 := by rw [r2.1.eq]; group
      _ = B * A * a 1 * a 0 := by group
  have h7 : a 7 = A * B * a 1 * a 0 := by
    rw [e7, e4, e5]
    calc A * a 1 * (a 0 * B) = A * (a 1 * B) * a 0 := by rw [r3.1.eq]; group
      _ = A * (B * a 1) * a 0 := by rw [← r1.1.eq]
      _ = A * B * a 1 * a 0 := by group
  have hinv : a 6 = (a 6)⁻¹ := (inv_eq_self_of_sq (ha 6)).symm
  calc Z = a 7 * a 6 := eZ
    _ = a 7 * (a 6)⁻¹ := by rw [← hinv]
    _ = A * B * a 1 * a 0 * (B * A * a 1 * a 0)⁻¹ := by rw [← h6, ← h7]
    _ = ⁅A, B⁆ := by rw [commutatorElement_def]; group

theorem triple_of_commute {x y : H} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (h : Commute x y) :
    (Commute x y ∧ Commute y (x * y) ∧ Commute x (x * y) ∧ x * y * (x * y) = 1) ∧
      (x * y) ^ 2 = 1 := by
  have e : x * y * (x * y) = 1 := by
    calc x * y * (x * y) = x * (y * x) * y := by group
      _ = x * x * (y * y) := by rw [← h.eq]; group
      _ = 1 := by rw [← sq, ← sq, hx, hy, one_mul]
  exact ⟨⟨h, h.symm.mul_right (Commute.refl y), (Commute.refl x).mul_right h, e⟩,
    by rw [sq]; exact e⟩

def gadgetAssignment (A A' B B' : H) : Fin 8 → H :=
  ![A', B', A * A', B * B', A * B', A' * B, A * A' * (B * B'), A * B' * (A' * B)]

theorem gadget_of_commutator {A A' B B' : H} (hA : A ^ 2 = 1) (hA' : A' ^ 2 = 1)
    (hB : B ^ 2 = 1) (hB' : B' ^ 2 = 1) (h1 : Commute A A') (h2 : Commute B B')
    (h3 : Commute A B') (h4 : Commute A' B) (hc : ⁅A', B'⁆ = ⁅A, B⁆)
    (cA : Commute ⁅A, B⁆ A) (cA' : Commute ⁅A, B⁆ A') (cB : Commute ⁅A, B⁆ B)
    (cB' : Commute ⁅A, B⁆ B') (hc2 : ⁅A, B⁆ ^ 2 = 1) :
    (∀ i, gadgetAssignment A A' B B' i ^ 2 = 1) ∧
      ∀ t, (∀ x ∈ gadgetValues A B ⁅A, B⁆ (gadgetAssignment A A' B B') t,
        ∀ y ∈ gadgetValues A B ⁅A, B⁆ (gadgetAssignment A A' B B') t, Commute x y) ∧
      (gadgetValues A B ⁅A, B⁆ (gadgetAssignment A A' B B') t).prod = 1 := by
  set c := ⁅A, B⁆ with hcdef
  have hci : c⁻¹ = c := inv_eq_self_of_sq hc2
  have hBA : B * A = c * (A * B) := by
    rw [← hci, hcdef, commutatorElement_def]
    group
  have hB'A' : B' * A' = c * (A' * B') := by
    rw [← hci, ← hc, commutatorElement_def]
    group
  have hcs : c * c = 1 := by rw [← sq, hc2]
  obtain ⟨t0, s2⟩ := triple_of_commute hA hA' h1
  obtain ⟨t1, s3⟩ := triple_of_commute hB hB' h2
  obtain ⟨t2, s4⟩ := triple_of_commute hA hB' h3
  obtain ⟨t3, s5⟩ := triple_of_commute hA' hB h4
  have h23 : Commute (A * A') (B * B') := by
    show A * A' * (B * B') = B * B' * (A * A')
    calc A * A' * (B * B') = A * (A' * B) * B' := by group
      _ = A * (B * A') * B' := by rw [h4.eq]
      _ = A * B * (A' * B') := by group
      _ = A * B * (c⁻¹ * (B' * A')) := by rw [hB'A']; group
      _ = c⁻¹ * (A * B) * (B' * A') := by rw [(cA.mul_right cB).inv_left.eq]; group
      _ = c⁻¹ * c⁻¹ * (B * A) * (B' * A') := by rw [hBA]; group
      _ = B * (A * B') * A' := by
        rw [← mul_inv_rev, hcs, inv_one, one_mul]
        group
      _ = B * B' * (A * A') := by rw [h3.eq]; group
  obtain ⟨t4, s6⟩ := triple_of_commute s2 s3 h23
  have cS : Commute c (A * A' * (B * B')) := (cA.mul_right cA').mul_right (cB.mul_right cB')
  have h45 : A * B' * (A' * B) = c * (A * A' * (B * B')) := by
    calc A * B' * (A' * B) = A * (B' * A') * B := by group
      _ = A * c * (A' * B' * B) := by rw [hB'A']; group
      _ = c * (A * A' * (B * B')) := by rw [← cA.eq, h2.eq]; group
  have h54 : A' * B * (A * B') = c * (A * A' * (B * B')) := by
    calc A' * B * (A * B') = A' * (B * A) * B' := by group
      _ = A' * c * (A * B * B') := by rw [hBA]; group
      _ = c * (A * A' * (B * B')) := by rw [← cA'.eq, h1.eq]; group
  have h45c : Commute (A * B') (A' * B) := h45.trans h54.symm
  obtain ⟨t5, s7⟩ := triple_of_commute s4 s5 h45c
  have e76 : A * B' * (A' * B) * (A * A' * (B * B')) = c := by
    rw [h45, mul_assoc, ← sq, s6, mul_one]
  have c76 : Commute (A * B' * (A' * B)) (A * A' * (B * B')) := by
    rw [h45]
    exact cS.mul_left (Commute.refl _)
  have t6 : Commute (A * B' * (A' * B)) (A * A' * (B * B')) ∧
      Commute (A * A' * (B * B')) c ∧ Commute (A * B' * (A' * B)) c ∧
      A * B' * (A' * B) * (A * A' * (B * B')) * c = 1 := by
    refine ⟨c76, cS.symm, ?_, by rw [e76, ← sq, hc2]⟩
    rw [h45]
    exact (Commute.refl c).mul_left cS.symm
  refine ⟨fun i => ?_, fun t => ?_⟩
  · fin_cases i
    exacts [hA', hB', s2, s3, s4, s5, s6, s7]
  · fin_cases t
    exacts [triple_iff.mpr t0, triple_iff.mpr t1, triple_iff.mpr t2, triple_iff.mpr t3,
      triple_iff.mpr t4, triple_iff.mpr t5, triple_iff.mpr t6]

end B0064
