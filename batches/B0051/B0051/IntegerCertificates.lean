module

public import B0051.FanoRank
public import B0051.KernelCard
public import B0051.LogIndex
public import B0017.SevenSubgroups
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0051
open B0017.Statements B0017.Z4Cube
open Finset

def rankSum (t : Label → Bool) (s : Finset Label) : ℕ :=
  fanoRank t s + fanoRank (fun _ => true) s

def orbitRepresentative : Fin 8 → Label → Bool :=
  ![![false, false, false, false, false, false, false], ![false, true, false, true, false, false,
    false], ![true, false, true, false, true, false, true], ![false, false, true, false, true,
    true, true], ![false, false, false, true, false, false, false], ![false, true, false, true,
    false, true, false], ![true, true, false, true, false, false, false], ![true, false, true,
    false, true, true, true]]

def dot6 (u v : Fin 6 → ℤ) : ℤ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5

def subsetIndex (s : Finset Label) : Fin 128 :=
  ⟨(∑ i ∈ s, 2 ^ i.val) % 128, Nat.mod_lt _ (by norm_num)⟩

def IsRankCertificate (Y : Label → Fin 2 → Fin 6 → ℤ) (t : Label → Bool) (s : Finset Label)
    (P D : Fin 6 → Fin 6 → ℤ) (C : Label → Fin 2 → Fin 6 → ℤ) (p : ℕ) : Prop :=
  (∀ i : Fin 6, rankSum t s ≤ i.val → ∀ x ∈ s, ∀ c : Fin 2, dot6 (P i) (Y x c) = 0) ∧
  (∀ i i' : Fin 6, rankSum t s ≤ i.val → rankSum t s ≤ i'.val →
    dot6 (P i) (fun k => D k i') = if i = i' then 1 else 0) ∧
  (∀ i i' : Fin 6, i.val < rankSum t s → i'.val < rankSum t s →
    ∑ x ∈ s, (dot6 (P i) (Y x 0) * C x 0 i' + dot6 (P i) (Y x 1) * C x 1 i') =
      if i = i' then 2 ^ p else 0)

instance (Y : Label → Fin 2 → Fin 6 → ℤ) (t : Label → Bool) (s : Finset Label)
    (P D : Fin 6 → Fin 6 → ℤ) (C : Label → Fin 2 → Fin 6 → ℤ) (p : ℕ) :
    Decidable (IsRankCertificate Y t s P D C p) := by
  unfold IsRankCertificate
  infer_instance

theorem fanoRank_large (t : Label → Bool) {s : Finset Label} (big : 4 ≤ s.card) :
    fanoRank t s = 3 := by
  have no : ¬ ∃ a, t a = true ∧ s ⊆ line a := by
    rintro ⟨a, _, sub⟩
    have := card_le_card sub
    rw [line_size] at this
    omega
  simp only [fanoRank, show ¬ s.card ≤ 1 by omega, show s.card ≠ 2 by omega, no, false_or,
    ite_false]

theorem fanoRank_triangle (t : Label → Bool) {s : Finset Label} (three : s.card = 3)
    (no : ∀ a, ¬ s ⊆ line a) : fanoRank t s = 3 := by
  have no' : ¬ ∃ a, t a = true ∧ s ⊆ line a := fun ⟨a, _, sub⟩ => no a sub
  simp only [fanoRank, three, no']
  rfl

theorem rankSum_le (t : Label → Bool) (s : Finset Label) : rankSum t s ≤ 6 := by
  have := fanoRank_le t s
  have := fanoRank_le (fun _ => true) s
  unfold rankSum
  omega

theorem triangle_inside : ∀ s : Finset Label, 4 ≤ s.card →
    ∃ s' : Finset Label, s' ⊆ s ∧ s'.card = 3 ∧ ∀ a, ¬ s' ⊆ line a := by
  decide +kernel

variable {q : ℕ} [Fact q.Prime]

theorem two_unit (hq : q ≠ 2) (p : ℕ) : IsUnit ((2 : ZMod q) ^ p) := by
  refine IsUnit.pow p (Ne.isUnit fun h => hq ?_)
  have dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
  exact le_antisymm (Nat.le_of_dvd two_pos dvd) (Fact.out : q.Prime).two_le

theorem cast_dot6 {R : Type} [CommRing R] (u v : Fin 6 → ℤ) :
    ((dot6 u v : ℤ) : R) = ∑ k, (u k : R) * (v k : R) := by
  simp [dot6, Fin.sum_univ_six]

abbrev kernelSet (q : ℕ) (Y : Label → Fin 2 → Fin 6 → ℤ) (s : Finset Label) : Type :=
  {m : Fin 6 → ZMod q // ∀ j ∈ s ×ˢ (univ : Finset (Fin 2)),
    ∑ k, m k * (Y j.1 j.2 k : ZMod q) = 0}

theorem card_of_certificate (hq : q ≠ 2) {Y : Label → Fin 2 → Fin 6 → ℤ} {t : Label → Bool}
    {s : Finset Label} {P D : Fin 6 → Fin 6 → ℤ} {C : Label → Fin 2 → Fin 6 → ℤ} {p : ℕ}
    (h : IsRankCertificate Y t s P D C p) :
    Fintype.card (kernelSet q Y s) = q ^ (6 - rankSum t s) := by
  obtain ⟨hN, hD, hC⟩ := h
  have card := card_common_kernel (R := ZMod q) (fun j k => (Y j.1 j.2 k : ZMod q))
    (s ×ˢ (univ : Finset (Fin 2))) (rankSum t s) (rankSum_le t s)
    (fun i k => (P i k : ZMod q)) (fun k i => (D k i : ZMod q))
    (fun j i => (C j.1 j.2 i : ZMod q)) _ (two_unit hq p)
    (by
      intro i hi j hj
      rw [mem_product] at hj
      have h0 := congrArg (fun z : ℤ => (z : ZMod q)) (hN i hi j.1 hj.1 j.2)
      simpa only [cast_dot6, Int.cast_zero] using h0)
    (by
      intro i i' hi hi'
      have h0 := congrArg (fun z : ℤ => (z : ZMod q)) (hD i i' hi hi')
      simp only [cast_dot6] at h0
      rw [h0]
      split <;> simp)
    (by
      intro i i' hi hi'
      have h0 := congrArg (fun z : ℤ => (z : ZMod q)) (hC i i' hi hi')
      simp only [Int.cast_sum, Int.cast_add, Int.cast_mul, cast_dot6] at h0
      have rhs : ((if i = i' then 2 ^ p else 0 : ℤ) : ZMod q) =
          if i = i' then (2 : ZMod q) ^ p else 0 := by
        split <;> simp
      rw [rhs] at h0
      rw [sum_product, ← h0]
      refine sum_congr rfl fun x _ => ?_
      rw [Fin.sum_univ_two])
  rw [ZMod.card] at card
  convert card

end B0051
