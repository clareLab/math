module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Group.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.Order.Int.LeastGreatest

@[expose] public section

namespace B0192

universe u

variable {G : Type u} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

namespace BiOrder

theorem mabs_mul_bound {x y b : G} {m n : ℕ} (hx : |x|ₘ ≤ b ^ m) (hy : |y|ₘ ≤ b ^ n) :
    |x * y|ₘ ≤ b ^ (m + n) := by
  obtain ⟨hx, hx'⟩ := mabs_le'.mp hx
  obtain ⟨hy, hy'⟩ := mabs_le'.mp hy
  rw [mabs_le', mul_inv_rev]
  exact ⟨by rw [pow_add]; exact mul_le_mul' hx hy,
    by rw [Nat.add_comm, pow_add]; exact mul_le_mul' hy' hx'⟩

def boundedPowers (G : Type u) [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G] :
    Subgroup G where
  carrier := {x | ∃ b : G, ∀ n : ℕ, |x|ₘ ^ n ≤ b}
  one_mem' := ⟨1, fun _ => by simp⟩
  inv_mem' := by
    rintro x ⟨b, hb⟩
    exact ⟨b, fun n => by rw [mabs_inv]; exact hb n⟩
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    have h : |x * y|ₘ ≤ (max |x|ₘ |y|ₘ) ^ (1 + 1 : ℕ) :=
      mabs_mul_bound (by rw [pow_one]; exact le_max_left _ _)
        (by rw [pow_one]; exact le_max_right _ _)
    rcases le_total |x|ₘ |y|ₘ with he | he
    · rw [max_eq_right he] at h
      exact ⟨b, fun n => (pow_le_pow_left' h n).trans (by rw [← pow_mul]; exact hb _)⟩
    rw [max_eq_left he] at h
    exact ⟨a, fun n => (pow_le_pow_left' h n).trans (by rw [← pow_mul]; exact ha _)⟩

instance : (boundedPowers G).Normal where
  conj_mem := by
    rintro x ⟨b, hb⟩ g
    have h : |g * x * g⁻¹|ₘ ≤ g * |x|ₘ * g⁻¹ := by
      rw [mabs_le', conj_inv]
      exact ⟨mul_le_mul_left (mul_le_mul_right (le_mabs_self _) _) _,
        mul_le_mul_left (mul_le_mul_right (inv_le_mabs _) _) _⟩
    refine ⟨g * b * g⁻¹, fun n => (pow_le_pow_left' h n).trans ?_⟩
    rw [conj_pow]
    exact mul_le_mul_left (mul_le_mul_right (hb n) _) _

theorem exists_cofinal [IsMulFG G] [Nontrivial G] :
    ∃ b : G, 1 < b ∧ ∀ x : G, ∃ n : ℕ, x < b ^ n := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  obtain ⟨S, hs⟩ := Group.isMulFG_iff.mp (inferInstance : IsMulFG G)
  obtain ⟨g, _, hg⟩ := (insert a S).exists_max_image (fun x => |x|ₘ)
    ⟨a, Finset.mem_insert_self _ _⟩
  let b := |g|ₘ
  have hb : 1 < b := (one_lt_mabs.mpr ha).trans_le (hg a (Finset.mem_insert_self _ _))
  have he (x : G) : ∃ n : ℕ, |x|ₘ ≤ b ^ n := by
    have h : x ∈ Subgroup.closure (S : Set G) := hs.symm ▸ Subgroup.mem_top x
    induction h using Subgroup.closure_induction with
    | mem x hx => exact ⟨1, by rw [pow_one]; exact hg x (Finset.mem_insert_of_mem hx)⟩
    | one => exact ⟨0, by simp⟩
    | mul x y _ _ ih jh =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨n, hn⟩ := jh
      exact ⟨m + n, mabs_mul_bound hm hn⟩
    | inv x _ ih => rwa [mabs_inv]
  refine ⟨b, hb, fun x => ?_⟩
  obtain ⟨n, hn⟩ := he x
  refine ⟨n + 1, (le_mabs_self x).trans_lt (hn.trans_lt ?_)⟩
  rw [pow_succ]
  exact lt_mul_of_one_lt_right' _ hb

theorem infinite_quotient [IsMulFG G] [Nontrivial G] : Infinite (G ⧸ boundedPowers G) := by
  obtain ⟨b, hb, he⟩ := exists_cofinal (G := G)
  refine ⟨fun hf => ?_⟩
  have hi : (boundedPowers G).FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hf
  obtain ⟨n, hn, _, a, ha⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi.index_ne_zero b
  obtain ⟨m, hm⟩ := he a
  have hk := ha m
  rw [mabs_of_one_le (Left.one_le_pow_of_le hb.le n), ← pow_mul] at hk
  exact hm.not_ge ((pow_le_pow_right' hb.le (Nat.le_mul_of_pos_left m hn)).trans hk)

theorem floor {b : G} (hb : 1 < b) (hu : b ∉ boundedPowers G) (x : G) :
    ∃ n : ℤ, b ^ n ≤ x ∧ x < b ^ (n + 1) := by
  have he (y : G) : ∃ n : ℕ, y < b ^ n := by
    by_contra! h
    exact hu ⟨y, fun n => by rw [mabs_of_one_lt hb]; exact h n⟩
  have hmono : StrictMono (fun n : ℤ => b ^ n) := by
    apply strictMono_int_of_lt_succ
    intro n
    rw [zpow_add_one]
    exact lt_mul_of_one_lt_right' _ hb
  obtain ⟨m, hm⟩ := he x⁻¹
  obtain ⟨n, hn⟩ := he x
  let S := {k : ℤ | b ^ k ≤ x}
  have hl : S.Nonempty := ⟨-(m : ℤ), by
    change b ^ (-(m : ℤ)) ≤ x
    rw [zpow_neg, zpow_natCast]
    simpa using inv_le_inv_iff.mpr hm.le⟩
  have hh : ∀ i ∈ S, i ≤ (n : ℤ) := by
    intro i hi
    apply hmono.le_iff_le.mp
    rw [zpow_natCast]
    exact le_trans hi hn.le
  obtain ⟨i, hi, hmax⟩ := Int.exists_greatest_of_bdd ⟨n, hh⟩ hl
  exact ⟨i, hi, lt_of_not_ge (fun h => (lt_add_one i).not_ge (hmax _ h))⟩

end BiOrder

end B0192
