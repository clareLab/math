module

public import B0198.Moment.Local.CubeGroupRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters

variable {D : Datum} {T : Set (Space D.n)} {k : ℕ}

def prefixSign (ε : Fin k → Bool) (e : Fin k → ZMod 2) : ℤ :=
  ∏ i, zmodSign (if ε i then e i else 0)

theorem prefixSign_add (ε : Fin k → Bool) (e e' : Fin k → ZMod 2) :
    prefixSign ε (e + e') = prefixSign ε e * prefixSign ε e' := by
  unfold prefixSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zmodSign_add]
  congr 1
  cases ε i <;> simp

theorem fun_add_self (e : Fin k → ZMod 2) : e + e = 0 :=
  funext fun i => zmod_two_add_self (e i)

theorem eq_of_add_eq_zero {e b : Fin k → ZMod 2} (h : e + b = 0) : b = e := by
  have : b = e + (e + b) := by rw [← add_assoc, fun_add_self, zero_add]
  rw [this, h, add_zero]

theorem prefixSign_zero (ε : Fin k → Bool) : prefixSign ε 0 = 1 := by
  simp [prefixSign, zmodSign]

theorem prefixSign_mul_self (ε : Fin k → Bool) (e : Fin k → ZMod 2) :
    prefixSign ε e * prefixSign ε e = 1 := by
  rw [← prefixSign_add, fun_add_self, prefixSign_zero]

theorem prefixSign_eq (ε : Fin k → Bool) (e : Fin k → ZMod 2) :
    prefixSign ε e = zmodSign (∑ i, if ε i then e i else 0) :=
  (zmodSign_sum _ _).symm

theorem prefixSign_cases (ε : Fin k → Bool) (e : Fin k → ZMod 2) :
    prefixSign ε e = 1 ∨ prefixSign ε e = -1 := by
  rw [prefixSign_eq]
  exact zmodSign_cases _

theorem cornerSign_split (ε : Corner k) (e : CubeGroup k) :
    cornerSign ε e = prefixSign ε.1 e.1 * zmodSign (if ε.2.1 then e.2.1 else 0) *
      zmodSign (if ε.2.2 then e.2.2 else 0) := by
  rw [cornerSign_eq, prefixSign_eq]
  unfold cornerSum
  rw [zmodSign_add, zmodSign_add]

theorem sum_bool_prod (a : Fin k → Bool → ℤ) :
    ∑ δ : Fin k → Bool, ∏ i, a i (δ i) = ∏ i, (a i true + a i false) := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_congr rfl fun i _ => Fintype.sum_bool _

theorem prefixSign_sum (e : Fin k → ZMod 2) :
    ∑ ε, prefixSign ε e = if e = 0 then 2 ^ k else 0 := by
  unfold prefixSign
  rw [sum_bool_prod (fun i b => zmodSign (if b then e i else 0))]
  change ∏ i, (zmodSign (e i) + zmodSign 0) = _
  split_ifs with he
  · subst he
    simp [zmodSign]
  · obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra h
      exact he (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [zmodSign, hi]

noncomputable def latticeCorner (ε : Fin k → Bool) (t : (Fin k → ZMod 2) → Lat D T) :
    Lat D T :=
  ∑ e, prefixSign ε e • t e

theorem latticeCorner_add (ε : Fin k → Bool) (t t' : (Fin k → ZMod 2) → Lat D T) :
    latticeCorner ε (t + t') = latticeCorner ε t + latticeCorner ε t' := by
  simp only [latticeCorner, Pi.add_apply, zsmul_add, Finset.sum_add_distrib]

theorem latticeCorner_neg (ε : Fin k → Bool) (t : (Fin k → ZMod 2) → Lat D T) :
    latticeCorner ε (-t) = -latticeCorner ε t := by
  simp only [latticeCorner, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

theorem fourier_inversion (t : (Fin k → ZMod 2) → Lat D T) (e : Fin k → ZMod 2) :
    ∑ ε, prefixSign ε e • latticeCorner ε t = (2 ^ k : ℤ) • t e := by
  unfold latticeCorner
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← prefixSign_add, ← Finset.sum_smul, prefixSign_sum]
  rw [Finset.sum_eq_single e]
  · simp [fun_add_self]
  · intro b _ hb
    simp only [show ¬ (e + b = 0) from fun h => hb (eq_of_add_eq_zero h), ↓reduceIte, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ e) h

theorem space_nsmul_cancel {r : ℕ} {v w : Space D.n} (h : (2 ^ r : ℕ) • v = (2 ^ r : ℕ) • w) :
    v = w := by
  funext i
  have := congrFun h i
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  exact mul_left_cancel₀ (pow_ne_zero r two_ne_zero) this

theorem scaled_of_nsmul {m r : ℕ} {y : Space D.n} (h : (2 ^ m : ℕ) • y ∈ scaled D T (m + r)) :
    y ∈ scaled D T r := by
  obtain ⟨z, hz, e⟩ := AddSubgroup.mem_map.mp h
  refine AddSubgroup.mem_map.mpr ⟨z, hz, ?_⟩
  change (2 ^ r : ℕ) • z = y
  apply space_nsmul_cancel (r := m)
  change (2 ^ (m + r) : ℕ) • z = (2 ^ m : ℕ) • y at e
  rw [smul_smul, ← pow_add, e]

theorem scaled_zsmul {r : ℕ} (z : ℤ) {y : Space D.n} (h : y ∈ scaled D T r) :
    z • y ∈ scaled D T r :=
  AddSubgroup.zsmul_mem _ h z

theorem scaled_succ_of_two {r : ℕ} {y : Space D.n} (h : y ∈ scaled D T r) :
    (2 : ℤ) • y ∈ scaled D T (r + 1) := by
  obtain ⟨z, hz, rfl⟩ := AddSubgroup.mem_map.mp h
  refine AddSubgroup.mem_map.mpr ⟨z, hz, ?_⟩
  change (2 ^ (r + 1) : ℕ) • z = (2 : ℤ) • ((2 ^ r : ℕ) • z)
  rw [pow_succ, mul_comm, ← smul_smul, ← natCast_zsmul]
  rfl

theorem latticeCorner_coe (ε : Fin k → Bool) (t : (Fin k → ZMod 2) → Lat D T) :
    (latticeCorner ε t : Space D.n) = ∑ e, prefixSign ε e • (t e : Space D.n) := by
  simp only [latticeCorner, AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_zsmul]

theorem fourier_inversion_coe (t : (Fin k → ZMod 2) → Lat D T) (e : Fin k → ZMod 2) :
    ∑ ε, prefixSign ε e • (latticeCorner ε t : Space D.n) = (2 ^ k : ℕ) • (t e : Space D.n) := by
  have h := congrArg (fun x : Lat D T => (x : Space D.n)) (fourier_inversion t e)
  simp only [AddSubmonoidClass.coe_finsetSum, AddSubgroup.coe_zsmul] at h
  rw [h, ← natCast_zsmul]
  norm_num

theorem even_of_corners {r : ℕ} (t : (Fin k → ZMod 2) → Lat D T)
    (h : ∀ ε, (latticeCorner ε t : Space D.n) ∈ scaled D T (k + r)) (e : Fin k → ZMod 2) :
    (t e : Space D.n) ∈ scaled D T r := by
  apply scaled_of_nsmul (m := k)
  rw [← fourier_inversion_coe]
  exact AddSubgroup.sum_mem _ fun ε _ => scaled_zsmul _ (h ε)

theorem parity_of_corners (t : (Fin k → ZMod 2) → Lat D T)
    (h : ∀ ε, (latticeCorner ε t : Space D.n) ∈ scaled D T k) (e : Fin k → ZMod 2) :
    (t e : Space D.n) - (t 0 : Space D.n) ∈ scaled D T 1 := by
  apply scaled_of_nsmul (m := k)
  rw [smul_sub, ← fourier_inversion_coe, ← fourier_inversion_coe, ← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun ε _ => ?_
  rw [← sub_smul, prefixSign_zero]
  rcases prefixSign_cases ε e with h1 | h1
  · rw [h1, sub_self, zero_smul]
    exact zero_mem _
  · rw [h1, show (-1 - 1 : ℤ) = -1 * 2 by norm_num, mul_smul]
    exact scaled_zsmul _ (scaled_succ_of_two (h ε))

def highSubgroup (D : Datum) (T : Set (Space D.n)) (k : ℕ) : AddSubgroup (LevelModule D T k) where
  carrier := {s | ∃ t : (Fin k → ZMod 2) → Lat D T, (∀ e, s e = toResidue D T 2 (t e)) ∧
    ∀ ε, (latticeCorner ε t : Space D.n) ∈ scaled D T (k - 1)}
  zero_mem' := ⟨0, fun e => rfl, fun ε => by
    rw [show latticeCorner ε (0 : (Fin k → ZMod 2) → Lat D T) = 0 by simp [latticeCorner]]
    exact zero_mem _⟩
  add_mem' := by
    rintro s s' ⟨t, ht, hc⟩ ⟨t', ht', hc'⟩
    refine ⟨t + t', fun e => ?_, fun ε => ?_⟩
    · rw [Pi.add_apply, ht, ht', Pi.add_apply]
      rfl
    · rw [latticeCorner_add, AddSubgroup.coe_add]
      exact add_mem (hc ε) (hc' ε)
  neg_mem' := by
    rintro s ⟨t, ht, hc⟩
    refine ⟨-t, fun e => ?_, fun ε => ?_⟩
    · rw [Pi.neg_apply, ht, Pi.neg_apply]
      rfl
    · rw [latticeCorner_neg, AddSubgroup.coe_neg]
      exact neg_mem (hc ε)

end B0198.Moment.Local
