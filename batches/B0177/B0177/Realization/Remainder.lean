module

public import B0177.Realization.Convex

@[expose] public noncomputable section

namespace B0177

open PPFormula Filter Topology

universe u

namespace SylvesterRank

variable {R : Type u} [Ring R] (r : SylvesterRank R)

theorem isRegularMultiple_prime_sum (k : ℕ) :
    IsRegularMultiple (R := R)
      (∑ i ∈ Finset.range k, (kerSmul (Nat.nth Nat.Prime i)).dim r)
      (fun A => ∑ i ∈ Finset.range k, r.restrictedRank (kerSmul (Nat.nth Nat.Prime i)) A) := by
  induction k with
  | zero =>
    simp only [Finset.sum_range_zero]
    exact ⟨le_rfl, r, fun hp => (lt_irrefl _ hp).elim, fun _ => (zero_mul _).symm⟩
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (r.isRegularMultiple_kerSmul (Nat.prime_nth_prime k))

def remainderWeight (k : ℕ) := (rangeSmul (primeProduct k)).dim r

theorem remainderWeight_nonneg (k : ℕ) : 0 ≤ r.remainderWeight k := dim_nonneg _ _

theorem remainderWeight_le_one (k : ℕ) : r.remainderWeight k ≤ 1 := by
  rw [remainderWeight, dim_rangeSmul]
  exact r.rankOf_le_one _

theorem remainder_eq (k : ℕ) :
    ∃ s : SylvesterRank R,
      (∀ {m n} (A : RM R m n), r.restrictedRank (rangeSmul (primeProduct k)) A =
        r.remainderWeight k * s.rank A) ∧
      (0 < r.remainderWeight k → ∀ p : ℕ, p ∣ primeProduct k →
        r.rankOf ((p : R) ^ 2) = r.rankOf (p : R) → s.rankOf (p : R) = 1) := by
  let L : PPFormula R Unit := rangeSmul (primeProduct k)
  rcases (dim_nonneg r L).eq_or_lt with h | h
  · refine ⟨r, fun A => ?_, fun hp => (hp.ne h).elim⟩
    change r.restrictedRank L A = L.dim r * _
    have ht := r.restrictedRank_le_cols L A
    rw [← h, mul_zero] at ht
    rw [← h, zero_mul]
    exact le_antisymm ht (r.restrictedRank_nonneg _ _)
  let s := r.restriction L (rangeSmul_sMulClosed _) h
  refine ⟨s, fun A => mul_div_cancel₀ _ h.ne' |>.symm, fun _ p hd hp => ?_⟩
  let P := (Matrix.of fun _ _ => (p : R) : RM R 1 1)
  have he := dim_eq_kernel_add_map r P (L.pow (Fin 1))
  have hi : L.Implies (rangeSmul p) := by
    obtain ⟨a, ha⟩ := hd
    unfold L
    rw [ha]
    exact rangeSmul_mul_implies' _ _
  have hk : (PPFormula.graph P (L.pow (Fin 1))).zeroFiber.Implies
      (((kerSmul p).inf (rangeSmul p)).pow (Fin 1)) := by
    intro X _ _ x hx
    unfold P at hx
    rw [mem_kernel_sol, mem_pow_sol, smulVec_fin_one] at hx
    refine (mem_pow_sol _ x).2 fun i => (mem_inf_sol _ _ _).2
      ⟨(mem_kerSmul_sol p _).2 ?_, hi X (hx.1 i)⟩
    exact congrFun hx.2 i
  have hh := dim_le_of_implies r hk
  rw [dim_pow, dim_kerSmul_inf_rangeSmul_eq_zero r hp, mul_zero] at hh
  rw [dim_pow, Nat.cast_one, one_mul, le_antisymm hh (dim_nonneg _ _), zero_add] at he
  change (PPFormula.map P (L.pow (Fin 1))).dim r / L.dim r = 1
  exact (div_eq_one_iff_eq h.ne').2 he.symm

theorem exists_regular_sum (h : ∀ p : ℕ, p.Prime → r.rankOf ((p : R) ^ 2) = r.rankOf (p : R))
    (k : ℕ) (s : SylvesterRank R) (hs : 0 < r.remainderWeight k → s.IsRegular) :
    ∃ t : SylvesterRank R, t.IsRegular ∧ ∀ {m n} (A : RM R m n),
      t.rank A = r.rank A - r.restrictedRank (rangeSmul (primeProduct k)) A +
        r.remainderWeight k * s.rank A := by
  have e := rank_eq_sum_restrictedRank r h k (1 : RM R 1 1)
  simp only [rank_one, restrictedRank_one] at e
  have hw : IsRegularMultiple (R := R) (r.remainderWeight k)
      (fun A => r.remainderWeight k * s.rank A) :=
    ⟨r.remainderWeight_nonneg k, s, hs, fun _ => rfl⟩
  obtain ⟨_, t, ht, he⟩ := (r.isRegularMultiple_prime_sum k).add hw
  change 1 = _ + r.remainderWeight k at e
  rw [← e] at ht he
  refine ⟨t, ht one_pos, fun A => ?_⟩
  have ha := he A
  rw [one_mul] at ha
  rw [rank_eq_sum_restrictedRank r h k A, add_sub_cancel_right]
  exact ha.symm

end SylvesterRank

end B0177
