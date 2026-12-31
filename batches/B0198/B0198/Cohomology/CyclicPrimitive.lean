module

public import B0198.Cohomology.Defs
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Tactic.Abel

@[expose] public section

namespace B0198.Cohomology

variable {G A : Type} [Group G] [TopologicalSpace G] [AddCommGroup A]
  {c : G → G → A}

theorem CentralCocycle.one_left (hc : CentralCocycle c) (x : G) : c 1 x = c 1 1 := by
  simpa only [one_mul, add_left_inj] using (hc.2 1 1 x).symm

theorem CentralCocycle.one_right (hc : CentralCocycle c) (x : G) : c x 1 = c 1 1 := by
  simpa only [mul_one, add_left_inj] using hc.2 x 1 1

def cyclicPrimitive (c : G → G → A) (x : G) : ℕ → A
  | 0 => c 1 1
  | n + 1 => cyclicPrimitive c x n - c (x ^ n) x

theorem cyclicPrimitive_add (hc : CentralCocycle c) (x : G) (a b : ℕ) :
    cyclicPrimitive c x (a + b) =
      cyclicPrimitive c x a + cyclicPrimitive c x b - c (x ^ a) (x ^ b) := by
  induction b with
  | zero => simp [cyclicPrimitive, hc.one_right]
  | succ b ih =>
    rw [← Nat.add_assoc, cyclicPrimitive, ih, cyclicPrimitive, pow_add, pow_succ]
    have e := hc.2 (x ^ a) (x ^ b) x
    grind

omit [TopologicalSpace G] in
theorem cyclicPrimitive_mod (h2 : ∀ a : A, a + a = 0) (x : G) {m : ℕ} (hm : 0 < m)
    (period : ∀ g, c (g * x ^ m) x = c g x) (a : ℕ) :
    cyclicPrimitive c x (a % (2 * m)) = cyclicPrimitive c x a := by
  have shift (n : ℕ) : cyclicPrimitive c x (n + m) =
      cyclicPrimitive c x n + (cyclicPrimitive c x m - c 1 1) := by
    induction n with
    | zero => simp [cyclicPrimitive]
    | succ n ih =>
      rw [Nat.succ_add, cyclicPrimitive, ih, pow_add, period, cyclicPrimitive]
      abel
  have twice (n : ℕ) : cyclicPrimitive c x (n + 2 * m) = cyclicPrimitive c x n := by
    rw [two_mul, ← add_assoc, shift, shift, add_assoc, h2, add_zero]
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases h : a < 2 * m
    · rw [Nat.mod_eq_of_lt h]
    rw [Nat.mod_eq_sub_mod (by omega), ih (a - 2 * m) (by omega),
      ← twice (a - 2 * m), Nat.sub_add_cancel (by omega)]

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem CentralCocycle.period (hc : CentralCocycle c) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ g h u, u ∈ U → c (g * u) h = c g h := by
  let d (p : (G × G) × G) := c (p.1.1 * p.2) p.1.2 - c p.1.1 p.1.2
  have hd : IsLocallyConstant d := by
    have e : Continuous (fun p : (G × G) × G => (p.1.1 * p.2, p.1.2)) := by fun_prop
    exact (hc.1.comp_continuous e).sub (hc.1.comp_continuous continuous_fst)
  have ht : Set.univ ×ˢ ({1} : Set G) ⊆ {p | d p = 0} := by
    rintro ⟨p, u⟩ ⟨_, hu⟩
    change u = 1 at hu
    simp [d, hu]
  obtain ⟨_, V, _, ov, hu, hv, he⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hd.isOpen_fiber 0) ht
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ov
    (hv (Set.mem_singleton _))
  exact ⟨U.toSubgroup, U.isOpen, fun g h u e =>
    sub_eq_zero.mp (he (a := ((g, h), u)) ⟨hu trivial, hU e⟩)⟩

end B0198.Cohomology
