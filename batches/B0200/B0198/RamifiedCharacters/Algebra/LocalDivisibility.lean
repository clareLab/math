module

public import B0198.RamifiedCharacters.Algebra.InertiaProduct
public import B0198.RamifiedCharacters.Algebra.LocalCocycle
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

open Multiplicative

variable {V : Type} [AddCommGroup V] {k : ℕ}

theorem inertia_product_induction (P : InertiaProduct k → Prop) (hx : P (inertiaBasis k))
    (hy : P (frobeniusBasis k)) (hm : ∀ g h, P g → P h → P (g * h)) :
    ∀ g, P g := by
  have he : P 1 := by
    rw [← inertia_basis_sq k, sq]
    exact hm _ _ hx hx
  have hp (g) (hg : P g) (n : ℕ) : P (g ^ n) := by
    induction n with
    | zero => rwa [pow_zero]
    | succ n ih => rw [pow_succ]; exact hm _ _ ih hg
  rintro ⟨a, b⟩
  have h := hm _ _ (hp _ hx a.toAdd.val) (hp _ hy b.toAdd.val)
  rwa [inertia_product_pow, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    ofAdd_toAdd, ofAdd_toAdd] at h

theorem isotropic_multiples (q : Refinement V) (x : V) (hx : q.Q x = 0) :
    Isotropic q (AddSubgroup.zmultiples x) := by
  have h (n : ℕ) : q.Q (n • x) = 0 ∧ q.B (n • x) x = 0 := by
    induction n with
    | zero => simp [q.quadratic_zero, q.zero_left]
    | succ n ih =>
      rw [succ_nsmul, q.polar, q.add, ih.1, ih.2, q.diagonal, hx]
      simp
  intro y hy
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  cases n with
  | ofNat m => simpa using (h m).1
  | negSucc m =>
    rw [show Int.negSucc m = -((↑(m + 1 : ℕ)) : ℤ) by omega, neg_smul, q.quadratic_neg]
    rw [natCast_zsmul]
    exact (h (m + 1)).1

theorem LocalValues.cyclic (v : LocalValues k V) :
    ∀ g, v.J g ∈ AddSubgroup.zmultiples (v.J (frobeniusBasis k)) := by
  apply inertia_product_induction
  · rw [v.unramified]; exact AddSubgroup.zero_mem _
  · exact AddSubgroup.mem_zmultiples _
  intro g h hg hh
  rw [v.additive]
  exact AddSubgroup.add_mem _ hg hh

theorem act_fst {G : Type} [Group G] (a : SignedTranslation G) (g : G)
    (x : Coefficients V) : (a.act g x).1 = sign (a.s g) x.1 := by
  unfold SignedTranslation.act
  cases a.s g <;> rfl

theorem LocalValues.even_fst (v : LocalValues k V) {b lam t : Bool} {p m l : V}
    (hv : v.Prescribed b lam t p m l) :
    ∀ g, ∃ w, (v.c g).1 = w + w := by
  obtain ⟨_, _, _, _, hx, hy, _⟩ := hv
  apply inertia_product_induction
  · rw [hx]
    cases b <;> cases lam <;> simp [interchange, sign]
    all_goals first | exact ⟨p, rfl⟩ | exact ⟨0, by simp⟩
  · rw [hy]
    cases b <;> cases lam <;> simp [interchange, sign]
    all_goals first | exact ⟨m, rfl⟩ | exact ⟨0, by simp⟩
  rintro g h ⟨u, hu⟩ ⟨w, hw⟩
  refine ⟨u + sign (v.a.s g) w, ?_⟩
  rw [v.crossed, Prod.fst_add, act_fst, hu, hw, sign_sum]
  abel

theorem double_centre (q : Refinement V) (i : Bits) (x y : Coefficients V) (α β : R)
    (hx : ∃ w, x.1 = w + w) : 2 * centre q i x y α β = 2 * (α + β) := by
  obtain ⟨w, hw⟩ := hx
  rw [centre, hw, q.add, q.add, q.polar, q.diagonal]
  grind

end B0198.RamifiedCharacters
