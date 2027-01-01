module

public import B0198.RamifiedCharacters.Algebra.PrescribedPrimitive
public import B0198.RamifiedCharacters.Algebra.TameInflation
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

theorem odd_smul_injective {A : Type} [AddCommGroup A] (m : ℕ)
    (ann : ∀ x : A, (2 ^ m : ℕ) • x = 0) (r : ℕ) (odd : Odd r) :
    Function.Injective (fun a : A => r • a) := by
  have zero (k : ℕ) (x : A) (hx : (2 ^ k : ℕ) • x = 0) (hr : r • x = 0) : x = 0 := by
    induction k generalizing x with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ, mul_smul] at hx
      have h := ih (2 • x) hx (by rw [smul_comm, hr, smul_zero])
      obtain ⟨j, rfl⟩ := odd
      rw [add_smul, one_smul, Nat.mul_comm, mul_smul, h, smul_zero, zero_add] at hr
      exact hr
  intro x y e
  apply sub_eq_zero.mp
  exact zero m (x - y) (ann _) (by rw [smul_sub]; exact sub_eq_zero.mpr e)

theorem quadratic_cup_inflation : Statements.QuadraticCupInflation := by
  intro G H _ _ _ _ _ _ _ _ _ _ _ _ π cp sp odd τ φ n it ip fac rel
  obtain ⟨u, v, cu, cv, hu, hv, ut, up, vt, vp, rep⟩ :=
    tame_representatives τ φ n it ip fac rel
  refine ⟨u, v, cu, cv, hu, hv, ut, up, vt, vp, ?_⟩
  intro m A _ _ ann a ha t
  let f : A →+ A := 2 • AddMonoidHom.id A
  have two (x : f.ker) : 2 • x = 0 := Subtype.ext (show f x.val = 0 from x.prop)
  let a' : f.ker := ⟨a, ha⟩
  let t' := fun g h => if u g * v h = 1 then a' else 0
  obtain ⟨_, ht', et', _⟩ := rep two a'
  have eq (g h : H) : f.ker.subtype (t' g h) = t g h := by
    unfold t' t
    split <;> rfl
  have ct : IsLocallyConstant (Function.uncurry t) :=
    ((cu.comp_continuous (continuous_fst (Y := H))).prodMk
      (cv.comp_continuous (continuous_snd (X := H)))).comp
        (fun p => if p.1 * p.2 = 1 then a else 0)
  have ht (g h k : H) : t g h + t (g * h) k = t h k + t g (h * k) := by
    simp only [← eq, ← map_add]
    exact congrArg f.ker.subtype (ht' g h k)
  have et : tameError φ τ (2 * n) t = a := by
    have e : f.ker.subtype (tameError φ τ (2 * n) t') = a := congrArg Subtype.val et'
    rw [tameError_map] at e
    simpa only [eq] using e
  refine ⟨ct, ht, ?_⟩
  intro w cw hw
  let d (g h : H) := w g h - t g h
  have cd : IsLocallyConstant (Function.uncurry d) := cw.comp₂ ct (· - ·)
  have hd (g h k : H) : d g h + d (g * h) k = d h k + d g (h * k) := by
    unfold d
    rw [sub_add_sub_comm, hw, ht]
    abel
  have ed : tameError φ τ (2 * n) d = tameError φ τ (2 * n) w - a := by
    rw [← et]
    unfold tameError d
    rw [Finset.sum_sub_distrib]
    abel
  let _ := trivialAction H A
  refine (inflation_injective π cp sp odd (odd_smul_injective m ann) d).trans ?_
  have test := prescribed_primitive τ φ n it ip fac rel m ann d cd hd
  constructor
  · rintro ⟨b, cb, hb⟩
    have e := (test (b τ)).mp ⟨b, cb, rfl, hb⟩
    rw [ed] at e
    refine ⟨-b τ, ?_⟩
    rw [smul_neg, add_comm, ← e, sub_add_cancel]
  · rintro ⟨x, hx⟩
    obtain ⟨b, cb, _, hb⟩ := (test (-x)).mpr (by rw [ed, hx, smul_neg, neg_neg]; abel)
    exact ⟨b, cb, hb⟩

end B0198.RamifiedCharacters
