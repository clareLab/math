module

public import B0198.RamifiedCharacters.Algebra.BinaryPrimitive
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

theorem prescribed_primitive : Statements.PrescribedPrimitive := by
  intro G _ _ _ _ _ _ τ φ n it ip fac rel m
  induction m with
  | zero =>
    intro A _ _ ann w _ _ a
    have z (x : A) : x = 0 := by simpa using ann x
    constructor
    · intro _
      rw [z (tameError _ _ _ _), z a, smul_zero, neg_zero]
    · intro _
      exact ⟨fun _ => 0, IsLocallyConstant.const _, (z a).symm, fun g h => by simp [z (w g h)]⟩
  | succ m ih =>
    intro A _ _ ann w cw hw a
    constructor
    · rintro ⟨b, _, rfl, e⟩
      have h := tame_coboundary φ τ (2 * n) rel (fun _ _ => (0 : A)) b
      simp only [zero_add, ← e] at h
      rw [h]
      simp [tameError]
    intro error
    let f : A →+ A := 2 • AddMonoidHom.id A
    let d := f.rangeRestrict
    have kill (x : f.range) : (2 ^ m : ℕ) • x = 0 := by
      obtain ⟨x, y, rfl⟩ := x
      apply Subtype.ext
      change (2 ^ m : ℕ) • (2 • y) = 0
      rw [← mul_smul, ← pow_succ, ann]
    have eq (g h k : G) : d (w g h) + d (w (g * h) k) = d (w h k) + d (w g (h * k)) := by
      rw [← map_add, hw, map_add]
    obtain ⟨b, cb, bt, hb⟩ := (ih kill (fun g h => d (w g h)) (cw.comp d) eq (d a)).mpr
      (by rw [← tameError_map, error, map_neg, map_nsmul])
    choose s hs using (show ∀ x : f.range, ∃ y : A, f y = x.val from fun x => x.prop)
    let c := s ∘ b
    have cc : IsLocallyConstant c := cb.comp s
    have hc (g : G) : f (c g) = (b g).val := hs _
    let r (g h : G) := w g h + ((-c g) + (-c h) - (-c (g * h)))
    have hr (g h : G) : r g h ∈ f.ker := by
      change f (r g h) = 0
      have e : f (w g h) = (b g).val + (b h).val - (b (g * h)).val :=
        congrArg Subtype.val (hb g h)
      simp only [r, map_add, map_sub, map_neg, hc, e]
      abel
    let z (g h : G) : f.ker := ⟨r g h, hr g h⟩
    have cz : IsLocallyConstant (Function.uncurry z) := by
      let l := Function.invFun (fun x : f.ker => x.val)
      have left : Function.LeftInverse l (fun x : f.ker => x.val) :=
        Function.leftInverse_invFun Subtype.val_injective
      have cr : IsLocallyConstant (Function.uncurry r) :=
        cw.comp₂ (((cc.comp_continuous continuous_fst).prodMk
          (cc.comp_continuous continuous_snd)).prodMk
          (cc.comp_continuous continuous_mul)) (fun v p => v + (-p.1.1 + -p.1.2 - -p.2))
      rw [show Function.uncurry z = l ∘ Function.uncurry r from
        funext fun p => (left (z p.1 p.2)).symm]
      exact cr.comp l
    have hz (g h k : G) : z g h + z (g * h) k = z h k + z g (h * k) := by
      apply Subtype.ext
      change r g h + r (g * h) k = r h k + r g (h * k)
      unfold r
      rw [add_add_add_comm, hw, mul_assoc]
      abel
    have two (x : f.ker) : 2 • x = 0 := Subtype.ext (show f x.val = 0 from x.prop)
    let t : f.ker := ⟨a - c τ, by
      change f (a - c τ) = 0
      rw [map_sub, hc, bt]
      exact sub_self _⟩
    have zero : tameError φ τ (2 * n) z = 0 := by
      apply Subtype.ext
      change f.ker.subtype (tameError φ τ (2 * n) z) = 0
      rw [tameError_map]
      change tameError φ τ (2 * n) r = 0
      have kt := congrArg Subtype.val (two t)
      change 2 • (a - c τ) = 0 at kt
      have e : (2 * n) • a - (2 * n) • c τ = 0 := by
        rw [← smul_sub, Nat.mul_comm, mul_smul, kt, smul_zero]
      rw [show tameError φ τ (2 * n) r = _ from
        tame_coboundary φ τ (2 * n) rel w (fun g => -c g), error, smul_neg,
        sub_eq_zero.mp e, sub_self]
    obtain ⟨u, cu, ut, hu⟩ := binary_primitive two τ φ n it ip fac rel z cz hz zero t
    refine ⟨fun g => c g + (u g).val, cc.comp₂ cu (fun x y => x + y.val), ?_, fun g h => ?_⟩
    · change c τ + (u τ).val = a
      rw [ut]
      change c τ + (a - c τ) = a
      abel
    · have e : r g h = (u g).val + (u h).val - (u (g * h)).val :=
        congrArg Subtype.val (hu g h)
      unfold r at e
      rw [eq_sub_iff_add_eq.mpr e]
      dsimp only
      abel

end B0198.RamifiedCharacters
