module

public import B0198.RamifiedCharacters.Algebra.SignedCoboundary
public import B0198.RamifiedCharacters.Arithmetic.QuadraticInertiaFactorization

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField Multiplicative
open scoped Pointwise

set_option linter.tacticAnalysis.introMerge false in
theorem local_comparison : Statements.LocalComparison := by
  intro F L _ _ _ _ _ p P odd prime lies D x y hx mx hy V _ h4 a b c d J K α β
  intro hc hd hJ hK hα hβ agree ax ay
  obtain ⟨sx, ix, cx, jx, tx⟩ := ax
  obtain ⟨sy, iy, cy, jy, ty⟩ := ay
  have zero {U : Type} [AddCommGroup U] (kill : ∀ z : U, z + z + (z + z) = 0)
      (f : D → U) (fx : f x = 0) (fy : f y = 0)
      (hf : ∀ g h, f (g * h) = f g + f h) (g : D) : f g = 0 := by
    let ρ : D →* Multiplicative U :=
      { toFun := fun t => ofAdd (f t)
        map_one' := by
          have h := hf 1 1
          rw [one_mul, left_eq_add] at h
          rw [h]; rfl
        map_mul' := fun t s => congrArg ofAdd (hf t s) }
    have ann (w : Multiplicative U) : w ^ (2 ^ 2 : ℕ) = 1 := by
      rw [show (2 ^ 2 : ℕ) = 2 * 2 from rfl, pow_mul, sq, sq]
      exact congrArg ofAdd (kill w.toAdd)
    have cont := decomposition_automatic_continuity F L p P odd prime lies 2 ann ρ
    obtain ⟨i, j, h⟩ := (decomposition_image F L p P odd prime lies x y hx mx hy
      2 ann ρ cont).2 g
    rw [show ρ x = 1 from congrArg ofAdd fx, show ρ y = 1 from congrArg ofAdd fy,
      one_pow, one_pow, one_mul] at h
    exact congrArg toAdd h
  have same {U : Type} [AddCommGroup U] (kill : ∀ z : U, z + z + (z + z) = 0)
      (f r : D → U) (fx : f x = r x) (fy : f y = r y)
      (hf : ∀ g h, f (g * h) = f g + f h) (hr : ∀ g h, r (g * h) = r g + r h) :
      ∀ g, f g = r g := by
    intro g
    apply sub_eq_zero.mp
    refine zero kill (fun h => f h - r h) (sub_eq_zero.mpr fx) (sub_eq_zero.mpr fy) ?_ g
    intro u v
    rw [hf, hr, add_sub_add_comm]
  have four : ∀ z : R, z + z + (z + z) = 0 := by decide
  have bits (f r : D → Bool) (fx : f x = r x) (fy : f y = r y)
      (hf : ∀ g h, f (g * h) = (f g ^^ f h)) (hr : ∀ g h, r (g * h) = (r g ^^ r h)) :
      ∀ g, f g = r g := by
    let z := fun u => 2 * bit u
    have inj : ∀ u v, z u = z v → u = v := by unfold z; decide
    have add : ∀ u v, z (u ^^ v) = z u + z v := by unfold z; decide
    intro g
    apply inj
    exact same four (fun t => z (f t)) (fun t => z (r t)) (congrArg z fx) (congrArg z fy)
      (fun u v => by rw [hf, add]) (fun u v => by rw [hr, add]) g
  have hs := bits a.s b.s sx sy a.sign_mul b.sign_mul
  have hi (g : D) : a.i g = b.i g := by
    have hu := bits (fun t => (a.i t).u) (fun t => (b.i t).u)
      (congrArg Bits.u ix) (congrArg Bits.u iy)
      (fun u v => congrArg Bits.u (a.bits_mul u v))
      (fun u v => congrArg Bits.u (b.bits_mul u v)) g
    have ha := bits (fun t => (a.i t).a) (fun t => (b.i t).a)
      (congrArg Bits.a ix) (congrArg Bits.a iy)
      (fun u v => congrArg Bits.a (a.bits_mul u v))
      (fun u v => congrArg Bits.a (b.bits_mul u v)) g
    exact congrArg₂ Bits.mk hu ha
  have ht := same four (fun g => 2 * α g) (fun g => 2 * β g) tx ty
    (fun g h => by rw [hα, mul_add]) (fun g h => by rw [hβ, mul_add])
  have signed (f : D → V) (fx : f x = 0) (fy : f y = 0)
      (hf : ∀ g h, f (g * h) = f g + f h ∨ f (g * h) = f g + -f h) :
      ∀ g, f g = 0 := by
    have twice (g : D) : f g + f g = 0 := by
      refine zero h4 (fun t => f t + f t) (by rw [fx, zero_add]) (by rw [fy, zero_add]) ?_ g
      intro u v
      rcases hf u v with e | e
      · rw [e, add_add_add_comm]
      rw [e, add_add_add_comm, ← neg_add, neg_eq_of_add_eq_zero_right (h4 (f v))]
    apply zero h4 f fx fy
    intro u v
    rcases hf u v with e | e
    · exact e
    rw [e, neg_eq_of_add_eq_zero_right (twice v)]
  let E := fun g => c g - d g
  have ex : E x = 0 := sub_eq_zero.mpr cx
  have ey : E y = 0 := sub_eq_zero.mpr cy
  have mul (g h : D) : E (g * h) = E g + a.act g (E h) := by
    unfold E
    rw [hc, hd, add_sub_add_comm, a.act_sub]
    simp only [SignedTranslation.act, hs, hi]
  have f := signed (fun g => (E g).1) (congrArg Prod.fst ex) (congrArg Prod.fst ey)
    (fun g h => by cases e : a.s g <;> simp [mul, SignedTranslation.act, e, translate, sign])
  have l := signed (fun g => (E g).2.1) (by rw [ex]; rfl) (by rw [ey]; rfl)
    (fun g h => by
      cases e : a.s g <;> cases u : (a.i g).u <;>
        simp [mul, SignedTranslation.act, e, u, translate, sign, f])
  have r := signed (fun g => (E g).2.2.1) (by rw [ex]; rfl) (by rw [ey]; rfl)
    (fun g h => by
      cases e : a.s g <;> cases i : (a.i g).a <;>
        simp [mul, SignedTranslation.act, e, i, translate, sign, f])
  have t := signed (fun g => (E g).2.2.2) (by rw [ex]; rfl) (by rw [ey]; rfl)
    (fun g h => by
      cases e : a.s g <;> cases u : (a.i g).u <;> cases i : (a.i g).a <;>
        simp [mul, SignedTranslation.act, e, u, i, translate, sign, f, l, r])
  have eq (g : D) : c g = d g :=
    sub_eq_zero.mp (Prod.ext (f g) (Prod.ext (l g) (Prod.ext (r g) (t g))) : E g = 0)
  refine ⟨fun g => ⟨hs g, hi g, eq g, same h4 J K jx jy hJ hK g, ht g⟩, ?_⟩
  intro q X
  funext g h
  simp only [localCochain, SignedTranslation.diff, SignedTranslation.act, hs, hi, eq]
  rw [cochain_centre q _ _ _ _ _ (ht g)]

end B0198.RamifiedCharacters
