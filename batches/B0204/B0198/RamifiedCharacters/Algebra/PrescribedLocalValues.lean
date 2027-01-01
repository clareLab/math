module

public import B0198.RamifiedCharacters.Algebra.LocalCrossedValues

public section

namespace B0198.RamifiedCharacters

theorem prescribed_local_values : Statements.PrescribedLocalValues := by
  intro k hk V _ h4 b lam t p m l n δ α hd x y data
  obtain ⟨a, sx, sy, ix, iy⟩ := prescribed_translation (by omega : 0 < k) b lam t
  obtain ⟨c, hc, cx, cy⟩ := local_crossed_values hk h4 a b lam t sx sy ix iy p m l
  obtain ⟨J, jx, jy, hj⟩ := prescribed_additive hk h4 n
  obtain ⟨r, rx, ry, hr⟩ := prescribed_additive hk (by decide : ∀ z : R, z + z + (z + z) = 0) α
  obtain ⟨f, fx, fy, hf⟩ := prescribed_binary_values (by omega : 0 < k) true false
  let u := fun g => bit (f g) * δ + r g
  have ux : u x = δ := by simp [u, x, fx, rx, bit]
  have uy : u y = α := by simp [u, y, fy, ry, bit]
  have hu (g h) : 2 * u (g * h) = 2 * (u g + u h) := by
    unfold u
    rw [hr, hf]
    cases f g <;> cases f h <;> simp [bit] <;> grind
  let v : LocalValues k V := ⟨a, c, J, u, hc, hj, jx, hu⟩
  have hv : data v := by
    refine ⟨⟨sx, sy, ix, iy, cx, cy, ?_⟩, jy, congrArg (2 * ·) ux, congrArg (2 * ·) uy⟩
    intro e
    exact (congrArg (2 * ·) ux).trans (hd e)
  refine ⟨v, hv, ?_⟩
  intro w hw
  obtain ⟨⟨ws, wt, wi, wj, wc, wd, _⟩, wn, wx, wy⟩ := hw
  have same : ∀ g, w.a.s g = v.a.s g ∧ w.a.i g = v.a.i g ∧ w.c g = v.c g ∧
      w.J g = v.J g ∧ 2 * w.α g = 2 * v.α g := by
    apply inertia_product_induction
    · exact ⟨ws.trans sx.symm, wi.trans ix.symm, wc.trans cx.symm,
        w.unramified.trans jx.symm, wx.trans hv.2.2.1.symm⟩
    · exact ⟨wt.trans sy.symm, wj.trans iy.symm, wd.trans cy.symm,
        wn.trans jy.symm, wy.trans hv.2.2.2.symm⟩
    rintro g h ⟨gs, gi, gc, gj, gu⟩ ⟨hs, hi, hh, hj', hu'⟩
    simp only [w.a.sign_mul, v.a.sign_mul, w.a.bits_mul, v.a.bits_mul, w.crossed, v.crossed,
      w.additive, v.additive, w.central_add, v.central_add, SignedTranslation.act,
      gs, gi, gc, gj, hs, hi, hh, hj', mul_add, gu, hu', and_self]
  refine ⟨same, ?_⟩
  intro q
  funext g h
  obtain ⟨gs, gi, gc, gj, gu⟩ := same g
  obtain ⟨_, hi, hh, hj', _⟩ := same h
  simp only [LocalValues.value, localCochain, LocalValues.lift, SignedTranslation.diff,
    SignedTranslation.act, gs, gi, gc, gj, hi, hh, hj', (same (g * h)).2.2.1,
    (same (g * h)).2.2.2.1]
  rw [cochain_centre q _ _ _ _ _ gu]

end B0198.RamifiedCharacters
