module

public import B0198.Cohomology.Normalization

public section

namespace B0198.Cohomology

theorem torsion_representative (X : DiscreteModule) (n : ℕ)
    (div : ∀ a : X.A, ∃ t : X.A, n • t = a) (c : X.Two) (hc : IsTwoCocycle c) :
    IsBoundary (n • c) ↔ ∃ d : X.Two, IsTwoCocycle d ∧ n • d = 0 ∧ IsBoundary (c - d) := by
  constructor
  · rintro ⟨b, hb, db⟩
    choose t ht using div
    let a := t ∘ b
    have ha : IsLocallyConstant a := hb.comp t
    have eq : n • X.d₁ a = n • c := by
      funext g h
      rw [Pi.smul_apply, Pi.smul_apply, DiscreteModule.d₁, smul_sub, smul_add,
        smul_comm n g]
      simp only [a, Function.comp_apply, ht]
      exact db g h
    refine ⟨c - X.d₁ a, DiscreteModule.subtract_boundary hc ha, ?_, ?_⟩
    · rw [smul_sub, eq, sub_self]
    · rw [sub_sub_cancel]
      exact ⟨a, ha, fun _ _ => rfl⟩
  · rintro ⟨d, _, hd, b, hb, db⟩
    refine ⟨fun g => n • b g, hb.comp (fun a => n • a), fun g h => ?_⟩
    rw [smul_comm g n, ← smul_add, ← smul_sub, db]
    change (n • (c - d)) g h = _
    rw [smul_sub, hd, sub_zero]

theorem kummerRepresentatives : Statements.KummerRepresentatives := by
  intro K L _ _ _ _ n hn X
  apply torsion_representative X n
  intro a
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq a.toMul.val hn
  have hne : x ≠ 0 := fun h => a.toMul.ne_zero (hx.symm.trans (by rw [h, zero_pow hn.ne']))
  let v := Units.mk0 x hne
  have hv : v ^ n = a.toMul := Units.ext ((Units.val_pow_eq_pow_val _ _).trans hx)
  exact ⟨Additive.ofMul v, congrArg Additive.ofMul hv⟩

end B0198.Cohomology
