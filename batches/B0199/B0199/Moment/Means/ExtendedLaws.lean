module

public import B0199.Moment.Means.ResidueTorsion

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0199.Moment B0199.Cyclic Finset

variable (D : Datum) (T : Set (SpaceP D.p D.n))

theorem residueAct_one (k : ℕ) (x : Residue D T k) : residueAct D T k 1 x = x :=
  (residueAct_distrib D T k).1 x

theorem residueAct_mul (k : ℕ) (g h : Gal(D.L/D.F)) (x : Residue D T k) :
    residueAct D T k (g * h) x = residueAct D T k g (residueAct D T k h x) :=
  (residueAct_distrib D T k).2.1 g h x

theorem lam_geom (a : ℕ) (y : SpaceP D.p D.n) :
    (D.Z ^ a) y - y = lam D (∑ j ∈ range a, (D.Z ^ j) y) := by
  have h := congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f y) (mul_geom_sum D.Z a)
  simp only [mul_apply_eq_comp, LinearMap.sum_apply, LinearMap.sub_apply,
    one_apply_eq_self] at h
  simp only [lam, LinearMap.sub_apply, one_apply_eq_self]
  exact h.symm

theorem twistedAct_one_eq (χ : PChar D.p D.F D.L) (g : Gal(D.L/D.F)) (x : Residue D T 1) :
    twistedAct D T 1 χ g x = residueAct D T 1 g x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  set a := (Multiplicative.toAdd (χ.1 g)).val
  have hm : ∑ j ∈ range a, (D.Z ^ j) (D.ρ g y) ∈ Lat D T :=
    sum_mem fun j _ => lat_Z_pow D T j _ (lat_rho D T g y y.2)
  have h1 : (D.Z ^ a) (D.ρ g y) ∈ Lat D T := lat_Z_pow D T a _ (lat_rho D T g y y.2)
  change (Submodule.Quotient.mk (⟨(D.Z ^ a) (D.ρ g y), h1⟩ : Lat D T) : Residue D T 1) =
    Submodule.Quotient.mk (⟨D.ρ g y, lat_rho D T g y y.2⟩ : Lat D T)
  rw [Submodule.Quotient.eq]
  refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
  rw [pow_one, Submodule.coe_sub, lam_geom D a]
  rfl

theorem residueMap_twistedAct (χ : PChar D.p D.F D.L) (g : Gal(D.L/D.F)) (x : Residue D T 2) :
    residueMap D T (show 1 ≤ 2 by norm_num) (twistedAct D T 2 χ g x) =
      twistedAct D T 1 χ g (residueMap D T (show 1 ≤ 2 by norm_num) x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

variable {D}

theorem column_cocycle (d : LowDatum D) (g h : Gal(D.L/D.F)) :
    d.column (g * h) = d.column g + residueAct D d.lattice 1 g (d.column h) := by
  obtain ⟨χ, τ, hτ, hcol⟩ := d.2
  show d.1.2.1 (g * h) = d.1.2.1 g + residueAct D d.1.1.1 1 g (d.1.2.1 h)
  rw [← hcol, ← hcol, ← hcol, hτ.2.1, map_add, residueMap_twistedAct, twistedAct_one_eq]

theorem extendedAction_distrib (d : LowDatum D) : IsDistribAction (extendedAction d) := by
  have : NeZero D.p := ⟨D.prime.out.ne_zero⟩
  have hc1 : d.column 1 = 0 :=
    cocycle_one (residueAct_distrib D d.lattice 1) (column_cocycle d)
  refine ⟨fun m => ?_, fun g h m => ?_, fun g m m' => ?_⟩
  · unfold extendedAction
    rw [residueAct_one, hc1, nsmul_zero, sub_zero]
  · unfold extendedAction
    ext
    · simp only
      rw [column_cocycle, residueAct_mul, map_sub, map_nsmul, nsmul_add]
      abel
    · rfl
  · unfold extendedAction
    ext
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      rw [val_add_nsmul (residue_p_smul D d.lattice (d.column g))]
      abel
    · rfl

theorem extendedDualAction_apply (d : LowDatum D) (g : Gal(D.L/D.F))
    (l : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) (m : Residue D d.lattice 1 × ZMod D.p) :
    extendedDualAction d g l m = cyclotomicModP D g * l (extendedAction d g⁻¹ m) := by
  have hadd := (extendedAction_distrib d).2.2 g⁻¹
  let l' : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p :=
    { toFun := fun m => cyclotomicModP D g * l (extendedAction d g⁻¹ m)
      map_zero' := by
        have h0 := hadd 0 0
        rw [add_zero] at h0
        rw [left_eq_add.mp h0, map_zero, mul_zero]
      map_add' := fun x y => by rw [hadd, map_add, mul_add] }
  exact Classical.epsilon_spec (p := fun l'' : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p =>
    ∀ m, l'' m = cyclotomicModP D g * l (extendedAction d g⁻¹ m)) ⟨l', fun _ => rfl⟩ m

theorem isDualCocycle_of_extendedDualAction (d : LowDatum D)
    (w : Gal(D.L/D.F) → (Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p))
    (hw : ∀ g h, w (g * h) = w g + extendedDualAction d g (w h)) :
    IsDualCocycle (extendedAction d) (cyclotomicModP D) w := by
  intro g h x
  rw [hw g h, AddMonoidHom.add_apply, extendedDualAction_apply]

end B0199.Moment.Means
