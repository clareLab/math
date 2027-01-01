module

public import B0199.Moment.Cube.CornerComparison
public import B0199.Moment.Cube.RepresentativeInertia

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment Finset

variable {D : Datum} {T : Set (SpaceP D.p D.n)}

theorem exists_lam_eq_mul {γ : ZMod D.p} (hγ : γ ≠ 0) :
    ∃ W : Module.End ℚ_[D.p] (SpaceP D.p D.n), (∀ y ∈ Lat D T, W y ∈ Lat D T) ∧
      Commute W D.Z ∧ lam D = (D.Z ^ γ.val - 1) * W := by
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  have : Fact (1 < D.p) := ⟨(Fact.out : D.p.Prime).one_lt⟩
  refine ⟨∑ j ∈ range γ⁻¹.val, (D.Z ^ γ.val) ^ j, fun y hy => ?_, ?_, ?_⟩
  · rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← pow_mul]
    exact lat_Z_pow D T _ y hy
  · exact Commute.sum_left _ _ _ fun j _ => ((Commute.refl D.Z).pow_left _).pow_left _
  · rw [mul_geom_sum, ← pow_mul, ← Z_pow_mod D, ← ZMod.val_mul, mul_inv_cancel₀ hγ,
      ZMod.val_one, pow_one]
    rfl

theorem InLamPow.add {k : ℕ} {x y : SpaceP D.p D.n} (hx : InLamPow D T k x)
    (hy : InLamPow D T k y) : InLamPow D T k (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, add_mem ha hb, (map_add _ a b).symm⟩

theorem inLamPow_of_Z_pow_sub_one {γ : ZMod D.p} (hγ : γ ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    {v : SpaceP D.p D.n} (hv : InLamPow D T k ((D.Z ^ γ.val - 1) v)) :
    InLamPow D T (k - 1) v := by
  obtain ⟨W, hW, hWc, hWe⟩ := exists_lam_eq_mul (T := T) hγ
  obtain ⟨y, hy, e⟩ := hv
  have c1 : Commute W (D.Z ^ γ.val - 1) := (hWc.pow_right _).sub_right (Commute.one_right _)
  have c2 : Commute W (lam D ^ k) :=
    (show Commute W (lam D) from hWc.sub_right (Commute.one_right _)).pow_right k
  refine ⟨W y, hW y hy, lam_injective D ?_⟩
  calc lam D v = ((D.Z ^ γ.val - 1) * W) v := by rw [← hWe]
    _ = W ((D.Z ^ γ.val - 1) v) := by rw [← c1.eq]; rfl
    _ = W ((lam D ^ k) y) := by rw [e]
    _ = (lam D ^ k) (W y) := by rw [← mul_apply_eq_comp, c2.eq]; rfl
    _ = lam D ((lam D ^ (k - 1)) (W y)) := by
      conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ', mul_apply_eq_comp]

theorem eq_on_decomposition_of_coboundary {k : ℕ} (hk : 1 ≤ k) {χ χ' : PChar D.p D.F D.L}
    {q : PrimeIdeal D.F} (hqS : q ∉ D.S)
    (hres : ∀ g ∈ decomposition D.L (.inl q), ∀ y ∈ Lat D T, InLamPow D T 1 (D.ρ g y - y))
    (hτ : selTau D q ∈ inertiaAt D q) (hγ : Multiplicative.toAdd (χ.1 (selTau D q)) ≠ 0)
    (hχ : ∀ g ∈ decomposition D.L (.inl q), χ.1 g = χ'.1 g)
    {θ θ' : Gal(D.L/D.F) → Residue D T k}
    (hθ : (fun g : decomposition D.L (.inl q) => θ g.1) ∈ localAllowed D T k χ (.inl q))
    (hθ' : (fun g : decomposition D.L (.inl q) => θ' g.1) ∈ localAllowed D T k χ' (.inl q))
    (h0 : θ (selTau D q) = θ' (selTau D q)) :
    ∀ g ∈ decomposition D.L (.inl q), θ g = θ' g := by
  obtain ⟨u, -, hu0, hu, hθu⟩ := hθ
  obtain ⟨u', -, hu0', hu', hθu'⟩ := hθ'
  have h1 := hu0 hqS
  have h1' := hu0' hqS
  rw [Submodule.Quotient.mk_eq_zero] at h1 h1'
  obtain ⟨v, hv⟩ := h1
  obtain ⟨v', hv'⟩ := h1'
  have hτd : selTau D q ∈ decomposition D.L (.inl q) := inertia_le_decomposition q hτ
  have hθg : ∀ g : decomposition D.L (.inl q), θ g.1 = toResidue D T k (u.1 g) := fun g => by
    have e := hθu g
    simp only at e
    rw [e, toResidue_of_mem (hu g)]
  have hθg' : ∀ g : decomposition D.L (.inl q), θ' g.1 = toResidue D T k (u'.1 g) := fun g => by
    have e := hθu' g
    simp only at e
    rw [e, toResidue_of_mem (hu' g)]
  have hdiff : ∀ g : decomposition D.L (.inl q), u.1 g - u'.1 g =
      twistP D.p D.ρ D.Z χ.1 g (v - v') - (v - v') := by
    intro g
    have e1 : u.1 g = twistP D.p D.ρ D.Z χ.1 g v - v := hv g
    have e2 : u'.1 g = twistP D.p D.ρ D.Z χ.1 g v' - v' := by
      have e := hv' g
      change u'.1 g = twistP D.p (fun d : decomposition D.L (.inl q) => D.ρ d) D.Z
        ((χ'.1).comp (decomposition D.L (.inl q)).subtype) g v' - v' at e
      rw [e]
      simp only [twistP, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
        hχ g g.2]
    rw [e1, e2, map_sub]
    abel
  have hstep : InLamPow D T (k - 1) (v - v') := by
    refine inLamPow_of_Z_pow_sub_one hγ hk ?_
    have e := hdiff ⟨_, hτd⟩
    have hρτ : D.ρ (selTau D q) = 1 := rho_inertia hqS hτ
    have e3 : twistP D.p D.ρ D.Z χ.1 (selTau D q) (v - v') - (v - v') =
        (D.Z ^ (Multiplicative.toAdd (χ.1 (selTau D q))).val - 1) (v - v') := by
      simp only [twistP, hρτ, mul_one, LinearMap.sub_apply, one_apply_eq_self]
    rw [← e3, ← e]
    rw [← toResidue_eq_iff (hu _) (hu' _), ← hθg ⟨_, hτd⟩, ← hθg' ⟨_, hτd⟩]
    exact h0
  intro g hg
  rw [hθg ⟨g, hg⟩, hθg' ⟨g, hg⟩, toResidue_eq_iff (hu _) (hu' _), hdiff]
  obtain ⟨y, hy, ey⟩ := hstep
  have hc : Commute (twistP D.p D.ρ D.Z χ.1 g) (lam D ^ (k - 1)) :=
    (twist_commute_lam D χ.1 g).pow_right _
  have ew : twistP D.p D.ρ D.Z χ.1 g (v - v') - (v - v') =
      (lam D ^ (k - 1)) (twistP D.p D.ρ D.Z χ.1 g y - y) := by
    rw [ey, map_sub, ← mul_apply_eq_comp, hc.eq]
    rfl
  have hρy : D.ρ g y ∈ Lat D T := lat_rho D T g y hy
  have h2 : InLamPow D T 1 (twistP D.p D.ρ D.Z χ.1 g y - y) := by
    have e4 : twistP D.p D.ρ D.Z χ.1 g y - y =
        (D.Z ^ (Multiplicative.toAdd (χ.1 g)).val - 1) (D.ρ g y) + (D.ρ g y - y) := by
      simp only [twistP, LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp]
      abel
    rw [e4]
    exact (Z_pow_sub_one_mem _ hρy).add (hres g hg y hy)
  obtain ⟨w, hw, ew2⟩ := h2
  refine ⟨w, hw, ?_⟩
  rw [ew, ew2, ← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel hk]

end B0199.Moment.Cube
