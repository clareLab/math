module

public import B0199.Moment.Means.ResidueCount
public import B0199.Moment.Cube.Defs

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Moment B0199.Cyclic Finset

variable (D : Datum) (T : Set (SpaceP D.p D.n))

def lamInv : Module.End ℚ_[D.p] (SpaceP D.p D.n) :=
  -((D.p : ℚ_[D.p])⁻¹ • ∑ i ∈ range D.p, ∑ j ∈ range i, D.Z ^ j)

theorem lam_lamInv (y : SpaceP D.p D.n) : lam D (lamInv D y) = y := by
  have h := p_smul_eq_lam D y
  have hp : (D.p : ℚ_[D.p]) ≠ 0 := by exact_mod_cast D.prime.out.ne_zero
  have h' : lam D (∑ i ∈ range D.p, ∑ j ∈ range i, (D.Z ^ j) y) = -(D.p • y) := by
    rw [h, neg_neg]
  rw [lamInv, LinearMap.neg_apply, LinearMap.smul_apply]
  simp only [LinearMap.sum_apply]
  rw [map_neg, map_smul, h', smul_neg, neg_neg, ← Nat.cast_smul_eq_nsmul ℚ_[D.p], smul_smul,
    inv_mul_cancel₀ hp, one_smul]

theorem Z_pow_p : D.Z ^ D.p = 1 := by
  have h := mul_geom_sum D.Z D.p
  rw [sum_Z_pow, mul_zero] at h
  exact (sub_eq_zero.mp h.symm)

theorem lam_injective : Function.Injective (lam D) := by
  intro x y hxy
  have h0 : lam D (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hZ : D.Z (x - y) = x - y := by
    have e : lam D (x - y) = D.Z (x - y) - (x - y) := by
      rw [lam, LinearMap.sub_apply, one_apply_eq_self]
    rw [e] at h0
    exact sub_eq_zero.mp h0
  have hpow : ∀ i : ℕ, (D.Z ^ i) (x - y) = x - y := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, hZ]
  have hs := congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f (x - y)) (sum_Z_pow D)
  simp only [LinearMap.sum_apply, hpow, sum_const, card_range, LinearMap.zero_apply] at hs
  have hp : (D.p : ℚ_[D.p]) ≠ 0 := by exact_mod_cast D.prime.out.ne_zero
  rw [← Nat.cast_smul_eq_nsmul ℚ_[D.p], smul_eq_zero] at hs
  exact sub_eq_zero.mp (hs.resolve_left hp)

theorem lamInv_lam (y : SpaceP D.p D.n) : lamInv D (lam D y) = y :=
  lam_injective D (lam_lamInv D _)

theorem lam_mem_of_pow_sub {a : ZMod D.p} (ha : a ≠ 0) {w : SpaceP D.p D.n}
    (hw : (D.Z ^ a.val) w - w ∈ Lat D T) : lam D w ∈ Lat D T := by
  have : Fact (1 < D.p) := ⟨D.prime.out.one_lt⟩
  set b := (a⁻¹).val
  have hmod : a.val * b % D.p = 1 := by
    have e : ((a.val * b : ℕ) : ZMod D.p) = 1 := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_inv_cancel₀ ha]
    rw [← ZMod.val_natCast, e, ZMod.val_one]
  have hZ : (D.Z ^ a.val) ^ b = D.Z := by
    rw [← pow_mul, ← Nat.div_add_mod (a.val * b) D.p, pow_add, pow_mul, Z_pow_p, one_pow,
      one_mul, hmod, pow_one]
  have hg := geom_sum_mul (D.Z ^ a.val) b
  rw [hZ] at hg
  have e : lam D w = ∑ j ∈ range b, ((D.Z ^ a.val) ^ j) ((D.Z ^ a.val) w - w) := by
    have h2 := congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f w) hg
    simp only [mul_apply_eq_comp, LinearMap.sum_apply, LinearMap.sub_apply,
      one_apply_eq_self] at h2
    rw [lam, LinearMap.sub_apply, one_apply_eq_self, ← h2]
  rw [e]
  refine sum_mem fun j _ => ?_
  rw [← pow_mul]
  exact lat_Z_pow D T _ _ hw

theorem coe_latLam_pow (n : ℕ) (z : Lat D T) :
    (((latLam D T ^ n) z : Lat D T) : SpaceP D.p D.n) = (lam D ^ n) (z : SpaceP D.p D.n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
    rfl

theorem lat_lam_pow (n : ℕ) : ∀ y ∈ Lat D T, (lam D ^ n) y ∈ Lat D T := by
  induction n with
  | zero => intro y hy; simpa using hy
  | succ n ih =>
    intro y hy
    rw [pow_succ', mul_apply_eq_comp]
    exact lat_lam D T _ (ih y hy)

theorem toResidue_of_mem (k : ℕ) {x : SpaceP D.p D.n} (hx : x ∈ Lat D T) :
    Cube.toResidue D T k x = Submodule.Quotient.mk ⟨x, hx⟩ := by
  simp [Cube.toResidue, hx]

def coboundaryLabel {G : Type} (act : G → Module.End ℚ_[D.p] (SpaceP D.p D.n)) (k : ℕ)
    (r : Residue D T (k + 1)) (g : G) : Residue D T k :=
  Cube.toResidue D T k ((act g - 1) (lamInv D (Cube.residueLift D T r)))

theorem coboundaryLabel_eq {G : Type} (act : G → Module.End ℚ_[D.p] (SpaceP D.p D.n))
    (hact : ∀ g, Commute (act g) (lam D)) (hlat : ∀ g, ∀ y ∈ Lat D T, act g y ∈ Lat D T)
    (k : ℕ) {w : SpaceP D.p D.n} (hw : lam D w ∈ Lat D T) (hu : ∀ g, act g w - w ∈ Lat D T)
    (g : G) :
    coboundaryLabel D T act k (Submodule.Quotient.mk ⟨lam D w, hw⟩) g =
      Submodule.Quotient.mk ⟨act g w - w, hu g⟩ := by
  set r : Residue D T (k + 1) := Submodule.Quotient.mk ⟨lam D w, hw⟩
  have hr : (Submodule.Quotient.mk (Quotient.out r) : Residue D T (k + 1)) = r :=
    Quotient.out_eq' r
  rw [Submodule.Quotient.eq] at hr
  obtain ⟨z, hz⟩ := hr
  have hz' : Cube.residueLift D T r = lam D (w + (lam D ^ k) (z : SpaceP D.p D.n)) := by
    have e := congrArg (fun v : Lat D T => (v : SpaceP D.p D.n)) hz
    simp only [coe_latLam_pow, Submodule.coe_sub] at e
    rw [Cube.residueLift, map_add, ← mul_apply_eq_comp (lam D) (lam D ^ k), ← pow_succ', e]
    abel
  have hm : act g (z : SpaceP D.p D.n) - z ∈ Lat D T := sub_mem (hlat g _ z.2) z.2
  have e1 : (act g - 1) (w + (lam D ^ k) (z : SpaceP D.p D.n)) =
      (act g w - w) + (lam D ^ k) (act g (z : SpaceP D.p D.n) - z) := by
    have hc := congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f (z : SpaceP D.p D.n))
      ((hact g).pow_right k).eq
    simp only [mul_apply_eq_comp] at hc
    rw [LinearMap.sub_apply, one_apply_eq_self, map_add, map_sub (lam D ^ k), hc]
    abel
  have hmem : (act g w - w) + (lam D ^ k) (act g (z : SpaceP D.p D.n) - z) ∈ Lat D T :=
    add_mem (hu g) (lat_lam_pow D T k _ hm)
  unfold coboundaryLabel
  rw [hz', lamInv_lam, e1, toResidue_of_mem D T k hmem, Submodule.Quotient.eq]
  refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
  rw [coe_latLam_pow, Submodule.coe_sub]
  simp

theorem localAllowed_coboundary {k : ℕ} {χ : PChar D.p D.F D.L} {q : PrimeIdeal D.F}
    (hq : q ∉ D.S) (τ : decomposition D.L (.inl q)) (hρ : D.ρ τ.1 = 1)
    (ha : Multiplicative.toAdd (χ.1 τ.1) ≠ 0)
    {x : decomposition D.L (.inl q) → Residue D T k} (hx : x ∈ localAllowed D T k χ (.inl q)) :
    ∃ r : Residue D T (k + 1), x = coboundaryLabel D T
      (fun g : decomposition D.L (.inl q) => twistP D.p D.ρ D.Z χ.1 g.1) k r := by
  unfold localAllowed at hx
  obtain ⟨u, -, hcob, hu, hxu⟩ := hx
  have hnot : ¬ IsOld D.S (Sum.inl q : Place D.F) := hq
  have h0 := hcob hnot
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
  obtain ⟨w, hw⟩ := h0
  have hw' : ∀ g : decomposition D.L (.inl q),
      u.1 g = twistP D.p D.ρ D.Z χ.1 g.1 w - w := by
    intro g
    have e := hw g
    rw [Submodule.subtype_apply] at e
    rw [e]
    simp only [localTwistP, twistP, MonoidHom.comp_apply, Subgroup.subtype_apply]
  have hl : lam D w ∈ Lat D T := by
    refine lam_mem_of_pow_sub D T ha ?_
    have h := hu τ
    rw [hw' τ] at h
    have e : twistP D.p D.ρ D.Z χ.1 τ.1 w = (D.Z ^ (Multiplicative.toAdd (χ.1 τ.1)).val) w := by
      rw [twistP, mul_apply_eq_comp, hρ, one_apply_eq_self]
    rw [e] at h
    exact h
  have hu' : ∀ g : decomposition D.L (.inl q), twistP D.p D.ρ D.Z χ.1 g.1 w - w ∈ Lat D T := by
    intro g
    rw [← hw' g]
    exact hu g
  refine ⟨Submodule.Quotient.mk ⟨lam D w, hl⟩, funext fun g => ?_⟩
  have hc := coboundaryLabel_eq D T
    (fun g : decomposition D.L (.inl q) => twistP D.p D.ρ D.Z χ.1 g.1)
    (fun g => twist_commute_lam D χ.1 g.1) (fun g => lat_twist D T χ.1 g.1) k hl hu' g
  rw [hc, hxu g]
  exact congrArg (Submodule.Quotient.mk (p := lamLat D T k))
    (Subtype.ext (hw' g) : (⟨u.1 g, hu g⟩ : Lat D T) = ⟨_, hu' g⟩)

end B0199.Moment.Means
