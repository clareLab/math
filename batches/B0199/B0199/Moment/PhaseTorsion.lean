module

public import B0199.Moment.Local.LevelLaws
public import B0199.Moment.Local.Theorems
public import B0199.Moment.Main.Residues
public import B0199.Moment.Means.ResidueTorsion

public section

namespace B0199.Moment.Assembly

open B0199.Moment B0199.Cyclic B0198.Cohomology Finset

variable {D : Datum}

theorem lam_geom_sum (y : SpaceP D.p D.n) (i : ℕ) :
    lam D (∑ j ∈ range i, (D.Z ^ j) y) = (D.Z ^ i) y - y := by
  have h := congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f y) (mul_geom_sum D.Z i)
  simp only [mul_apply_eq_comp, LinearMap.sum_apply, LinearMap.sub_apply,
    one_apply_eq_self] at h
  simp only [lam, LinearMap.sub_apply, one_apply_eq_self]
  exact h

theorem double_sum_eq (y : SpaceP D.p D.n) :
    ∑ i ∈ range D.p, ∑ j ∈ range i, (D.Z ^ j) y =
      (∑ i ∈ range D.p, i) • y +
        lam D (∑ i ∈ range D.p, ∑ j ∈ range i, ∑ k ∈ range j, (D.Z ^ k) y) := by
  have h : lam D (∑ i ∈ range D.p, ∑ j ∈ range i, ∑ k ∈ range j, (D.Z ^ k) y) =
      ∑ i ∈ range D.p, ∑ j ∈ range i, ((D.Z ^ j) y - y) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => lam_geom_sum y j
  rw [h]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, card_range, Finset.sum_smul]
  abel

theorem nsmul_mem_latPow_two (T : Set (SpaceP D.p D.n)) (hp : D.p ≠ 2) (y : SpaceP D.p D.n)
    (hy : y ∈ Lat D T) : D.p • y ∈ latPow D T 2 := by
  obtain ⟨k, hk⟩ := (Fact.out : D.p.Prime).odd_of_ne_two hp
  have hcL : (∑ i ∈ range D.p, ∑ j ∈ range i, (D.Z ^ j) y) ∈ Lat D T :=
    sum_mem fun i _ => sum_mem fun j _ => lat_Z_pow D T j y hy
  have heL : (∑ i ∈ range D.p, ∑ j ∈ range i, ∑ l ∈ range j, (D.Z ^ l) y) ∈ Lat D T :=
    sum_mem fun i _ => sum_mem fun j _ => sum_mem fun l _ => lat_Z_pow D T l y hy
  have hsum : (∑ i ∈ range D.p, i) = k * D.p := by
    rw [Finset.sum_range_id, hk, Nat.add_sub_cancel,
      show (2 * k + 1) * (2 * k) = 2 * (k * (2 * k + 1)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  have h3 : lam D (∑ i ∈ range D.p, ∑ j ∈ range i, (D.Z ^ j) y) = -(D.p • y) := by
    rw [Means.p_smul_eq_lam D y, neg_neg]
  have hle : lam D (∑ i ∈ range D.p, ∑ j ∈ range i, ∑ l ∈ range j, (D.Z ^ l) y) =
      (∑ i ∈ range D.p, ∑ j ∈ range i, (D.Z ^ j) y) - (k * D.p) • y := by
    rw [double_sum_eq, hsum]
    abel
  refine ⟨k • (∑ i ∈ range D.p, ∑ j ∈ range i, (D.Z ^ j) y) -
    ∑ i ∈ range D.p, ∑ j ∈ range i, ∑ l ∈ range j, (D.Z ^ l) y,
    sub_mem (Submodule.smul_of_tower_mem _ k hcL) heL, ?_⟩
  change (lam D ^ 2) _ = D.p • y
  rw [pow_two, mul_apply_eq_comp, map_sub, map_nsmul, h3, hle]
  simp only [map_sub, map_nsmul, map_neg, h3, smul_neg, smul_smul]
  abel

theorem nsmul_eq_zero_of_lam_sq (T : Set (SpaceP D.p D.n)) (hp : D.p ≠ 2) (m : ℕ) (hm : 1 ≤ m)
    (x : Residue D T (m + 1)) (hx : (residueLam D T (m + 1))^[2] x = 0) : D.p • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Local.residueLam_iterate_mk, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨w, hw⟩ := hx
  have hyw : y = (latLam D T ^ (m - 1)) w := by
    apply Local.latLam_pow_injective T 2
    rw [← hw, ← mul_apply_eq_comp, ← pow_add, show 2 + (m - 1) = m + 1 by omega]
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_lamLat_iff]
  obtain ⟨v, hv, hve⟩ := nsmul_mem_latPow_two T hp (w : SpaceP D.p D.n) w.2
  refine ⟨v, hv, ?_⟩
  change (lam D ^ (m + 1)) v = ((D.p • y : Lat D T) : SpaceP D.p D.n)
  have hve' : (lam D ^ 2) v = D.p • (w : SpaceP D.p D.n) := hve
  rw [Submodule.coe_smul_of_tower, hyw, latLam_pow_coe, ← map_nsmul, ← hve',
    ← mul_apply_eq_comp, ← pow_add, show m - 1 + 2 = m + 1 by omega]

theorem nsmul_lamPhase_eq_zero (d : LowDatum D) (χ : PChar D.p D.F D.L) (m : ℕ) (hm : 3 ≤ m)
    (h : PairingLawsP d χ m) (h' : ConditionLawsP d χ m h)
    (F₀ : RelativeGroup (localL D.F D.L) →+ Circle)
    (c : Gal(D.L/D.F) → Residue D d.lattice (m + 1)) :
    D.p • lamPhase F₀ (conditionsLP d χ m h h') (m - 1) c = 0 := by
  by_cases ha : Nonempty (LamLift (conditionsLP d χ m h h') (m - 1) c)
  · obtain ⟨a⟩ := ha
    obtain ⟨-, -, -, -, hN, -⟩ := Local.lamRelativePhase _ _ _ (localL D.F D.L) (pairingLP d χ m h)
      (conditionsLP d χ m h h') F₀ (m - 1) (by omega)
      (Local.isExactLamLevel_pairingLP d χ m h (by omega))
      ⟨(Local.residueAdj d m).toAddMonoidHom, fun x y => Local.levelFormP_lam_left m x y,
        fun x y => Local.levelFormP_lam_right m x y,
        fun x hx => Local.residueAdj_sq_eq_zero m x hx⟩ c a
    exact hN D.p fun x hx => nsmul_eq_zero_of_lam_sq d.lattice D.odd m (by omega) x hx
  · have hn : ¬ ∃ z : relativeCycles (localL D.F D.L),
        ∃ a : LamLift (conditionsLP d χ m h h') (m - 1) c, z.val = a.pair :=
      fun ⟨_, a, _⟩ => ha ⟨a⟩
    unfold lamPhase
    simp [hn]

theorem nsmul_phaseValueP (d : LowDatum D) (χ : PChar D.p D.F D.L) (m : ℕ) (hm : 3 ≤ m)
    (F₀ : RelativeGroup (localL D.F D.L) →+ Circle)
    (τ : Gal(D.L/D.F) → Residue D d.lattice 2) : D.p • phaseValueP d χ m F₀ τ = 0 := by
  unfold phaseValueP
  split_ifs with h h'
  · exact nsmul_lamPhase_eq_zero d χ m hm h h' F₀ _
  · exact nsmul_zero _
  · exact nsmul_zero _

theorem toComplex_zero : toComplex 0 = 1 := by
  simpa using toComplex_nsmul 0 (0 : Circle)

end B0199.Moment.Assembly
