module

public import B0199.Moment.Main.GeneratingLattice
public import B0199.Moment.Main.LevelFields

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter

variable {D : Datum}

theorem twistedAct_one_eq (T : Set (SpaceP D.p D.n)) (χ : PChar D.p D.F D.L)
    (g : Gal(D.L/D.F)) (x : Residue D T 1) : twistedAct D T 1 χ g x = residueAct D T 1 g x := by
  obtain ⟨y, rfl⟩ := exists_toResidue T 1 x
  rw [twistedAct_toResidue, residueAct_toResidue, toResidue_eq_iff]
  show (D.Z ^ (Multiplicative.toAdd (χ.1 g)).val * D.ρ g) y - D.ρ g y ∈ latPow D T 1
  rw [mul_apply_eq_comp]
  exact Z_pow_sub_mem T _ (lat_rho D T g y y.2)

theorem toResidue_Z_pow (T : Set (SpaceP D.p D.n)) (k : ℕ) {y : SpaceP D.p D.n}
    (hy : y ∈ Lat D T) (hk : (D.Z ^ k) y ∈ Lat D T) :
    toResidue T 1 ⟨(D.Z ^ k) y, hk⟩ = toResidue T 1 ⟨y, hy⟩ := by
  rw [toResidue_eq_iff]
  exact Z_pow_sub_mem T k hy

def reduceCocycle (T : Set (SpaceP D.p D.n)) (k : ℕ) (u : Gal(D.L/D.F) → SpaceP D.p D.n)
    (hu : ∀ g, u g ∈ Lat D T) : Gal(D.L/D.F) → Residue D T k :=
  fun g => toResidue T k ⟨u g, hu g⟩

set_option linter.deprecated false in
theorem reduceCocycle_mem {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T)
    (χ : PChar D.p D.F D.L) (u : cocyclesP D.p (twistP D.p D.ρ D.Z χ.1))
    (hsel : Submodule.Quotient.mk u ∈ selmerP D.p D.L D.ρ D.Z D.S D.C χ)
    (hu : ∀ g, u.1 g ∈ Lat D T) (k : ℕ) :
    reduceCocycle T k u.1 hu ∈ representatives D T k χ := by
  refine ⟨?_, fun g h => ?_, fun v => ?_⟩
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun g₀ => ?_
    have ho := (isOpen_latPow D T hT k).preimage
      (u.2.1.sub (continuous_const : Continuous fun _ : Gal(D.L/D.F) => u.1 g₀))
    have hm : g₀ ∈ (fun g => u.1 g - u.1 g₀) ⁻¹' (latPow D T k : Set (SpaceP D.p D.n)) := by
      show u.1 g₀ - u.1 g₀ ∈ latPow D T k
      rw [sub_self]
      exact zero_mem _
    refine Filter.mem_of_superset (ho.mem_nhds hm) fun g hg => ?_
    exact (toResidue_eq_iff T k _ _).2 hg
  · show toResidue T k ⟨u.1 (g * h), hu (g * h)⟩ =
      toResidue T k ⟨u.1 g, hu g⟩ + twistedAct D T k χ g (toResidue T k ⟨u.1 h, hu h⟩)
    rw [twistedAct_toResidue, ← toResidue_add]
    congr 1
    exact Subtype.ext (u.2.2 g h)
  · have hv := Submodule.mem_iInf _ |>.1 hsel v
    rw [Submodule.mem_comap] at hv
    unfold restrictionH1P at hv
    rw [Submodule.mapQ_apply] at hv
    refine ⟨restrictionP D.p (decomposition D.L v) (twistP D.p D.ρ D.Z χ.1)
      (localTwistP D.p D.L D.ρ D.Z v (χ.1.comp (decomposition D.L v).subtype)) (fun _ => rfl) u,
      fun hold => ?_, fun hnew => ?_, fun g => hu g.1, fun g => rfl⟩
    · rwa [if_pos hold] at hv
    · rwa [if_neg hnew, Submodule.mem_bot] at hv

theorem reduceCocycle_residueMap (T : Set (SpaceP D.p D.n)) {l k : ℕ} (h : l ≤ k)
    (u : Gal(D.L/D.F) → SpaceP D.p D.n) (hu : ∀ g, u g ∈ Lat D T) (g : Gal(D.L/D.F)) :
    residueMap D T h (reduceCocycle T k u hu g) = reduceCocycle T l u hu g := rfl

theorem latPow_zero_eq (T : Set (SpaceP D.p D.n)) {y : SpaceP D.p D.n} (hy : y ∈ Lat D T) :
    y ∈ latPow D T 0 := ⟨y, hy, by simp⟩

theorem mem_latPow_one_of_Z_pow (T : Set (SpaceP D.p D.n)) {n : ℕ} (hn0 : 0 < n)
    (hnp : n < D.p) {δ : SpaceP D.p D.n} (hδ : δ ∈ Lat D T)
    (h : (D.Z ^ n) δ - δ ∈ latPow D T 2) : δ ∈ latPow D T 1 := by
  set S := ∑ i ∈ Finset.range n, D.Z ^ i
  have hS : (D.Z ^ n) δ - δ = lam D (S δ) := by
    rw [← mul_apply_eq_comp, lam, mul_geom_sum, LinearMap.sub_apply, one_apply_eq_self]
  obtain ⟨z, hz, ez⟩ := h
  have ez' : (lam D ^ 1) ((lam D ^ 1) z) = (lam D ^ 1) (S δ) := by
    rw [← mul_apply_eq_comp, ← pow_add, pow_one]
    change (lam D ^ 2) z = lam D (S δ)
    rw [← hS]
    exact ez
  have h1 : S δ ∈ latPow D T 1 := ⟨z, hz,
    lam_pow_injective D 1 ez'⟩
  have h2 : S δ - n • δ ∈ latPow D T 1 := by
    have e : S δ - n • δ = ∑ i ∈ Finset.range n, ((D.Z ^ i) δ - δ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, LinearMap.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Z_pow_sub_mem T i hδ
  have h3 : n • δ ∈ latPow D T 1 := by
    have := sub_mem h1 h2
    rwa [sub_sub_cancel] at this
  have h4 : D.p • δ ∈ latPow D T 1 := p_smul_mem_latPow_succ T 0 (latPow_zero_eq T hδ)
  have hcop : Nat.Coprime n D.p :=
    ((Nat.Prime.coprime_iff_not_dvd (Fact.out : D.p.Prime)).2
      (Nat.not_dvd_of_pos_of_lt hn0 hnp)).symm
  have hg := Nat.gcd_eq_gcd_ab n D.p
  rw [Nat.Coprime.gcd_eq_one hcop, Nat.cast_one] at hg
  have e : δ = (Nat.gcdA n D.p) • ((n : ℤ) • δ) + (Nat.gcdB n D.p) • ((D.p : ℤ) • δ) := by
    rw [smul_smul, smul_smul, ← add_smul, mul_comm, mul_comm (Nat.gcdB n D.p), ← hg, one_smul]
  rw [e]
  refine add_mem (zsmul_mem ?_ _) (zsmul_mem ?_ _)
  · rw [natCast_zsmul]
    exact h3
  · rw [natCast_zsmul]
    exact h4

end B0199.Moment
