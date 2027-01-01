module

public import B0199.Moment.Main.ColumnReductions

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter

variable {D : Datum}

theorem inertiaLabel_of_coboundary {T : Set (SpaceP D.p D.n)} (θ : Gal(D.L/D.F) → Residue D T 2)
    (χ : PChar D.p D.F D.L) (q : PrimeIdeal D.F) {w : SpaceP D.p D.n} (hw : w ∈ Lat D T)
    (hγ : χ.1 (selTau D q) ≠ 1)
    (hθ : θ (selTau D q) = toResidue T 2
      ⟨(D.Z ^ (Multiplicative.toAdd (χ.1 (selTau D q))).val) w - w,
        sub_mem (lat_Z_pow D T _ w hw) hw⟩) :
    inertiaLabel D T 2 θ χ q = toResidue T 1 ⟨w, hw⟩ := by
  set n := (Multiplicative.toAdd (χ.1 (selTau D q))).val
  have hn0 : 0 < n := by
    rw [Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero]
    intro h
    exact hγ (by rw [← ofAdd_toAdd (χ.1 (selTau D q)), h, ofAdd_zero])
  have hnp : n < D.p := ZMod.val_lt _
  have hex : ∃ s : Residue D T 1, ∃ y z : Lat D T,
      (z : SpaceP D.p D.n) = (D.Z ^ n - 1) (y : SpaceP D.p D.n) ∧
      θ (selTau D q) = Submodule.Quotient.mk z ∧ s = Submodule.Quotient.mk y :=
    ⟨_, ⟨w, hw⟩, ⟨_, sub_mem (lat_Z_pow D T _ w hw) hw⟩, by
      simp [LinearMap.sub_apply], hθ, rfl⟩
  obtain ⟨y, z, hz, hθz, hs⟩ := Classical.epsilon_spec hex
  have hl : inertiaLabel D T 2 θ χ q = Submodule.Quotient.mk y := hs
  rw [hl]
  show toResidue T 1 y = toResidue T 1 ⟨w, hw⟩
  rw [toResidue_eq_iff]
  have h2 : toResidue T 2 z = toResidue T 2 ⟨_, sub_mem (lat_Z_pow D T _ w hw) hw⟩ :=
    hθz.symm.trans hθ
  rw [toResidue_eq_iff, hz, LinearMap.sub_apply, one_apply_eq_self] at h2
  have e : (D.Z ^ n) ((y : SpaceP D.p D.n) - w) - ((y : SpaceP D.p D.n) - w) =
      ((D.Z ^ n) y - y) - ((D.Z ^ n) w - w) := by
    rw [map_sub]
    abel
  apply mem_latPow_one_of_Z_pow T hn0 hnp (sub_mem y.2 hw)
  rw [e]
  exact h2

theorem equiv_twist (e : SpaceP D.p D.n ≃ₗ[ℚ_[D.p]] SpaceP D.p D.n)
    (hρ : ∀ g x, e (D.ρ g x) = D.ρ g (e x)) (hZ : ∀ x, e (D.Z x) = D.Z (e x))
    (χ : PChar D.p D.F D.L) (g : Gal(D.L/D.F)) (x : SpaceP D.p D.n) :
    e (twistP D.p D.ρ D.Z χ.1 g x) = twistP D.p D.ρ D.Z χ.1 g (e x) := by
  have hZk : ∀ k, ∀ y, e ((D.Z ^ k) y) = (D.Z ^ k) (e y) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hZ, ih]
  rw [twistP, mul_apply_eq_comp, mul_apply_eq_comp, hZk, hρ]

theorem residue_smul_eq (T : Set (SpaceP D.p D.n)) (a : ℤ_[D.p]) (x : Residue D T 1) :
    a • x = (PadicInt.toZMod a).val • x := by
  have hmem : a - (((PadicInt.toZMod a).val : ℕ) : ℤ_[D.p]) ∈
      RingHom.ker (PadicInt.toZMod : ℤ_[D.p] →+* ZMod D.p) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  have e : a = (((PadicInt.toZMod a).val : ℕ) : ℤ_[D.p]) + (D.p : ℤ_[D.p]) * t := by
    rw [← ht]
    ring
  calc a • x = ((((PadicInt.toZMod a).val : ℕ) : ℤ_[D.p]) + (D.p : ℤ_[D.p]) * t) • x := by
        rw [← e]
    _ = (PadicInt.toZMod a).val • x := by
        rw [add_smul, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
          residue_one_p_smul, smul_zero, add_zero]

theorem lowDatum_nonempty (D : Datum) : Nonempty (LowDatum D) := by
  obtain ⟨T, hT, -⟩ := D.iso
  obtain ⟨T₀, h₀, -⟩ := (lowLattices_spec D).2 T hT
  have hT₀ := (lowLattices_spec D).1 T₀ h₀
  have hcol : IsLowColumn D T₀ 0 := ⟨IsLocallyConstant.const 0, fun g h => by
    show (0 : Residue D T₀ 1) = 0 + residueAct D T₀ 1 g 0
    rw [map_zero, add_zero], fun _ _ _ => rfl⟩
  let χ₁ : PChar D.p D.F D.L := ⟨1, IsLocallyConstant.of_constant _ fun _ _ => rfl⟩
  let u₀ : cocyclesP D.p (twistP D.p D.ρ D.Z χ₁.1) := 0
  have hsel : Submodule.Quotient.mk u₀ ∈ selmerP D.p D.L D.ρ D.Z D.S D.C χ₁ := by
    rw [Submodule.Quotient.mk_zero]
    exact zero_mem _
  have hu : ∀ g, u₀.1 g ∈ Lat D T₀ := fun _ => zero_mem _
  refine ⟨⟨⟨⟨T₀, h₀⟩, ⟨0, (lowColumns_spec hT₀ 0).2 hcol⟩⟩,
    ⟨χ₁, reduceCocycle T₀ 2 u₀.1 hu, reduceCocycle_mem hT₀ χ₁ u₀ hsel hu 2, fun g => ?_⟩⟩⟩
  rw [reduceCocycle_residueMap]
  exact (toResidue_eq_zero_iff T₀ 1 _).2 (zero_mem _)

theorem exists_largePrime {H : ℝ} (hb : 0 < Real.log (Real.log H)) {χ : PChar D.p D.F D.L}
    (hlow : χ ∈ LowGood D H) : ∃ q, q ∈ largePrimes D H χ := by
  classical
  obtain ⟨⟨χ', hs, hreg⟩, -, -⟩ := hlow
  obtain ⟨d₀⟩ := lowDatum_nonempty D
  have hK : K1 d₀ ∈ lowFields D :=
    List.mem_map.2 ⟨d₀, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
  have hI : (fun b : ℝ => (0.15 * b, 0.25 * b)) ∈ lowIntervals := List.mem_cons_self
  have h6 := hreg.2.2.2.2.2 (K1 d₀) hK _ hI
  obtain ⟨-, hfd, -⟩ := K1_spec d₀
  have hr : (0 : ℝ) < Module.finrank D.F (K1 d₀) := by exact_mod_cast Module.finrank_pos
  have hpos : (0 : ℝ) < (0.25 * Real.log (Real.log H) - 0.15 * Real.log (Real.log H)) /
      (8 * Module.finrank D.F (K1 d₀)) := by
    apply div_pos _ (by positivity)
    linarith
  have hne := lt_of_lt_of_le hpos h6
  have hne' : _ ≠ 0 := Nat.cast_pos.1 hne |>.ne'
  obtain ⟨q, hq, -⟩ := Set.nonempty_of_ncard_ne_zero hne'
  refine ⟨q, ?_, hq.2⟩
  rw [← hs]
  exact hq.1

end B0199.Moment
