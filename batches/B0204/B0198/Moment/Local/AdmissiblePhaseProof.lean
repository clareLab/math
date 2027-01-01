module

public import B0198.Moment.Local.ConditionLawsProof
public import B0198.Moment.Local.RootPowers

public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment Topology Filter

variable {D : Datum} {T : Set (Space D.n)}

theorem levelForm_mk (d : LowDatum D) (j : ℕ) (x y : Lat D d.lattice) :
    levelForm d j (toResidue D d.lattice (j + 3) x) (toResidue D d.lattice (j + 3) y) =
      rootPow D (j + 3) (PadicInt.toZModPow (j + 3) (latticeValue (lowDatum_stable d) x y)) := by
  unfold levelForm rootPow
  rw [levelBeta_mk (lowDatum_stable d)]

theorem lattice_bounded (hT : IsStableLattice D.ρ T) (X : Space D.n) :
    ∃ m : ℕ, (2 : ℚ_[2]) ^ m • X ∈ T := by
  obtain ⟨⟨M, rfl⟩, -⟩ := hT
  set z := M.symm X
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (∑ i, ‖z i‖ + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨m, (2 : ℚ_[2]) ^ m • z, fun i => ?_, by rw [map_smul, M.apply_symm_apply]⟩
  have hi : ‖z i‖ ≤ ∑ i, ‖z i‖ := Finset.single_le_sum (fun i _ => norm_nonneg (z i))
    (Finset.mem_univ i)
  change ‖(2 : ℚ_[2]) ^ m * z i‖ ≤ 1
  have n2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using Padic.norm_p (p := 2)
  rw [norm_mul, norm_pow, n2]
  have h2 : ((2 : ℝ)⁻¹) ^ m = (1 / 2) ^ m := by norm_num
  rw [h2]
  have hpos : 0 < ∑ i, ‖z i‖ + 1 := by positivity
  calc (1 / 2 : ℝ) ^ m * ‖z i‖ ≤ (1 / (∑ i, ‖z i‖ + 1)) * (∑ i, ‖z i‖ + 1) :=
        mul_le_mul hm.le (by linarith) (norm_nonneg _) (by positivity)
    _ = 1 := by field_simp

noncomputable abbrev localModule (D : Datum) (v : Place D.F) : B0198.Cohomology.DiscreteModule :=
  (B0198.Cohomology.unitsModule D.F D.L).restrict (decomposition D.L v)

theorem cup_old (d : LowDatum D) (a : SquareClass D.F) (j : ℕ) (v : Place D.F)
    (hv : IsOld D.S v) {x y : decomposition D.L v → Residue D d.lattice (j + 3)}
    (hx : x ∈ localAllowed d (j + 3) a v) (hy : y ∈ localAllowed d (j + 3) a v) :
    B0198.Cohomology.IsBoundary (G := (localModule D v).G) (M := (localModule D v).A)
      (fun g h => levelForm d j (x g) (twistedAction D d.lattice (j + 3) a g.1 (y h))) := by
  have hT := lowDatum_stable d
  obtain ⟨u, hu1, -, hu, hxu⟩ := hx
  obtain ⟨w, hw1, -, hw, hyw⟩ := hy
  obtain ⟨b, hb, hbe⟩ := (normalScale_property hT).2.2.2 v hv _ u w
    (fun g => (mem_lat_iff hT).mp (hu g)) (fun g => (mem_lat_iff hT).mp (hw g)) (hu1 hv)
    (hw1 hv) (j + 3) (by omega)
  refine rootPow_boundary (j + 3) (decomposition D.L v) b hb _ fun g h => ?_
  rw [hxu, hyw, twistedAction_mk hT, levelForm_mk, ← hbe g h]
  congr 1
  rw [localTwist_eq]
  unfold B0198.Twists.reduction
  have hP : ‖normalScale D d.lattice * D.β (u.1 g)
      (((quadraticCharacter D.L a g.1 : ℤˣ) : ℤ) • D.ρ g.1 (w.1 h))‖ ≤ 1 :=
    lattice_integral hT (hu g) ((((quadraticCharacter D.L a g.1 : ℤˣ) : ℤ) •
      (⟨D.ρ g.1 (w.1 h), lat_stable hT.2 g.1 (hw h)⟩ : Lat D d.lattice)).2)
  rw [dite_eq_left hP]
  rfl

theorem cup_new (d : LowDatum D) (a : SquareClass D.F) (j : ℕ) (v : Place D.F)
    (hv : ¬ IsOld D.S v) {x y : decomposition D.L v → Residue D d.lattice (j + 3)}
    (hx : x ∈ localAllowed d (j + 3) a v) (hy : y ∈ localAllowed d (j + 3) a v) :
    B0198.Cohomology.IsBoundary (G := (localModule D v).G) (M := (localModule D v).A)
      (fun g h => levelForm d j (x g) (twistedAction D d.lattice (j + 3) a g.1 (y h))) := by
  have hT := lowDatum_stable d
  obtain ⟨u, -, hu0, hu, hxu⟩ := hx
  obtain ⟨w, -, -, hw, hyw⟩ := hy
  obtain ⟨X, hX⟩ : ∃ X, ∀ g, u.1 g = localTwist D.L D.ρ v
      ((quadraticCharacter D.L a).comp (decomposition D.L v).subtype) g X - X := by
    have h0 := hu0 hv
    rw [Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  obtain ⟨m, hm⟩ := lattice_bounded hT X
  let X' : Lat D d.lattice := ⟨(2 : ℚ_[2]) ^ m • X, (mem_lat_iff hT).mpr hm⟩
  let f : decomposition D.L v → ℤ_[2] := fun g => latticeValue hT X' ⟨w.1 g, hw g⟩
  let b : decomposition D.L v → ZMod (2 ^ (j + 3 + m)) :=
    fun g => PadicInt.toZModPow (j + 3 + m) (f g)
  have hb : IsLocallyConstant b := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g₀
    filter_upwards [(residue_locallyConstant hT (j + 3 + m) (fun g => w.1 g) w.2.1
      hw).eventually_eq g₀] with g hg
    rw [toResidue_eq_iff] at hg
    exact (latticeValue_scaled_right hT X' ⟨w.1 g, hw g⟩ ⟨w.1 g₀, hw g₀⟩ hg).symm
  refine rootPow_boundary (j + 3 + m) (decomposition D.L v) b hb _ fun g h => ?_
  rw [hxu, hyw, twistedAction_mk hT, levelForm_mk, rootPow_shift (j + 3) m]
  congr 1
  have key : 2 ^ m * latticeValue hT ⟨u.1 g, hu g⟩
      (((quadraticCharacter D.L a g.1 : ℤˣ) : ℤ) • ⟨D.ρ g.1 (w.1 h), lat_stable hT.2 g.1 (hw h)⟩)
      = f g + B0198.Twists.cyclotomic D.L g.1 * f h - f (g * h) := by
    apply PadicInt.ext
    push_cast [latticeValue_coe]
    change (2 : ℚ_[2]) ^ m * (normalScale D d.lattice * D.β (u.1 g)
        (((quadraticCharacter D.L a g.1 : ℤˣ) : ℤ) • D.ρ g.1 (w.1 h))) =
      normalScale D d.lattice * D.β ((2 : ℚ_[2]) ^ m • X) (w.1 g) +
        (B0198.Twists.cyclotomic D.L g.1 : ℚ_[2]) *
          (normalScale D d.lattice * D.β ((2 : ℚ_[2]) ^ m • X) (w.1 h)) -
        normalScale D d.lattice * D.β ((2 : ℚ_[2]) ^ m • X) (w.1 (g * h))
    rw [hX g, w.2.2 g h, localTwist_eq, localTwist_eq, map_sub, LinearMap.sub_apply,
      beta_twist, map_smul D.β ((2 : ℚ_[2]) ^ m) X, map_add, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [key, map_sub, map_add, map_mul]

theorem isBoundary_add {v : Place D.F} {c₁ c₂ : (localModule D v).Two}
    (h₁ : B0198.Cohomology.IsBoundary c₁) (h₂ : B0198.Cohomology.IsBoundary c₂) :
    B0198.Cohomology.IsBoundary (c₁ + c₂) := by
  obtain ⟨b₁, hb₁, e₁⟩ := h₁
  obtain ⟨b₂, hb₂, e₂⟩ := h₂
  refine ⟨b₁ + b₂, hb₁.add hb₂, fun g h => ?_⟩
  simp only [Pi.add_apply, smul_add, ← e₁, ← e₂]
  abel

theorem isBoundary_neg {v : Place D.F} {c : (localModule D v).Two}
    (h : B0198.Cohomology.IsBoundary c) : B0198.Cohomology.IsBoundary (-c) := by
  obtain ⟨b, hb, e⟩ := h
  refine ⟨-b, hb.neg, fun g h => ?_⟩
  simp only [Pi.neg_apply, smul_neg, ← e]
  abel

theorem isBoundary_zero (v : Place D.F) :
    B0198.Cohomology.IsBoundary (0 : (localModule D v).Two) :=
  ⟨0, IsLocallyConstant.const 0, fun g h => by simp⟩

end B0198.Moment.Local
