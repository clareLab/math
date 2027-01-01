module

public import B0199.Moment.Main.ReductionBound
public import B0199.Moment.Main.ColumnReductions
public import B0199.Moment.Main.RepresentativeFiniteness

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter Polynomial

variable {D : Datum}

theorem intOp_commute (P : ℤ_[D.p][X]) {f : Module.End ℚ_[D.p] (SpaceP D.p D.n)}
    (hf : Commute (lam D) f) : Commute (intOp D P) f := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add]
    exact hP.add_left hQ
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, intOp_C, intOp_X]
    exact ((Commute.one_left f).smul_left _).mul_left (hf.pow_left n)

set_option linter.deprecated false in
theorem selmer_map (χ : PChar D.p D.F D.L) {e : Module.End ℚ_[D.p] (SpaceP D.p D.n)}
    (he : Function.Bijective e) (hρ : ∀ g, Commute e (D.ρ g)) (hZ : Commute e D.Z)
    (u : cocyclesP D.p (twistP D.p D.ρ D.Z χ.1))
    (hu : Submodule.Quotient.mk u ∈ selmerP D.p D.L D.ρ D.Z D.S D.C χ) :
    ∃ u' : cocyclesP D.p (twistP D.p D.ρ D.Z χ.1), (∀ g, u'.1 g = e (u.1 g)) ∧
      Submodule.Quotient.mk u' ∈ selmerP D.p D.L D.ρ D.Z D.S D.C χ := by
  have hcomm : ∀ (a : ℕ) g x, e ((D.Z ^ a * D.ρ g) x) = (D.Z ^ a * D.ρ g) (e x) := by
    intro a g x
    rw [← mul_apply_eq_comp, ((hZ.pow_right a).mul_right (hρ g)).eq, mul_apply_eq_comp]
  have htw : ∀ (ψ : Gal(D.L/D.F) → Multiplicative (ZMod D.p)) g x,
      e (twistP D.p D.ρ D.Z ψ g x) = twistP D.p D.ρ D.Z ψ g (e x) :=
    fun ψ g x => hcomm _ g x
  have hloc : ∀ (v : Place D.F) (ψ : decomposition D.L v →* Multiplicative (ZMod D.p)) d x,
      e (localTwistP D.p D.L D.ρ D.Z v ψ d x) = localTwistP D.p D.L D.ρ D.Z v ψ d (e x) :=
    fun v ψ d x => hcomm _ d.1 x
  let u' : cocyclesP D.p (twistP D.p D.ρ D.Z χ.1) :=
    ⟨fun g => e (u.1 g), ⟨e.continuous_of_finiteDimensional.comp u.2.1, fun g h => by
      show e (u.1 (g * h)) = e (u.1 g) + twistP D.p D.ρ D.Z χ.1 g (e (u.1 h))
      rw [u.2.2 g h, map_add, htw]⟩⟩
  refine ⟨u', fun g => rfl, ?_⟩
  let E : SpaceP D.p D.n ≃ₗ[ℚ_[D.p]] SpaceP D.p D.n := LinearEquiv.ofBijective e he
  have hE : ∀ x, E x = e x := fun x => rfl
  unfold selmerP at hu ⊢
  rw [Submodule.mem_iInf] at hu ⊢
  intro v
  have hv := hu v
  rw [Submodule.mem_comap] at hv ⊢
  unfold restrictionH1P at hv ⊢
  rw [Submodule.mapQ_apply] at hv ⊢
  by_cases hold : IsOld D.S v
  · rw [if_pos hold] at hv ⊢
    refine D.stable E (fun g x => ?_) (fun x => ?_) v _ _ _ (fun d => ?_) hv
    · rw [hE, hE, ← mul_apply_eq_comp, (hρ g).eq, mul_apply_eq_comp]
    · rw [hE, hE, ← mul_apply_eq_comp, hZ.eq, mul_apply_eq_comp]
    · rfl
  · rw [if_neg hold, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hv ⊢
    obtain ⟨x, hx⟩ := hv
    refine ⟨e x, fun d => ?_⟩
    have h1 := hx d
    change u.1 d.1 = _ at h1
    change e (u.1 d.1) = _
    rw [h1, map_sub, hloc]

theorem cocycle_scaled_mem {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T)
    {w : Gal(D.L/D.F) → SpaceP D.p D.n} (hw : Continuous w) :
    ∃ c : ℚ_[D.p], c ≠ 0 ∧ ∀ g, c • w g ∈ Lat D T := by
  obtain ⟨C, hC⟩ := (isCompact_range hw).isBounded.exists_norm_le
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_lat D T hT) 0 (zero_mem _)
  have pos : 0 < max C 0 + 1 := by positivity
  have hp1 : (D.p : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : D.p.Prime).one_lt)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε pos) hp1
  refine ⟨(D.p : ℚ_[D.p]) ^ k, pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : D.p.Prime).ne_zero),
    fun g => hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_pow, Padic.norm_p]
  have h1 : ‖w g‖ ≤ max C 0 + 1 := (hC _ ⟨g, rfl⟩).trans (by linarith [le_max_left C 0])
  calc ((D.p : ℝ)⁻¹) ^ k * ‖w g‖ ≤ ((D.p : ℝ)⁻¹) ^ k * (max C 0 + 1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ < ε := by rwa [lt_div_iff₀ pos] at hk

theorem lam_bijective : Function.Bijective (lam D) := by
  have e : ⇑(lam D) = ⇑(lamEquiv D 1) := funext fun x => by rw [lamEquiv_apply, pow_one]
  rw [e]
  exact (lamEquiv D 1).bijective

theorem bijective_of_lam_comp {f : Module.End ℚ_[D.p] (SpaceP D.p D.n)} {k : ℕ}
    (hf : ∀ x, (lam D ^ k) (f x) = (D.p : ℚ_[D.p]) • x) : Function.Bijective f := by
  have hinj : Function.Injective f := by
    intro x y hxy
    have h := congrArg (lam D ^ k) hxy
    rw [hf, hf] at h
    exact smul_right_injective _ (Nat.cast_ne_zero.2 (Fact.out : D.p.Prime).ne_zero) h
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

theorem one_le_allowedCount (hcount : Arith.CocycleCountP) (hfib : Arith.CharacterFibres)
    {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T) (χ : PChar D.p D.F D.L) :
    1 ≤ allowedCount D T χ := by
  have hsel : Submodule.Quotient.mk (0 : cocyclesP D.p (twistP D.p D.ρ D.Z χ.1)) ∈
      selmerP D.p D.L D.ρ D.Z D.S D.C χ := by
    rw [Submodule.Quotient.mk_zero]
    exact zero_mem _
  exact (Set.ncard_pos (representatives_finite hcount hfib hT χ 1)).2
    ⟨_, reduceCocycle_mem hT χ 0 hsel (fun _ => zero_mem _) 1⟩

set_option linter.deprecated false in
theorem pow_selmerRank_le (hcount : Arith.CocycleCountP) (hfib : Arith.CharacterFibres)
    {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T) (χ : PChar D.p D.F D.L) :
    D.p ^ selmerRankP D.p D.L D.ρ D.Z D.S D.C χ ≤ allowedCount D T χ ^ (D.p - 1) := by
  classical
  have hfin := representatives_finite hcount hfib hT χ 1
  set τw := twistP D.p D.ρ D.Z χ.1 with hτw
  let Zc : Submodule ℚ_[D.p] (Gal(D.L/D.F) → SpaceP D.p D.n) :=
    { carrier := {w | ∃ u : cocyclesP D.p τw,
        Submodule.Quotient.mk u ∈ selmerP D.p D.L D.ρ D.Z D.S D.C χ ∧ u.1 = w}
      add_mem' := by
        rintro w w' ⟨u, hu, rfl⟩ ⟨u', hu', rfl⟩
        exact ⟨u + u', by rw [Submodule.Quotient.mk_add]; exact add_mem hu hu', rfl⟩
      zero_mem' := ⟨0, by rw [Submodule.Quotient.mk_zero]; exact zero_mem _, rfl⟩
      smul_mem' := by
        rintro c w ⟨u, hu, rfl⟩
        exact ⟨c • u, by rw [Submodule.Quotient.mk_smul]; exact Submodule.smul_mem _ c hu,
          rfl⟩ }
  have hmap : ∀ {e : Module.End ℚ_[D.p] (SpaceP D.p D.n)}, Function.Bijective e →
      (∀ g, Commute e (D.ρ g)) → Commute e D.Z → ∀ w ∈ Zc, (fun g => e (w g)) ∈ Zc := by
    rintro e he hρ hZ w ⟨u, hu, rfl⟩
    obtain ⟨u', hu', hsel⟩ := selmer_map χ he hρ hZ u hu
    exact ⟨u', hsel, funext hu'⟩
  obtain ⟨Fp, hFp⟩ := p_eq_intOp_X_mul D
  obtain ⟨Gp, hGp⟩ := lam_pow_pred_intOp D
  have hlamF : ∀ x, lam D (intOp D Fp x) = (D.p : ℚ_[D.p]) • x := by
    intro x
    have h := congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f x) hFp
    simp only [map_mul, intOp_X, intOp_C, mul_apply_eq_comp, LinearMap.smul_apply,
      one_apply_eq_self, natCast_coe] at h
    exact h.symm
  have hlamh : ∀ x, (lam D ^ (D.p - 1)) x = (D.p : ℚ_[D.p]) • intOp D Gp x := by
    intro x
    have h := congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f x) hGp
    simp only [map_mul, map_pow, intOp_X, intOp_C, mul_apply_eq_comp, LinearMap.smul_apply,
      one_apply_eq_self, natCast_coe] at h
    exact h
  have hFb : Function.Bijective (intOp D Fp) :=
    bijective_of_lam_comp (k := 1) fun x => by rw [pow_one, hlamF]
  have hGb : Function.Bijective (intOp D Gp) := by
    have hinj : Function.Injective (intOp D Gp) := by
      intro x y hxy
      have h := congrArg (fun z => (D.p : ℚ_[D.p]) • z) hxy
      simp only [← hlamh] at h
      exact lam_pow_injective D _ h
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have hρl : ∀ g, Commute (lam D) (D.ρ g) := fun g => lam_commute_rho D g
  have hZl : Commute (lam D) D.Z := lam_commute_Z D
  set lamInv := ((lamUnit D)⁻¹ : (Module.End ℚ_[D.p] (SpaceP D.p D.n))ˣ).1 with hlamInv
  have hlli : ∀ x, lam D (lamInv x) = x := by
    intro x
    rw [← lamUnit_val, ← mul_apply_eq_comp, hlamInv, Units.mul_inv, one_apply_eq_self]
  have hlil : ∀ x, lamInv (lam D x) = x := by
    intro x
    rw [← lamUnit_val, ← mul_apply_eq_comp, hlamInv, Units.inv_mul, one_apply_eq_self]
  have hlib : Function.Bijective lamInv :=
    ⟨fun x y h => by rw [← hlli x, ← hlli y, h], fun y => ⟨lam D y, hlil y⟩⟩
  obtain ⟨C, hC⟩ := (isCompact_lat hT).isBounded.exists_norm_le
  let red : (Gal(D.L/D.F) → SpaceP D.p D.n) → Gal(D.L/D.F) → Residue D T 1 := fun w g =>
    if h : w g ∈ Lat D T then toResidue T 1 ⟨w g, h⟩ else 0
  have hred_eq : ∀ w (hw : ∀ g, w g ∈ Lat D T), red w = reduceCocycle T 1 w hw :=
    fun w hw => funext fun g => dif_pos (hw g)
  have hFlam : ∀ x, intOp D Fp (lam D x) = lam D (intOp D Fp x) := fun x => by
    rw [← mul_apply_eq_comp, (intOp_commute Fp (Commute.refl (lam D))).eq,
      mul_apply_eq_comp]
  have hred : ∀ w ∈ Zc, (∀ g, w g ∈ Lat D T) → red w ∈ representatives D T 1 χ := by
    rintro w ⟨u, hu, rfl⟩ hw
    rw [hred_eq _ hw]
    exact reduceCocycle_mem hT χ u hu hw 1
  have hfibre : ∀ w ∈ Zc, ∀ w' ∈ Zc, (∀ g, w g ∈ Lat D T) → (∀ g, w' g ∈ Lat D T) →
      red w = red w' → ∃ t ∈ Zc, (∀ g, t g ∈ Lat D T) ∧ ∀ g, w' g - w g = lam D (t g) := by
    intro w hw w' hw' iw iw' e
    refine ⟨fun g => lamInv (w' g - w g), hmap hlib (fun g => lamInv_commute_rho D g)
      (lamInv_commute_Z D) _ (Zc.sub_mem hw' hw), fun g => ?_, fun g => (hlli _).symm⟩
    have h := congrFun e g
    simp only [red, dif_pos (iw g), dif_pos (iw' g)] at h
    obtain ⟨y, hy, hyx⟩ := (toResidue_eq_iff T 1 _ _).1 h.symm
    have hyx' : lam D y = w' g - w g := by simpa using hyx
    show lamInv (w' g - w g) ∈ Lat D T
    rw [← hyx', hlil]
    exact hy
  have hbd : ∀ w ∈ Zc, ∃ c : ℚ_[D.p], c ≠ 0 ∧ ∀ g, c • w g ∈ Lat D T := by
    rintro w ⟨u, -, rfl⟩
    exact cocycle_scaled_mem hT u.2.1
  show D.p ^ Module.finrank ℚ_[D.p] (selmerP D.p D.L D.ρ D.Z D.S D.C χ) ≤
    (representatives D T 1 χ).ncard ^ (D.p - 1)
  by_cases hfd : FiniteDimensional ℚ_[D.p] (selmerP D.p D.L D.ρ D.Z D.S D.C χ)
  · let b := Module.finBasis ℚ_[D.p] (selmerP D.p D.L D.ρ D.Z D.S D.C χ)
    choose w hw using fun i => Submodule.Quotient.mk_surjective _ (b i).1
    refine lam_reduction_bound (ρ := τw) (Zc := Zc) (T := Lat D T) (lam := lam D)
      (hmap lam_bijective hρl hZl) (lat_lam D T) hlamF hFlam (lat_intOp D T Fp)
      (hmap hFb (fun g => intOp_commute Fp (hρl g)) (intOp_commute Fp hZl))
      hlamh (lat_intOp D T Gp) (hmap hGb (fun g => intOp_commute Gp (hρl g))
        (intOp_commute Gp hZl)) ⟨C, hC⟩ hbd (representatives D T 1 χ) hfin red hred hfibre
      (fun i => (w i).1) (fun i => ⟨w i, by rw [hw i]; exact (b i).2, rfl⟩) ?_
    rintro c ⟨x, hx⟩
    have zero : ∑ i, c i • b i = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      simp only [Submodule.coe_smul, ← hw, ← Submodule.Quotient.mk_smul]
      rw [show (∑ i, Submodule.Quotient.mk (c i • w i) : H1P D.p τw) =
          Submodule.Quotient.mk (∑ i, c i • w i) from (map_sum (Submodule.mkQ _) _ _).symm]
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨x, fun g => ?_⟩
      rw [← hx g]
      show ((∑ i, c i • w i : cocyclesP D.p τw) : Gal(D.L/D.F) → SpaceP D.p D.n) g = _
      rw [Submodule.coe_sum, Finset.sum_apply]
      rfl
    exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent c zero)
  · rw [Module.finrank_of_not_finite hfd, pow_zero]
    have h1 := one_le_allowedCount hcount hfib hT χ
    unfold allowedCount at h1
    exact Nat.one_le_pow _ _ (by omega)

theorem rpow_selmerRank_le (hcount : Arith.CocycleCountP) (hfib : Arith.CharacterFibres)
    {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T) (χ : PChar D.p D.F D.L) :
    (D.p : ℝ) ^ ((selmerRankP D.p D.L D.ρ D.Z D.S D.C χ : ℝ) / (D.p - 1)) ≤
      allowedCount D T χ := by
  set r := selmerRankP D.p D.L D.ρ D.Z D.S D.C χ
  set A := allowedCount D T χ
  have hp1 : 1 ≤ D.p := (Fact.out : D.p.Prime).one_lt.le
  have hq : (0 : ℝ) < (D.p : ℝ) - 1 := by
    have : (1 : ℝ) < D.p := by exact_mod_cast (Fact.out : D.p.Prime).one_lt
    linarith
  have hle : ((D.p : ℝ) ^ r) ≤ (A : ℝ) ^ (D.p - 1) := by
    exact_mod_cast pow_selmerRank_le hcount hfib hT χ
  have hp0 : (0 : ℝ) ≤ D.p := Nat.cast_nonneg _
  calc (D.p : ℝ) ^ ((r : ℝ) / (D.p - 1)) = ((D.p : ℝ) ^ r) ^ (1 / ((D.p : ℝ) - 1)) := by
        rw [← Real.rpow_natCast (D.p : ℝ) r, ← Real.rpow_mul hp0, mul_one_div]
    _ ≤ ((A : ℝ) ^ (D.p - 1)) ^ (1 / ((D.p : ℝ) - 1)) :=
        Real.rpow_le_rpow (by positivity) hle (by positivity)
    _ = A := by
        rw [← Real.rpow_natCast (A : ℝ) (D.p - 1), ← Real.rpow_mul (Nat.cast_nonneg _),
          Nat.cast_sub hp1, Nat.cast_one, mul_one_div_cancel hq.ne', Real.rpow_one]

end B0199.Moment

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField

def RankBoundP : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (χ : PChar D.p D.F D.L),
    (D.p : ℝ) ^ ((selmerRankP D.p D.L D.ρ D.Z D.S D.C χ : ℝ) / (D.p - 1)) ≤
      allowedCount D d.lattice χ

theorem rankBound (hcount : Arith.CocycleCountP) (hfib : Arith.CharacterFibres) :
    RankBoundP := fun _ d χ => rpow_selmerRank_le hcount hfib (lattice_stable d) χ

end B0199.Moment.Main
