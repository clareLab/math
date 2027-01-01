module

public import B0199.Moment.Local.KummerRepresentative
public import B0199.Moment.Local.CupReciprocity
public import B0198.Cohomology.Relative

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment

section Generic

variable (X : DiscreteModule)

theorem d₂_add (a a' : X.Two) : X.d₂ (a + a') = X.d₂ a + X.d₂ a' := by
  funext g h k
  simp only [DiscreteModule.d₂, Pi.add_apply, smul_add]
  abel

theorem d₂_neg (a : X.Two) : X.d₂ (-a) = -X.d₂ a := by
  funext g h k
  simp only [DiscreteModule.d₂, Pi.neg_apply, smul_neg]
  abel

theorem d₂_nsmul (n : ℕ) (a : X.Two) : X.d₂ (n • a) = n • X.d₂ a := by
  funext g h k
  simp only [DiscreteModule.d₂, Pi.smul_apply, smul_comm g n, nsmul_sub, nsmul_add]

end Generic

section Circle

variable (p : ℕ) [NeZero p]

@[expose] noncomputable def circleChar : ZMod p →+ Circle :=
  ZMod.lift p ⟨zmultiplesHom Circle (((1 : ℚ) / p : ℚ) : Circle), by
    change ((p : ℤ) • (((1 : ℚ) / p : ℚ) : Circle)) = 0
    rw [← AddCircle.coe_zsmul (p := (1 : ℚ)), zsmul_eq_mul, Int.cast_natCast,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne p))]
    exact AddCircle.coe_period (𝕜 := ℚ) (p := 1)⟩

theorem circleChar_apply (a : ZMod p) :
    circleChar p a = (((a.val : ℚ) / p : ℚ) : Circle) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Int.cast_natCast]
  rw [circleChar, ZMod.lift_coe]
  change ((a.val : ℤ) • (((1 : ℚ) / p : ℚ) : Circle)) = _
  rw [← AddCircle.coe_zsmul (p := (1 : ℚ)), zsmul_eq_mul, Int.cast_natCast, mul_one_div]

end Circle

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L]

section Representatives

omit [Fact p.Prime] in
theorem rootIncl_smul (g : (muModule p F L).G) (a : (muModule p F L).A) :
    rootIncl p L (g • a) = (show (unitsModule F L).G from g) •
      (show (unitsModule F L).A from rootIncl p L a) := by
  apply Additive.toMul.injective
  apply Units.ext
  rfl

omit [Fact p.Prime] in
theorem rootIncl_smul_restrict (H : Subgroup Gal(L/F)) (g : ((muModule p F L).restrict H).G)
    (a : ((muModule p F L).restrict H).A) :
    rootIncl p L (g • a) = (show ((unitsModule F L).restrict H).G from g) •
      (show ((unitsModule F L).restrict H).A from rootIncl p L a) := by
  apply Additive.toMul.injective
  apply Units.ext
  rfl

omit [Fact p.Prime] in
theorem rootIncl_alternating (a b c d : Additive (rootsOfUnity p L)) :
    rootIncl p L (a - b + c - d) =
      rootIncl p L a - rootIncl p L b + rootIncl p L c - rootIncl p L d := by
  rw [map_sub, map_add, map_sub]

omit [Fact p.Prime] in
theorem rootInclTwo_add (v : B0198.Arithmetic.Place F)
    (ω₁ ω₂ : ((muModule p F L).restrict (decomposition L v)).Two) :
    rootInclTwo p F L v (ω₁ + ω₂) = rootInclTwo p F L v ω₁ + rootInclTwo p F L v ω₂ := by
  funext g h
  exact map_add (rootIncl p L) (ω₁ g h) (ω₂ g h)

omit [Fact p.Prime] in
theorem rootInclTwo_neg (v : B0198.Arithmetic.Place F)
    (ω : ((muModule p F L).restrict (decomposition L v)).Two) :
    rootInclTwo p F L v (-ω) = -rootInclTwo p F L v ω := by
  funext g h
  exact map_neg (rootIncl p L) (ω g h)

omit [Fact p.Prime] in
theorem rootInclTwo_zero (v : B0198.Arithmetic.Place F) :
    rootInclTwo p F L v 0 = 0 := by
  funext g h
  exact map_zero (rootIncl p L)

omit [Fact p.Prime] in
theorem hasKummerRepresentative_zero {v : B0198.Arithmetic.Place F}
    {x : ((unitsModule F L).restrict (decomposition L v)).Two} (hx : IsBoundary x) :
    HasKummerRepresentative p F L v x 0 := by
  refine ⟨IsLocallyConstant.const 0, ?_, ?_⟩
  · funext g h k
    simp [DiscreteModule.d₂]
  · rw [rootInclTwo_zero, sub_zero]
    exact hx

omit [Fact p.Prime] in
theorem hasKummerRepresentative_add {v : B0198.Arithmetic.Place F}
    {x₁ x₂ : ((unitsModule F L).restrict (decomposition L v)).Two}
    {ω₁ ω₂ : ((muModule p F L).restrict (decomposition L v)).Two}
    (h₁ : HasKummerRepresentative p F L v x₁ ω₁) (h₂ : HasKummerRepresentative p F L v x₂ ω₂) :
    HasKummerRepresentative p F L v (x₁ + x₂) (ω₁ + ω₂) := by
  refine ⟨h₁.1.add h₂.1, ?_, ?_⟩
  · rw [d₂_add, h₁.2.1, h₂.2.1, add_zero]
  · rw [rootInclTwo_add]
    have e : x₁ + x₂ - (rootInclTwo p F L v ω₁ + rootInclTwo p F L v ω₂) =
        (x₁ - rootInclTwo p F L v ω₁) + (x₂ - rootInclTwo p F L v ω₂) := by abel
    rw [e]
    exact isBoundary_add h₁.2.2 h₂.2.2

omit [Fact p.Prime] in
theorem hasKummerRepresentative_neg {v : B0198.Arithmetic.Place F}
    {x : ((unitsModule F L).restrict (decomposition L v)).Two}
    {ω : ((muModule p F L).restrict (decomposition L v)).Two}
    (h : HasKummerRepresentative p F L v x ω) :
    HasKummerRepresentative p F L v (-x) (-ω) := by
  refine ⟨h.1.neg, ?_, ?_⟩
  · rw [d₂_neg, h.2.1, neg_zero]
  · rw [rootInclTwo_neg]
    have e : -x - -rootInclTwo p F L v ω = -(x - rootInclTwo p F L v ω) := by abel
    rw [e]
    exact isBoundary_neg h.2.2

omit [Fact p.Prime] in
theorem root_locallyConstant {X : Type} [TopologicalSpace X]
    (ω : X → Additive (rootsOfUnity p L)) (x : X → Additive Lˣ)
    (hx : ∀ a, rootIncl p L (ω a) = x a) (hc : IsLocallyConstant x) : IsLocallyConstant ω :=
  locallyConstant_of_factor hc fun a b e => rootIncl_injective (by rw [hx, hx]; exact e)

omit [Fact p.Prime] in
theorem root_cocycle (H : Subgroup Gal(L/F))
    (ω : ((muModule p F L).restrict H).Two) (x : ((unitsModule F L).restrict H).Two)
    (hx : ∀ g h, rootIncl p L (ω g h) = x g h) (hxd : ((unitsModule F L).restrict H).d₂ x = 0) :
    ((muModule p F L).restrict H).d₂ ω = 0 := by
  funext g h k
  have e : ((unitsModule F L).restrict H).d₂ x g h k = 0 := by rw [hxd]; rfl
  refine rootIncl_injective (((rootIncl_alternating (g • ω h k) (ω (g * h) k) (ω g (h * k))
    (ω g h)).trans ?_).trans (map_zero (rootIncl p L)).symm)
  rw [rootIncl_smul_restrict, hx, hx, hx, hx]
  exact e

omit [Fact p.Prime] in
theorem root_cocycle_global (ω : (muModule p F L).Two) (x : (unitsModule F L).Two)
    (hx : ∀ g h, rootIncl p L (ω g h) = x g h) (hxd : (unitsModule F L).d₂ x = 0) :
    (muModule p F L).d₂ ω = 0 := by
  funext g h k
  have e : (unitsModule F L).d₂ x g h k = 0 := by rw [hxd]; rfl
  refine rootIncl_injective (((rootIncl_alternating (g • ω h k) (ω (g * h) k) (ω g (h * k))
    (ω g h)).trans ?_).trans (map_zero (rootIncl p L)).symm)
  rw [rootIncl_smul, hx, hx, hx, hx]
  exact e

end Representatives

section Value

variable (p F L) in
@[expose] def kummerCycles : AddSubgroup (relativeCycles (localL F L)) where
  carrier := {z | z.val.1 = 0 ∧
    (∀ v, ∃ ω, HasKummerRepresentative p F L v (z.val.2 v) ω) ∧
    {v | ¬ IsBoundary (z.val.2 v)}.Finite}
  zero_mem' := ⟨rfl, fun v => ⟨0, hasKummerRepresentative_zero isBoundary_zero⟩,
    Set.finite_empty.subset fun v hv => hv isBoundary_zero⟩
  add_mem' := by
    rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
    refine ⟨?_, fun v => ?_, (ha3.union hb3).subset fun v hv => ?_⟩
    · change a.val.1 + b.val.1 = 0
      rw [ha1, hb1, add_zero]
    · obtain ⟨ω₁, h₁⟩ := ha2 v
      obtain ⟨ω₂, h₂⟩ := hb2 v
      exact ⟨ω₁ + ω₂, hasKummerRepresentative_add h₁ h₂⟩
    · by_contra hn
      rw [Set.mem_union, not_or] at hn
      exact hv (isBoundary_add (of_not_not hn.1) (of_not_not hn.2))
  neg_mem' := by
    rintro a ⟨ha1, ha2, ha3⟩
    refine ⟨?_, fun v => ?_, ha3.subset fun v hv => ?_⟩
    · change -a.val.1 = 0
      rw [ha1, neg_zero]
    · obtain ⟨ω, h⟩ := ha2 v
      exact ⟨-ω, hasKummerRepresentative_neg h⟩
    · intro hn
      exact hv (isBoundary_neg hn)

variable (p F L) in
@[expose] noncomputable def kummerValue
    (inv : ∀ v : B0198.Arithmetic.Place F,
      ((muModule p F L).restrict (decomposition L v)).Two →+ ZMod p)
    (v : B0198.Arithmetic.Place F) (x : ((unitsModule F L).restrict (decomposition L v)).Two) :
    ZMod p := by
  classical
  exact if h : ∃ ω, HasKummerRepresentative p F L v x ω then inv v h.choose else 0

variable (inv : ∀ v : B0198.Arithmetic.Place F,
    ((muModule p F L).restrict (decomposition L v)).Two →+ ZMod p)
  (hinv : ∀ v (b : ((muModule p F L).restrict (decomposition L v)).One),
    IsLocallyConstant b → inv v (((muModule p F L).restrict (decomposition L v)).d₁ b) = 0)

include hinv in
theorem kummerValue_eq {v : B0198.Arithmetic.Place F}
    {x : ((unitsModule F L).restrict (decomposition L v)).Two}
    {ω : ((muModule p F L).restrict (decomposition L v)).Two}
    (h : HasKummerRepresentative p F L v x ω) : kummerValue p F L inv v x = inv v ω := by
  classical
  unfold kummerValue
  split_ifs with he
  · exact invariant_eq_of_representatives inv hinv v x _ ω he.choose_spec h
  · exact absurd ⟨ω, h⟩ he

include hinv in
theorem kummerValue_of_boundary {v : B0198.Arithmetic.Place F}
    {x : ((unitsModule F L).restrict (decomposition L v)).Two} (hx : IsBoundary x) :
    kummerValue p F L inv v x = 0 := by
  rw [kummerValue_eq inv hinv (hasKummerRepresentative_zero hx), map_zero]

include hinv in
theorem kummerValue_support (z : kummerCycles p F L) :
    (Function.support fun v => kummerValue p F L inv v (z.val.val.2 v)).Finite :=
  z.2.2.2.subset fun _ hv hb => hv (kummerValue_of_boundary inv hinv hb)

include hinv in
theorem kummerValue_sum_add (a b : kummerCycles p F L) :
    ∑ᶠ v, kummerValue p F L inv v ((a + b).val.val.2 v) =
      ∑ᶠ v, kummerValue p F L inv v (a.val.val.2 v) +
        ∑ᶠ v, kummerValue p F L inv v (b.val.val.2 v) := by
  have hsum : ∀ v, kummerValue p F L inv v ((a + b).val.val.2 v) =
      kummerValue p F L inv v (a.val.val.2 v) + kummerValue p F L inv v (b.val.val.2 v) := by
    intro v
    obtain ⟨ω₁, h₁⟩ := a.2.2.1 v
    obtain ⟨ω₂, h₂⟩ := b.2.2.1 v
    rw [kummerValue_eq inv hinv h₁, kummerValue_eq inv hinv h₂, ← map_add]
    exact kummerValue_eq inv hinv (hasKummerRepresentative_add h₁ h₂)
  simp only [hsum]
  exact finsum_add_distrib (kummerValue_support inv hinv a) (kummerValue_support inv hinv b)

include hinv in
variable (p F L) in
@[expose] noncomputable def kummerCharacter : kummerCycles p F L →+ Circle :=
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  AddMonoidHom.mk' (fun z => circleChar p (∑ᶠ v, kummerValue p F L inv v (z.val.val.2 v)))
    (fun a b => by rw [kummerValue_sum_add inv hinv a b, map_add])

end Value

end B0199.Moment.Local
