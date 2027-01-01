module

public import B0199.Pieces.Integral

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField IntegralRepresentation

namespace FiniteGaloisModule

variable {F L : Type} [Field F] [Field L] [Algebra F L] {X Y : FiniteGaloisModule F L} {p : ℕ}
  [Fact p.Prime] {n : ℕ} (e : X.M →+ Y.M →+ ZMod (p ^ n))
  (he : ∀ (g : Gal(L/F)) x y, e (g • x) (g • y) = PadicInt.toZModPow n (cyclotomicP p L g) * e x y)
  {H : Subgroup Gal(L/F)}

def IsCupBoundary (u : H → X.M) (w : H → Y.M) : Prop :=
  ∃ b : H → ZMod (p ^ n), IsLocallyConstant b ∧ ∀ g h,
    e (u g) ((g : Gal(L/F)) • w h) =
      b g + PadicInt.toZModPow n (cyclotomicP p L g.1) * b h - b (g * h)

theorem IsCupBoundary.add_right {u : H → X.M} {w w' : H → Y.M} (h₁ : IsCupBoundary e u w)
    (h₂ : IsCupBoundary e u w') : IsCupBoundary e u (w + w') := by
  obtain ⟨b₁, hb₁, e₁⟩ := h₁
  obtain ⟨b₂, hb₂, e₂⟩ := h₂
  refine ⟨b₁ + b₂, hb₁.add hb₂, fun g h => ?_⟩
  simp only [Pi.add_apply, smul_add, map_add, e₁, e₂]
  ring

theorem IsCupBoundary.add_left {u u' : H → X.M} {w : H → Y.M} (h₁ : IsCupBoundary e u w)
    (h₂ : IsCupBoundary e u' w) : IsCupBoundary e (u + u') w := by
  obtain ⟨b₁, hb₁, e₁⟩ := h₁
  obtain ⟨b₂, hb₂, e₂⟩ := h₂
  refine ⟨b₁ + b₂, hb₁.add hb₂, fun g h => ?_⟩
  simp only [Pi.add_apply, map_add, AddMonoidHom.add_apply, e₁, e₂]
  ring

include he in
theorem isCupBoundary_coboundary_right (u : X.cocycles H) (a : Y.M) :
    IsCupBoundary e u.1 fun h => (h : Gal(L/F)) • a - a := by
  refine ⟨fun g => -e (u.1 g) ((g : Gal(L/F)) • a), ?_, fun g h => ?_⟩
  · have h1 : IsLocallyConstant fun g : H => (u.1 g, (g : Gal(L/F)) • a) :=
      IsLocallyConstant.prodMk u.2.1 ((Y.orbit a).comp_continuous continuous_subtype_val)
    exact h1.comp fun x => -e x.1 x.2
  · beta_reduce
    rw [u.2.2 g h, map_add, AddMonoidHom.add_apply, Subgroup.coe_mul, mul_smul, he, smul_sub,
      map_sub]
    ring

include he in
theorem isCupBoundary_coboundary_left (a : X.M) (w : Y.cocycles H) :
    IsCupBoundary e (fun g => (g : Gal(L/F)) • a - a) w.1 := by
  refine ⟨fun g => e a (w.1 g), w.2.1.comp _, fun g h => ?_⟩
  have hw : (g : Gal(L/F)) • w.1 h = w.1 (g * h) - w.1 g := by
    rw [w.2.2 g h]
    abel
  rw [map_sub, AddMonoidHom.sub_apply, he, hw, map_sub]
  ring

include he in
theorem isCupBoundary_of_mk_eq {u u₀ : X.cocycles H} {w w₀ : Y.cocycles H}
    (h₀ : IsCupBoundary e u₀.1 w₀.1)
    (hu : (QuotientAddGroup.mk u : X.H1 H) = QuotientAddGroup.mk u₀)
    (hw : (QuotientAddGroup.mk w : Y.H1 H) = QuotientAddGroup.mk w₀) :
    IsCupBoundary e u.1 w.1 := by
  rw [QuotientAddGroup.eq] at hu hw
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hw
  have hu' : u.1 = u₀.1 + fun g : H => (g : Gal(L/F)) • (-a) - (-a) := funext fun g => by
    have := ha g
    change -u.1 g + u₀.1 g = _ at this
    rw [Pi.add_apply, smul_neg]
    rw [neg_add_eq_sub, sub_eq_iff_eq_add] at this
    rw [this]
    abel
  have hw' : w.1 = w₀.1 + fun g : H => (g : Gal(L/F)) • (-b) - (-b) := funext fun g => by
    have := hb g
    change -w.1 g + w₀.1 g = _ at this
    rw [Pi.add_apply, smul_neg]
    rw [neg_add_eq_sub, sub_eq_iff_eq_add] at this
    rw [this]
    abel
  have h1 : IsCupBoundary e u₀.1 w.1 := by
    rw [hw']
    exact h₀.add_right e (isCupBoundary_coboundary_right e he u₀ (-b))
  rw [hu']
  exact h1.add_left e (isCupBoundary_coboundary_left e he (-a) w)

end FiniteGaloisModule

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  {A : CyclicRealization p F L}
  (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))

section Kummer

variable (hEq : EquivarianceP A) (hF : FaltingsP A) (hK : TwistKummerEndP A)
include hEq hF hK

theorem mem_twistKummer_of_partConditions (k : Fin D.length) (v : Place F)
    (ψ : decomposition L v →* Multiplicative (ZMod p))
    (y : cocyclesP p (localTwistP p L (partRep A D k) (partOp A D k) v ψ))
    (hy : Submodule.Quotient.mk y ∈ partConditions A D k v ψ)
    (w : cocyclesP p (localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ))
    (hw : ∀ d, w.1 d = partInclusion A D k (y.1 d)) :
    Submodule.Quotient.mk w ∈ A.twistKummer v ψ := by
  obtain ⟨c, hc, hce⟩ := hy
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [h1MapP_mk, Submodule.Quotient.eq] at hce
  obtain ⟨x, hx⟩ := hce
  let Pu : cocyclesP p (localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ) :=
    cocycleMapP p _ _ (D.proj k)
    (twistP_intertwine p (ρ := fun d : decomposition L v => tensorD p A.rep d)
      (σ := fun d : decomposition L v => tensorD p A.rep d)
      (fun g x => (isEquivariantP_proj D k).1 g x) (isEquivariantP_proj D k).2 ψ) u
  have hPu : Submodule.Quotient.mk Pu ∈ A.twistKummer v ψ :=
    localMap_of_equivariant hEq hF hK (D.proj k) (isEquivariantP_proj D k) v ψ u Pu
      (fun _ => rfl) hc
  have heq : (Submodule.Quotient.mk w : H1P p (localTwistP p L (tensorD p A.rep)
      (zetaOp p (2 * A.dimension)) v ψ)) = Submodule.Quotient.mk Pu := by
    rw [Submodule.Quotient.eq]
    refine ⟨-partInclusion A D k x, fun d => ?_⟩
    have h1 := congrArg (partInclusion A D k) (hx d)
    change partInclusion A D k (partRetraction A D k (u.1 d) - y.1 d) =
      partInclusion A D k (localTwistP p L (partRep A D k) (partOp A D k) v ψ d x - x) at h1
    rw [map_sub, map_sub, partInclusion_retraction, partInclusion_twist] at h1
    change w.1 d - D.proj k (u.1 d) = localTwistP p L (tensorD p A.rep)
      (zetaOp p (2 * A.dimension)) v ψ d (-partInclusion A D k x) - (-partInclusion A D k x)
    rw [hw d, map_neg, ← neg_sub (D.proj k (u.1 d)), h1]
    abel
  rw [heq]
  exact hPu

theorem mem_partConditions_of_twistKummer (k : Fin D.length) (v : Place F)
    (ψ : decomposition L v →* Multiplicative (ZMod p))
    (E : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))))
    (hE : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) E)
    (z : cocyclesP p (A.twistAt v ψ)) (hz : Submodule.Quotient.mk z ∈ A.twistKummer v ψ)
    (w : cocyclesP p (localTwistP p L (partRep A D k) (partOp A D k) v ψ))
    (hw : ∀ d, w.1 d = partRetraction A D k (E (z.1 d))) :
    Submodule.Quotient.mk w ∈ partConditions A D k v ψ := by
  let Ez : cocyclesP p (A.twistAt v ψ) := cocycleMapP p _ _ E
    (twistP_intertwine p (ρ := fun d : decomposition L v => tensorD p A.rep d)
      (σ := fun d : decomposition L v => tensorD p A.rep d) (fun g x => hE.1 g x) hE.2 ψ) z
  have hEz : Submodule.Quotient.mk Ez ∈ A.twistKummer v ψ :=
    localMap_of_equivariant hEq hF hK E hE v ψ z Ez (fun _ => rfl) hz
  exact localMap_partRetraction A D k v ψ Ez w hw hEz

end Kummer

end B0199.Cyclic
