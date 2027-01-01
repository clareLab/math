module

public import B0199.Realizations.Parts
public import B0199.Galois.Frobenius

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  (A : CyclicRealization p F L)

section Conditions

variable {A}

theorem isEquivariantP_tensorMap_endAction (hEq : EquivarianceP A) (u : A.Endomorphisms) :
    IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension))
      (tensorMap p (A.endAction u)) :=
  ⟨fun g x => by
    rw [tensorD_apply, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← tensorMap_mul, ← tensorMap_mul,
      hEq u g],
    fun x => (zetaOp_tensorMap p _ x).symm⟩

theorem isEquivariantP_zetaOp :
    IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) (zetaOp p (2 * A.dimension)) :=
  ⟨fun g x => zetaOp_tensorMap p (A.rep g) x, fun _ => rfl⟩

theorem localMap_of_equivariant (hEq : EquivarianceP A) (hF : FaltingsP A)
    (hK : TwistKummerEndP A) (E : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))))
    (hE : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) E) :
    LocalMapP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) (tensorD p A.rep)
      (zetaOp p (2 * A.dimension)) E A.twistKummer A.twistKummer := by
  have hZ : LocalMapP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) (tensorD p A.rep)
      (zetaOp p (2 * A.dimension)) (zetaOp p (2 * A.dimension)) A.twistKummer A.twistKummer :=
    hK _ (Or.inr rfl)
  have hgen : ∀ f ∈ (tensorMapAlgHom p).toLinearMap '' Set.range A.endAction,
      IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) f ∧
      LocalMapP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) (tensorD p A.rep)
        (zetaOp p (2 * A.dimension)) f A.twistKummer A.twistKummer := by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨isEquivariantP_tensorMap_endAction hEq u, hK _ (Or.inl ⟨u, rfl⟩)⟩
  have hterm : ∀ k : Fin (p - 1),
      IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension))
        (tensorMap p (centralizerCoefficient p E k) * zetaOp p (2 * A.dimension) ^ (k : ℕ)) ∧
      LocalMapP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) (tensorD p A.rep)
        (zetaOp p (2 * A.dimension))
        (tensorMap p (centralizerCoefficient p E k) * zetaOp p (2 * A.dimension) ^ (k : ℕ))
        A.twistKummer A.twistKummer := by
    intro k
    have hc := hF.2.1 _ (centralizerCoefficient_commute p A.rep E hE.1 k)
    have hmem : tensorMap p (centralizerCoefficient p E k) ∈ Submodule.span ℚ_[p]
        ((tensorMapAlgHom p).toLinearMap '' Set.range A.endAction) := by
      rw [Submodule.span_image]
      exact ⟨_, hc, rfl⟩
    have h1 := localMapP_of_mem_span _ hgen hmem
    have hpow := isEquivariantP_pow (isEquivariantP_zetaOp (A := A)) (k : ℕ)
    exact ⟨h1.1.mul hpow, localMapP_mul hpow h1.2 (localMapP_pow isEquivariantP_zetaOp hZ _)⟩
  rw [eq_sum_of_commute_zetaOp p E hE.2]
  exact (localMapP_sum Finset.univ _ (fun k _ => (hterm k).1) (fun k _ => (hterm k).2)).2

end Conditions

theorem continuous_tensorD (hc : ContinuityP A) :
    Continuous fun x : Gal(L/F) × SpaceP p (2 * A.dimension * (p - 1)) =>
      tensorD p A.rep x.1 x.2 := by
  have h1 : Continuous (tensorColumns p (2 * A.dimension)).symm :=
    LinearMap.continuous_of_finiteDimensional (tensorColumns p (2 * A.dimension)).symm.toLinearMap
  have h2 : Continuous (tensorColumns p (2 * A.dimension)) :=
    LinearMap.continuous_of_finiteDimensional (tensorColumns p (2 * A.dimension)).toLinearMap
  have h3 : Continuous fun x : Gal(L/F) × SpaceP p (2 * A.dimension * (p - 1)) =>
      fun j => A.rep x.1 (tensorColumns p (2 * A.dimension) x.2 j) :=
    continuous_pi fun j => hc.comp (continuous_fst.prodMk
      ((continuous_apply j).comp (h2.comp continuous_snd)))
  exact h1.comp h3

section PartHypotheses

variable
  (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
  (i : Fin D.length)

theorem continuous_partRep (hc : ContinuityP A) :
    Continuous fun x : Gal(L/F) × SpaceP p (Module.finrank ℚ_[p] (D.part i)) =>
      partRep A D i x.1 x.2 :=
  continuous_restrictRep p (D.mem i) (D.proj_self i) (part_stable A D i).1 (continuous_tensorD A hc)

theorem partOp_commute (g : Gal(L/F)) :
    partOp A D i * partRep A D i g = partRep A D i g * partOp A D i := by
  refine LinearMap.ext fun y => partInclusion_injective A D i ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, partInclusion_op, partInclusion_rep, partInclusion_rep,
    partInclusion_op, tensorD_apply, zetaOp_tensorMap]

theorem aeval_partOp : Polynomial.aeval (partOp A D i) (Polynomial.cyclotomic p ℚ_[p]) = 0 :=
  aeval_restrictOp_eq_zero p (D.mem i) (D.proj_self i) (part_stable A D i).2
    (aeval_zetaOp_cyclotomic p)

theorem semisimpleP_part : SemisimpleP p (partRep A D i) (partOp A D i) := by
  intro W hW hWZ
  rcases partRep_simple A D i W hW hWZ with h | h
  · subst h
    exact ⟨⊤, isCompl_bot_top, fun _ _ _ => Submodule.mem_top, fun _ _ => Submodule.mem_top⟩
  · subst h
    refine ⟨⊥, isCompl_top_bot, fun g x hx => ?_, fun x hx => ?_⟩
    · rw [Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]
    · rw [Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]

theorem unramifiedOutsideP_part (hN : NeronOggShafarevichP A) :
    UnramifiedOutsideP p L (partRep A D i) A.badPrimes := by
  intro q hq P hP hPq g hg
  refine LinearMap.ext fun y => partInclusion_injective A D i ?_
  rw [partInclusion_rep, tensorD_apply, hN.2 q hq P hP hPq g hg, tensorMap_one]
  rfl

theorem noRootFrobenius_part (hW : WeilBoundP A) :
    NoRootFrobenius p L (partRep A D i) (partOp A D i) A.badPrimes := by
  intro q hq P hP hPq φ hφ k y hy
  obtain ⟨f, hf, hroots⟩ := hW q hq P hP hPq φ hφ
  have hN : (Ideal.absNorm q.asIdeal : ℝ) ≠ 1 := by
    rw [Ne, Nat.cast_eq_one, Ideal.absNorm_eq_one_iff]
    exact q.isPrime.ne_top
  have hx : tensorMap p (A.rep φ) (partInclusion A D i y) =
      (zetaOp p (2 * A.dimension) ^ k) (partInclusion A D i y) := by
    rw [← tensorD_apply, ← partInclusion_rep, hy, pow_intertwine p (partInclusion_op A D i)]
  have h0 := eq_zero_of_tensorMap_eq_zetaOp_pow p (A.rep φ) f hf _ hN hroots k _ hx
  exact partInclusion_injective A D i (h0.trans (map_zero _).symm)

def partConjugate (e : Module.End ℚ_[p] (SpaceP p (Module.finrank ℚ_[p] (D.part i)))) :
    Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))) :=
  partInclusion A D i ∘ₗ e ∘ₗ partRetraction A D i

theorem partConjugate_apply (e : Module.End ℚ_[p] (SpaceP p (Module.finrank ℚ_[p] (D.part i))))
    (x : SpaceP p (2 * A.dimension * (p - 1))) :
    partConjugate A D i e x = partInclusion A D i (e (partRetraction A D i x)) := rfl

theorem isEquivariantP_partConjugate
    (e : Module.End ℚ_[p] (SpaceP p (Module.finrank ℚ_[p] (D.part i))))
    (he : ∀ g y, e (partRep A D i g y) = partRep A D i g (e y))
    (hZ : ∀ y, e (partOp A D i y) = partOp A D i (e y)) :
    IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) (partConjugate A D i e) :=
  ⟨fun g x => by rw [partConjugate_apply, partConjugate_apply, partRetraction_rep, he,
      partInclusion_rep],
    fun x => by rw [partConjugate_apply, partConjugate_apply, partRetraction_op, hZ,
      partInclusion_op]⟩

set_option maxHeartbeats 2000000 in
theorem stableP_part (hEq : EquivarianceP A) (hF : FaltingsP A) (hK : TwistKummerEndP A) :
    StableP p L (partRep A D i) (partOp A D i) (partConditions A D i) := by
  intro e he hZ v ψ u w hw hu
  obtain ⟨c, hc, hcu⟩ := hu
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hE := isEquivariantP_partConjugate A D i e.toLinearMap (fun g y => he g y) hZ
  have hEint := localTwistP_intertwine hE v ψ
  have hz' := localMap_of_equivariant hEq hF hK _ hE v ψ z
    (cocycleMapP p _ _ (partConjugate A D i e.toLinearMap) hEint z) (fun _ => rfl) hc
  refine ⟨_, hz', ?_⟩
  have heint : ∀ d y, e.toLinearMap (localTwistP p L (partRep A D i) (partOp A D i) v ψ d y) =
      localTwistP p L (partRep A D i) (partOp A D i) v ψ d (e.toLinearMap y) :=
    twistP_intertwine p (ρ := fun d : decomposition L v => partRep A D i d)
      (σ := fun d : decomposition L v => partRep A D i d) (fun g y => he g y) hZ ψ
  have h1 := congrArg (h1MapP p _ _ e.toLinearMap heint) hcu
  simp only [h1MapP_mk] at h1
  rw [h1MapP_mk]
  have hw' : (Submodule.Quotient.mk w : H1P p (localTwistP p L (partRep A D i) (partOp A D i) v ψ))
      = Submodule.Quotient.mk (cocycleMapP p _ _ e.toLinearMap heint u) := by
    congr 1
    exact Subtype.ext (funext fun d => hw d)
  rw [hw', ← h1]
  congr 1
  refine Subtype.ext (funext fun d => ?_)
  rw [cocycleMapP_apply, cocycleMapP_apply, cocycleMapP_apply, cocycleMapP_apply,
    partConjugate_apply, partRetraction_inclusion]

end PartHypotheses

end B0199.Cyclic
