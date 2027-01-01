module

public import B0199.Pieces.KummerParts

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField IntegralRepresentation FiniteGaloisModule Matrix

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  {A : CyclicRealization p F L} {m : ℕ} {σ τ : IntegralRepresentation p Gal(L/F) m}
  {P : LinearMap.BilinForm ℚ_[p] (SpaceP p m)} (hσ : ContinuousIntegral σ)
  (hτ : ContinuousIntegral τ) (hPP : IsPerfectIntegralPairing σ τ P) (q : PrimeIdeal F)
  (ψ : decomposition L (.inl q) →* Multiplicative (ZMod p))
  (ι₁ ι₂ : SpaceP p m →ₗ[ℚ_[p]] SpaceP p (2 * A.dimension * (p - 1)))
  (hι₁ : ∀ (d : decomposition L (.inl q)) x, ι₁ (σ.toFun d x) = A.twistAt (.inl q) ψ d (ι₁ x))
  (hι₂ : ∀ (d : decomposition L (.inl q)) y, ι₂ (τ.toFun d y) = A.twistAt (.inl q) ψ d (ι₂ y))
  (hPB : ∀ x y, P x y = weilD p A.weil (ι₁ x) (ι₂ y))
  (R : Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L (.inl q)))))
  (R' : Submodule ℚ_[p] (H1P p (τ.restrictTo (decomposition L (.inl q)))))

include hι₁ hι₂ hPB in
theorem orthogonal_of_propagated (a N : ℕ)
    (hΛ₁ : ∀ x ∈ integralCube p m, (p : ℚ_[p]) ^ a • ι₁ x ∈ A.latticeO)
    (hΛ₂ : ∀ y ∈ integralCube p m, ι₂ y ∈ A.dualLatticeO)
    (hK₁ : ∀ z : cocyclesP p (σ.restrictTo (decomposition L (.inl q))),
      Submodule.Quotient.mk z ∈ R → ∀ Z : cocyclesP p (A.twistAt (.inl q) ψ),
      (∀ d, Z.1 d = (p : ℚ_[p]) ^ a • ι₁ (z.1 d)) →
        Submodule.Quotient.mk Z ∈ A.twistKummer (.inl q) ψ)
    (hK₂ : ∀ z : cocyclesP p (τ.restrictTo (decomposition L (.inl q))),
      Submodule.Quotient.mk z ∈ R' → ∀ Z : cocyclesP p (A.twistAt (.inl q) ψ),
      (∀ d, Z.1 d = ι₂ (z.1 d)) → Submodule.Quotient.mk Z ∈ A.twistKummer (.inl q) ψ)
    (hcup : ∀ z₁ z₂ : cocyclesP p (A.twistAt (.inl q) ψ),
      Submodule.Quotient.mk z₁ ∈ A.twistKummer (.inl q) ψ →
      Submodule.Quotient.mk z₂ ∈ A.twistKummer (.inl q) ψ → (∀ d, z₁.1 d ∈ A.latticeO) →
      (∀ d, z₂.1 d ∈ A.dualLatticeO) → ∀ n : ℕ, 0 < n →
      ∃ b : decomposition L (.inl q) → ZMod (p ^ n), IsLocallyConstant b ∧ ∀ g h,
        reductionP p n ((p : ℚ_[p]) ^ (2 * N) *
          weilD p A.weil (z₁.1 g) (A.twistAt (.inl q) ψ g (z₂.1 h))) =
          b g + PadicInt.toZModPow n (cyclotomicP p L g.1) * b h - b (g * h))
    (n : ℕ) (c : (levelModule τ hτ n).H1 (decomposition L (.inl q)))
    (hc : c ∈ propagated hτ n _ R') :
    p ^ (a + 2 * N) • c ∈ (levelModule σ hσ n).orthogonalClasses p n (levelModule τ hτ n)
      (levelPairing hσ hτ hPP n) (.inl q) (propagated hσ n _ R) := by
  classical
  obtain ⟨z, hz, rfl⟩ := hc
  intro u w hu hw
  obtain ⟨zi, hzi, hzie⟩ := hu
  have h0 : IsCupBoundary (levelPairing hσ hτ hPP n) (reduceHom hσ n _ zi).1
      (p ^ (a + 2 * N) • reduceHom hτ n _ z).1 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      exact ⟨0, IsLocallyConstant.const 0, fun g h => Subsingleton.elim _ _⟩
    let Z₁ : cocyclesP p (A.twistAt (.inl q) ψ) := cocycleMapP p _ _ ((p : ℚ_[p]) ^ a • ι₁)
      (fun d x => by
        change (p : ℚ_[p]) ^ a • ι₁ (σ.toFun d x) = A.twistAt (.inl q) ψ d ((p : ℚ_[p]) ^ a • ι₁ x)
        rw [hι₁, map_smul]) zi.1
    let Z₂ : cocyclesP p (A.twistAt (.inl q) ψ) := cocycleMapP p _ _ ι₂ hι₂ z.1
    obtain ⟨b, hb, hbe⟩ := hcup Z₁ Z₂ (hK₁ zi.1 hzi Z₁ fun d => rfl) (hK₂ z.1 hz Z₂ fun d => rfl)
      (fun d => hΛ₁ _ (zi.2 d)) (fun d => hΛ₂ _ (z.2 d)) n hn
    refine ⟨b, hb, fun g h => ?_⟩
    rw [← hbe g h]
    have hzh : ((p ^ (a + 2 * N) : ℕ) • z.1.1 h) ∈ integralCube p m :=
      nsmul_mem_integralCube (z.2 h) _
    have e1 : (g : Gal(L/F)) • ((p ^ (a + 2 * N) • reduceHom hτ n _ z).1 h :
        (levelModule τ hτ n).M) = reduce n (τ.toFun g ((p ^ (a + 2 * N) : ℕ) • z.1.1 h)) := by
      rw [levelModule_smul, τ.reduce_apply g hzh, reduce_nsmul (z.2 h)]
      rfl
    change levelPairing hσ hτ hPP n (reduce n (zi.1.1 g)) _ = _
    rw [e1]
    change reductionP p n (P (lift (reduce n (zi.1.1 g)))
      (lift (reduce n (τ.toFun g ((p ^ (a + 2 * N) : ℕ) • z.1.1 h))))) = _
    rw [reductionP_pairing_eq hPP (zi.2 g) (lift_mem _)
      (τ.integral g _ hzh) (CongruentMod.lift_reduce (zi.2 g))
      (CongruentMod.lift_reduce (τ.integral g _ hzh))]
    congr 1
    rw [hPB, ← Nat.cast_smul_eq_nsmul ℚ_[p], map_smul, map_smul, hι₂]
    change _ = (p : ℚ_[p]) ^ (2 * N) * weilD p A.weil ((p : ℚ_[p]) ^ a • ι₁ (zi.1.1 g))
      (A.twistAt (.inl q) ψ g (ι₂ (z.1.1 h)))
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  refine isCupBoundary_of_mk_eq _ (levelPairing_smul hσ hτ hPP n) h0 hzie.symm ?_
  rw [hw]
  change p ^ (a + 2 * N) • (QuotientAddGroup.mk (reduceHom hτ n _ z) :
    (levelModule τ hτ n).H1 _) = _
  rw [← QuotientAddGroup.mk_nsmul]

section Levels

variable {G : Subgroup Gal(L/F)}

omit [NumberField F] in
theorem congruentMod_of_sub {n : ℕ} {x y t : SpaceP p m} (ht : t ∈ integralCube p m)
    (h : x - y = (p : ℚ_[p]) ^ n • t) : CongruentMod n x y := ⟨t, ht, h⟩

omit [NumberField F] in
theorem mk_eq_of_congruent {n : ℕ} (u₁ u₂ : (levelModule σ hσ n).cocycles G)
    (f₁ f₂ : G → SpaceP p m) (hf₂ : ∀ d, f₂ d ∈ integralCube p m)
    (hu₁ : ∀ d, u₁.1 d = reduce n (f₁ d))
    (hu₂ : ∀ d, u₂.1 d = reduce n (f₂ d)) (x : SpaceP p m) (hx : x ∈ integralCube p m)
    (h : ∀ d, CongruentMod n (f₁ d) (f₂ d + (σ.toFun d x - x))) :
    (QuotientAddGroup.mk u₁ : (levelModule σ hσ n).H1 G) = QuotientAddGroup.mk u₂ := by
  rw [QuotientAddGroup.eq]
  refine ⟨-reduce n x, fun d => ?_⟩
  have hσx := σ.integral d x hx
  have hdx : σ.toFun d x - x ∈ integralCube p m := sub_mem_integralCube hσx hx
  have hsum : f₂ d + (σ.toFun d x - x) ∈ integralCube p m :=
    fun i => norm_add_le_one p (hf₂ d i) (hdx i)
  have e := (h d).reduce_eq hsum
  change -u₁.1 d + u₂.1 d = _
  rw [hu₁, hu₂, e, reduce_add (hf₂ d) hdx, reduce_sub hσx hx, σ.reduce_apply d hx]
  change _ = σ.levelMatrix n d *ᵥ (-reduce n x) - -reduce n x
  rw [Matrix.mulVec_neg]
  abel

omit [NumberField F] in
theorem reduce_nsmul_lift {n : ℕ} (N : ℕ) (a : Fin m → ZMod (p ^ n)) :
    reduce n (N • lift a) = N • a := by
  rw [reduce_nsmul (lift_mem a), reduce_lift]

omit [NumberField F] in
def levelCocycleOf (n : ℕ) (f : G → SpaceP p m) (hf : IsLocallyConstant f)
    (hint : ∀ d, f d ∈ integralCube p m)
    (hcoc : ∀ g h, CongruentMod n (f (g * h)) (f g + σ.toFun g (f h))) :
    (levelModule σ hσ n).cocycles G :=
  ⟨fun d => reduce n (f d), hf.comp (fun x => reduce n x), fun g h => by
    change reduce n (f (g * h)) = reduce n (f g) + σ.levelMatrix n g *ᵥ reduce n (f h)
    rw [(hcoc g h).reduce_eq (y := f g + σ.toFun g (f h))
        (fun i => norm_add_le_one p (hint g i) (σ.integral g _ (hint h) i)),
      reduce_add (hint g) (σ.integral g _ (hint h)), σ.reduce_apply g (hint h)]⟩

end Levels

include hι₂ hPB in
theorem propagated_of_orthogonal (hD : TateDualityP A) (hKL : KummerLevelsP A)
    (hψ : IsLocallyConstant ψ) (a : ℕ)
    (π₁ π₂ : SpaceP p (2 * A.dimension * (p - 1)) →ₗ[ℚ_[p]] SpaceP p m)
    (hπ₁ : ∀ (d : decomposition L (.inl q)) w,
      π₁ (A.twistAt (.inl q) ψ d w) = σ.toFun d (π₁ w))
    (hπ₂ : ∀ (d : decomposition L (.inl q)) w,
      π₂ (A.twistAt (.inl q) ψ d w) = τ.toFun d (π₂ w))
    (hker : ∀ w y, weilD p A.weil w (ι₂ y) = weilD p A.weil (ι₁ (π₁ w)) (ι₂ y))
    (hπ₁Λ : ∀ w ∈ A.latticeO, π₁ w ∈ integralCube p m)
    (hπ₂Λ : ∀ w ∈ A.dualLatticeO, (p : ℚ_[p]) ^ a • π₂ w ∈ integralCube p m)
    (hπι : ∀ y, π₂ (ι₂ y) = y)
    (hΛ₂ : ∀ y ∈ integralCube p m, ι₂ y ∈ A.dualLatticeO)
    (hK₃ : ∀ Z : cocyclesP p (A.twistAt (.inl q) ψ),
      Submodule.Quotient.mk Z ∈ A.twistKummer (.inl q) ψ →
      ∀ z : cocyclesP p (σ.restrictTo (decomposition L (.inl q))),
      (∀ d, z.1 d = π₁ (Z.1 d)) → Submodule.Quotient.mk z ∈ R)
    (hK₄ : ∀ Z : cocyclesP p (A.twistAt (.inl q) ψ),
      Submodule.Quotient.mk Z ∈ A.twistKummer (.inl q) ψ →
      ∀ z : cocyclesP p (τ.restrictTo (decomposition L (.inl q))),
      (∀ d, z.1 d = (p : ℚ_[p]) ^ a • π₂ (Z.1 d)) → Submodule.Quotient.mk z ∈ R')
    (n : ℕ) (hn : 0 < n) (c : (levelModule τ hτ n).H1 (decomposition L (.inl q)))
    (hc : c ∈ (levelModule σ hσ n).orthogonalClasses p n (levelModule τ hτ n)
      (levelPairing hσ hτ hPP n) (.inl q) (propagated hσ n _ R)) :
    p ^ a • c ∈ propagated hτ n _ R' := by
  classical
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective c
  set W : decomposition L (.inl q) → SpaceP p (2 * A.dimension * (p - 1)) :=
    fun h => ι₂ (lift (w.1 h)) with hWdef
  have hWcong : ∀ g h, CongruentMod n (lift (w.1 (g * h))) (lift (w.1 g) +
      τ.toFun g (lift (w.1 h))) := by
    intro g h
    rw [w.2.2 g h]
    exact (congruentMod_lift_add _ _).trans ((CongruentMod.refl _ _).add
      (τ.congruentMod_lift_apply g _))
  have hWlev : A.IsLevelCocycle (.inl q) ψ A.dualLatticeO n W := by
    refine ⟨w.2.1.comp (fun a => ι₂ (lift a)), fun h => hΛ₂ _ (lift_mem _), fun g h => ?_⟩
    obtain ⟨t, ht, he⟩ := hWcong g h
    refine ⟨ι₂ t, hΛ₂ t ht, ?_⟩
    have e2 := congrArg ι₂ he
    rw [map_sub, map_add, map_smul, hι₂] at e2
    change ι₂ (lift (w.1 (g * h))) - ι₂ (lift (w.1 g)) -
      A.twistAt (.inl q) ψ g (ι₂ (lift (w.1 h))) = _
    rw [← e2]
    abel
  obtain ⟨N, hN⟩ := hKL
  obtain ⟨-, -, hK3c, hK4c⟩ := hN (.inl q) ψ hψ n hn
  obtain ⟨hlev₁, -, -, hiff₂⟩ := hD (.inl q) ψ hψ n hn
  have hWmem : W ∈ A.dualKummerLevel n (.inl q) ψ := by
    refine (hiff₂ W hWlev).mpr fun u hu => ?_
    obtain ⟨zu, hzuK, hzuΛ, m₀, hm₀, hzu⟩ := hK3c u hu
    have hul := hlev₁ u hu
    let zi : cocyclesP p (σ.restrictTo (decomposition L (.inl q))) :=
      cocycleMapP p _ _ π₁ hπ₁ zu
    have hziR : Submodule.Quotient.mk zi ∈ R := hK₃ zu hzuK zi fun d => rfl
    let ziI : σ.integralCocycles (decomposition L (.inl q)) := ⟨zi, fun d => hπ₁Λ _ (hzuΛ d)⟩
    let u₁ : (levelModule σ hσ n).cocycles (decomposition L (.inl q)) :=
      levelCocycleOf hσ n (fun d => π₁ (u d)) (hul.1.comp (fun x => π₁ x))
        (fun d => hπ₁Λ _ (hul.2.1 d))
        fun g h => by
          obtain ⟨t, ht, he⟩ := hul.2.2 g h
          refine ⟨π₁ t, hπ₁Λ t ht, ?_⟩
          rw [← hπ₁, ← map_add, ← map_sub, show u (g * h) - (u g + A.twistAt (.inl q) ψ g (u h)) =
            u (g * h) - u g - A.twistAt (.inl q) ψ g (u h) by abel, he, map_smul]
    have hu₁ : (QuotientAddGroup.mk u₁ : (levelModule σ hσ n).H1 _) =
        QuotientAddGroup.mk (reduceHom hσ n _ ziI) := by
      refine mk_eq_of_congruent hσ u₁ _ (fun d => π₁ (u d)) (fun d => π₁ (zu.1 d))
        (fun d => hπ₁Λ _ (hzuΛ d)) (fun d => rfl) (fun d => rfl)
        (π₁ m₀) (hπ₁Λ _ hm₀) fun d => ?_
      obtain ⟨t, ht, he⟩ := hzu d
      refine ⟨π₁ t, hπ₁Λ t ht, ?_⟩
      rw [← hπ₁, ← map_sub, ← map_add, ← map_sub, show u d - (zu.1 d +
        (A.twistAt (.inl q) ψ d m₀ - m₀)) = u d - zu.1 d - (A.twistAt (.inl q) ψ d m₀ - m₀) by
          abel, he, map_smul]
    obtain ⟨b, hb, hbe⟩ := hc u₁ w ⟨ziI, hziR, hu₁.symm⟩ rfl
    refine ⟨b, hb, fun g h => ?_⟩
    rw [← hbe g h]
    have hτw := τ.integral g _ (lift_mem (w.1 h))
    change reductionP p n (weilD p A.weil (u g) (A.twistAt (.inl q) ψ g (ι₂ (lift (w.1 h))))) =
      reductionP p n (P (lift (reduce n (π₁ (u g))))
        (lift (τ.levelMatrix n g *ᵥ (w.1 h : Fin m → ZMod (p ^ n)))))
    rw [reductionP_pairing_eq hPP (hπ₁Λ _ (hul.2.1 g)) (lift_mem _) hτw
      (CongruentMod.lift_reduce (hπ₁Λ _ (hul.2.1 g))) (τ.congruentMod_lift_apply g _),
      hPB, ← hι₂, hker]
  obtain ⟨z', hz'K, hz'Λ, m', hm', hz'⟩ := hK4c W hWmem
  let zj : cocyclesP p (τ.restrictTo (decomposition L (.inl q))) :=
    cocycleMapP p _ _ ((p : ℚ_[p]) ^ a • π₂) (fun d x => by
      change (p : ℚ_[p]) ^ a • π₂ (A.twistAt (.inl q) ψ d x) = τ.toFun d ((p : ℚ_[p]) ^ a • π₂ x)
      rw [hπ₂, map_smul]) z'
  have hzjR : Submodule.Quotient.mk zj ∈ R' := hK₄ z' hz'K zj fun d => rfl
  let zjI : τ.integralCocycles (decomposition L (.inl q)) := ⟨zj, fun d => hπ₂Λ _ (hz'Λ d)⟩
  refine ⟨zjI, hzjR, ?_⟩
  change QuotientAddGroup.mk (reduceHom hτ n _ zjI) = p ^ a • QuotientAddGroup.mk w
  rw [← QuotientAddGroup.mk_nsmul]
  symm
  have hpw : ∀ d, (p ^ a • w).1 d = reduce n ((p : ℚ_[p]) ^ a • π₂ (W d)) := fun d => by
    change p ^ a • w.1 d = reduce n ((p : ℚ_[p]) ^ a • π₂ (ι₂ (lift (w.1 d))))
    rw [hπι, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact (reduce_nsmul_lift (p ^ a) (w.1 d)).symm
  refine mk_eq_of_congruent hτ _ _ _ (fun d => zj.1 d) (fun d => hπ₂Λ _ (hz'Λ d)) hpw
    (fun d => rfl) ((p : ℚ_[p]) ^ a • π₂ m') (hπ₂Λ _ hm') fun d => ?_
  obtain ⟨t, ht, he⟩ := hz' d
  refine ⟨(p : ℚ_[p]) ^ a • π₂ t, hπ₂Λ t ht, ?_⟩
  have e2 := congrArg (fun y => (p : ℚ_[p]) ^ a • π₂ y) he
  simp only [map_sub, map_smul, hπ₂] at e2
  change (p : ℚ_[p]) ^ a • π₂ (W d) - ((p : ℚ_[p]) ^ a • π₂ (z'.1 d) +
    (τ.toFun d ((p : ℚ_[p]) ^ a • π₂ m') - (p : ℚ_[p]) ^ a • π₂ m')) = _
  rw [map_smul]
  linear_combination (norm := module) e2

end B0199.Cyclic
