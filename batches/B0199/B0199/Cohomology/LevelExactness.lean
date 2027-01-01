module

public import B0199.Cohomology.LevelSelmer

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}
  {σ : IntegralRepresentation p Gal(L/F) m} (hσ : ContinuousIntegral σ)

theorem isLocallyConstant_reduce {X : Type} [TopologicalSpace X] (n : ℕ) {f : X → SpaceP p m}
    (hf : Continuous f) (h1 : ∀ x, f x ∈ integralCube p m) :
    IsLocallyConstant fun x => reduce n (f x) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  have hall : ∀ᶠ y in 𝓝 x, ∀ i, reductionP p n (f y i) = reductionP p n (f x i) := by
    rw [eventually_all]
    intro i
    exact (IsLocallyConstant.iff_eventually_eq _).mp
      (isLocallyConstant_reductionP p n ((continuous_apply i).comp hf) fun y => h1 y i) x
  filter_upwards [hall] with y hy
  exact funext hy

theorem reduce_lift_level {n : ℕ} (a : (levelModule σ hσ n).M) :
    @Eq (Fin m → ZMod (p ^ n)) (reduce n (lift a)) a :=
  reduce_lift (show Fin m → ZMod (p ^ n) from a)

omit hσ in
theorem reduce_lift_cocycle_vec {n : ℕ} (a b c : Fin m → ZMod (p ^ n)) (g : Gal(L/F))
    (h : a = b + σ.levelMatrix n g *ᵥ c) :
    reduce n (lift a) = reduce n (lift b + σ.toFun g (lift c)) := by
  rw [reduce_lift, reduce_add (lift_mem _) (σ.integral _ _ (lift_mem _)),
    σ.reduce_apply _ (lift_mem _), reduce_lift, reduce_lift, h]

omit hσ in
theorem reduce_sub_lift {n : ℕ} (g : Gal(L/F)) (a : Fin m → ZMod (p ^ n)) :
    reduce n (σ.toFun g (lift a) - lift a) = σ.levelMatrix n g *ᵥ a - a := by
  rw [reduce_sub (σ.integral g _ (lift_mem a)) (lift_mem a), σ.reduce_apply g (lift_mem a),
    reduce_lift]

theorem reduce_lift_cocycle {n : ℕ} (a b c : (levelModule σ hσ n).M) (g : Gal(L/F))
    (h : a = b + g • c) : reduce n (lift a) = reduce n (lift b + σ.toFun g (lift c)) := by
  have h' : @Eq (Fin m → ZMod (p ^ n)) a
      ((show Fin m → ZMod (p ^ n) from b) + σ.levelMatrix n g *ᵥ c) := h
  exact reduce_lift_cocycle_vec a b c g h'

theorem congruentMod_lift_cocycle {n : ℕ} {H : Subgroup Gal(L/F)}
    (u : (levelModule σ hσ n).cocycles H) (g h : H) :
    CongruentMod n (lift (u.1 (g * h))) (lift (u.1 g) + σ.toFun g (lift (u.1 h))) := by
  refine CongruentMod.of_reduce_eq (lift_mem _)
    (fun i => norm_add_le_one p (lift_mem _ i) (σ.integral _ _ (lift_mem _) i)) ?_
  exact reduce_lift_cocycle hσ (u.1 (g * h)) (u.1 g) (u.1 h) g (u.2.2 g h)

theorem reduce_smul_sub_lift {n : ℕ} (g : Gal(L/F)) (a : (levelModule σ hσ n).M) :
    g • a - a = reduce n (σ.toFun g (lift a) - lift a) := by
  exact (reduce_sub_lift g a).symm

include hσ in
theorem continuous_toFun_apply (x : SpaceP p m) : Continuous fun g : Gal(L/F) => σ.toFun g x :=
  hσ.comp (Continuous.prodMk_left x)

def coboundaryIntegral (H : Subgroup Gal(L/F)) (t : SpaceP p m) (ht : t ∈ integralCube p m) :
    σ.integralCocycles H :=
  ⟨⟨fun h => σ.toFun h t - t, ((continuous_toFun_apply hσ t).comp continuous_subtype_val).sub
      continuous_const, fun g h => by
    change σ.toFun (g * h : Gal(L/F)) t - t = σ.toFun g t - t + σ.toFun g (σ.toFun h t - t)
    rw [σ.map_mul, mul_apply_eq_comp, map_sub]
    abel⟩, fun h => sub_mem_integralCube (σ.integral _ _ ht) ht⟩

variable [NumberField F]

theorem mem_levelConditions_of_mulH1 {S : Finset (PrimeIdeal F)}
    {R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))}
    (hun : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F), σ.toFun g = 1) {k n : ℕ}
    (hkn : k ≤ n) (v : Place F) (x : (levelModule σ hσ k).H1 (decomposition L v))
    (hx : mulH1 hσ hkn _ x ∈ levelConditions hσ S R n v) : x ∈ levelConditions hσ S R k v := by
  classical
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hpk : ((p : ℚ_[p]) ^ (n - k)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hprop : mulH1 hσ hkn _ (QuotientAddGroup.mk u) ∈
      propagated hσ n (decomposition L v) (R v) →
      (QuotientAddGroup.mk u : (levelModule σ hσ k).H1 _) ∈
        propagated hσ k (decomposition L v) (R v) := by
    intro hw
    obtain ⟨z, hz, hzu⟩ := hw
    change QuotientAddGroup.mk _ = QuotientAddGroup.mk _ at hzu
    rw [QuotientAddGroup.eq] at hzu
    obtain ⟨a, ha⟩ := hzu
    set t := lift a
    let z' : σ.integralCocycles (decomposition L v) := z + coboundaryIntegral hσ _ t (lift_mem a)
    have hz'c : ∀ g, CongruentMod n (z'.1.1 g) ((p : ℚ_[p]) ^ (n - k) • lift (u.1 g)) := by
      intro g
      have e0 := ha g
      rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply,
        neg_add_eq_iff_eq_add, reduce_smul_sub_lift hσ] at e0
      have e : mulVec hkn (u.1 g) = reduce n (z.1.1 g) + reduce n (σ.toFun g t - t) := e0
      rw [← reduce_add (z.2 g) (sub_mem_integralCube
        (σ.integral _ _ (lift_mem a)) (lift_mem a))] at e
      refine CongruentMod.of_reduce_eq (z'.2 g) (fun i => norm_mul_le_one p
        (norm_p_pow_le_one p _) (lift_mem _ i)) ?_
      exact e.symm
    let z'' : σ.integralCocycles (decomposition L v) :=
      ⟨((p : ℚ_[p]) ^ (n - k))⁻¹ • z'.1, fun g => by
        have h := (hz'c g)
        rw [show z'.1.1 g = (p : ℚ_[p]) ^ (n - k) • (((p : ℚ_[p]) ^ (n - k))⁻¹ • z'.1.1 g) by
          rw [smul_smul, mul_inv_cancel₀ hpk, one_smul]] at h
        have h' := h.div_pow (Nat.sub_le n k)
        exact h'.mem_integralCube (lift_mem _)⟩
    refine ⟨z'', ?_, ?_⟩
    · change Submodule.Quotient.mk (((p : ℚ_[p]) ^ (n - k))⁻¹ • (z.1 + _)) ∈ R v
      rw [Submodule.Quotient.mk_smul]
      refine (R v).smul_mem _ ?_
      have hcob : Submodule.Quotient.mk (coboundaryIntegral hσ (decomposition L v) t
          (lift_mem a)).1 = (0 : H1P p (σ.restrictTo (decomposition L v))) := by
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨t, fun g => rfl⟩
      rw [Submodule.Quotient.mk_add, hcob, add_zero]
      exact hz
    · change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
      congr 1
      refine Subtype.ext (funext fun g => ?_)
      change reduce k (((p : ℚ_[p]) ^ (n - k))⁻¹ • z'.1.1 g) = u.1 g
      have h := hz'c g
      rw [show z'.1.1 g = (p : ℚ_[p]) ^ (n - k) • (((p : ℚ_[p]) ^ (n - k))⁻¹ • z'.1.1 g) by
        rw [smul_smul, mul_inv_cancel₀ hpk, one_smul]] at h
      have h' := h.div_pow (Nat.sub_le n k)
      rw [Nat.sub_sub_self hkn] at h'
      rw [h'.reduce_eq (lift_mem _), reduce_lift_level]
  rcases v with q | w
  · by_cases hq : q ∈ S
    · simp only [levelConditions, hq, ↓reduceIte] at hx ⊢
      exact hprop hx
    · simp only [levelConditions, hq, ↓reduceIte] at hx ⊢
      obtain ⟨a, ha⟩ := hx _ rfl
      refine FiniteGaloisModule.mem_unramifiedClasses_of_rep _ q _ ⟨0, fun g hg => ?_⟩
      have e := ha g hg
      have hg1 := hun q hq g.1 hg
      change mulVec hkn (u.1 g) = σ.levelMatrix n g *ᵥ (show Fin m → ZMod (p ^ n) from a) -
        (show Fin m → ZMod (p ^ n) from a) at e
      rw [levelMatrix_eq_one_of_eq_one hg1, Matrix.one_mulVec, sub_self] at e
      change reduce n ((p : ℚ_[p]) ^ (n - k) • lift (u.1 g)) = 0 at e
      have hc : CongruentMod n ((p : ℚ_[p]) ^ (n - k) • lift (u.1 g))
          ((p : ℚ_[p]) ^ (n - k) • 0) := by
        rw [smul_zero]
        refine CongruentMod.of_reduce_eq (fun i => norm_mul_le_one p (norm_p_pow_le_one p _)
          (lift_mem _ i)) (fun i => by simp) ?_
        rw [e, reduce_zero]
      have hc' := hc.div_pow (Nat.sub_le n k)
      rw [Nat.sub_sub_self hkn] at hc'
      rw [smul_zero, sub_self, ← reduce_lift_level hσ (u.1 g), hc'.reduce_eq (fun i => by simp)]
      exact reduce_zero k
  · exact hprop hx

omit [NumberField F] in
theorem exists_mulH1_eq {j n : ℕ} (hjn : j ≤ n) (x : (levelModule σ hσ n).H1 ⊤)
    (hx : castH1 hσ hjn ⊤ x = 0) :
    ∃ x' : (levelModule σ hσ (n - j)).H1 ⊤, mulH1 hσ (Nat.sub_le n j) ⊤ x' = x := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hx' : FiniteGaloisModule.mapCocycles (castLevel hσ hjn) (castLevel_smul hσ hjn) ⊤ u ∈
      (levelModule σ hσ j).coboundaries ⊤ := (QuotientAddGroup.eq_zero_iff _).mp hx
  obtain ⟨a, ha⟩ := hx'
  set t := lift a
  have hpj : ((p : ℚ_[p]) ^ j) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  let V : (⊤ : Subgroup Gal(L/F)) → SpaceP p m := fun g =>
    ((p : ℚ_[p]) ^ j)⁻¹ • (lift (u.1 g) - (σ.toFun g t - t))
  have hVe : ∀ g, lift (u.1 g) - (σ.toFun g t - t) = (p : ℚ_[p]) ^ j • V g := fun g => by
    simp only [V, smul_smul, mul_inv_cancel₀ hpj, one_smul]
  have hVc : ∀ g, CongruentMod j (lift (u.1 g)) (σ.toFun g t - t) := by
    intro g
    refine CongruentMod.of_reduce_eq (lift_mem _)
      (sub_mem_integralCube (σ.integral _ _ (lift_mem a)) (lift_mem a)) ?_
    have e := ha g
    change castVec hjn (u.1 g) = (g : Gal(L/F)) • a - a at e
    rw [← reduce_smul_sub_lift hσ]
    exact e
  have hVint : ∀ g, V g ∈ integralCube p m := by
    intro g
    obtain ⟨s, hs, es⟩ := hVc g
    have : V g = s := by
      apply smul_right_injective _ hpj
      change (p : ℚ_[p]) ^ j • V g = (p : ℚ_[p]) ^ j • s
      rw [← hVe g, es]
    rw [this]
    exact hs
  have hUcont : Continuous fun g : (⊤ : Subgroup Gal(L/F)) => lift (u.1 g) :=
    (u.2.1.comp lift).continuous
  have hT : Continuous fun g : (⊤ : Subgroup Gal(L/F)) => σ.toFun g t - t :=
    ((continuous_toFun_apply hσ t).comp continuous_subtype_val).sub continuous_const
  have hVcont : Continuous V := by
    show Continuous fun g => ((p : ℚ_[p]) ^ j)⁻¹ • (lift (u.1 g) - (σ.toFun g t - t))
    exact (hUcont.sub hT).const_smul (((p : ℚ_[p]) ^ j)⁻¹)
  let v : (levelModule σ hσ (n - j)).cocycles ⊤ :=
    ⟨fun g => reduce (n - j) (V g), isLocallyConstant_reduce (n - j) hVcont hVint, fun g h => by
      change reduce (n - j) (V (g * h)) = reduce (n - j) (V g) +
        σ.levelMatrix (n - j) g *ᵥ reduce (n - j) (V h)
      rw [← σ.reduce_apply _ (hVint h), ← reduce_add (hVint g) (σ.integral _ _ (hVint h))]
      refine CongruentMod.reduce_eq (fun i => norm_add_le_one p (hVint g i)
        (σ.integral _ _ (hVint h) i)) (CongruentMod.div_pow hjn ?_)
      rw [← hVe, smul_add, ← hVe, ← map_smul, ← hVe]
      have hc := congruentMod_lift_cocycle hσ u g h
      have e : lift (u.1 g) + σ.toFun g (lift (u.1 h)) - (σ.toFun (g * h : Gal(L/F)) t - t) =
          (lift (u.1 g) - (σ.toFun g t - t)) + σ.toFun g (lift (u.1 h) - (σ.toFun h t - t)) := by
        rw [σ.map_mul, mul_apply_eq_comp, map_sub, map_sub]
        abel
      rw [← e]
      exact hc.sub (CongruentMod.refl n _)⟩
  refine ⟨QuotientAddGroup.mk v, ?_⟩
  change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
  rw [QuotientAddGroup.eq]
  refine ⟨reduce n t, fun g => ?_⟩
  rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply,
    ← reduce_lift_level hσ (u.1 g)]
  change @Eq (Fin m → ZMod (p ^ n)) (-mulVec (Nat.sub_le n j) (reduce (n - j) (V g)) +
    reduce n (lift (u.1 g))) (σ.levelMatrix n g *ᵥ reduce n t - reduce n t)
  have hVeg := hVe g
  have hUm : lift (u.1 g) ∈ integralCube p m := lift_mem _
  have htm : t ∈ integralCube p m := lift_mem a
  rw [mulVec_apply_reduce (Nat.sub_le n j) (hVint g), Nat.sub_sub_self hjn, ← hVeg]
  generalize lift (u.1 g) = Ug at hUm ⊢
  rw [reduce_sub hUm (sub_mem_integralCube (σ.integral _ _ htm) htm),
    reduce_sub (σ.integral _ _ htm) htm, σ.reduce_apply _ htm]
  abel

end B0199.Cyclic
