module

public import B0199.Moment.Arith.CocycleCount

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField IntermediateField
open scoped Classical Pointwise

def additiveHoms (N M : Type) [Mul N] [Add M] [TopologicalSpace N] : Set (N → M) :=
  {f | IsLocallyConstant f ∧ ∀ g h, f (g * h) = f g + f h}

theorem finite_of_cosets {G X : Type} [Group G] [Finite X] (N : Subgroup G) [N.FiniteIndex]
    (Z : Set (G → X)) (hres : ((fun z => z ∘ N.subtype) '' Z).Finite) (f : G → X → X → X)
    (hmul : ∀ z ∈ Z, ∀ r g, g ∈ N → z (r * g) = f r (z r) (z g)) : Z.Finite := by
  let Ψ : (G → X) → (N → X) × (G ⧸ N → X) := fun z => (z ∘ N.subtype, fun c => z c.out)
  refine Set.Finite.of_finite_image (f := Ψ)
    ((hres.prod (Set.finite_univ (α := G ⧸ N → X))).subset ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, Set.mem_univ _⟩
  · intro z hz z' hz' he
    simp only [Ψ, Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    funext g
    set c : G ⧸ N := QuotientGroup.mk g with hc
    have hn : c.out⁻¹ * g ∈ N := QuotientGroup.eq.mp ((QuotientGroup.out_eq' c).trans hc)
    have hg : g = c.out * (c.out⁻¹ * g) := by group
    have e1 : z (c.out⁻¹ * g) = z' (c.out⁻¹ * g) := congrFun h1 ⟨_, hn⟩
    rw [hg, hmul z hz _ _ hn, hmul z' hz' _ _ hn, congrFun h2 c, e1]

theorem additiveHoms_finite {p : ℕ} [hp : Fact p.Prime] (N : Type) [Group N]
    [TopologicalSpace N] (hN : (additiveHoms N (ZMod p)).Finite) :
    ∀ (k : ℕ) (M : Type) [AddCommGroup M] [Finite M], Nat.card M = p ^ k →
      (additiveHoms N M).Finite := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  intro k
  induction k with
  | zero =>
    intro M _ _ hM
    rw [pow_zero, Nat.card_eq_one_iff_unique] at hM
    have : Subsingleton M := hM.1
    exact Set.subsingleton_of_subsingleton.finite
  | succ k ih =>
    intro M _ _ hM
    have : Fintype M := Fintype.ofFinite M
    have hdvd : p ∣ Fintype.card M := by
      rw [← Nat.card_eq_fintype_card, hM]
      exact dvd_pow_self p (Nat.succ_ne_zero k)
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hdvd
    set M' := AddSubgroup.zmultiples x with hM'
    have hcardQ : Nat.card (M ⧸ M') = p ^ k := by
      have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup M'
      rw [hM, Nat.card_zmultiples, hx, pow_succ] at h1
      exact (Nat.eq_of_mul_eq_mul_right hp.out.pos h1).symm
    have hQ := ih (M ⧸ M') hcardQ
    have hmod : ∀ n : ℕ, (n % p) • x = n • x := by
      intro n
      have h := mod_addOrderOf_nsmul x n
      rwa [hx] at h
    let ι : ZMod p →+ M :=
      { toFun := fun j => j.val • x
        map_zero' := by simp
        map_add' := fun a b => by
          show (a + b).val • x = a.val • x + b.val • x
          rw [ZMod.val_add, hmod, add_nsmul] }
    have hιv : ∀ j, ι j = j.val • x := fun _ => rfl
    have hι : Function.Injective ι := by
      rw [injective_iff_map_eq_zero]
      intro j hj
      rw [hιv] at hj
      have h := addOrderOf_dvd_of_nsmul_eq_zero hj
      rw [hx] at h
      exact (ZMod.val_eq_zero j).mp (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt j))
    let φ : M → ZMod p := fun y => Classical.epsilon fun j => ι j = y
    have hφ : ∀ y ∈ M', ι (φ y) = y := by
      intro y hy
      obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
      refine Classical.epsilon_spec (p := fun j => ι j = m • x) ⟨(m : ZMod p), ?_⟩
      rw [← zsmul_one, map_zsmul, hιv, ZMod.val_one, one_nsmul]
    let π : M →+ M ⧸ M' := QuotientAddGroup.mk' M'
    refine Set.Finite.subset (hQ.biUnion (t := fun c => {f | f ∈ additiveHoms N M ∧
      (fun g => π (f g)) = c}) fun c _ => ?_) ?_
    · by_cases hne : ∃ f₀, f₀ ∈ additiveHoms N M ∧ (fun g => π (f₀ g)) = c
      · obtain ⟨f₀, hf₀, hc⟩ := hne
        refine ((hN.image fun d g => f₀ g + ι (d g))).subset ?_
        rintro f ⟨hf, hfc⟩
        have hmem : ∀ g, -f₀ g + f g ∈ M' := by
          intro g
          have e := congrFun (hc.trans hfc.symm) g
          exact (QuotientAddGroup.eq).mp e
        refine ⟨fun g => φ (-f₀ g + f g), ⟨hf₀.1.comp₂ hf.1 fun a b => φ (-a + b), ?_⟩, ?_⟩
        · intro g h
          apply hι
          rw [map_add, hφ _ (hmem _), hφ _ (hmem _), hφ _ (hmem _), hf.2, hf₀.2]
          abel
        · funext g
          show f₀ g + ι (φ (-f₀ g + f g)) = f g
          rw [hφ _ (hmem g)]
          abel
      · exact Set.finite_empty.subset fun f hf => hne ⟨f, hf⟩
    · intro f hf
      refine Set.mem_biUnion (x := fun g => π (f g)) ⟨hf.1.comp π, fun g h => ?_⟩ ⟨hf, rfl⟩
      show π (f (g * h)) = π (f g) + π (f h)
      rw [hf.2, map_add]

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L]

theorem finiteIndex_fixingSubgroup (E : IntermediateField F L) [FiniteDimensional F E] :
    E.fixingSubgroup.FiniteIndex :=
  have : Finite (Gal(L/F) ⧸ E.fixingSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ E.fixingSubgroup_isOpen
  Subgroup.finiteIndex_of_finite_quotient

theorem additiveHoms_decomposition_finite (hin : CoreInputs p) (q : PrimeIdeal F)
    (E : IntermediateField F L) [FiniteDimensional F E]
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ p ∧ ζ ∈ E) :
    (additiveHoms (E.fixingSubgroup.subgroupOf (decomposition L (.inl q))) (ZMod p)).Finite := by
  have : NumberField E := NumberField.of_module_finite F E
  have hEL : IsAlgClosure E L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) E⟩
  obtain ⟨ζ, hζp, hζE⟩ := hζ
  have hμ : ∃ ζ' : E, IsPrimitiveRoot ζ' p :=
    ⟨⟨ζ, hζE⟩, IsPrimitiveRoot.of_map_of_injective (f := algebraMap E L) hζp
      (algebraMap E L).injective⟩
  obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  set P := primeAbove L q with hPdef
  let Q : PrimeIdeal E := ⟨P.under (𝓞 E), inferInstance,
    Ideal.IsIntegral.under_ne_bot _ (Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot _)⟩
  have hPQ : P.LiesOver Q.asIdeal := ⟨rfl⟩
  obtain ⟨hP', hlies'⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) Q
  obtain ⟨σ, hσ⟩ := B0198.RamifiedCharacters.absolute_prime_conjugacy E L Q
    (primeAbove L Q) P hP' hlies' hP hPQ
  obtain ⟨inv, -, -, -, hloc⟩ := hin E L
  have hcard := (hloc Q hμ).2.2
  have hfin : Finite {a : decomposition L (.inl Q) →* Multiplicative (ZMod p) //
      IsLocallyConstant a} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  set D := decomposition L (.inl q) with hD
  set DQ := decomposition L (.inl Q) with hDQ
  set N1 := E.fixingSubgroup.subgroupOf D with hN1
  let res : Gal(L/E) → Gal(L/F) := fun x => x.restrictScalars F
  have hres : ∀ x, res x ∈ E.fixingSubgroup := fun x => (E.fixingSubgroupEquiv.symm x).2
  have hsmul : ∀ (x : Gal(L/E)) (I : Ideal (𝓞 L)), res x • I = x • I := fun _ _ => rfl
  set σF := res σ with hσF
  have hσP : σF • primeAbove L Q = P := by rw [hsmul]; exact hσ
  have hσP' : σF⁻¹ • P = primeAbove L Q := by rw [inv_smul_eq_iff, hσP]
  have hmemD : ∀ x : DQ, σF * res x.1 * σF⁻¹ ∈ D := by
    intro x
    show _ ∈ MulAction.stabilizer Gal(L/F) P
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hσP', hsmul x.1]
    have hx : x.1 • primeAbove L Q = primeAbove L Q := x.2
    rw [hx, hσP]
  have hmemE : ∀ x : DQ, σF * res x.1 * σF⁻¹ ∈ E.fixingSubgroup := fun x =>
    mul_mem (mul_mem (hres σ) (hres x.1)) (inv_mem (hres σ))
  let Θ : DQ → N1 := fun x => ⟨⟨σF * res x.1 * σF⁻¹, hmemD x⟩, hmemE x⟩
  have hΘmul : ∀ a b, Θ (a * b) = Θ a * Θ b := by
    intro a b
    apply Subtype.ext
    apply Subtype.ext
    show σF * res (a.1 * b.1) * σF⁻¹ = σF * res a.1 * σF⁻¹ * (σF * res b.1 * σF⁻¹)
    have e : res (a.1 * b.1) = res a.1 * res b.1 := AlgEquiv.ext fun _ => rfl
    rw [e]
    group
  have hΘs : Function.Surjective Θ := by
    intro y
    have hyE : y.1.1 ∈ E.fixingSubgroup := y.2
    have hyD : y.1.1 • P = P := y.1.2
    have hx0 : σF⁻¹ * y.1.1 * σF ∈ E.fixingSubgroup :=
      mul_mem (mul_mem (inv_mem (hres σ)) hyE) (hres σ)
    set x := E.fixingSubgroupEquiv ⟨_, hx0⟩ with hxdef
    have hxr : res x = σF⁻¹ * y.1.1 * σF := AlgEquiv.ext fun _ => rfl
    have hxQ : x ∈ DQ := by
      show _ ∈ MulAction.stabilizer Gal(L/E) (primeAbove L Q)
      rw [MulAction.mem_stabilizer_iff, ← hsmul, hxr, mul_smul, mul_smul, hσP, hyD, hσP']
    refine ⟨⟨x, hxQ⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    show σF * res x * σF⁻¹ = y.1.1
    rw [hxr]
    group
  have hΘc : Continuous Θ := by
    have h : Continuous fun x : DQ => σF * res x.1 * σF⁻¹ :=
      (continuous_const.mul ((continuous_restrictScalars E).comp continuous_subtype_val)).mul
        continuous_const
    exact (h.subtype_mk hmemD).subtype_mk _
  refine Set.Finite.of_finite_image (f := fun f => f ∘ Θ)
    ((Set.finite_range fun a : {a : DQ →* Multiplicative (ZMod p) // IsLocallyConstant a} =>
      fun x => Multiplicative.toAdd (a.1 x)).subset ?_) ?_
  · rintro _ ⟨f, hf, rfl⟩
    have hf1 : f 1 = 0 := by
      have h := hf.2 1 1
      rw [one_mul] at h
      exact left_eq_add.mp h
    let a : DQ →* Multiplicative (ZMod p) :=
      { toFun := fun x => Multiplicative.ofAdd (f (Θ x))
        map_one' := by
          show Multiplicative.ofAdd (f (Θ 1)) = 1
          have e : Θ 1 = 1 := by
            have h := hΘmul 1 1
            rw [one_mul] at h
            exact left_eq_mul.mp h
          rw [e, hf1, ofAdd_zero]
        map_mul' := fun x y => by
          show Multiplicative.ofAdd (f (Θ (x * y))) =
            Multiplicative.ofAdd (f (Θ x)) * Multiplicative.ofAdd (f (Θ y))
          rw [hΘmul, hf.2, ofAdd_add] }
    exact ⟨⟨a, (hf.1.comp_continuous hΘc).comp Multiplicative.ofAdd⟩, rfl⟩
  · intro f _ f' _ h
    funext y
    obtain ⟨x, rfl⟩ := hΘs y
    exact congrFun h x

end B0199.Moment.Arith
