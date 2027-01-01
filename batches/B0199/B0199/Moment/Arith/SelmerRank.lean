module

public import B0199.Moment.Arith.TwistedCocycles
public import B0199.Moment.Arith.CharacterFibres
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField IntermediateField
open scoped Classical Pointwise

section Reduction

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def unitBall : Set (Fin n → ℚ_[p]) := {x | ∀ i, ‖x i‖ ≤ 1}

def residueVec (x : Fin n → ℚ_[p]) : Fin n → ZMod p := fun i => padicResidue (x i)

def liftVec (y : Fin n → ZMod p) : Fin n → ℚ_[p] := fun i => ((y i).val : ℚ_[p])

theorem liftVec_mem (y : Fin n → ZMod p) : liftVec y ∈ unitBall :=
  fun _ => norm_natCast_le_one' _

theorem residueVec_liftVec (y : Fin n → ZMod p) : residueVec (liftVec y) = y := by
  funext i
  show padicResidue ((y i).val : ℚ_[p]) = y i
  rw [padicResidue_natCast, ZMod.natCast_zmod_val]

theorem add_mem_unitBall {x y : Fin n → ℚ_[p]} (hx : x ∈ unitBall) (hy : y ∈ unitBall) :
    x + y ∈ unitBall := fun i => norm_add_le_one (hx i) (hy i)

theorem residueVec_add {x y : Fin n → ℚ_[p]} (hx : x ∈ unitBall) (hy : y ∈ unitBall) :
    residueVec (x + y) = residueVec x + residueVec y := by
  funext i
  exact padicResidue_add (hx i) (hy i)

theorem residueVec_zero : residueVec (0 : Fin n → ℚ_[p]) = 0 :=
  funext fun _ => padicResidue_zero

theorem norm_le_inv_of_lt_one {a : ℚ_[p]} (h : ‖a‖ < 1) : ‖a‖ ≤ (p : ℝ)⁻¹ := by
  have h' := (Padic.norm_le_pow_iff_norm_lt_pow_add_one a (-1)).mpr (by simpa using h)
  simpa using h'

theorem residueVec_map_eq (f : Module.End ℚ_[p] (Fin n → ℚ_[p]))
    (hf : ∀ x ∈ unitBall, f x ∈ unitBall) {x x' : Fin n → ℚ_[p]} (hx : x ∈ unitBall)
    (hx' : x' ∈ unitBall) (h : residueVec x = residueVec x') :
    residueVec (f x) = residueVec (f x') := by
  have hd : ∀ i, ‖x i - x' i‖ < 1 := by
    intro i
    have hi : ‖x i - x' i‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact norm_add_le_one (hx i) (by rw [norm_neg]; exact hx' i)
    rw [← padicResidue_eq_zero_iff hi]
    have e1 : padicResidue (x i) = padicResidue (x' i) := congrFun h i
    have e2 : padicResidue (x i) = padicResidue (x' i) + padicResidue (x i - x' i) := by
      rw [← padicResidue_add (hx' i) hi, add_sub_cancel]
    rw [e1] at e2
    exact left_eq_add.mp e2
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp' : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set z : Fin n → ℚ_[p] := (p : ℚ_[p])⁻¹ • (x - x') with hz
  have hzB : z ∈ unitBall := by
    intro i
    rw [hz, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Padic.norm_p, inv_inv,
      Pi.sub_apply]
    calc (p : ℝ) * ‖x i - x' i‖ ≤ p * (p : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (norm_le_inv_of_lt_one (hd i)) hp'.le
      _ = 1 := mul_inv_cancel₀ hp'.ne'
  have hxz : x = x' + (p : ℚ_[p]) • z := by
    rw [hz, smul_smul, mul_inv_cancel₀ hp0, one_smul, add_sub_cancel]
  funext i
  apply padicResidue_eq_of_norm_sub_lt
  rw [hxz, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left,
    norm_mul, Padic.norm_p]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  calc (p : ℝ)⁻¹ * ‖f z i‖ ≤ (p : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (hf z hzB i) (by positivity)
    _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hp1

def reduceEnd (f : Module.End ℚ_[p] (Fin n → ℚ_[p])) (hf : ∀ x ∈ unitBall, f x ∈ unitBall) :
    AddMonoid.End (Fin n → ZMod p) where
  toFun y := residueVec (f (liftVec y))
  map_zero' := by
    have e : liftVec (0 : Fin n → ZMod p) = 0 := by
      funext i
      simp [liftVec]
    show residueVec (f (liftVec 0)) = 0
    rw [e, map_zero, residueVec_zero]
  map_add' y y' := by
    have e : residueVec (liftVec (y + y')) = residueVec (liftVec y + liftVec y') := by
      rw [residueVec_liftVec, residueVec_add (liftVec_mem y) (liftVec_mem y'),
        residueVec_liftVec, residueVec_liftVec]
    show residueVec (f (liftVec (y + y'))) =
      residueVec (f (liftVec y)) + residueVec (f (liftVec y'))
    rw [residueVec_map_eq f hf (liftVec_mem _) (add_mem_unitBall (liftVec_mem y)
      (liftVec_mem y')) e, map_add, residueVec_add (hf _ (liftVec_mem y)) (hf _ (liftVec_mem y'))]

theorem reduceEnd_apply (f : Module.End ℚ_[p] (Fin n → ℚ_[p]))
    (hf : ∀ x ∈ unitBall, f x ∈ unitBall) {x : Fin n → ℚ_[p]} (hx : x ∈ unitBall) :
    reduceEnd f hf (residueVec x) = residueVec (f x) :=
  residueVec_map_eq f hf (liftVec_mem _) hx (residueVec_liftVec _)

theorem reduceEnd_congr {f g : Module.End ℚ_[p] (Fin n → ℚ_[p])} (h : f = g)
    (hf : ∀ x ∈ unitBall, f x ∈ unitBall) (hg : ∀ x ∈ unitBall, g x ∈ unitBall) :
    reduceEnd f hf = reduceEnd g hg := by
  subst h
  rfl

theorem reduceEnd_mul (f g : Module.End ℚ_[p] (Fin n → ℚ_[p]))
    (hf : ∀ x ∈ unitBall, f x ∈ unitBall) (hg : ∀ x ∈ unitBall, g x ∈ unitBall)
    (hfg : ∀ x ∈ unitBall, (f * g) x ∈ unitBall) :
    reduceEnd (f * g) hfg = reduceEnd f hf * reduceEnd g hg := by
  refine AddMonoidHom.ext fun y => ?_
  show residueVec (f (g (liftVec y))) = reduceEnd f hf (residueVec (g (liftVec y)))
  rw [reduceEnd_apply f hf (hg _ (liftVec_mem y))]

theorem reduceEnd_one (h : ∀ x ∈ unitBall, (1 : Module.End ℚ_[p] (Fin n → ℚ_[p])) x ∈ unitBall) :
    reduceEnd 1 h = 1 :=
  AddMonoidHom.ext fun y => residueVec_liftVec y

theorem pow_mem_unitBall (f : Module.End ℚ_[p] (Fin n → ℚ_[p]))
    (hf : ∀ x ∈ unitBall, f x ∈ unitBall) (k : ℕ) : ∀ x ∈ unitBall, (f ^ k) x ∈ unitBall := by
  induction k with
  | zero => exact fun x hx => hx
  | succ k ih =>
    intro x hx
    rw [pow_succ]
    exact ih _ (hf x hx)

theorem reduceEnd_pow (f : Module.End ℚ_[p] (Fin n → ℚ_[p]))
    (hf : ∀ x ∈ unitBall, f x ∈ unitBall) (k : ℕ) :
    reduceEnd (f ^ k) (pow_mem_unitBall f hf k) = reduceEnd f hf ^ k := by
  induction k with
  | zero =>
    rw [reduceEnd_congr (pow_zero f) _ fun x hx => hx, reduceEnd_one, pow_zero]
  | succ k ih =>
    rw [reduceEnd_congr (pow_succ f k) _ fun x hx => pow_mem_unitBall f hf k _ (hf x hx),
      reduceEnd_mul _ _ (pow_mem_unitBall f hf k) hf, ih, pow_succ]

theorem isLocallyConstant_residueVec {X : Type} [TopologicalSpace X] (h : X → (Fin n → ℚ_[p]))
    (hc : Continuous h) : IsLocallyConstant fun x => residueVec (h x) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro y
  have e : (fun x => residueVec (h x)) ⁻¹' {y} = ⋂ i, {x | padicResidue (h x i) = y i} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact funext_iff
  rw [e]
  exact isOpen_iInter_of_finite fun i =>
    (isLocallyConstant_padicResidue.comp_continuous ((continuous_apply i).comp hc)).isOpen_fiber
      (y i)

end Reduction

section Selmer

variable {p : ℕ} [hp : Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L]
  [Algebra F L] [IsAlgClosure F L] {n : ℕ}

theorem selmer_vanish_inertia (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditionsP p L ρ Z) (hunr : UnramifiedOutsideP p L ρ S) (χ : PChar p F L)
    (u : cocyclesP p (twistP p ρ Z χ.1))
    (hu : Submodule.Quotient.mk u ∈ selmerP p L ρ Z S C χ) (q : PrimeIdeal F) (hqS : q ∉ S)
    (hχ : ∀ g ∈ (primeAbove L q).inertia Gal(L/F), χ.1 g = 1) :
    ∀ g ∈ (primeAbove L q).inertia Gal(L/F), u.1 g = 0 := by
  intro g hg
  have h := (Submodule.mem_iInf _).mp hu (.inl q)
  rw [Submodule.mem_comap] at h
  simp only [show ¬ IsOld S (.inl q) from hqS, ↓reduceIte, Submodule.mem_bot] at h
  unfold restrictionH1P at h
  rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
  obtain ⟨x, hx⟩ := h
  have hgD : g ∈ decomposition L (.inl q) := Ideal.inertia_le_stabilizer _ hg
  have e : u.1 g = localTwistP p L ρ Z (.inl q) (χ.1.comp (decomposition L (.inl q)).subtype)
      ⟨g, hgD⟩ x - x := hx ⟨g, hgD⟩
  obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  have hρg : ρ g = 1 := hunr q hqS _ hP hlies g hg
  have htw : localTwistP p L ρ Z (.inl q) (χ.1.comp (decomposition L (.inl q)).subtype)
      ⟨g, hgD⟩ = 1 := by
    show Z ^ (Multiplicative.toAdd (χ.1 g)).val * ρ g = 1
    rw [hχ g hg, hρg]
    simp
  rw [htw] at e
  simpa using e

def conjEnd (M : SpaceP p n ≃ₗ[ℚ_[p]] SpaceP p n) (f : Module.End ℚ_[p] (SpaceP p n)) :
    Module.End ℚ_[p] (SpaceP p n) :=
  (M.symm : SpaceP p n →ₗ[ℚ_[p]] SpaceP p n) ∘ₗ f ∘ₗ (M : SpaceP p n →ₗ[ℚ_[p]] SpaceP p n)

theorem conjEnd_apply (M : SpaceP p n ≃ₗ[ℚ_[p]] SpaceP p n) (f : Module.End ℚ_[p] (SpaceP p n))
    (x : SpaceP p n) : conjEnd M f x = M.symm (f (M x)) := rfl

theorem conjEnd_one (M : SpaceP p n ≃ₗ[ℚ_[p]] SpaceP p n) : conjEnd M 1 = 1 :=
  LinearMap.ext fun x => M.symm_apply_apply x

theorem conjEnd_mul (M : SpaceP p n ≃ₗ[ℚ_[p]] SpaceP p n) (f g : Module.End ℚ_[p] (SpaceP p n)) :
    conjEnd M (f * g) = conjEnd M f * conjEnd M g := by
  refine LinearMap.ext fun x => ?_
  show M.symm (f (g (M x))) = M.symm (f (M (M.symm (g (M x)))))
  rw [M.apply_symm_apply]

theorem conjEnd_pow (M : SpaceP p n ≃ₗ[ℚ_[p]] SpaceP p n) (f : Module.End ℚ_[p] (SpaceP p n))
    (k : ℕ) : conjEnd M (f ^ k) = conjEnd M f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, conjEnd_one]
  | succ k ih => rw [pow_succ, pow_succ, conjEnd_mul, ih]

theorem conjEnd_mem (M : SpaceP p n ≃ₗ[ℚ_[p]] SpaceP p n) (T : Set (SpaceP p n))
    (hTM : T = M '' {x | ∀ i, ‖x i‖ ≤ 1}) (f : Module.End ℚ_[p] (SpaceP p n))
    (hf : ∀ x ∈ T, f x ∈ T) : ∀ y ∈ unitBall, conjEnd M f y ∈ unitBall := by
  intro y hy
  have h1 : M y ∈ T := by
    rw [hTM]
    exact ⟨y, hy, rfl⟩
  have h2 := hf _ h1
  rw [hTM] at h2
  obtain ⟨y', hy', hey'⟩ := h2
  rw [conjEnd_apply, ← hey', LinearEquiv.symm_apply_apply]
  exact hy'

theorem exists_trivializing_field (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (hcont : Continuous fun x : Gal(L/F) × SpaceP p n => ρ x.1 x.2)
    (M : SpaceP p n ≃ₗ[ℚ_[p]] SpaceP p n)
    (hρB : ∀ g, ∀ y ∈ unitBall, conjEnd M (ρ g) y ∈ unitBall) :
    ∃ E : IntermediateField F L, FiniteDimensional F E ∧ IsGalois F E ∧
      (∃ ζ : L, IsPrimitiveRoot ζ p ∧ ζ ∈ E) ∧
      ∀ g ∈ E.fixingSubgroup, reduceEnd (conjEnd M (ρ g)) (hρB g) = 1 := by
  set Uk : Set Gal(L/F) := {g | ∀ y : Fin n → ZMod p,
    residueVec (M.symm (ρ g (M (liftVec y)))) = y} with hUk
  have hUko : IsOpen Uk := by
    have e : Uk = ⋂ y : Fin n → ZMod p, ⋂ i : Fin n,
        {g | padicResidue (M.symm (ρ g (M (liftVec y))) i) = y i} := by
      ext g
      simp only [hUk, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h y i
        exact congrFun (h y) i
      · intro h y
        exact funext fun i => h y i
    rw [e]
    refine isOpen_iInter_of_finite fun y => isOpen_iInter_of_finite fun i => ?_
    have hc : Continuous fun g : Gal(L/F) => M.symm (ρ g (M (liftVec y))) i :=
      (continuous_apply i).comp ((LinearMap.continuous_of_finiteDimensional
        (M.symm : SpaceP p n →ₗ[ℚ_[p]] SpaceP p n)).comp
        (hcont.comp (continuous_id.prodMk continuous_const)))
    exact (isLocallyConstant_padicResidue.comp_continuous hc).isOpen_fiber (y i)
  have h1U : (1 : Gal(L/F)) ∈ Uk := by
    intro y
    rw [map_one, one_apply_eq_self, LinearEquiv.symm_apply_apply]
    exact residueVec_liftVec y
  obtain ⟨E, hEfd, hEn, hEsub⟩ := (krullTopology_mem_nhds_one_iff_of_normal F L _).mp
    (Filter.inter_mem (hUko.mem_nhds h1U)
      ((muField p F L).fixingSubgroup_isOpen.mem_nhds (one_mem _)))
  have : FiniteDimensional F E := hEfd
  have : Algebra.IsSeparable F E := Algebra.isSeparable_tower_bot_of_isSeparable F E L
  have hEg : IsGalois F E := isGalois_iff.mpr ⟨inferInstance, hEn⟩
  obtain ⟨ζ, hζ, hζmu⟩ := exists_root_mem_sup (p := p) (⊥ : IntermediateField F L)
  rw [bot_sup_eq] at hζmu
  have hζE : ζ ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, mem_fixedField_iff]
    intro σ hσ
    exact (mem_fixingSubgroup_iff _ _).mp (hEsub hσ).2 ζ hζmu
  refine ⟨E, hEfd, hEg, ⟨ζ, hζ, hζE⟩, fun g hg => AddMonoidHom.ext fun y => ?_⟩
  exact (hEsub hg).1 y

theorem selmer_card_le_of (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditionsP p L ρ Z) (hunr : UnramifiedOutsideP p L ρ S) (χ : PChar p F L)
    (M : SpaceP p n ≃ₗ[ℚ_[p]] SpaceP p n) (Ab : Gal(L/F) → AddMonoid.End (Fin n → ZMod p))
    (hpres : ∀ g, ∀ y ∈ unitBall, M.symm (twistP p ρ Z χ.1 g (M y)) ∈ unitBall)
    (hAb : ∀ g, ∀ y ∈ unitBall,
      Ab g (residueVec y) = residueVec (M.symm (twistP p ρ Z χ.1 g (M y))))
    (t : Finset (PrimeIdeal F))
    (hχt : ∀ q : PrimeIdeal F, q ∉ S → q ∉ t →
      ∀ g ∈ (primeAbove L q).inertia Gal(L/F), χ.1 g = 1) (K : ℕ∞)
    (hK : {w : Gal(L/F) → (Fin n → ZMod p) | IsLocallyConstant w ∧
      (∀ g h, w (g * h) = w g + Ab g (w h)) ∧ ∀ q : PrimeIdeal F, q ∉ S → q ∉ t →
        ∀ g ∈ (primeAbove L q).inertia Gal(L/F), w g = 0}.encard ≤ K)
    (s : Finset (selmerP p L ρ Z S C χ))
    (hs : LinearIndependent ℚ_[p] (fun i : s => (i : selmerP p L ρ Z S C χ))) :
    ((p ^ s.card : ℕ) : ℕ∞) ≤ K := by
  set r := s.card with hr
  let es := s.equivFin
  let cls : Fin r → H1P p (twistP p ρ Z χ.1) := fun j =>
    ((es.symm j : s) : selmerP p L ρ Z S C χ)
  have hcls : LinearIndependent ℚ_[p] cls :=
    (hs.comp es.symm es.symm.injective).map' (selmerP p L ρ Z S C χ).subtype
      (Submodule.ker_subtype _)
  have hclsS : ∀ j, cls j ∈ selmerP p L ρ Z S C χ := fun j =>
    ((es.symm j : s) : selmerP p L ρ Z S C χ).2
  choose u hu using fun j => Submodule.Quotient.mk_surjective _ (cls j)
  have hulin : LinearIndependent ℚ_[p] u := by
    refine LinearIndependent.of_comp (Submodule.mkQ ((coboundariesP p (twistP p ρ Z χ.1)).comap
      (cocyclesP p (twistP p ρ Z χ.1)).subtype)) ?_
    have e : (Submodule.mkQ ((coboundariesP p (twistP p ρ Z χ.1)).comap
      (cocyclesP p (twistP p ρ Z χ.1)).subtype) ∘ u) = cls := funext hu
    rw [e]
    exact hcls
  let Φ : cocyclesP p (twistP p ρ Z χ.1) →ₗ[ℚ_[p]] (Gal(L/F) × Fin n → ℚ_[p]) :=
    { toFun := fun U x => M.symm (U.1 x.1) x.2
      map_add' := fun U V => by
        funext x
        simp
      map_smul' := fun c U => by
        funext x
        simp }
  have hΦinj : LinearMap.ker Φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun U hU => ?_
    apply Subtype.ext
    funext g
    have h0 : M.symm (U.1 g) = 0 := funext fun i => congrFun hU (g, i)
    rw [LinearEquiv.map_eq_zero_iff] at h0
    exact h0
  have hv : LinearIndependent ℚ_[p] (Φ ∘ u) := hulin.map' Φ hΦinj
  have hb : ∀ j, ∃ Bd, ∀ x, ‖(Φ ∘ u) j x‖ ≤ Bd := by
    intro j
    have hci : ∀ i, Continuous fun g => M.symm ((u j).1 g) i := fun i =>
      (continuous_apply i).comp ((LinearMap.continuous_of_finiteDimensional
        (M.symm : SpaceP p n →ₗ[ℚ_[p]] SpaceP p n)).comp (u j).2.1)
    choose Cb hCb using fun i =>
      (isCompact_univ (X := Gal(L/F))).exists_bound_of_continuousOn (hci i).continuousOn
    refine ⟨∑ i, |Cb i|, fun x => ?_⟩
    calc ‖(Φ ∘ u) j x‖ ≤ Cb x.2 := hCb x.2 x.1 (Set.mem_univ _)
      _ ≤ |Cb x.2| := le_abs_self _
      _ ≤ ∑ i, |Cb i| :=
          Finset.single_le_sum (fun i _ => abs_nonneg (Cb i)) (Finset.mem_univ _)
  obtain ⟨s', hs'card, hs'⟩ := exists_residues r (Φ ∘ u) hv hb
  have hspan : Submodule.span ℚ_[p] (Set.range u) ≤
      (selmerP p L ρ Z S C χ).comap (Submodule.mkQ ((coboundariesP p (twistP p ρ Z χ.1)).comap
      (cocyclesP p (twistP p ρ Z χ.1)).subtype)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    show Submodule.Quotient.mk (u j) ∈ selmerP p L ρ Z S C χ
    rw [hu j]
    exact hclsS j
  let cur : (Gal(L/F) × Fin n → ZMod p) → (Gal(L/F) → Fin n → ZMod p) := fun w g i => w (g, i)
  have hmaps : ∀ w ∈ (s' : Set (Gal(L/F) × Fin n → ZMod p)), cur w ∈
      {w : Gal(L/F) → (Fin n → ZMod p) | IsLocallyConstant w ∧
        (∀ g h, w (g * h) = w g + Ab g (w h)) ∧ ∀ q : PrimeIdeal F, q ∉ S → q ∉ t →
          ∀ g ∈ (primeAbove L q).inertia Gal(L/F), w g = 0} := by
    intro w hw
    obtain ⟨f, hf, hfb, rfl⟩ := hs' w hw
    rw [Set.range_comp, Submodule.span_image] at hf
    obtain ⟨U, hU, rfl⟩ := (Submodule.mem_map).mp hf
    have hUS : Submodule.Quotient.mk U ∈ selmerP p L ρ Z S C χ := hspan hU
    have hcurU : ∀ g, cur (fun x => padicResidue (Φ U x)) g = residueVec (M.symm (U.1 g)) :=
      fun _ => rfl
    have hball : ∀ g, M.symm (U.1 g) ∈ unitBall := fun g i => hfb (g, i)
    refine ⟨?_, fun g h => ?_, fun q hqS hqt g hg => ?_⟩
    · exact isLocallyConstant_residueVec (fun g => M.symm (U.1 g))
        ((LinearMap.continuous_of_finiteDimensional
          (M.symm : SpaceP p n →ₗ[ℚ_[p]] SpaceP p n)).comp U.2.1)
    · rw [hcurU, hcurU, hcurU, U.2.2 g h, map_add]
      have e1 : M.symm (twistP p ρ Z χ.1 g (U.1 h)) =
          M.symm (twistP p ρ Z χ.1 g (M (M.symm (U.1 h)))) := by
        rw [M.apply_symm_apply]
      rw [e1, residueVec_add (hball g) (hpres g _ (hball h)), hAb g _ (hball h)]
    · rw [hcurU, selmer_vanish_inertia ρ Z S C hunr χ U hUS q hqS (hχt q hqS hqt) g hg,
        map_zero, residueVec_zero]
  have hinj : Set.InjOn cur (s' : Set (Gal(L/F) × Fin n → ZMod p)) := by
    intro w _ w' _ he
    funext x
    exact congrFun (congrFun he x.1) x.2
  have hle := Set.encard_le_encard_of_injOn (fun w hw => hmaps w hw) hinj
  rw [Set.encard_coe_eq_coe_finsetCard, hs'card] at hle
  exact hle.trans hK

theorem selmer_card_le (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditionsP p L ρ Z) (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S)
    (hcont : Continuous fun x : Gal(L/F) × SpaceP p n => ρ x.1 x.2) (hZp : Z ^ p = 1)
    (hunr : UnramifiedOutsideP p L ρ S) (T : Set (SpaceP p n)) (hT : IsStableLatticeP p ρ Z T) :
    ∃ A B : ℕ, ∀ (χ : PChar p F L) (s : Finset (selmerP p L ρ Z S C χ)),
      LinearIndependent ℚ_[p] (fun i : s => (i : selmerP p L ρ Z S C χ)) →
      p ^ s.card ≤ A * B ^ (supportSet p L S χ).ncard := by
  obtain ⟨⟨M, hTM⟩, hρT, hZT⟩ := hT
  have hZk : ∀ k, ∀ x ∈ T, (Z ^ k) x ∈ T := by
    intro k
    induction k with
    | zero => exact fun x hx => hx
    | succ k ih =>
      intro x hx
      rw [pow_succ]
      exact ih _ (hZT x hx)
  have htwT : ∀ (χ : PChar p F L) g, ∀ x ∈ T, twistP p ρ Z χ.1 g x ∈ T :=
    fun χ g x hx => hZk _ _ (hρT g x hx)
  have hZB := conjEnd_mem M T hTM Z hZT
  have hρB : ∀ g, ∀ y ∈ unitBall, conjEnd M (ρ g) y ∈ unitBall :=
    fun g => conjEnd_mem M T hTM _ (hρT g)
  have htwB : ∀ (χ : PChar p F L) g, ∀ y ∈ unitBall,
      conjEnd M (twistP p ρ Z χ.1 g) y ∈ unitBall :=
    fun χ g => conjEnd_mem M T hTM _ (htwT χ g)
  set Zb : AddMonoid.End (Fin n → ZMod p) := reduceEnd (conjEnd M Z) hZB with hZbdef
  have hAb : ∀ (χ : PChar p F L) g, reduceEnd (conjEnd M (twistP p ρ Z χ.1 g)) (htwB χ g) =
      Zb ^ (Multiplicative.toAdd (χ.1 g)).val * reduceEnd (conjEnd M (ρ g)) (hρB g) := by
    intro χ g
    have e1 : conjEnd M (twistP p ρ Z χ.1 g) =
        conjEnd M Z ^ (Multiplicative.toAdd (χ.1 g)).val * conjEnd M (ρ g) := by
      rw [← conjEnd_pow, ← conjEnd_mul]
      rfl
    rw [reduceEnd_congr e1 _ fun x hx => pow_mem_unitBall _ hZB _ _ (hρB g x hx),
      reduceEnd_mul _ _ (pow_mem_unitBall _ hZB _) (hρB g), reduceEnd_pow]
  have hZbp : Zb ^ p = 1 := by
    rw [hZbdef, ← reduceEnd_pow (conjEnd M Z) hZB p,
      reduceEnd_congr (show conjEnd M Z ^ p = 1 by rw [← conjEnd_pow, hZp, conjEnd_one]) _
        fun x hx => hx, reduceEnd_one]
  have hY : (Zb - 1) ^ p = 0 := by
    have h := add_one_pow_prime (R := AddMonoid.End (Fin n → ZMod p)) hp.out
      (natCast_end_eq_zero p (Fin n → ZMod p)) (Zb - 1)
    rw [sub_add_cancel, hZbp] at h
    exact add_eq_right.mp h.symm
  have hρ1 : ∀ g, ρ g = 1 → reduceEnd (conjEnd M (ρ g)) (hρB g) = 1 := by
    intro g hg
    rw [reduceEnd_congr (show conjEnd M (ρ g) = 1 by rw [hg, conjEnd_one]) _ fun x hx => hx,
      reduceEnd_one]
  obtain ⟨E, hEfd, hEg, hζE, hEtriv⟩ := exists_trivializing_field ρ hcont M hρB
  obtain ⟨A, B, hAB⟩ := twistedCocycles_bound E hζE n S Zb hY
  obtain ⟨-, -, -, -, hsupp, -⟩ := characterFibres p F L S hS
  refine ⟨A, B, fun χ s hs => ?_⟩
  set t := (hsupp χ).1.toFinset with ht
  have htcard : (supportSet p L S χ).ncard = t.card := Set.ncard_eq_toFinset_card _ _
  have hχt : ∀ q : PrimeIdeal F, q ∉ S → q ∉ t →
      ∀ g ∈ (primeAbove L q).inertia Gal(L/F), χ.1 g = 1 := by
    intro q hqS hqt g hg
    by_contra hne
    exact hqt ((hsupp χ).1.mem_toFinset.mpr ⟨hqS, g, hg, hne⟩)
  let Ab : Gal(L/F) → AddMonoid.End (Fin n → ZMod p) := fun g =>
    reduceEnd (conjEnd M (twistP p ρ Z χ.1 g)) (htwB χ g)
  have hAb1 : Ab 1 = 1 := by
    show reduceEnd _ _ = 1
    rw [hAb, map_one, hρ1 1 (map_one ρ)]
    simp
  have hAbN : ∀ g ∈ E.fixingSubgroup, Ab g = Zb ^ (Multiplicative.toAdd (χ.1 g)).val := by
    intro g hg
    show reduceEnd _ _ = _
    rw [hAb, hEtriv g hg, mul_one]
  have hAbI : ∀ q : PrimeIdeal F, q ∉ S → q ∉ t →
      ∀ g ∈ (primeAbove L q).inertia Gal(L/F), Ab g = 1 := by
    intro q hqS hqt g hg
    obtain ⟨hP, hlies⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
    show reduceEnd _ _ = 1
    rw [hAb, hχt q hqS hqt g hg, hρ1 g (hunr q hqS _ hP hlies g hg)]
    simp
  have hWc := hAB Ab (fun g => (Multiplicative.toAdd (χ.1 g)).val) t hAb1 hAbN hAbI
  have hfin := selmer_card_le_of ρ Z S C hunr χ M Ab (fun g => htwB χ g)
    (fun g y hy => reduceEnd_apply _ (htwB χ g) hy) t hχt _ hWc s hs
  rw [htcard]
  exact_mod_cast hfin

theorem selmerRankBound : SelmerRankBound := by
  intro D
  obtain ⟨T, hT, -⟩ := D.iso
  have hZp : D.Z ^ D.p = 1 := by
    have h := congrArg (Polynomial.aeval D.Z)
      (Polynomial.cyclotomic_prime_mul_X_sub_one ℚ_[D.p] D.p)
    rw [map_mul, D.cyclotomic, zero_mul, map_sub, map_pow, Polynomial.aeval_X, map_one] at h
    exact (sub_eq_zero.mp h.symm)
  obtain ⟨A, B, hAB⟩ := selmer_card_le D.ρ D.Z D.S D.C D.above D.cont hZp D.unram T hT
  have hp1 : 1 < D.p := (Fact.out : D.p.Prime).one_lt
  have key : ∀ (χ : PChar D.p D.F D.L) (s : Finset (selmerP D.p D.L D.ρ D.Z D.S D.C χ)),
      LinearIndependent ℚ_[D.p] (fun i : s => (i : selmerP D.p D.L D.ρ D.Z D.S D.C χ)) →
      s.card ≤ (A + B) * (1 + (supportSet D.p D.L D.S χ).ncard) := by
    intro χ s hs
    set ω := (supportSet D.p D.L D.S χ).ncard
    have h1 := hAB χ s hs
    have h2 : A * B ^ ω ≤ (A + B) ^ (1 + ω) := by
      rw [pow_add, pow_one]
      exact Nat.mul_le_mul (Nat.le_add_right A B) (Nat.pow_le_pow_left (Nat.le_add_left B A) _)
    have h3 : (A + B) ^ (1 + ω) ≤ D.p ^ ((A + B) * (1 + ω)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_pow_self hp1).le _
    exact (Nat.pow_le_pow_iff_right hp1).mp (h1.trans (h2.trans h3))
  refine ⟨fun χ => ?_, ((A + B : ℕ) : ℝ), fun χ => ?_⟩
  · exact Module.rank_lt_aleph0_iff.mp ((rank_le (key χ)).trans_lt Cardinal.natCast_lt_aleph0)
  · have hr := Module.finrank_le_of_rank_le (rank_le (key χ))
    show ((Module.finrank ℚ_[D.p] (selmerP D.p D.L D.ρ D.Z D.S D.C χ) : ℕ) : ℝ) ≤ _
    exact_mod_cast hr

end Selmer

end B0199.Moment.Arith
