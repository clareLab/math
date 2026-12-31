module

public import B0198.RamifiedCharacters.Arithmetic.QuadraticTwistBound
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
public import B0198.RamifiedCharacters.Arithmetic.InertiaGenerator
public import B0198.RamifiedCharacters.Arithmetic.InertiaCocycles
public import B0198.RamifiedCharacters.Algebra.TwistedGeneratingSpan
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Algebra.Module.PUnit

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField Topology Filter

theorem reduceVector_neg {n : ℕ} {x : Fin n → ℚ_[2]} (hx : ∀ i, ‖x i‖ ≤ 1) :
    reduceVector (-x) = reduceVector x := by
  have hn : ∀ i, ‖(-x) i‖ ≤ 1 := fun i => by simpa using hx i
  have h2 : ∀ i, ‖((2 : ℚ_[2]) • x) i‖ ≤ 1 := fun i => by
    simpa [smul_eq_mul] using norm_two_mul_le (hx i)
  have e : x = -x + (2 : ℚ_[2]) • x := by
    rw [two_smul]
    abel
  conv_rhs => rw [e]
  rw [reduceVector_add hn h2, reduceVector_two_smul hx, add_zero]

theorem zmod_two_nsmul (t : ZMod (2 ^ 1)) : 2 ^ 1 • t = 0 := by
  revert t
  decide

theorem selmer_rank_linear_bound : Statements.SelmerRankLinearBound := by
  classical
  intro F L _ _ _ _ _ n ρ S C cont dyadic unram
  have : IsGalois F L := {}
  obtain ⟨e, he⟩ := exists_integral_conjugate ρ cont
  let σ₀ : Gal(L/F) → (Fin n → ℚ_[2]) →ₗ[ℚ_[2]] (Fin n → ℚ_[2]) :=
    fun g => e.symm.toLinearMap ∘ₗ ρ g ∘ₗ e.toLinearMap
  have σint : ∀ g x, (∀ i, ‖x i‖ ≤ 1) → ∀ i, ‖σ₀ g x i‖ ≤ 1 := he
  have σone : ∀ x, σ₀ 1 x = x := by
    intro x
    simp [σ₀]
  have escont : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have σcont : ∀ x, Continuous fun g => σ₀ g x := fun x =>
    escont.comp (cont.comp (continuous_id.prodMk continuous_const))
  let P : PrimeIdeal F → Ideal (𝓞 L) := fun p => B0198.Twists.primeAbove L p
  have over : ∀ p, (P p).IsPrime ∧ (P p).LiesOver p.asIdeal := fun p => primeAbove_spec p
  have ρtriv : ∀ p, p ∉ S → ∀ g ∈ (P p).inertia Gal(L/F), ρ g = 1 := fun p hp g hg =>
    unram p hp (P p) (over p).1 (over p).2 g hg
  let _ : TopologicalSpace (ZMod (2 ^ 1)) := ⊥
  have : DiscreteTopology (ZMod (2 ^ 1)) := ⟨rfl⟩
  let _ : TopologicalSpace Binary := ⊥
  have : DiscreteTopology Binary := ⟨rfl⟩
  let ρbar := reducedAction σ₀ σint
  have ρbar_app : ∀ g y, ρbar g y = reduceVector (σ₀ g (liftVector y)) := by
    intro g y
    conv_lhs => rw [← reduceVector_liftVector y]
    exact (reduceVector_map σ₀ σint g (liftVector_integral y)).symm
  have ρbar_one : ∀ y, ρbar 1 y = y := by
    intro y
    rw [ρbar_app, σone, reduceVector_liftVector]
  have ρbar_triv : ∀ p, p ∉ S → ∀ g ∈ (P p).inertia Gal(L/F), ∀ y, ρbar g y = y := by
    intro p hp g hg y
    rw [ρbar_app]
    have h : σ₀ g (liftVector y) = liftVector y := by simp [σ₀, ρtriv p hp g hg]
    rw [h, reduceVector_liftVector]
  have nhd : {g : Gal(L/F) | ∀ y, ρbar g y = y} ∈ 𝓝 1 := by
    have each : ∀ y : Fin n → ZMod (2 ^ 1), ∀ᶠ g in 𝓝 (1 : Gal(L/F)), ρbar g y = y := by
      intro y
      have ev := Filter.Tendsto.eventually ((σcont (liftVector y)).continuousAt (x := 1))
        (reduceVector_eventually (σint 1 _ (liftVector_integral y)))
      filter_upwards [ev] with g hg
      rw [ρbar_app, hg.2, σone, reduceVector_liftVector]
    exact Filter.eventually_all.mpr each
  obtain ⟨E, fin, hE⟩ := (krullTopology_mem_nhds_one_iff F L _).mp nhd
  have : NumberField E := NumberField.of_module_finite F E
  have : Finite (Gal(L/F) ⧸ E.fixingSubgroup) := by
    apply E.fixingSubgroup.index_ne_zero_iff_finite.mp
    rw [← E.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  obtain ⟨R₀, -, reps⟩ := finite_transversal E.fixingSubgroup
  let Tq := (finite_primes_above (E := E) S).toFinset
  obtain ⟨Hfin, -⟩ := absolute_restriction F L E S P Tq Tq subset_rfl over
    (fun p hp q hq => (finite_primes_above (E := E) S).mem_toFinset.mpr ⟨p, hp, hq⟩)
  let T₀ := conjugates (absoluteInertia S P)
  obtain ⟨B0fin, -⟩ := character_bound 1 ρbar T₀ E.fixingSubgroup R₀
    (fun k v => hE k.property v) reps Hfin
  refine ⟨Nat.card (binaryCocycles ρbar T₀), fun a => ?_⟩
  let Ωs : Set (PrimeIdeal F) := {p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))}
  have Ωfin : Ωs.Finite := (finite_nonzero_order (Quotient.out a)).subset fun p hp h0 =>
    hp.2 (by rw [h0]; exact ⟨0, (add_zero 0).symm⟩)
  let Ω := Ωfin.toFinset
  let A := S ∪ Ω
  have evenA : ∀ p, p ∉ A → p ∉ S ∧ Even (ord p (Quotient.out a)) := by
    intro p hp
    have hS : p ∉ S := fun h => hp (Finset.mem_union_left _ h)
    refine ⟨hS, ?_⟩
    by_contra h
    exact hp (Finset.mem_union_right _ (Ωfin.mem_toFinset.mpr ⟨hS, h⟩))
  let σa : Gal(L/F) → (Fin n → ℚ_[2]) →ₗ[ℚ_[2]] (Fin n → ℚ_[2]) := fun g =>
    e.symm.toLinearMap ∘ₗ B0198.Twists.twist ρ (B0198.Twists.quadraticCharacter L a) g ∘ₗ
      e.toLinearMap
  have σa_app : ∀ g x, σa g x =
      e.symm (B0198.Twists.twist ρ (B0198.Twists.quadraticCharacter L a) g (e x)) :=
    fun _ _ => rfl
  have σsign : ∀ g, (∀ x, σa g x = σ₀ g x) ∨ (∀ x, σa g x = -σ₀ g x) := by
    intro g
    rcases Int.units_eq_one_or (B0198.Twists.quadraticCharacter L a g) with h | h
    · left
      intro x
      change e.symm (((B0198.Twists.quadraticCharacter L a g : ℤ) : ℚ_[2]) • ρ g (e x)) =
        e.symm (ρ g (e x))
      rw [h, Units.val_one, Int.cast_one, one_smul]
    · right
      intro x
      change e.symm (((B0198.Twists.quadraticCharacter L a g : ℤ) : ℚ_[2]) • ρ g (e x)) =
        -e.symm (ρ g (e x))
      rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
        map_neg]
  have σa_int : ∀ g x, (∀ i, ‖x i‖ ≤ 1) → ∀ i, ‖σa g x i‖ ≤ 1 := by
    intro g x hx i
    rcases σsign g with h | h
    · rw [h]
      exact σint g x hx i
    · rw [h, Pi.neg_apply, norm_neg]
      exact σint g x hx i
  have σa_red : ∀ g x, (∀ i, ‖x i‖ ≤ 1) → reduceVector (σa g x) = ρbar g (reduceVector x) := by
    intro g x hx
    rcases σsign g with h | h
    · rw [h, reduceVector_map σ₀ σint g hx]
    · rw [h, reduceVector_neg (σint g x hx), reduceVector_map σ₀ σint g hx]
  obtain ⟨oneT, mulT⟩ :=
    twisted_action_mul (K := ℚ_[2]) ρ (B0198.Twists.quadraticCharacter L a)
  have tone : ∀ x, B0198.Twists.twist ρ (B0198.Twists.quadraticCharacter L a) 1 x = x :=
    oneT
  have tmul : ∀ g h x, B0198.Twists.twist ρ (B0198.Twists.quadraticCharacter L a) (g * h) x =
      B0198.Twists.twist ρ (B0198.Twists.quadraticCharacter L a) g
        (B0198.Twists.twist ρ (B0198.Twists.quadraticCharacter L a) h x) := mulT
  have twist_triv : ∀ p, p ∉ A → ∀ g ∈ (P p).inertia Gal(L/F), ∀ x,
      B0198.Twists.twist ρ (B0198.Twists.quadraticCharacter L a) g x = x := by
    intro p hp g hg x
    obtain ⟨hS, hev⟩ := evenA p hp
    have fixed := unramified_square_root F L p (P p) (fun h => hS (dyadic p h)) (over p).1
      (over p).2 (Quotient.out a) (even_iff_two_dvd.mp hev) (B0198.Twists.squareRoot L a)
      (B0198.Twists.squareRoot_sq L a) g hg
    rw [quadraticCharacter_smul]
    simp [fixed, ρtriv p hS g hg]
  have σa_one : ∀ x, σa 1 x = x := by
    intro x
    rw [σa_app, tone, LinearEquiv.symm_apply_apply]
  have σa_mul : ∀ g h x, σa (g * h) x = σa g (σa h x) := by
    intro g h x
    rw [σa_app, σa_app, σa_app, tmul, LinearEquiv.apply_symm_apply]
  have σa_triv : ∀ g ∈ absoluteInertia A P, ∀ x, σa g x = x := by
    rintro g ⟨p, hp, hg⟩ x
    rw [σa_app, twist_triv p hp g hg, LinearEquiv.symm_apply_apply]
  let Z : Submodule ℚ_[2] (Gal(L/F) → Fin n → ℚ_[2]) :=
    { carrier := {w | Continuous w ∧ (∀ g h, w (g * h) = w g + σa g (w h)) ∧
        ∀ g ∈ absoluteInertia A P, w g = 0}
      add_mem' := by
        rintro w w' ⟨c, h, z⟩ ⟨c', h', z'⟩
        refine ⟨c.add c', fun g k => ?_, fun g hg => ?_⟩
        · simp only [Pi.add_apply, h, h', map_add]
          abel
        · simp [z g hg, z' g hg]
      zero_mem' := ⟨continuous_const, by simp, by simp⟩
      smul_mem' := by
        rintro a w ⟨c, h, z⟩
        refine ⟨c.const_smul a, fun g k => ?_, fun g hg => ?_⟩
        · simp only [Pi.smul_apply, h, map_smul, smul_add]
        · simp [z g hg] }
  have conj : ∀ w ∈ Z, ∀ g ∈ conjugates (absoluteInertia A P), w g = 0 := by
    rintro w ⟨-, hw, hz⟩ _ ⟨k, t, ht, rfl⟩
    have one : w 1 = 0 := by
      have h := hw 1 1
      rwa [mul_one, σa_one, left_eq_add] at h
    rw [hw (k * t) k⁻¹, hw k t, hz t ht, map_zero, add_zero, σa_mul, σa_triv t ht, ← hw k k⁻¹,
      mul_inv_cancel, one]
  have bounded : ∀ w ∈ Z, ∃ c : ℚ_[2], c ≠ 0 ∧ ∀ g i, ‖c * w g i‖ ≤ 1 := by
    rintro w ⟨hc, -, -⟩
    obtain ⟨C, hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
    have pos : (0 : ℝ) < max C 0 + 1 := by positivity
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr pos) (by norm_num : (2⁻¹ : ℝ) < 1)
    refine ⟨2 ^ k, pow_ne_zero _ two_ne_zero, fun g i => ?_⟩
    have h1 : ‖w g i‖ ≤ max C 0 + 1 :=
      ((norm_le_pi_norm (w g) i).trans (hC _ ⟨g, rfl⟩)).trans
        (by linarith [le_max_left C 0])
    rw [norm_mul, norm_pow, norm_two]
    have h2 := mul_lt_mul_of_pos_right hk pos
    rw [inv_mul_cancel₀ pos.ne'] at h2
    calc (2⁻¹ : ℝ) ^ k * ‖w g i‖ ≤ (2⁻¹ : ℝ) ^ k * (max C 0 + 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := h2.le
  let TA := conjugates (absoluteInertia A P)
  let R := {r : Gal(L/F) → Fin n → ZMod (2 ^ 1) |
    ∃ w ∈ Z, (∀ g i, ‖w g i‖ ≤ 1) ∧ ∀ g i, r g i = B0198.RamifiedCharacters.reduction 1 (w g i)}
  have sub : R ⊆ (binaryCocycles ρbar TA : Set (Gal(L/F) → Fin n → ZMod (2 ^ 1))) := by
    rintro r ⟨w, hw, iw, hr⟩
    have er : r = fun g => reduceVector (w g) := funext fun g => funext fun i =>
      (hr g i).trans (reduceVector_apply _ _).symm
    rw [er]
    refine ⟨(reduceVector_isLocallyConstant hw.1 iw).continuous, fun g h => ?_, fun g => ?_,
      fun g hg => ?_⟩
    · show reduceVector (w (g * h)) = reduceVector (w g) + ρbar g (reduceVector (w h))
      rw [hw.2.1, reduceVector_add (iw g) (σa_int g _ (iw h)), σa_red g _ (iw h)]
    · show (2 : ℕ) • reduceVector (w g) = 0
      funext i
      rw [Pi.smul_apply, Pi.zero_apply, two_nsmul]
      generalize reduceVector (w g) i = t
      revert t
      decide
    · show reduceVector (w g) = 0
      rw [conj w hw g hg, reduceVector_zero]
  have gen : ∀ p : PrimeIdeal F, p ∉ S → ∃ τ : (P p).inertia Gal(L/F),
      ∃ b : F, ∃ y : L, y ^ 2 = algebraMap F L b ∧ τ.val y ≠ y := fun p hp =>
    (inertia_generator F L p (P p) (fun h => hp (dyadic p h)) (over p).1 (over p).2).1
  choose τ hτ using gen
  have hM : IsAddPGroup 2 (Fin n → ZMod (2 ^ 1)) := fun y =>
    ⟨1, funext fun i => zmod_two_nsmul (y i)⟩
  have hQ : IsPGroup 2 PUnit.{1} := fun _ => ⟨0, Subsingleton.elim _ _⟩
  have vanish : ∀ x ∈ binaryCocycles ρbar TA,
      (∀ p (hS : p ∉ S), p ∈ Ω → x (τ p hS).1 = 0) → x ∈ binaryCocycles ρbar T₀ := by
    rintro x ⟨xc, xcr, x2, xT⟩ hx
    refine ⟨xc, xcr, x2, ?_⟩
    have x1 : x 1 = 0 := by
      have h := xcr 1 1
      rwa [mul_one, ρbar_one, left_eq_add] at h
    rintro _ ⟨k, t, ⟨p, hp, ht⟩, rfl⟩
    have xt : x t = 0 := by
      by_cases hΩ : p ∈ Ω
      · have key := inertia_cocycles F L p (P p) (fun h => hp (dyadic p h)) (over p).1
          (over p).2 (τ p hp) (hτ p hp) PUnit.{1} (Fin n → ZMod (2 ^ 1)) 1
          (continuous_of_const fun _ _ => Subsingleton.elim _ _) hQ hM
          (fun g => x g.1) (fun _ => 0) (xc.comp continuous_subtype_val) continuous_const
          (fun g h => ?_) (fun g h => ?_) (hx p hp hΩ)
        · exact congrFun key ⟨t, ht⟩
        · change x (g.1 * h.1) = x g.1 + x h.1
          rw [xcr, ρbar_triv p hp g.1 g.2]
        · change (0 : Fin n → ZMod (2 ^ 1)) = 0 + (1 : _ →* PUnit.{1}) g • 0
          rw [smul_zero, add_zero]
      · have hpA : p ∉ A := fun h => (Finset.mem_union.mp h).elim hp hΩ
        exact xT t ⟨1, t, ⟨p, hpA, ht⟩, by simp⟩
    have ρt : ∀ y, ρbar t y = y := ρbar_triv p hp t ht
    rw [mul_assoc, xcr k (t * k⁻¹), xcr t k⁻¹, xt, zero_add, ρt, ← xcr k k⁻¹, mul_inv_cancel,
      x1]
  let X := binaryCocycles ρbar TA
  let φ : X → (Ω → Fin n → ZMod (2 ^ 1)) := fun r p =>
    r.1 (τ p.1 (Ωfin.mem_toFinset.mp p.2).1).1
  let rep : (Ω → Fin n → ZMod (2 ^ 1)) → X := fun v => Classical.epsilon fun r => φ r = v
  have rep_spec : ∀ r, φ (rep (φ r)) = φ r := fun r =>
    Classical.epsilon_spec (p := fun r' => φ r' = φ r) ⟨r, rfl⟩
  have diff : ∀ r : X, r.1 - (rep (φ r)).1 ∈ binaryCocycles ρbar T₀ := by
    intro r
    apply vanish _ (sub_mem r.2 (rep (φ r)).2)
    intro p hS hp
    have h := congrFun (rep_spec r) ⟨p, hp⟩
    change r.1 (τ p hS).1 - (rep (φ r)).1 (τ p hS).1 = 0
    rw [sub_eq_zero]
    exact h.symm
  let ψ : X → binaryCocycles ρbar T₀ × (Ω → Fin n → ZMod (2 ^ 1)) :=
    fun r => (⟨r.1 - (rep (φ r)).1, diff r⟩, φ r)
  have ψinj : Function.Injective ψ := by
    intro r r' h
    have h2 : φ r = φ r' := congrArg Prod.snd h
    have h1 : r.1 - (rep (φ r)).1 = r'.1 - (rep (φ r')).1 := congrArg (fun q => q.1.1) h
    rw [h2] at h1
    exact Subtype.ext (sub_left_injective h1)
  have Xfin : Finite X := Finite.of_injective ψ ψinj
  have card : Nat.card X ≤ Nat.card (binaryCocycles ρbar T₀) * 2 ^ (n * Ω.card) := by
    calc Nat.card X ≤ Nat.card (binaryCocycles ρbar T₀ × (Ω → Fin n → ZMod (2 ^ 1))) :=
          Nat.card_le_card_of_injective ψ ψinj
      _ = Nat.card (binaryCocycles ρbar T₀) * 2 ^ (n * Ω.card) := by
        rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin,
          Nat.card_eq_fintype_card (α := Ω), Fintype.card_coe]
        congr 1
        rw [pow_one, ← pow_mul]
  have key : ∀ (d : ℕ) (u : Fin d → Gal(L/F) → Fin n → ℚ_[2]), (∀ i, u i ∈ Z) →
      (∀ c : Fin d → ℚ_[2], (∃ x, ∀ g, ∑ i, c i • u i g = σa g x - x) → c = 0) →
      d ≤ Nat.card (binaryCocycles ρbar T₀) + n * Ω.card := by
    intro d u hu ind
    have Rfin : R.Finite := (Set.toFinite _).subset sub
    have bound := reduction_dimension_bound n σa Z bounded Rfin d u hu ind
    have le : R.ncard ≤ Nat.card X := by
      rw [← Nat.card_coe_set_eq]
      exact Set.ncard_le_ncard sub (Set.toFinite _)
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have lt : Nat.card (binaryCocycles ρbar T₀) * 2 ^ (n * Ω.card) < 2 ^ d := by
      calc Nat.card (binaryCocycles ρbar T₀) * 2 ^ (n * Ω.card)
          < 2 ^ Nat.card (binaryCocycles ρbar T₀) * 2 ^ (n * Ω.card) :=
            Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
        _ = 2 ^ (Nat.card (binaryCocycles ρbar T₀) + n * Ω.card) := (pow_add _ _ _).symm
        _ ≤ 2 ^ d := Nat.pow_le_pow_right two_pos hlt.le
    exact absurd (bound.trans (le.trans card)) (not_le.mpr lt)
  have hΩ : Ωs.ncard = Ω.card := Set.ncard_eq_toFinset_card Ωs Ωfin
  change Module.finrank ℚ_[2] (B0198.Twists.selmer L ρ S C a) ≤
    Nat.card (binaryCocycles ρbar T₀) + n * Ωs.ncard
  rw [hΩ]
  apply Module.finrank_le_of_rank_le
  apply rank_le
  intro s hs
  let v : Fin s.card → B0198.Twists.selmer L ρ S C a := fun i =>
    (s.equivFin.symm i : B0198.Twists.selmer L ρ S C a)
  have hv : LinearIndependent ℚ_[2] v := hs.comp _ s.equivFin.symm.injective
  choose w hw using fun i => Submodule.Quotient.mk_surjective _ (v i).1
  apply key s.card (fun i g => e.symm ((w i).1 g))
  · intro i
    refine ⟨escont.comp (w i).2.1, fun g h => ?_, ?_⟩
    · show e.symm ((w i).1 (g * h)) = e.symm ((w i).1 g) + σa g (e.symm ((w i).1 h))
      have hc : (w i).1 (g * h) = (w i).1 g +
          B0198.Twists.twist ρ (B0198.Twists.quadraticCharacter L a) g ((w i).1 h) :=
        (w i).2.2 g h
      rw [hc, map_add, σa_app, LinearEquiv.apply_symm_apply]
    · rintro g ⟨p, hpA, hg⟩
      obtain ⟨hS, -⟩ := evenA p hpA
      have mem := (v i).2
      unfold B0198.Twists.selmer at mem
      rw [Submodule.mem_iInf] at mem
      have hp' := mem (.inl p)
      have nold : ¬ B0198.Twists.IsOld S (.inl p) := hS
      rw [Submodule.mem_comap, ite_eq_right_of_eq_false _ _ (eq_false nold), Submodule.mem_bot,
        ← hw i] at hp'
      unfold B0198.Twists.restrictionH1 at hp'
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hp'
      obtain ⟨x, hx⟩ := hp'
      have hgD : g ∈ B0198.Twists.decomposition L (.inl p) := Ideal.inertia_le_stabilizer _ hg
      have e1 : (w i).1 g =
          B0198.Twists.twist ρ (B0198.Twists.quadraticCharacter L a) g x - x := hx ⟨g, hgD⟩
      change e.symm ((w i).1 g) = 0
      rw [e1, twist_triv p hpA g hg, sub_self, map_zero]
  · rintro c ⟨x, hx⟩
    have zero : ∑ i, c i • v i = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      simp only [Submodule.coe_smul, ← hw, ← Submodule.Quotient.mk_smul]
      rw [show (∑ i, Submodule.Quotient.mk (c i • w i) : B0198.Twists.H1
          (B0198.Twists.twist ρ (B0198.Twists.quadraticCharacter L a))) =
        Submodule.Quotient.mk (∑ i, c i • w i) from (map_sum (Submodule.mkQ _) _ _).symm]
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨e x, fun g => ?_⟩
      have h := congrArg e (hx g)
      rw [map_sum, map_sub, σa_app, LinearEquiv.apply_symm_apply] at h
      simp only [map_smul, LinearEquiv.apply_symm_apply] at h
      rw [← h]
      simp [Finset.sum_apply]
    exact funext (Fintype.linearIndependent_iff.mp hv c zero)

theorem rank_bound : Statements.RankBound := by
  intro F L _ _ _ _ _ n ρ S C cont dyadic unram
  obtain ⟨N, hN⟩ := selmer_rank_linear_bound F L n ρ S C cont dyadic unram
  refine ⟨(N : ℝ) + n, fun a => ?_⟩
  have h := hN a
  generalize ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)).ncard = k
    at h ⊢
  have h' : (B0198.Twists.selmerRank L ρ S C a : ℝ) ≤ (N : ℝ) + n * k := by exact_mod_cast h
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) k),
    Nat.cast_nonneg (α := ℝ) n]

end B0198.RamifiedCharacters
