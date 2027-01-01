module

public import B0198.RamifiedCharacters.Core.PairedBounds
public import B0198.RamifiedCharacters.Algebra.ReductionDimensionBound
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters Topology Filter

variable {D : Datum}

theorem localAllowed_add (d : LowDatum D) (k : ℕ) (a : SquareClass D.F) (v : Place D.F)
    {x y : decomposition D.L v → Residue D d.lattice k} (hx : x ∈ localAllowed d k a v)
    (hy : y ∈ localAllowed d k a v) : (fun g => x g + y g) ∈ localAllowed d k a v := by
  obtain ⟨u, hold, hnew, hu, hxu⟩ := hx
  obtain ⟨u', hold', hnew', hu', hyu⟩ := hy
  refine ⟨u + u', fun h => ?_, fun h => ?_, fun g => add_mem (hu g) (hu' g), fun g => ?_⟩
  · rw [Submodule.Quotient.mk_add]
    exact add_mem (hold h) (hold' h)
  · rw [Submodule.Quotient.mk_add, hnew h, hnew' h, add_zero]
  · show x g + y g = _
    rw [hxu g, hyu g, ← toResidue_add]
    rfl

theorem add_mem_representatives (d : LowDatum D) (k : ℕ) (a : SquareClass D.F)
    {θ θ' : Gal(D.L/D.F) → Residue D d.lattice k} (h : θ ∈ representatives d k a)
    (h' : θ' ∈ representatives d k a) : (fun g => θ g + θ' g) ∈ representatives d k a := by
  have hT := lattice_stable d
  obtain ⟨hloc, hcoc, hall⟩ := h
  obtain ⟨hloc', hcoc', hall'⟩ := h'
  refine ⟨hloc.comp₂ hloc' fun x y => x + y, fun g h => ?_, fun v =>
    localAllowed_add d k a v (hall v) (hall' v)⟩
  show θ (g * h) + θ' (g * h) = (θ g + θ' g) + twistedAction D d.lattice k a g (θ h + θ' h)
  rw [hcoc, hcoc', twistedAction_add hT]
  abel

theorem scaleResidue_toResidue_two {T : Set (Space D.n)} (y : Lat D T) :
    (scaleResidue D T 1 1 (toResidue D T 1 y) : Residue D T 2) =
      toResidue D T 2 (2 ^ 1 • y) :=
  scaleResidue_toResidue 1 1 y

theorem scaleResidue_twistedAction_two {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T)
    (a : SquareClass D.F) (g : Gal(D.L/D.F)) (x : Residue D T 1) :
    (scaleResidue D T 1 1 (twistedAction D T 1 a g x) : Residue D T 2) =
      twistedAction D T 2 a g (scaleResidue D T 1 1 x) :=
  scaleResidue_twistedAction hT 1 1 a g x

theorem residueMap_scaleResidue {T : Set (Space D.n)} (x : Residue D T 1) :
    residueMap D T 2 1 (scaleResidue D T 1 1 x) = 0 := by
  obtain ⟨y, rfl⟩ := exists_toResidue 1 x
  rw [scaleResidue_toResidue_two, residueMap_toResidue (by norm_num), toResidue_eq_zero_iff,
    mem_scaled_iff, coe_two_pow_nsmul]
  exact ⟨y, y.2, rfl⟩

theorem scale_mem_representatives (d : LowDatum D) (a : SquareClass D.F)
    {ψ : Gal(D.L/D.F) → Residue D d.lattice 1} (h : ψ ∈ representatives d 1 a) :
    (fun g => (scaleResidue D d.lattice 1 1 (ψ g) : Residue D d.lattice 2)) ∈
      representatives d 2 a := by
  have hT := lattice_stable d
  obtain ⟨hloc, hcoc, hall⟩ := h
  refine ⟨hloc.comp (scaleResidue D d.lattice 1 1), fun g h => ?_,
    fun v => (allowed_scale d 1 a v 1 _).1 (hall v)⟩
  show (scaleResidue D d.lattice 1 1 (ψ (g * h)) : Residue D d.lattice 2) = _
  rw [hcoc, scaleResidue_add, scaleResidue_twistedAction_two hT]

theorem inertiaLabel_congr {d : LowDatum D} {k : ℕ}
    {θ θ' : Gal(D.L/D.F) → Residue D d.lattice k} {p : PrimeIdeal D.F}
    (h : θ (selTau D.L p) = θ' (selTau D.L p)) : inertiaLabel d k θ p = inertiaLabel d k θ' p := by
  unfold inertiaLabel
  rw [h]

theorem exists_small_generating {G ι : Type} [AddCommGroup G] [Finite G] (m : ℕ)
    (hG : Nat.card G ≤ 2 ^ m) (P : Set ι) (O : ι → Set G)
    (h : AddSubgroup.closure (⋃ p ∈ P, O p) = ⊤) :
    ∃ W : Finset ι, (W : Set ι) ⊆ P ∧ W.card ≤ m ∧
      AddSubgroup.closure (⋃ p ∈ (W : Set ι), O p) = ⊤ := by
  classical
  have key : ∀ k, ∃ W : Finset ι, (W : Set ι) ⊆ P ∧ W.card ≤ k ∧
      (AddSubgroup.closure (⋃ p ∈ (W : Set ι), O p) = ⊤ ∨
        2 ^ k ≤ Nat.card (AddSubgroup.closure (⋃ p ∈ (W : Set ι), O p))) := by
    intro k
    induction k with
    | zero =>
      refine ⟨∅, by simp, le_rfl, Or.inr ?_⟩
      rw [pow_zero]
      exact Nat.card_pos
    | succ k ih =>
      obtain ⟨W, hW, hc, h1⟩ := ih
      by_cases htop : AddSubgroup.closure (⋃ p ∈ (W : Set ι), O p) = ⊤
      · exact ⟨W, hW, hc.trans (Nat.le_succ k), Or.inl htop⟩
      have h2 := h1.resolve_left htop
      obtain ⟨p, hp, hnot⟩ : ∃ p ∈ P,
          ¬ O p ⊆ AddSubgroup.closure (⋃ p ∈ (W : Set ι), O p) := by
        by_contra hall
        push Not at hall
        apply htop
        rw [eq_top_iff, ← h]
        exact (AddSubgroup.closure_le _).2 (Set.iUnion₂_subset fun p hp => hall p hp)
      refine ⟨insert p W, ?_, (Finset.card_insert_le p W).trans (Nat.succ_le_succ hc),
        Or.inr ?_⟩
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hp
        · exact hW hx
      set H := AddSubgroup.closure (⋃ q ∈ (W : Set ι), O q)
      set H' := AddSubgroup.closure (⋃ q ∈ ((insert p W : Finset ι) : Set ι), O q)
      have hle : H ≤ H' := AddSubgroup.closure_mono (Set.iUnion₂_subset fun q hq =>
        Set.subset_iUnion₂_of_subset q
          (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hq))) le_rfl)
      have hpH' : O p ⊆ H' := fun x hx => AddSubgroup.subset_closure
        (Set.mem_iUnion₂.2 ⟨p, Finset.mem_coe.2 (Finset.mem_insert_self p W), hx⟩)
      have hne : H ≠ H' := fun e => hnot (e ▸ hpH')
      obtain ⟨t, ht⟩ := AddSubgroup.card_dvd_of_le hle
      have ht1 : t ≠ 1 := by
        rintro rfl
        rw [mul_one] at ht
        exact hne (AddSubgroup.eq_of_le_of_card_ge hle ht.le)
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [mul_zero] at ht
        exact (Nat.card_pos (α := H')).ne' ht
      have ht2 : 2 ≤ t := by omega
      rw [ht, pow_succ]
      exact Nat.mul_le_mul h2 ht2
  obtain ⟨W, hW, hc, h1⟩ := key m
  refine ⟨W, hW, hc, ?_⟩
  rcases h1 with h1 | h1
  · exact h1
  · exact AddSubgroup.eq_top_of_card_eq _
      (le_antisymm (Nat.card_le_card_of_injective _ Subtype.val_injective) (hG.trans h1))

theorem ncard_le_card_mul_ncard_ker {α β : Type} [AddCommGroup α] [AddCommGroup β] [Finite β]
    (A : Set α) (hA : A.Finite) (hsub : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ A) (f : α →+ β) :
    A.ncard ≤ Nat.card β * {x | x ∈ A ∧ f x = 0}.ncard := by
  classical
  have := Fintype.ofFinite β
  set s := hA.toFinset
  have key : ∀ b ∈ s.image f,
      (s.filter fun a => f a = b).card ≤ {x | x ∈ A ∧ f x = 0}.ncard := by
    intro b hb
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 hb
    have ha₀' : a₀ ∈ A := hA.mem_toFinset.1 ha₀
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun a => a - a₀) ?_ ?_
      (hA.subset fun x hx => hx.1)
    · intro a ha
      rw [Finset.coe_filter] at ha
      obtain ⟨has, hfa⟩ := ha
      exact ⟨hsub a (hA.mem_toFinset.1 has) a₀ ha₀', by rw [map_sub, hfa, sub_self]⟩
    · intro a _ b _ e
      exact sub_left_injective e
  rw [Set.ncard_eq_toFinset_card A hA]
  refine (Finset.card_le_mul_card_image s _ key).trans ?_
  rw [mul_comm, Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)

theorem card_residue_le (d : LowDatum D) :
    Finite (Residue D d.lattice 1) ∧ Nat.card (Residue D d.lattice 1) ≤ 2 ^ D.n := by
  have hT := lattice_stable d
  obtain ⟨M, hM⟩ := hT.1
  have hinj := residueCoordinates_injective hT hM
  refine ⟨Finite.of_injective _ hinj, ?_⟩
  calc Nat.card (Residue D d.lattice 1) ≤ Nat.card (Fin D.n → ZMod (2 ^ 1)) :=
        Nat.card_le_card_of_injective _ hinj
    _ = 2 ^ D.n := by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_one]

theorem allowedCount_le_fullCount (d : LowDatum D) (X : ℕ) (a : SquareClass D.F)
    (h : 0 < fullCount d X a) :
    allowedCount d a ≤ 2 ^ (D.n * (D.n + 1)) * fullCount d X a := by
  classical
  obtain ⟨hVfin, hVcard⟩ := card_residue_le d
  have hFC : fullCount d X a = {θ | θ ∈ representatives d 2 a ∧
      (∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) ∧ IsFull d 2 X a θ}.ncard := rfl
  obtain ⟨θ, hθ, hθc, hθf⟩ : {θ | θ ∈ representatives d 2 a ∧
      (∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) ∧ IsFull d 2 X a θ}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [← hFC]; exact h.ne')
  let O : PrimeIdeal D.F → Set (Residue D d.lattice 1 × ZMod 2) := fun p =>
    {m | ∃ g : Gal(D.L/D.F),
      m = (residueAction D d.lattice 1 g (inertiaLabel d 2 θ p) + d.column g, 1)}
  have hgen : AddSubgroup.closure (⋃ p ∈ largePrimes D X a, O p) = ⊤ := by
    have hθf' := hθf
    unfold IsFull at hθf'
    convert hθf' using 2
    ext m
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, O]
  have hMcard : Nat.card (Residue D d.lattice 1 × ZMod 2) ≤ 2 ^ (D.n + 1) := by
    rw [Nat.card_prod, Nat.card_zmod, pow_succ]
    exact Nat.mul_le_mul_right 2 hVcard
  obtain ⟨W, hW, hWc, hWgen⟩ := exists_small_generating (D.n + 1) hMcard _ O hgen
  let f : (Gal(D.L/D.F) → Residue D d.lattice 1) →+ (W → Residue D d.lattice 1) :=
    { toFun := fun ψ p => ψ (selTau D.L p.1)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsub : ∀ x ∈ representatives d 1 a, ∀ y ∈ representatives d 1 a,
      x - y ∈ representatives d 1 a := by
    intro x hx y hy
    have e : x - y = fun g => x g + y g := funext fun g => by
      rw [Pi.sub_apply, sub_eq_add_neg, residue_neg]
    rw [e]
    exact add_mem_representatives d 1 a hx hy
  have hcount := ncard_le_card_mul_ncard_ker _ (representatives_finite d 1 a) hsub f
  have hβ : Nat.card (W → Residue D d.lattice 1) ≤ 2 ^ (D.n * (D.n + 1)) := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := W), Fintype.card_coe, pow_mul]
    calc Nat.card (Residue D d.lattice 1) ^ W.card ≤ (2 ^ D.n) ^ W.card :=
          Nat.pow_le_pow_left hVcard _
      _ ≤ (2 ^ D.n) ^ (D.n + 1) := Nat.pow_le_pow_right (by positivity) hWc
  have hker : {x | x ∈ representatives d 1 a ∧ f x = 0}.ncard ≤ fullCount d X a := by
    rw [hFC]
    refine Set.ncard_le_ncard_of_injOn
      (fun ψ g => θ g + (scaleResidue D d.lattice 1 1 (ψ g) : Residue D d.lattice 2)) ?_ ?_
      ((representatives_finite d 2 a).subset fun θ h => h.1)
    · rintro ψ ⟨hψ, hf⟩
      have hzero : ∀ p ∈ W, ψ (selTau D.L p) = 0 := fun p hp => congrFun hf ⟨p, hp⟩
      refine ⟨add_mem_representatives d 2 a hθ (scale_mem_representatives d a hψ),
        fun g => ?_, ?_⟩
      · show residueMap D d.lattice 2 1 (θ g + _) = _
        rw [residueMap_add _ (by norm_num), residueMap_scaleResidue, add_zero, hθc]
      · unfold IsFull
        rw [eq_top_iff, ← hWgen]
        refine AddSubgroup.closure_mono ?_
        intro m hm
        obtain ⟨p, hp, g, rfl⟩ := Set.mem_iUnion₂.1 hm
        refine ⟨p, hW hp, g, ?_⟩
        rw [inertiaLabel_congr (θ := fun g => θ g +
          (scaleResidue D d.lattice 1 1 (ψ g) : Residue D d.lattice 2)) (θ' := θ) ?_]
        show θ (selTau D.L p) + _ = θ (selTau D.L p)
        rw [hzero p hp, scaleResidue_zero, add_zero]
    · intro ψ _ ψ' _ e
      funext g
      exact scaleResidue_injective 1 1 (add_left_cancel (congrFun e g))
  calc allowedCount d a = (representatives d 1 a).ncard := rfl
    _ ≤ Nat.card (W → Residue D d.lattice 1) *
        {x | x ∈ representatives d 1 a ∧ f x = 0}.ncard := hcount
    _ ≤ 2 ^ (D.n * (D.n + 1)) * fullCount d X a := Nat.mul_le_mul hβ hker

theorem one_le_allowedCount (d : LowDatum D) (a : SquareClass D.F) : 1 ≤ allowedCount d a := by
  have hu : ∀ g, (0 : cocycles (B0198.Twists.twist D.ρ (quadraticCharacter D.L a))).1 g ∈
      Lat D d.lattice := fun _ => zero_mem _
  have sel : Submodule.Quotient.mk (0 : cocycles (B0198.Twists.twist D.ρ
      (quadraticCharacter D.L a))) ∈ selmer D.L D.ρ D.S D.C a := by
    rw [Submodule.Quotient.mk_zero]
    exact zero_mem _
  exact (Set.ncard_pos (representatives_finite d 1 a)).2
    ⟨_, reduction_mem_representatives d 1 sel hu⟩

theorem two_pow_selmerRank_le (d : LowDatum D) (a : SquareClass D.F) :
    2 ^ selmerRank D.L D.ρ D.S D.C a ≤ allowedCount d a := by
  classical
  have hT := lattice_stable d
  obtain ⟨M, hM⟩ := hT.1
  set τw := B0198.Twists.twist D.ρ (quadraticCharacter D.L a) with hτw
  let σa : Gal(D.L/D.F) → Space D.n →ₗ[ℚ_[2]] Space D.n := fun g =>
    M.symm.toLinearMap ∘ₗ τw g ∘ₗ M.toLinearMap
  have σa_app : ∀ g x, σa g x = M.symm (τw g (M x)) := fun _ _ => rfl
  let Z : Submodule ℚ_[2] (Gal(D.L/D.F) → Space D.n) :=
    { carrier := {w | ∃ u : cocycles τw, Submodule.Quotient.mk u ∈ selmer D.L D.ρ D.S D.C a ∧
        ∀ g, w g = M.symm (u.1 g)}
      add_mem' := by
        rintro w w' ⟨u, hu, e⟩ ⟨u', hu', e'⟩
        refine ⟨u + u', ?_, fun g => ?_⟩
        · rw [Submodule.Quotient.mk_add]
          exact add_mem hu hu'
        · show w g + w' g = M.symm (u.1 g + u'.1 g)
          rw [e, e', map_add]
      zero_mem' := ⟨0, by rw [Submodule.Quotient.mk_zero]; exact zero_mem _,
        fun g => by simp⟩
      smul_mem' := by
        rintro c w ⟨u, hu, e⟩
        refine ⟨c • u, ?_, fun g => ?_⟩
        · rw [Submodule.Quotient.mk_smul]
          exact Submodule.smul_mem _ c hu
        · show c • w g = M.symm (c • u.1 g)
          rw [e, map_smul] }
  have bounded : ∀ w ∈ Z, ∃ c : ℚ_[2], c ≠ 0 ∧ ∀ g i, ‖c * w g i‖ ≤ 1 := by
    rintro w ⟨u, -, e⟩
    have hw : w = fun g => M.symm (u.1 g) := funext e
    have hc : Continuous w := by
      rw [hw]
      exact (M.symm.toLinearMap.continuous_of_finiteDimensional).comp u.2.1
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
  let R := {r : Gal(D.L/D.F) → Fin D.n → ZMod (2 ^ 1) |
    ∃ w ∈ Z, (∀ g i, ‖w g i‖ ≤ 1) ∧
      ∀ g i, r g i = B0198.RamifiedCharacters.reduction 1 (w g i)}
  let φ : (Gal(D.L/D.F) → Residue D d.lattice 1) → Gal(D.L/D.F) → Fin D.n → ZMod (2 ^ 1) :=
    fun c g => residueCoordinates M d.lattice (c g)
  have hsubR : R ⊆ φ '' representatives d 1 a := by
    rintro r ⟨w, ⟨u, hsel, e⟩, hint, hr⟩
    have hu : ∀ g, u.1 g ∈ Lat D d.lattice := fun g => by
      have h := mem_of_integral hT hM (hint g)
      rwa [e g, LinearEquiv.apply_symm_apply] at h
    refine ⟨_, reduction_mem_representatives d 1 hsel hu, funext fun g => funext fun i => ?_⟩
    show residueCoordinates M d.lattice (toResidue D d.lattice 1 ⟨u.1 g, hu g⟩) i = r g i
    rw [residueCoordinates_toResidue hT hM, hr g i, reduceVector_apply]
    exact congrArg (fun x => B0198.RamifiedCharacters.reduction 1 (x i)) (e g).symm
  have hRfin : R.Finite := ((representatives_finite d 1 a).image φ).subset hsubR
  have hRcard : R.ncard ≤ allowedCount d a :=
    (Set.ncard_le_ncard hsubR ((representatives_finite d 1 a).image φ)).trans
      (Set.ncard_image_le (representatives_finite d 1 a))
  show 2 ^ Module.finrank ℚ_[2] (selmer D.L D.ρ D.S D.C a) ≤ _
  by_cases hfd : FiniteDimensional ℚ_[2] (selmer D.L D.ρ D.S D.C a)
  · let b := Module.finBasis ℚ_[2] (selmer D.L D.ρ D.S D.C a)
    choose w hw using fun i => Submodule.Quotient.mk_surjective _ (b i).1
    refine (reduction_dimension_bound D.n σa Z bounded hRfin _ (fun i g => M.symm ((w i).1 g))
      (fun i => ⟨w i, by rw [hw i]; exact (b i).2, fun g => rfl⟩) ?_).trans hRcard
    rintro c ⟨x, hx⟩
    have zero : ∑ i, c i • b i = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero]
      simp only [Submodule.coe_smul, ← hw, ← Submodule.Quotient.mk_smul]
      rw [show (∑ i, Submodule.Quotient.mk (c i • w i) : B0198.Twists.H1 τw) =
          Submodule.Quotient.mk (∑ i, c i • w i) from (map_sum (Submodule.mkQ _) _ _).symm]
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨M x, fun g => ?_⟩
      have h := congrArg M (hx g)
      rw [map_sum, map_sub, σa_app, LinearEquiv.apply_symm_apply] at h
      simp only [map_smul, LinearEquiv.apply_symm_apply] at h
      rw [← h]
      simp [Finset.sum_apply]
    exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent c zero)
  · rw [Module.finrank_of_not_finite hfd, pow_zero]
    exact one_le_allowedCount d a

end B0198.Moment
