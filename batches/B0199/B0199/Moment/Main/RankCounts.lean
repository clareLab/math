module

public import B0199.Moment.Main.LiftSets
public import B0198.RamifiedCharacters.Core.RankCounts

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField

variable {D : Datum}

theorem localAllowed_add (T : Set (SpaceP D.p D.n)) (k : ℕ) (χ : PChar D.p D.F D.L)
    (v : Place D.F) {x y : decomposition D.L v → Residue D T k}
    (hx : x ∈ localAllowed D T k χ v) (hy : y ∈ localAllowed D T k χ v) :
    (fun g => x g + y g) ∈ localAllowed D T k χ v := by
  obtain ⟨u, hold, hnew, hu, hxu⟩ := hx
  obtain ⟨u', hold', hnew', hu', hyu⟩ := hy
  refine ⟨u + u', fun h => ?_, fun h => ?_, fun g => add_mem (hu g) (hu' g), fun g => ?_⟩
  · rw [Submodule.Quotient.mk_add]
    exact add_mem (hold h) (hold' h)
  · rw [Submodule.Quotient.mk_add, hnew h, hnew' h, add_zero]
  · show x g + y g = _
    rw [hxu g, hyu g]
    rfl

theorem localAllowed_sub (T : Set (SpaceP D.p D.n)) (k : ℕ) (χ : PChar D.p D.F D.L)
    (v : Place D.F) {x y : decomposition D.L v → Residue D T k}
    (hx : x ∈ localAllowed D T k χ v) (hy : y ∈ localAllowed D T k χ v) :
    (fun g => x g - y g) ∈ localAllowed D T k χ v := by
  obtain ⟨u, hold, hnew, hu, hxu⟩ := hx
  obtain ⟨u', hold', hnew', hu', hyu⟩ := hy
  refine ⟨u - u', fun h => ?_, fun h => ?_, fun g => sub_mem (hu g) (hu' g), fun g => ?_⟩
  · rw [Submodule.Quotient.mk_sub]
    exact sub_mem (hold h) (hold' h)
  · rw [Submodule.Quotient.mk_sub, hnew h, hnew' h, sub_zero]
  · show x g - y g = _
    rw [hxu g, hyu g]
    rfl

theorem add_mem_representatives (T : Set (SpaceP D.p D.n)) (k : ℕ) (χ : PChar D.p D.F D.L)
    {θ θ' : Gal(D.L/D.F) → Residue D T k} (h : θ ∈ representatives D T k χ)
    (h' : θ' ∈ representatives D T k χ) : (fun g => θ g + θ' g) ∈ representatives D T k χ := by
  obtain ⟨hloc, hcoc, hall⟩ := h
  obtain ⟨hloc', hcoc', hall'⟩ := h'
  refine ⟨hloc.comp₂ hloc' fun x y => x + y, fun g h => ?_, fun v =>
    localAllowed_add T k χ v (hall v) (hall' v)⟩
  show θ (g * h) + θ' (g * h) = (θ g + θ' g) + twistedAct D T k χ g (θ h + θ' h)
  rw [hcoc, hcoc', map_add]
  abel

theorem sub_mem_representatives (T : Set (SpaceP D.p D.n)) (k : ℕ) (χ : PChar D.p D.F D.L)
    {θ θ' : Gal(D.L/D.F) → Residue D T k} (h : θ ∈ representatives D T k χ)
    (h' : θ' ∈ representatives D T k χ) : θ - θ' ∈ representatives D T k χ := by
  obtain ⟨hloc, hcoc, hall⟩ := h
  obtain ⟨hloc', hcoc', hall'⟩ := h'
  refine ⟨hloc.comp₂ hloc' fun x y => x - y, fun g h => ?_, fun v =>
    localAllowed_sub T k χ v (hall v) (hall' v)⟩
  show θ (g * h) - θ' (g * h) = (θ g - θ' g) + twistedAct D T k χ g (θ h - θ' h)
  rw [hcoc, hcoc', map_sub]
  abel

theorem scaleResidue_twistedAct (T : Set (SpaceP D.p D.n)) (a k : ℕ) (χ : PChar D.p D.F D.L)
    (g : Gal(D.L/D.F)) (x : Residue D T k) :
    scaleResidue D T a k (twistedAct D T k χ g x) =
      twistedAct D T (k + a) χ g (scaleResidue D T a k x) := by
  obtain ⟨y, rfl⟩ := exists_toResidue T k x
  rw [twistedAct_toResidue, scaleResidue_toResidue, scaleResidue_toResidue,
    twistedAct_toResidue]
  exact congrArg (toResidue T (k + a)) (Subtype.ext (lamPow_twist χ.1 a g y))

theorem scale_mem_representatives (T : Set (SpaceP D.p D.n)) (χ : PChar D.p D.F D.L)
    {ψ : Gal(D.L/D.F) → Residue D T 1} (h : ψ ∈ representatives D T 1 χ) :
    (fun g => (scaleResidue D T 1 1 (ψ g) : Residue D T 2)) ∈ representatives D T 2 χ := by
  obtain ⟨hloc, hcoc, hall⟩ := h
  refine ⟨hloc.comp _, fun g h => ?_, fun v => (allowed_scale T 1 χ v 1 _).1 (hall v)⟩
  show (scaleResidue D T 1 1 (ψ (g * h)) : Residue D T 2) = _
  rw [hcoc, map_add, scaleResidue_twistedAct]

theorem residueMap_scaleResidue (T : Set (SpaceP D.p D.n)) (x : Residue D T 1) :
    residueMap D T (show 1 ≤ 2 by norm_num) (scaleResidue D T 1 1 x) = 0 := by
  obtain ⟨y, rfl⟩ := exists_toResidue T 1 x
  rw [scaleResidue_toResidue]
  exact (toResidue_eq_zero_iff T 1 _).2 ⟨y, y.2, rfl⟩

theorem scaleResidue_injective (T : Set (SpaceP D.p D.n)) :
    Function.Injective (scaleResidue D T 1 1) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := exists_toResidue T 1 x
  rw [scaleResidue_toResidue, toResidue_eq_zero_iff] at hx
  obtain ⟨z, hz, e⟩ := hx
  have e' : (lam D ^ 1) (y : SpaceP D.p D.n) = (lam D ^ 1) ((lam D ^ 1) z) := by
    rw [← mul_apply_eq_comp, ← pow_add]
    exact e.symm
  have hy := lam_pow_injective D 1 e'
  exact (toResidue_eq_zero_iff T 1 y).2 ⟨z, hz, hy.symm⟩

theorem inertiaLabel_congr (T : Set (SpaceP D.p D.n)) {k : ℕ}
    {θ θ' : Gal(D.L/D.F) → Residue D T k} (χ : PChar D.p D.F D.L) {q : PrimeIdeal D.F}
    (h : θ (selTau D q) = θ' (selTau D q)) :
    inertiaLabel D T k θ χ q = inertiaLabel D T k θ' χ q := by
  unfold inertiaLabel
  rw [h]

theorem finite_of_ker_finite {α β : Type} [AddCommGroup α] [AddCommGroup β] [Finite β]
    (A : Set α) (hsub : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ A) (f : α →+ β)
    (hK : {x | x ∈ A ∧ f x = 0}.Finite) : A.Finite := by
  have hcover : A ⊆ ⋃ b : β, {x | x ∈ A ∧ f x = b} := fun x hx =>
    Set.mem_iUnion.2 ⟨f x, hx, rfl⟩
  refine (Set.finite_iUnion fun b => ?_).subset hcover
  rcases Set.eq_empty_or_nonempty {x | x ∈ A ∧ f x = b} with he | ⟨a₀, ha₀, hfa⟩
  · rw [he]
    exact Set.finite_empty
  refine (hK.image fun k => k + a₀).subset fun x hx => ⟨x - a₀, ⟨hsub x hx.1 a₀ ha₀, ?_⟩, ?_⟩
  · rw [map_sub, hx.2, hfa, sub_self]
  · exact sub_add_cancel x a₀

theorem allowedCount_le_fullCount (d : LowDatum D) (H : ℝ) (χ : PChar D.p D.F D.L)
    (h : 0 < fullCount d H χ) :
    allowedCount D d.lattice χ ≤
      D.p ^ (Nat.card (Residue D d.lattice 1) * (Nat.card (Residue D d.lattice 1) * D.p)) *
        fullCount d H χ := by
  classical
  have hT := lattice_stable d
  have : Finite (Residue D d.lattice 1) := residue_finite hT 1
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  set c := Nat.card (Residue D d.lattice 1)
  have hfin2 : (fullSet d H χ).Finite := Set.finite_of_ncard_pos h
  obtain ⟨θ, hθ, hθc, hθf⟩ : (fullSet d H χ).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [← fullCount_eq]; exact h.ne')
  let O : PrimeIdeal D.F → Set (Residue D d.lattice 1 × ZMod D.p) := fun q =>
    {m | ∃ g : Gal(D.L/D.F), m = extendedAction d g (inertiaLabel D d.lattice 2 θ χ q, 1)}
  have hgen : AddSubgroup.closure (⋃ q ∈ largePrimes D H χ, O q) = ⊤ := by
    have hθf' := hθf
    unfold IsFull at hθf'
    convert hθf' using 2
    ext m
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, O]
  have hMcard : Nat.card (Residue D d.lattice 1 × ZMod D.p) ≤ 2 ^ (c * D.p) := by
    rw [Nat.card_prod, Nat.card_zmod]
    exact (Nat.lt_two_pow_self).le
  obtain ⟨W, hW, hWc, hWgen⟩ := B0198.Moment.exists_small_generating (c * D.p) hMcard _ O hgen
  let f : (Gal(D.L/D.F) → Residue D d.lattice 1) →+ (W → Residue D d.lattice 1) :=
    { toFun := fun ψ q => ψ (selTau D q.1)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsub : ∀ x ∈ representatives D d.lattice 1 χ, ∀ y ∈ representatives D d.lattice 1 χ,
      x - y ∈ representatives D d.lattice 1 χ := fun x hx y hy =>
    sub_mem_representatives d.lattice 1 χ hx hy
  have hkerinj : Set.InjOn
      (fun ψ g => θ g + (scaleResidue D d.lattice 1 1 (ψ g) : Residue D d.lattice 2))
      {x | x ∈ representatives D d.lattice 1 χ ∧ f x = 0} := by
    intro ψ _ ψ' _ e
    funext g
    exact scaleResidue_injective d.lattice (add_left_cancel (congrFun e g))
  have hkermap : Set.MapsTo
      (fun ψ g => θ g + (scaleResidue D d.lattice 1 1 (ψ g) : Residue D d.lattice 2))
      {x | x ∈ representatives D d.lattice 1 χ ∧ f x = 0} (fullSet d H χ) := by
    rintro ψ ⟨hψ, hf⟩
    have hzero : ∀ q ∈ W, ψ (selTau D q) = 0 := fun q hq => congrFun hf ⟨q, hq⟩
    refine ⟨add_mem_representatives d.lattice 2 χ hθ (scale_mem_representatives d.lattice χ hψ),
      fun g => ?_, ?_⟩
    · show residueMap D d.lattice _ (θ g + _) = _
      rw [map_add, residueMap_scaleResidue, add_zero, hθc]
    · unfold IsFull
      rw [eq_top_iff, ← hWgen]
      refine AddSubgroup.closure_mono ?_
      intro m hm
      obtain ⟨q, hq, g, rfl⟩ := Set.mem_iUnion₂.1 hm
      refine ⟨q, hW hq, g, ?_⟩
      rw [inertiaLabel_congr d.lattice (θ := fun g => θ g +
        (scaleResidue D d.lattice 1 1 (ψ g) : Residue D d.lattice 2)) (θ' := θ) χ ?_]
      show θ (selTau D q) + _ = θ (selTau D q)
      rw [hzero q hq, map_zero, add_zero]
  have hKfin : {x | x ∈ representatives D d.lattice 1 χ ∧ f x = 0}.Finite :=
    Set.Finite.of_finite_image (hfin2.subset (Set.mapsTo_iff_image_subset.1 hkermap)) hkerinj
  have hAfin := finite_of_ker_finite _ hsub f hKfin
  have hcount := B0198.Moment.ncard_le_card_mul_ncard_ker _ hAfin hsub f
  have hβ : Nat.card (W → Residue D d.lattice 1) ≤ D.p ^ (c * (c * D.p)) := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := W), Fintype.card_coe, pow_mul]
    calc c ^ W.card ≤ c ^ (c * D.p) := by
          rcases Nat.eq_zero_or_pos c with hc | hc
          · have : (Nat.card (Residue D d.lattice 1)) ≠ 0 := Nat.card_pos.ne'
            exact absurd hc this
          · exact Nat.pow_le_pow_right hc hWc
      _ ≤ (D.p ^ c) ^ (c * D.p) :=
          Nat.pow_le_pow_left (Nat.lt_pow_self (Fact.out : D.p.Prime).one_lt).le _
  have hker : {x | x ∈ representatives D d.lattice 1 χ ∧ f x = 0}.ncard ≤ fullCount d H χ := by
    rw [fullCount_eq]
    exact Set.ncard_le_ncard_of_injOn _ hkermap hkerinj hfin2
  calc allowedCount D d.lattice χ = (representatives D d.lattice 1 χ).ncard := rfl
    _ ≤ Nat.card (W → Residue D d.lattice 1) *
        {x | x ∈ representatives D d.lattice 1 χ ∧ f x = 0}.ncard := hcount
    _ ≤ D.p ^ (c * (c * D.p)) * fullCount d H χ := Nat.mul_le_mul hβ hker

theorem allowedCountBound (D : Datum) : ∃ N : ℕ, ∀ (d : LowDatum D) (H : ℝ)
    (χ : PChar D.p D.F D.L), 0 < fullCount d H χ →
      allowedCount D d.lattice χ ≤ D.p ^ N * fullCount d H χ := by
  classical
  let e : LowDatum D → ℕ := fun d =>
    Nat.card (Residue D d.lattice 1) * (Nat.card (Residue D d.lattice 1) * D.p)
  refine ⟨∑ d, e d, fun d H χ h => (allowedCount_le_fullCount d H χ h).trans ?_⟩
  refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Fact.out : D.p.Prime).pos ?_)
  exact Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)

end B0199.Moment
