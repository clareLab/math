module

public import B0198.Moment.Means.CupReciprocity

@[expose] public section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists NumberField

theorem isLocallyConstant_smul_const {G M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G M]
    (hopen : ∀ x : M, IsOpen (MulAction.stabilizer G x : Set G)) (m : M) :
    IsLocallyConstant fun g : G => g • m := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro y
  rw [isOpen_iff_mem_nhds]
  intro g hg
  have hU : IsOpen ((fun k => g⁻¹ * k) ⁻¹' (MulAction.stabilizer G m : Set G)) :=
    (hopen m).preimage (continuous_const.mul continuous_id)
  refine Filter.mem_of_superset (hU.mem_nhds ?_) ?_
  · simp
  · intro k hk
    simp only [Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff, mul_smul] at hk
    have h1 := congrArg (g • ·) hk
    simp only [smul_inv_smul] at h1
    exact h1.trans hg

theorem isOpen_stabilizer_prod {G M N : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G M] [MulAction G N]
    (hM : ∀ x : M, IsOpen (MulAction.stabilizer G x : Set G))
    (hN : ∀ x : N, IsOpen (MulAction.stabilizer G x : Set G)) (z : M × N) :
    IsOpen (MulAction.stabilizer G z : Set G) := by
  refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer G z.1 ⊓ MulAction.stabilizer G z.2)
    ?_ ?_
  · intro g hg
    rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff] at hg
    rw [MulAction.mem_stabilizer_iff]
    exact Prod.ext hg.1 hg.2
  · rw [Subgroup.coe_inf]
    exact (hM z.1).inter (hN z.2)

theorem cup_difference_coboundary {G M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup M] [DistribMulAction G M]
    (hopen : ∀ x : M, IsOpen (MulAction.stabilizer G x : Set G))
    (u u' : G → M) (w w' : G → (M →+ ZMod 2)) (hu : IsLocallyConstant u)
    (hw' : IsLocallyConstant w') (hcu : ∀ g h, u (g * h) = u g + g • u h)
    (hcw' : ∀ g h x, w' (g * h) x = w' g x + w' h (g⁻¹ • x)) (H : Subgroup G) (m : M)
    (hm : ∀ g ∈ H, u g - u' g = g • m - m) (β : M →+ ZMod 2)
    (hβ : ∀ g ∈ H, ∀ x, w g x - w' g x = β (g⁻¹ • x) - β x) :
    ∃ b : H → ZMod 2, IsLocallyConstant b ∧
      ∀ g h : H, w g (g • u h) + w' g (g • u' h) = b g + b h - b (g * h) := by
  refine ⟨fun g => β (u g) - w' g (g • m), ?_, fun g h => ?_⟩
  · exact ((hu.comp β).comp₂ (hw'.comp₂ (isLocallyConstant_smul_const hopen m)
      fun f x => f x) fun x y => x - y).comp_continuous continuous_subtype_val
  · have h1 := hβ g g.2 ((g : G) • u h)
    have h2 := hm h h.2
    have h3 : u' h = u h - ((h : G) • m - m) := by rw [← h2]; abel
    rw [inv_smul_smul] at h1
    have h5 : ((g : G) • u' h) = (g : G) • u h - ((g : G) * h) • m + (g : G) • m := by
      rw [h3, smul_sub, smul_sub, mul_smul]
      abel
    change w g ((g : G) • u h) + w' g ((g : G) • u' h) =
      (β (u g) - w' g ((g : G) • m)) + (β (u h) - w' h ((h : G) • m)) -
        (β (u ((g : G) * h)) - w' ((g : G) * h) (((g : G) * h) • m))
    rw [h5, hcu, hcw']
    simp only [map_add, map_sub, mul_smul, inv_smul_smul]
    have h2' : (2 : ZMod 2) = 0 := rfl
    linear_combination h1 + (w' g ((g : G) • u h) + w' g ((g : G) • m) -
      w' g ((g : G) • (h : G) • m)) * h2'

theorem four_term_reversal (hrec : B0198.Moment.Local.BinaryCupReciprocity)
    (htame : B0198.Moment.Local.TameCupError)
    {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [Finite M] [DistribMulAction Gal(L/F) M]
    (hopen : ∀ x : M, IsOpen (MulAction.stabilizer Gal(L/F) x : Set Gal(L/F)))
    (S : Finset (PrimeIdeal F)) (hS : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S)
    (hM : ∀ p : PrimeIdeal F, p ∉ S →
      ∀ g ∈ (primeAbove L p).inertia Gal(L/F), ∀ x : M, g • x = x)
    (τ φ : PrimeIdeal F → Gal(L/F))
    (hτ : ∀ p : PrimeIdeal F, p ∉ S → τ p ∈ (primeAbove L p).inertia Gal(L/F) ∧
      ∃ a : F, ∃ y : L, y ^ 2 = algebraMap F L a ∧ τ p y ≠ y)
    (hφ : ∀ p : PrimeIdeal F, p ∉ S → IsFrobenius L p (primeAbove L p) (φ p))
    (p q p' q' : PrimeIdeal F) (hp : p ∉ S) (hq : q ∉ S) (hp' : p' ∉ S) (hq' : q' ∉ S)
    (hpq : p ≠ q) (hpq' : p ≠ q') (hp'q : p' ≠ q) (hp'q' : p' ≠ q')
    (u u' : Gal(L/F) → M) (w w' : Gal(L/F) → (M →+ ZMod 2))
    (hu : IsLocallyConstant u) (hu' : IsLocallyConstant u') (hw : IsLocallyConstant w)
    (hw' : IsLocallyConstant w')
    (hcu : ∀ g h, u (g * h) = u g + g • u h) (hcu' : ∀ g h, u' (g * h) = u' g + g • u' h)
    (hcw : ∀ g h x, w (g * h) x = w g x + w h (g⁻¹ • x))
    (hcw' : ∀ g h x, w' (g * h) x = w' g x + w' h (g⁻¹ • x))
    (hu0 : ∀ r : PrimeIdeal F, r ∉ S → r ≠ q →
      ∀ g ∈ (primeAbove L r).inertia Gal(L/F), u g = 0)
    (hu0' : ∀ r : PrimeIdeal F, r ∉ S → r ≠ q' →
      ∀ g ∈ (primeAbove L r).inertia Gal(L/F), u' g = 0)
    (hw0 : ∀ r : PrimeIdeal F, r ∉ S → r ≠ p →
      ∀ g ∈ (primeAbove L r).inertia Gal(L/F), w g = 0)
    (hw0' : ∀ r : PrimeIdeal F, r ∉ S → r ≠ p' →
      ∀ g ∈ (primeAbove L r).inertia Gal(L/F), w' g = 0)
    (hold_u : ∀ v : Place F, IsOld S v →
      ∃ m : M, ∀ g ∈ decomposition L v, u g - u' g = g • m - m)
    (hold_w : ∀ v : Place F, IsOld S v → ∃ β : M →+ ZMod 2,
      ∀ g ∈ decomposition L v, ∀ x, w g x - w' g x = β (g⁻¹ • x) - β x) :
    w (τ p) (u (φ p)) + w (φ q) (u (τ q)) = w' (τ p') (u' (φ p')) + w' (φ q') (u' (τ q')) := by
  classical
  let U : Gal(L/F) → M × M := fun g => (u g, u' g)
  let W : Gal(L/F) → (M × M →+ ZMod 2) := fun g => (w g).coprod (w' g)
  have hW : ∀ g (z : M × M), W g z = w g z.1 + w' g z.2 := fun g z => rfl
  have hUlc : IsLocallyConstant U := hu.prodMk hu'
  have hWlc : IsLocallyConstant W := hw.comp₂ hw' fun a b => a.coprod b
  have hcU : ∀ g h, U (g * h) = U g + g • U h := fun g h => Prod.ext (hcu g h) (hcu' g h)
  have hcW : ∀ g h z, W (g * h) z = W g z + W h (g⁻¹ • z) := by
    intro g h z
    rw [hW, hW, hW, hcw, hcw']
    change _ = _ + _ + (w h (g⁻¹ • z.1) + w' h (g⁻¹ • z.2))
    ring
  have hMM : ∀ r : PrimeIdeal F, r ∉ S →
      ∀ g ∈ (primeAbove L r).inertia Gal(L/F), ∀ z : M × M, g • z = z :=
    fun r hr g hg z => Prod.ext (hM r hr g hg z.1) (hM r hr g hg z.2)
  have hPQ : Disjoint ({p, p'} : Finset (PrimeIdeal F)) {q, q'} := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr hr'
    rcases hr with rfl | rfl <;> rcases hr' with h | h
    exacts [hpq h, hpq' h, hp'q h, hp'q' h]
  have hU0 : ∀ r : PrimeIdeal F, r ∉ S → r ∉ ({q, q'} : Finset (PrimeIdeal F)) →
      ∀ g ∈ (primeAbove L r).inertia Gal(L/F), U g = 0 := by
    intro r hr hrQ g hg
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrQ
    exact Prod.ext (hu0 r hr hrQ.1 g hg) (hu0' r hr hrQ.2 g hg)
  have hW0 : ∀ r : PrimeIdeal F, r ∉ S → r ∉ ({p, p'} : Finset (PrimeIdeal F)) →
      ∀ g ∈ (primeAbove L r).inertia Gal(L/F), W g = 0 := by
    intro r hr hrP g hg
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrP
    refine AddMonoidHom.ext fun z => ?_
    rw [hW, hw0 r hr hrP.1 g hg, hw0' r hr hrP.2 g hg]
    simp
  have hold : ∀ v : Place F, IsOld S v → ∃ b : decomposition L v → ZMod 2,
      IsLocallyConstant b ∧ ∀ g h : decomposition L v, W g (g • U h) = b g + b h - b (g * h) := by
    intro v hv
    obtain ⟨m, hm⟩ := hold_u v hv
    obtain ⟨β, hβ⟩ := hold_w v hv
    exact cup_difference_coboundary hopen u u' w w' hu hw' hcu hcw' _ m hm β hβ
  have hPS : ∀ r ∈ ({p, p'} : Finset (PrimeIdeal F)), r ∉ S := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have hQS : ∀ r ∈ ({q, q'} : Finset (PrimeIdeal F)), r ∉ S := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have key := reciprocity_sum hrec htame (M := M × M) (isOpen_stabilizer_prod hopen hopen) S hS
    hMM τ φ hτ hφ U W hUlc hWlc hcU hcW {p, p'} {q, q'} hPQ hPS hQS hU0 hW0 hold
  have hP : ∑ r ∈ ({p, p'} : Finset (PrimeIdeal F)), W (τ r) (U (φ r)) =
      w (τ p) (u (φ p)) + w' (τ p') (u' (φ p')) := by
    by_cases h : p = p'
    · subst h
      simp [hW, U]
    · rw [Finset.sum_pair h, hW, hW]
      change w (τ p) (u (φ p)) + w' (τ p) (u' (φ p)) +
        (w (τ p') (u (φ p')) + w' (τ p') (u' (φ p'))) = _
      rw [hw0' p hp h (τ p) (hτ p hp).1, hw0 p' hp' (Ne.symm h) (τ p') (hτ p' hp').1]
      simp
  have hQ : ∑ r ∈ ({q, q'} : Finset (PrimeIdeal F)), W (φ r) (U (τ r)) =
      w (φ q) (u (τ q)) + w' (φ q') (u' (τ q')) := by
    by_cases h : q = q'
    · subst h
      simp [hW, U]
    · rw [Finset.sum_pair h, hW, hW]
      change w (φ q) (u (τ q)) + w' (φ q) (u' (τ q)) +
        (w (φ q') (u (τ q')) + w' (φ q') (u' (τ q'))) = _
      rw [hu0' q hq h (τ q) (hτ q hq).1, hu0 q' hq' (Ne.symm h) (τ q') (hτ q' hq').1]
      simp
  rw [hP, hQ] at key
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination key - (w' (τ p') (u' (φ p')) + w' (φ q') (u' (τ q'))) * h2

end B0198.Moment.Means
