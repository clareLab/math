module

public import B0198.Moment.Local.Conditions
public import B0198.RamifiedCharacters.Arithmetic.DecompositionCup
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedCoboundary
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters Topology Filter
open scoped Pointwise

abbrev contragredient (G M : Type) [Group G] [AddCommGroup M] [DistribMulAction G M] :
    DistribMulAction G (M →+ ZMod 2) where
  smul g f :=
    { toFun := fun x => f (g⁻¹ • x)
      map_zero' := by rw [smul_zero, map_zero]
      map_add' := fun x y => by rw [smul_add, map_add] }
  one_smul f := AddMonoidHom.ext fun x =>
    show f (1⁻¹ • x) = f x by rw [inv_one, one_smul]
  mul_smul g h f := AddMonoidHom.ext fun x =>
    show f ((g * h)⁻¹ • x) = f (h⁻¹ • g⁻¹ • x) by rw [mul_inv_rev, mul_smul]
  smul_zero g := AddMonoidHom.ext fun x => AddMonoidHom.zero_apply (g⁻¹ • x)
  smul_add g f f' := AddMonoidHom.ext fun x => AddMonoidHom.add_apply f f' (g⁻¹ • x)

theorem zmod_two_eq_zero_of_ne_one : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide

theorem isOpen_stabilizer_dual {G M : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup M] [Finite M] [DistribMulAction G M]
    (hopen : ∀ x : M, IsOpen (MulAction.stabilizer G x : Set G)) (f : M →+ ZMod 2) :
    IsOpen (@MulAction.stabilizer G (M →+ ZMod 2) _
      (contragredient G M).toMulAction f : Set G) := by
  let _ := contragredient G M
  refine Subgroup.isOpen_mono (H₁ := ⨅ x : M, MulAction.stabilizer G x) ?_ ?_
  · intro g hg
    rw [MulAction.mem_stabilizer_iff]
    ext x
    have hx : g⁻¹ ∈ MulAction.stabilizer G x := inv_mem (Subgroup.mem_iInf.mp hg x)
    change f (g⁻¹ • x) = f x
    rw [MulAction.mem_stabilizer_iff.mp hx]
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite hopen

theorem cup_isLocallyConstant {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [DistribMulAction G M]
    (stab : ∀ x : M, IsOpen (MulAction.stabilizer G x : Set G))
    {u : G → M} {w : G → (M →+ ZMod 2)} (uc : IsLocallyConstant u)
    (wc : IsLocallyConstant w) :
    IsLocallyConstant (Function.uncurry fun g h => w g (g • u h)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  rintro ⟨g, h⟩
  have h1 : ∀ᶠ p in 𝓝 (g, h), w p.1 = w g :=
    (continuous_fst.tendsto (g, h)).eventually (wc.eventually_eq g)
  have h2 : ∀ᶠ p in 𝓝 (g, h), u p.2 = u h :=
    (continuous_snd.tendsto (g, h)).eventually (uc.eventually_eq h)
  have o : IsOpen ((fun k => g⁻¹ * k) ⁻¹' (MulAction.stabilizer G (u h) : Set G)) :=
    (stab (u h)).preimage (continuous_const.mul continuous_id)
  have m : g ∈ (fun k => g⁻¹ * k) ⁻¹' (MulAction.stabilizer G (u h) : Set G) := by
    change g⁻¹ * g ∈ MulAction.stabilizer G (u h)
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  have h3' : ∀ᶠ k in 𝓝 g, k • u h = g • u h := by
    refine mem_of_superset (o.mem_nhds m) fun k hk => ?_
    have e : (g⁻¹ * k) • u h = u h := hk
    rw [mul_smul, inv_smul_eq_iff] at e
    exact e
  have h3 : ∀ᶠ p in 𝓝 (g, h), p.1 • u h = g • u h :=
    (continuous_fst.tendsto (g, h)).eventually h3'
  filter_upwards [h1, h2, h3] with p a b c
  change w p.1 (p.1 • u p.2) = w g (g • u h)
  rw [a, b, c]

theorem coboundary_of_sum {H : Type} [Group H] [TopologicalSpace H]
    (e e' : H → H → ZMod 2) (c : H → ZMod 2) (hc : IsLocallyConstant c)
    (hsum : ∀ g h, e g h + e' g h = c (g * h) - c g - c h)
    (he : ∃ b : H → ZMod 2, IsLocallyConstant b ∧ ∀ g h, e g h = b g + b h - b (g * h)) :
    ∃ b : H → ZMod 2, IsLocallyConstant b ∧ ∀ g h, e' g h = b g + b h - b (g * h) := by
  obtain ⟨b, hb, hbe⟩ := he
  refine ⟨fun g => -b g - c g, hb.comp₂ hc fun x y => -x - y, fun g h => ?_⟩
  have := hsum g h
  rw [hbe] at this
  linear_combination this

theorem cup_coboundary_swap {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    [DistribMulAction G M] (u : G → M) (w : G → (M →+ ZMod 2)) (hu : IsLocallyConstant u)
    (hw : IsLocallyConstant w) (hu' : ∀ g h, u (g * h) = u g + g • u h)
    (hw' : ∀ g h x, w (g * h) x = w g x + w h (g⁻¹ • x)) (H : Subgroup G) :
    (∃ b : H → ZMod 2, IsLocallyConstant b ∧
        ∀ g h : H, w g (g • u h) = b g + b h - b (g * h)) ↔
      ∃ b : H → ZMod 2, IsLocallyConstant b ∧
        ∀ g h : H, w h (g⁻¹ • u g) = b g + b h - b (g * h) := by
  have key : ∀ g h : G, w g (g • u h) + w h (g⁻¹ • u g) =
      w (g * h) (u (g * h)) - w g (u g) - w h (u h) := by
    intro g h
    rw [hu', hw']
    simp only [map_add, smul_add, inv_smul_smul]
    ring
  have hc : IsLocallyConstant fun k : H => w k (u k) :=
    (hw.comp₂ hu fun f x => f x).comp_continuous continuous_subtype_val
  constructor
  · exact coboundary_of_sum _ _ _ hc fun g h => key g h
  · refine coboundary_of_sum _ _ _ hc fun g h => ?_
    rw [add_comm]
    exact key g h

theorem tame_cup_error : Local.TameCupError := by
  intro F L _ _ _ _ _ M _ _ _ _ stab u w uc wc ucr wcr p odd triv uin τ hτ moves φ hφ
  obtain ⟨prime, lies⟩ := primeAbove_spec (L := L) p
  let P := primeAbove L p
  let H := MulAction.stabilizer Gal(L/F) P
  let x : H := ⟨τ, Ideal.inertia_le_stabilizer _ hτ⟩
  let y : H := ⟨φ, frobenius_mem_stabilizer p P prime lies φ hφ⟩
  let _ : DistribMulAction H (M →+ ZMod 2) := contragredient H M
  let B : (M →+ ZMod 2) →+ M →+ Binary := AddMonoidHom.id _
  let c : H → (M →+ ZMod 2) := fun g => w g.val
  let d : H → M := fun g => u g.val
  have key := decomposition_cup F L p P odd prime lies x y hτ moves hφ
    (M := M →+ ZMod 2) (N := M)
    (fun g hg m => AddMonoidHom.ext fun t =>
      congrArg m (triv _ (Subgroup.inv_mem _ hg) t))
    (fun g hg t => triv g.val hg t) B
    (fun g m t => by
      show m ((g⁻¹ : H) • (g : H) • t) = m t
      rw [inv_smul_smul])
    c d (wc.comp_continuous continuous_subtype_val) (uc.comp_continuous continuous_subtype_val)
    (fun g h => AddMonoidHom.ext fun t => wcr g.val h.val t) (fun g h => ucr g.val h.val)
  have hd0 : u τ = 0 := uin τ hτ
  have key' : (∃ b : H → Binary, IsLocallyConstant b ∧
      ∀ g h, B (c g) (g • d h) = b g + b h - b (g * h)) ↔ w τ (u φ) = 0 :=
    key.trans (by simp [B, c, d, x, y, hd0])
  have z2 : ∀ v : ZMod 2, v = 1 ↔ ¬ v = 0 := by decide
  rw [z2]
  exact not_congr key'

theorem reciprocity_sum (hrec : Local.BinaryCupReciprocity) (htame : Local.TameCupError)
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
    (u : Gal(L/F) → M) (w : Gal(L/F) → (M →+ ZMod 2)) (hu : IsLocallyConstant u)
    (hw : IsLocallyConstant w) (hu' : ∀ g h, u (g * h) = u g + g • u h)
    (hw' : ∀ g h x, w (g * h) x = w g x + w h (g⁻¹ • x))
    (P Q : Finset (PrimeIdeal F)) (hPQ : Disjoint P Q) (hPS : ∀ p ∈ P, p ∉ S)
    (hQS : ∀ p ∈ Q, p ∉ S)
    (hu0 : ∀ p : PrimeIdeal F, p ∉ S → p ∉ Q →
      ∀ g ∈ (primeAbove L p).inertia Gal(L/F), u g = 0)
    (hw0 : ∀ p : PrimeIdeal F, p ∉ S → p ∉ P →
      ∀ g ∈ (primeAbove L p).inertia Gal(L/F), w g = 0)
    (hold : ∀ v : Place F, IsOld S v → ∃ b : decomposition L v → ZMod 2, IsLocallyConstant b ∧
      ∀ g h : decomposition L v, w g (g • u h) = b g + b h - b (g * h)) :
    ∑ p ∈ P, w (τ p) (u (φ p)) + ∑ p ∈ Q, w (φ p) (u (τ p)) = 0 := by
  classical
  have hodd : ∀ p : PrimeIdeal F, p ∉ S → (2 : 𝓞 F) ∉ p.asIdeal := fun p hp h2 => hp (hS p h2)
  have hfirst : ∀ p : PrimeIdeal F, p ∉ S → p ∉ Q →
      ((¬ ∃ b : decomposition L (.inl p) → ZMod 2, IsLocallyConstant b ∧
        ∀ g h : decomposition L (.inl p), w g (g • u h) = b g + b h - b (g * h)) ↔
        w (τ p) (u (φ p)) = 1) :=
    fun p hp hq => htame F L M hopen u w hu hw hu' hw' p (hodd p hp) (hM p hp) (hu0 p hp hq)
      (τ p) (hτ p hp).1 (hτ p hp).2 (φ p) (hφ p hp)
  have hsecond : ∀ p : PrimeIdeal F, p ∉ S → p ∉ P →
      ((¬ ∃ b : decomposition L (.inl p) → ZMod 2, IsLocallyConstant b ∧
        ∀ g h : decomposition L (.inl p), w g (g • u h) = b g + b h - b (g * h)) ↔
        w (φ p) (u (τ p)) = 1) := by
    intro p hp hpP
    let _ := contragredient Gal(L/F) M
    have : Finite (M →+ ZMod 2) := Finite.of_injective _ DFunLike.coe_injective
    let ev₀ : M → ((M →+ ZMod 2) →+ ZMod 2) := fun x =>
      { toFun := fun f => f x
        map_zero' := AddMonoidHom.zero_apply _
        map_add' := fun f f' => AddMonoidHom.add_apply f f' _ }
    let ev : Gal(L/F) → ((M →+ ZMod 2) →+ ZMod 2) := fun g => ev₀ (u g)
    have hwc : ∀ g h, w (g * h) = w g + g • w h := fun g h => AddMonoidHom.ext fun x => hw' g h x
    have hevc : ∀ g h (f : M →+ ZMod 2), ev (g * h) f = ev g f + ev h (g⁻¹ • f) := by
      intro g h f
      change f (u (g * h)) = f (u g) + f ((g⁻¹)⁻¹ • u h)
      rw [inv_inv, hu', map_add]
    have hinert : ∀ g ∈ (primeAbove L p).inertia Gal(L/F), ∀ f : M →+ ZMod 2, g • f = f := by
      intro g hg f
      ext x
      change f (g⁻¹ • x) = f x
      rw [hM p hp g⁻¹ (inv_mem hg)]
    have h := htame F L (M →+ ZMod 2) (isOpen_stabilizer_dual hopen) w ev hw (hu.comp ev₀) hwc
      hevc p (hodd p hp) hinert (hw0 p hp hpP) (τ p) (hτ p hp).1 (hτ p hp).2 (φ p) (hφ p hp)
    exact (not_congr (cup_coboundary_swap u w hu hw hu' hw' _)).trans h
  have hout : ∀ v : Place F, (∀ p ∈ P ∪ Q, v ≠ .inl p) →
      ∃ b : decomposition L v → ZMod 2, IsLocallyConstant b ∧
        ∀ g h : decomposition L v, w g (g • u h) = b g + b h - b (g * h) := by
    intro v hv
    rcases v with p | v
    · by_cases hp : p ∈ S
      · exact hold (.inl p) hp
      · have hpP : p ∉ P := fun h => hv p (Finset.mem_union_left _ h) rfl
        have hpQ : p ∉ Q := fun h => hv p (Finset.mem_union_right _ h) rfl
        by_contra hc
        have h1 := (hfirst p hp hpQ).mp hc
        rw [hw0 p hp hpP (τ p) (hτ p hp).1] at h1
        simp at h1
    · exact hold (.inr v) trivial
  have hZ : ∀ p ∈ P ∪ Q, (2 : 𝓞 F) ∉ p.asIdeal := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact hodd p (hPS p h)
    · exact hodd p (hQS p h)
  have heven := hrec F L M hopen u w hu hw hu' hw' (P ∪ Q) hZ hout
  have h0 := ZMod.natCast_eq_zero_iff_even.mpr heven
  rw [Finset.natCast_card_filter] at h0
  let val : PrimeIdeal F → ZMod 2 := fun p =>
    if p ∈ P then w (τ p) (u (φ p)) else w (φ p) (u (τ p))
  have hsum : ∑ p ∈ P ∪ Q, val p = 0 := by
    rw [← h0]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hval : (¬ ∃ b : decomposition L (.inl p) → ZMod 2, IsLocallyConstant b ∧
        ∀ g h : decomposition L (.inl p), w g (g • u h) = b g + b h - b (g * h)) ↔
        val p = 1 := by
      by_cases hpP : p ∈ P
      · have hpQ : p ∉ Q := Finset.disjoint_left.mp hPQ hpP
        simp only [val, hpP, ↓reduceIte]
        exact hfirst p (hPS p hpP) hpQ
      · have hpQ : p ∈ Q := (Finset.mem_union.mp hp).resolve_left hpP
        simp only [val, hpP, ↓reduceIte]
        exact hsecond p (hQS p hpQ) hpP
    split_ifs with hc
    · exact zmod_two_eq_zero_of_ne_one _ fun h1 => hval.mpr h1 hc
    · exact hval.mp hc
  rw [Finset.sum_union hPQ] at hsum
  have hP : ∑ p ∈ P, val p = ∑ p ∈ P, w (τ p) (u (φ p)) :=
    Finset.sum_congr rfl fun p hp => by simp only [val, hp, ↓reduceIte]
  have hQ : ∑ p ∈ Q, val p = ∑ p ∈ Q, w (φ p) (u (τ p)) :=
    Finset.sum_congr rfl fun p hp => by
      simp only [val, Finset.disjoint_right.mp hPQ hp, ↓reduceIte]
  rw [hP, hQ] at hsum
  exact hsum

end B0198.Moment
