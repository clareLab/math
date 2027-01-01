module

public import B0199.Moment.Local.TameKernel
public import B0199.Moment.Algebra.Defs
import Mathlib.Topology.Algebra.Group.Quotient
import B0198.RamifiedCharacters.Algebra.ProcyclicQuotient
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.KrullTopology
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0199.Moment Topology
open scoped Pointwise

section General

theorem locallyConstant_of_comp_mk {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) {β : Type} (f : G ⧸ N → β)
    (hf : IsLocallyConstant (fun g : G => f g)) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_isOpen_fiber] at hf ⊢
  intro c
  exact (QuotientGroup.isQuotientMap_mk N).isOpen_preimage.mp (hf c)

theorem apply_locallyConstant {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] (x : L) : IsLocallyConstant (fun g : Gal(L/K) => g x) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro y
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun h => g * h) '' (MulAction.stabilizer Gal(L/K) x : Set Gal(L/K)), ?_,
    (stabilizer_isOpen_of_isIntegral x).leftCoset g, ⟨1, one_mem _, mul_one g⟩⟩
  rintro _ ⟨h, hh, rfl⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hg ⊢
  have hx : h x = x := MulAction.mem_stabilizer_iff.mp hh
  rw [← hg, AlgEquiv.mul_apply, hx]

theorem locallyConstant_eq_of_denseRange {X ι β : Type} [TopologicalSpace X] {e : ι → X}
    (he : DenseRange e) {f g : X → β} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    (h : ∀ i, f (e i) = g (e i)) : f = g := by
  have hc : IsClosed {x | f x = g x} :=
    isOpen_compl_iff.mp ((hf.prodMk hg) {z : β × β | z.1 = z.2}ᶜ)
  have hs : closure (Set.range e) ⊆ {x | f x = g x} :=
    closure_minimal (by rintro _ ⟨i, rfl⟩; exact h i) hc
  funext x
  exact hs (he.closure_range ▸ Set.mem_univ x)

theorem closure_zpowers_subset {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (W : Subgroup G) [W.Normal] (hW : IsOpen (W : Set G)) (x : G) {t : G}
    (ht : t ∈ (Subgroup.zpowers x).topologicalClosure) : ∃ a : ℕ, ∃ w ∈ W, t = x ^ a * w := by
  have : Finite (G ⧸ W) := Subgroup.quotient_finite_of_isOpen W hW
  obtain ⟨e, he0, -, he⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := W)) x
  have hopen : IsOpen ((Subgroup.zpowers x ⊔ W : Subgroup G) : Set G) :=
    Subgroup.isOpen_mono le_sup_right hW
  have hle := Subgroup.topologicalClosure_minimal _ (le_sup_left : Subgroup.zpowers x ≤ _)
    (Subgroup.isClosed_of_isOpen _ hopen)
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (hle ht)
  obtain ⟨c, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  refine ⟨(c % e).toNat, (x ^ e) ^ (c / e) * z, W.mul_mem (W.zpow_mem he _) hz, ?_⟩
  have h1 : x ^ c = x ^ (c % e).toNat * (x ^ e) ^ (c / e) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast he0.ne')),
      ← zpow_natCast x e, ← zpow_mul, ← zpow_add, Int.emod_add_mul_ediv]
  rw [h1, mul_assoc]

theorem pow_add_one_lt {N c e : ℕ} (hN : 2 ≤ N) (he : 2 ≤ e) (hc : c < e) :
    N ^ c + 1 < N ^ e := by
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · have : N ^ 2 ≤ N ^ e := Nat.pow_le_pow_right (by omega) he
    nlinarith
  · have h1 : N ^ 1 ≤ N ^ c := Nat.pow_le_pow_right (by omega) hc0
    have h2 : N ^ (c + 1) ≤ N ^ e := Nat.pow_le_pow_right (by omega) hc
    rw [pow_succ] at h2
    rw [pow_one] at h1
    nlinarith

end General

section Quotient

variable (p : ℕ) (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsAlgClosure K L] (q : PrimeIdeal K)

@[expose] noncomputable def tameSubgroup : Subgroup (decomposition L (.inl q)) :=
  (tameKernel p K L q).subgroupOf (decomposition L (.inl q))

instance tameSubgroup_normal : (tameSubgroup p K L q).Normal where
  conj_mem n hn g := by
    rw [tameSubgroup, Subgroup.mem_subgroupOf] at hn ⊢
    exact tameKernel_conj g.2 hn

omit [NumberField K] in
instance decomposition_compactSpace : CompactSpace (decomposition L (.inl q)) :=
  isCompact_iff_compactSpace.mp
    (B0198.RamifiedCharacters.decomposition_closed (F := K) (primeAbove L q)).isCompact

instance tameSubgroup_isClosed :
    IsClosed (tameSubgroup p K L q : Set (decomposition L (.inl q))) :=
  (tameKernel_isClosed (p := p) (K := K) (L := L) (q := q)).preimage continuous_subtype_val

instance tameQuotient_totallyDisconnected :
    TotallyDisconnectedSpace (decomposition L (.inl q) ⧸ tameSubgroup p K L q) := by
  have := B0198.RamifiedCharacters.quotient_zero_dimensional (tameSubgroup p K L q)
  infer_instance

omit [IsAlgClosure K L] in
theorem mem_tameSubgroup (d : decomposition L (.inl q)) :
    d ∈ tameSubgroup p K L q ↔ d.1 ∈ tameKernel p K L q := by
  rw [tameSubgroup, Subgroup.mem_subgroupOf]

end Quotient

section Coordinates

variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsAlgClosure K L] {q : PrimeIdeal K}

theorem inertia_ratio_eq (hq : (p : 𝓞 K) ∉ q.asIdeal) {g : Gal(L/K)}
    (hg : g ∈ (primeAbove L q).inertia Gal(L/K)) {n : ℕ} {x : K} (hx : x ≠ 0) {y w : L}
    (hy : y ^ (p ^ n) = algebraMap K L x) (hw : w ^ (p ^ n) = algebraMap K L x) :
    g w / w = g y / y := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  have hx' : algebraMap K L x ≠ 0 := (map_ne_zero _).mpr hx
  have hpn : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hy0 : y ≠ 0 := fun h => hx' (by rw [← hy, h, zero_pow hpn])
  have hw0 : w ≠ 0 := fun h => hx' (by rw [← hw, h, zero_pow hpn])
  have hε : (w / y) ^ (p ^ n) = 1 := by rw [div_pow, hw, hy, div_self hx']
  have fix : g (w / y) = w / y :=
    inertia_fixes_roots_of_unity q _ over.1 over.2 (prime_pow_not_mem q hq n) _ hε g hg
  have ew : w = w / y * y := by rw [div_mul_cancel₀ _ hy0]
  have hgw : g w = w / y * g y := by
    conv_lhs => rw [ew]
    rw [map_mul, fix]
  rw [hgw]
  field_simp

theorem frobenius_tame_relation (hq : (p : 𝓞 K) ∉ q.asIdeal) {τ φ : Gal(L/K)}
    (hτ : τ ∈ (primeAbove L q).inertia Gal(L/K)) (hφD : φ ∈ decomposition L (.inl q))
    (hφ : IsFrobenius L q (primeAbove L q) φ) :
    (τ ^ Nat.card (𝓞 K ⧸ q.asIdeal) * φ)⁻¹ * (φ * τ) ∈ tameKernel p K L q := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  set N := Nat.card (𝓞 K ⧸ q.asIdeal)
  rw [mem_tameKernel]
  refine ⟨?_, fun n x y hx hy => ?_⟩
  · have h1 : φ⁻¹ * (τ ^ N)⁻¹ * φ⁻¹⁻¹ ∈ (primeAbove L q).inertia Gal(L/K) :=
      conj_mem_inertia _ φ⁻¹ _ (inv_mem hφD) (inv_mem (pow_mem hτ N))
    have e : (τ ^ N * φ)⁻¹ * (φ * τ) = φ⁻¹ * (τ ^ N)⁻¹ * φ⁻¹⁻¹ * τ := by group
    rw [e]
    exact mul_mem h1 hτ
  have hx0 : (x : K) ≠ 0 := x.ne_zero
  have hpn : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hy0 : y ≠ 0 := fun h => ((map_ne_zero (algebraMap K L)).mpr hx0)
    (by rw [← hy, h, zero_pow hpn])
  have hφy : (φ y) ^ (p ^ n) = algebraMap K L x := by
    rw [← map_pow, hy, φ.commutes]
  have hη : (τ y / y) ^ (p ^ n) = 1 := by
    rw [div_pow, ← map_pow, hy, τ.commutes, div_self ((map_ne_zero _).mpr hx0)]
  have hφη : φ (τ y / y) = (τ y / y) ^ N :=
    frobenius_root_of_unity q _ over.2 (prime_pow_not_mem q hq n) φ hφ _ hη
  have hφy0 : φ y ≠ 0 := (map_ne_zero φ).mpr hy0
  have key : (φ * τ) y = (τ ^ N * φ) y := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, inertia_pow_apply hq hτ (φ y) hφy hφy0,
      inertia_ratio_eq hq hτ hx0 hy hφy]
    have : τ y = (τ y / y) * y := by rw [div_mul_cancel₀ _ hy0]
    conv_lhs => rw [this]
    rw [map_mul, hφη]
  change (τ ^ N * φ).symm ((φ * τ) y) = y
  rw [key]
  exact (τ ^ N * φ).symm_apply_apply y

variable {ζ : Lˣ}

theorem tame_approximation (hq : (p : 𝓞 K) ∉ q.asIdeal) (hζ : IsPrimitiveRoot ζ p)
    {τ φ : Gal(L/K)} (hτ : IsNormalisedTame p K L ζ q τ) (hφD : φ ∈ decomposition L (.inl q))
    (hφ : IsFrobenius L q (primeAbove L q) φ) (W : Subgroup Gal(L/K)) [W.Normal]
    (hW : IsOpen (W : Set Gal(L/K))) {g : Gal(L/K)} (hg : g ∈ decomposition L (.inl q)) :
    ∃ a b : ℕ, ∃ w ∈ W, ∃ n ∈ tameKernel p K L q, τ ^ a * φ ^ b = g * w * n := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  obtain ⟨s, hs, t, ht, rfl⟩ := (B0198.RamifiedCharacters.decomposition_by_frobenius K L q
    (primeAbove L q) over.1 over.2 φ hφ g).mp (MulAction.mem_stabilizer_iff.mp hg)
  obtain ⟨t1, ht1, hn1⟩ := inertia_mem_closure_mul hq hζ hτ hs
  obtain ⟨a, w1, hw1, rfl⟩ := closure_zpowers_subset W hW τ ht1
  obtain ⟨b, w2, hw2, rfl⟩ := closure_zpowers_subset W hW φ ht
  have hφb : φ ^ b ∈ decomposition L (.inl q) := pow_mem hφD b
  have hn' := tameKernel_conj (inv_mem hφb) (inv_mem hn1)
  have hw1' : (φ ^ b)⁻¹ * w1⁻¹ * ((φ ^ b)⁻¹)⁻¹ ∈ W :=
    ‹W.Normal›.conj_mem _ (inv_mem hw1) _
  refine ⟨a, b, w2⁻¹ * (((φ ^ b)⁻¹ * ((τ ^ a * w1)⁻¹ * s)⁻¹ * ((φ ^ b)⁻¹)⁻¹) *
      ((φ ^ b)⁻¹ * w1⁻¹ * ((φ ^ b)⁻¹)⁻¹) *
      ((φ ^ b)⁻¹ * ((τ ^ a * w1)⁻¹ * s)⁻¹ * ((φ ^ b)⁻¹)⁻¹)⁻¹),
    W.mul_mem (inv_mem hw2) (‹W.Normal›.conj_mem _ hw1' _), _, hn', ?_⟩
  group

end Coordinates

end B0199.Moment.Local
