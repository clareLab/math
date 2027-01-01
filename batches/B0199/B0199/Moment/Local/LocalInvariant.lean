module

public import B0199.Moment.Local.TameDescent
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Topology
open scoped Pointwise

section Group

theorem tame_pow_mul {G : Type} [Group G] {φ τ : G} {N : ℕ} (h : φ * τ = τ ^ N * φ) (a b : ℕ) :
    φ ^ b * τ ^ a = τ ^ (N ^ b * a) * φ ^ b := by
  have h1 : ∀ a : ℕ, φ * τ ^ a = τ ^ (N * a) * φ := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← pow_add, mul_add, mul_one]
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, h1, mul_assoc, ← pow_succ', ← mul_assoc N,
      ← pow_succ']

theorem coordinate_hom {p : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {φ τ : G} {N : ℕ} (hN : (N : ZMod p) = 1) (h : φ * τ = τ ^ N * φ)
    (hd : DenseRange (fun ab : ℕ × ℕ => τ ^ ab.1 * φ ^ ab.2)) {f : G → ZMod p}
    (hf : IsLocallyConstant f) (α β : ZMod p)
    (hval : ∀ a b : ℕ, f (τ ^ a * φ ^ b) = a * α + b * β) (x y : G) :
    f (x * y) = f x + f y := by
  have e := locallyConstant_eq_of_denseRange (hd.prodMap hd)
    (f := fun z : G × G => f (z.1 * z.2)) (g := fun z : G × G => f z.1 + f z.2)
    (hf.comp_continuous continuous_mul)
    ((hf.comp_continuous continuous_fst).add (hf.comp_continuous continuous_snd)) ?_
  · exact congrFun e (x, y)
  rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩
  simp only [Prod.map_apply]
  have hm : τ ^ a * φ ^ b * (τ ^ a' * φ ^ b') = τ ^ (a + N ^ b * a') * φ ^ (b + b') := by
    rw [mul_assoc, ← mul_assoc (φ ^ b), tame_pow_mul h, mul_assoc, ← mul_assoc, ← pow_add,
      ← pow_add]
  rw [hm, hval, hval, hval]
  push_cast
  rw [hN, one_pow, one_mul]
  ring

end Group

section Decomposition

variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsAlgClosure K L] {q : PrimeIdeal K}

theorem decomposition_fixes_root (hq : (p : 𝓞 K) ∉ q.asIdeal)
    (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD p]) {d : Gal(L/K)}
    (hd : d ∈ decomposition L (.inl q)) (ξ : L) (hξ : ξ ^ p = 1) : d ξ = ξ := by
  have hp : p.Prime := Fact.out
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  obtain ⟨φ, hφ⟩ := B0198.RamifiedCharacters.absolute_frobenius K L q _ over.1 over.2
  obtain ⟨s, hs, t, ht, rfl⟩ := (B0198.RamifiedCharacters.decomposition_by_frobenius K L q
    (primeAbove L q) over.1 over.2 φ hφ d).mp (MulAction.mem_stabilizer_iff.mp hd)
  have hφξ : φ ∈ MulAction.stabilizer Gal(L/K) ξ :=
    frobenius_fixes_root q _ hp hq over.1 over.2 (by rwa [card_eq_absNorm]) φ hφ ξ hξ
  have hle : (Subgroup.zpowers φ).topologicalClosure ≤ MulAction.stabilizer Gal(L/K) ξ :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr hφξ)
      (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral ξ))
  have ht' : t ξ = ξ := MulAction.mem_stabilizer_iff.mp (hle ht)
  rw [AlgEquiv.mul_apply, ht']
  exact inertia_fixes_roots_of_unity q _ over.1 over.2 (by simpa using hq) ξ hξ s hs

theorem decomposition_smul_root (hq : (p : 𝓞 K) ∉ q.asIdeal)
    (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD p]) {d : Gal(L/K)}
    (hd : d ∈ decomposition L (.inl q)) (a : Additive (rootsOfUnity p L)) : d • a = a := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  rw [muAction_val]
  exact decomposition_fixes_root hq hN hd _ (by
    rw [← Units.val_pow_eq_pow_val, (Additive.toMul a).2, Units.val_one])

theorem kummer_spec (hq : (p : 𝓞 K) ∉ q.asIdeal) (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD p])
    {π : K} (hπ : π ≠ 0) {d : Gal(L/K)} (hd : d ∈ decomposition L (.inl q)) {r : L}
    (hr : r ^ p = algebraMap K L π) :
    d r = ((Additive.toMul (kummerCocycle p K L π d) : rootsOfUnity p L) : Lˣ) * r := by
  have hp : p.Prime := Fact.out
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have : NeZero p := ⟨hp.ne_zero⟩
  have hπL : algebraMap K L π ≠ 0 := (map_ne_zero _).mpr hπ
  have hr0 : r ≠ 0 := fun h => hπL (by rw [← hr, h, zero_pow hp.ne_zero])
  have hex : ∃ a : Additive (rootsOfUnity p L), ∃ r' : L, r' ^ p = algebraMap K L π ∧
      r' ≠ 0 ∧ d r' = ((Additive.toMul a : rootsOfUnity p L) : Lˣ) * r' := by
    have h1 : (d r / r) ^ p = 1 := by
      rw [div_pow, ← map_pow, hr, d.commutes, div_self hπL]
    refine ⟨Additive.ofMul (rootsOfUnity.mkOfPowEq (d r / r) h1), r, hr, hr0, ?_⟩
    rw [toMul_ofMul, rootsOfUnity.coe_mkOfPowEq, div_mul_cancel₀ _ hr0]
  obtain ⟨r', hr', hr'0, e⟩ := Classical.epsilon_spec hex
  set a := kummerCocycle p K L π d
  change d r' = ((Additive.toMul a : rootsOfUnity p L) : Lˣ) * r' at e
  have hε : (r / r') ^ p = 1 := by rw [div_pow, hr, hr', div_self hπL]
  have hfix : d (r / r') = r / r' := decomposition_fixes_root hq hN hd _ hε
  have er : r = r / r' * r' := by rw [div_mul_cancel₀ _ hr'0]
  conv_lhs => rw [er]
  rw [map_mul, hfix, e]
  conv_rhs => rw [er]
  ring

end Decomposition

theorem locallyConstant_of_factor {X Y Z : Type} [TopologicalSpace X] {g : X → Y} {f : X → Z}
    (hg : IsLocallyConstant g) (h : ∀ x y, g x = g y → f x = f y) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq] at hg ⊢
  intro x
  filter_upwards [hg x] with y hy using h y x hy

section Inertia

variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsAlgClosure K L] {q : PrimeIdeal K} {ζ : Lˣ}

theorem inertia_value (hq : (p : 𝓞 K) ∉ q.asIdeal) (hζ : IsPrimitiveRoot ζ p)
    (τ : decomposition L (.inl q)) (hτ : IsNormalisedTame p K L ζ q τ.1) {β : Type}
    {f : decomposition L (.inl q) ⧸ tameSubgroup p K L q → β} (hf : IsLocallyConstant f)
    {g : decomposition L (.inl q)} (hg : g.1 ∈ (primeAbove L q).inertia Gal(L/K)) :
    ∃ a : ℕ, f (QuotientGroup.mk' (tameSubgroup p K L q) g) =
      f (QuotientGroup.mk' (tameSubgroup p K L q) τ ^ a) := by
  set π := QuotientGroup.mk' (tameSubgroup p K L q)
  have hO : IsOpen {d : decomposition L (.inl q) | f (π (g * d)) = f (π g)} :=
    (hf.comp_continuous (QuotientGroup.continuous_mk.comp
      (continuous_const.mul continuous_id))) {f (π g)}
  have h1 : {d : decomposition L (.inl q) | f (π (g * d)) = f (π g)} ∈ 𝓝 1 :=
    hO.mem_nhds (by simp)
  obtain ⟨V, hV, hsub⟩ := (mem_nhds_subtype _ _ _).mp h1
  obtain ⟨E, fin, nor, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal K L V).mp hV
  have hWn : E.fixingSubgroup.Normal := by
    rw [← IntermediateField.restrictNormalHom_ker E]
    exact MonoidHom.normal_ker _
  have hWo : IsOpen (E.fixingSubgroup : Set Gal(L/K)) := E.fixingSubgroup_isOpen
  obtain ⟨t, ht, hn1⟩ := inertia_mem_closure_mul hq hζ hτ hg
  obtain ⟨a, w1, hw1, rfl⟩ := closure_zpowers_subset E.fixingSubgroup hWo τ.1 ht
  set n1 := (τ.1 ^ a * w1)⁻¹ * g.1
  have hw2 : n1⁻¹ * w1⁻¹ * n1⁻¹⁻¹ ∈ E.fixingSubgroup := hWn.conj_mem _ (inv_mem hw1) _
  have hn1D := tameKernel_le_decomposition hn1
  have hwD : n1⁻¹ * w1⁻¹ * n1⁻¹⁻¹ ∈ decomposition L (.inl q) := by
    have e : n1⁻¹ * w1⁻¹ * n1⁻¹⁻¹ = g.1⁻¹ * τ.1 ^ a * n1 := by simp only [n1]; group
    rw [e]
    exact mul_mem (mul_mem (inv_mem g.2) (pow_mem τ.2 a)) hn1D
  have hd : τ ^ a = g * ⟨_, hwD⟩ * (⟨n1, hn1D⟩ : decomposition L (.inl q))⁻¹ := by
    apply Subtype.ext
    simp only [Subgroup.coe_pow, Subgroup.coe_mul, Subgroup.coe_inv, n1]
    group
  have hπn : π (⟨n1, hn1D⟩ : decomposition L (.inl q))⁻¹ = 1 := by
    have h1 : π ⟨n1, hn1D⟩ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ((mem_tameSubgroup p K L q ⟨n1, hn1D⟩).mpr hn1)
    rw [map_inv, h1, inv_one]
  refine ⟨a, ?_⟩
  rw [← map_pow, hd, map_mul, hπn, mul_one]
  exact (hsub (show (⟨_, hwD⟩ : decomposition L (.inl q)) ∈ Subtype.val ⁻¹' V from
    hE hw2)).symm

end Inertia

end B0199.Moment.Local
