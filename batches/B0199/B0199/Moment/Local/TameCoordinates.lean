module

public import B0199.Moment.Local.TameQuotient
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.KrullTopology
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0199.Moment Topology
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsAlgClosure K L] {q : PrimeIdeal K} {ζ : Lˣ}

theorem tame_denseRange (hq : (p : 𝓞 K) ∉ q.asIdeal) (hζ : IsPrimitiveRoot ζ p)
    (τ φ : decomposition L (.inl q)) (hτ : IsNormalisedTame p K L ζ q τ.1)
    (hφ : IsFrobenius L q (primeAbove L q) φ.1) :
    DenseRange (fun ab : ℕ × ℕ => (QuotientGroup.mk' (tameSubgroup p K L q) τ) ^ ab.1 *
      (QuotientGroup.mk' (tameSubgroup p K L q) φ) ^ ab.2) := by
  intro x
  rw [mem_closure_iff]
  intro U hU hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
  set π := QuotientGroup.mk' (tameSubgroup p K L q)
  have hO : IsOpen {d : decomposition L (.inl q) | π (g * d) ∈ U} :=
    hU.preimage (QuotientGroup.continuous_mk.comp (continuous_const.mul continuous_id))
  have h1 : {d : decomposition L (.inl q) | π (g * d) ∈ U} ∈ 𝓝 1 :=
    hO.mem_nhds (by simpa using hx)
  obtain ⟨V, hV, hsub⟩ := (mem_nhds_subtype _ _ _).mp h1
  obtain ⟨E, fin, nor, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal K L V).mp hV
  have hWn : E.fixingSubgroup.Normal := by
    rw [← IntermediateField.restrictNormalHom_ker E]
    exact MonoidHom.normal_ker _
  have hWo : IsOpen (E.fixingSubgroup : Set Gal(L/K)) := E.fixingSubgroup_isOpen
  obtain ⟨a, b, w, hw, n, hn, e⟩ :=
    tame_approximation hq hζ hτ φ.2 hφ E.fixingSubgroup hWo g.2
  have hnD := tameKernel_le_decomposition hn
  have hwD : w ∈ decomposition L (.inl q) := by
    have : w = g.1⁻¹ * (τ.1 ^ a * φ.1 ^ b) * n⁻¹ := by rw [e]; group
    rw [this]
    exact mul_mem (mul_mem (inv_mem g.2) (mul_mem (pow_mem τ.2 a) (pow_mem φ.2 b)))
      (inv_mem hnD)
  have hd : τ ^ a * φ ^ b = g * ⟨w, hwD⟩ * ⟨n, hnD⟩ := Subtype.ext (by simpa using e)
  have hπn : π ⟨n, hnD⟩ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ((mem_tameSubgroup p K L q _).mpr hn)
  refine ⟨π (τ ^ a * φ ^ b), ?_, ⟨(a, b), by simp [π]⟩⟩
  rw [hd, map_mul, hπn, mul_one]
  exact hsub (show (⟨w, hwD⟩ : decomposition L (.inl q)) ∈ Subtype.val ⁻¹' V from hE hw)

omit [Fact p.Prime] in
theorem fixesRadicals_isClosed' (r : ℕ) :
    IsClosed {t : Gal(L/K) | FixesRadicals p K L q r t} := by
  have e : {t : Gal(L/K) | FixesRadicals p K L q r t} =
      (fun t : Gal(L/K) => t⁻¹) ⁻¹' {t | FixesRadicals p K L q r (t⁻¹ * 1)} := by
    ext t
    simp
  rw [e]
  exact (fixesRadicals_isClosed r 1).preimage continuous_inv

theorem tame_exponents (hq : (p : 𝓞 K) ∉ q.asIdeal) (hζ : IsPrimitiveRoot ζ p)
    (τ φ : decomposition L (.inl q)) (hτ : IsNormalisedTame p K L ζ q τ.1)
    (hφ : IsFrobenius L q (primeAbove L q) φ.1)
    (U : Subgroup (decomposition L (.inl q) ⧸ tameSubgroup p K L q))
    (hU : IsOpen (U : Set (decomposition L (.inl q) ⧸ tameSubgroup p K L q))) :
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ (QuotientGroup.mk' (tameSubgroup p K L q) τ) ^ m ∈ U ∧
      (QuotientGroup.mk' (tameSubgroup p K L q) φ) ^ k ∈ U ∧
      ∃ i j : decomposition L (.inl q) ⧸ tameSubgroup p K L q → ℕ,
        IsLocallyConstant i ∧ IsLocallyConstant j ∧ ∀ a b : ℕ,
          i ((QuotientGroup.mk' (tameSubgroup p K L q) τ) ^ a *
            (QuotientGroup.mk' (tameSubgroup p K L q) φ) ^ b) = a % (p * m) ∧
          j ((QuotientGroup.mk' (tameSubgroup p K L q) τ) ^ a *
            (QuotientGroup.mk' (tameSubgroup p K L q) φ) ^ b) = b % (p * k) := by
  classical
  have hp : p.Prime := Fact.out
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  set π := QuotientGroup.mk' (tameSubgroup p K L q)
  set I := (primeAbove L q).inertia Gal(L/K)
  have hπ1 : ∀ d : decomposition L (.inl q), d.1 ∈ tameKernel p K L q → π d = 1 := fun d hd =>
    (QuotientGroup.eq_one_iff _).mpr ((mem_tameSubgroup p K L q _).mpr hd)
  have hout : ∀ f : decomposition L (.inl q) → ℕ,
      (∀ d n, n.1 ∈ tameKernel p K L q → f (d * n) = f d) →
      ∀ d, f (Quotient.out (π d)) = f d := by
    intro f hf d
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (tameSubgroup p K L q) d
    change f (Quotient.out ((d : decomposition L (.inl q) ⧸ tameSubgroup p K L q))) = f d
    rw [e]
    exact hf d h ((mem_tameSubgroup p K L q _).mp h.2)
  have hlc : ∀ f : decomposition L (.inl q) → ℕ, IsLocallyConstant f →
      (∀ d n, n.1 ∈ tameKernel p K L q → f (d * n) = f d) →
      IsLocallyConstant
        (fun x : decomposition L (.inl q) ⧸ tameSubgroup p K L q => f x.out) := by
    intro f hf hinv
    apply locallyConstant_of_comp_mk
    convert hf using 1
    funext g
    exact hout f hinv g
  let U' : Subgroup (decomposition L (.inl q)) := U.comap π
  have hU' : IsOpen (U' : Set (decomposition L (.inl q))) :=
    hU.preimage QuotientGroup.continuous_mk
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ∀ d : decomposition L (.inl q), d.1 ∈ I →
      FixesRadicals p K L q r d.1 → d ∈ U' := by
    by_contra hne
    push Not at hne
    let C : ℕ → Set (decomposition L (.inl q)) := fun r =>
      (Subtype.val ⁻¹' ((I : Set Gal(L/K)) ∩ {t | FixesRadicals p K L q r t})) ∩
        (U' : Set (decomposition L (.inl q)))ᶜ
    have cl : ∀ r, IsClosed (C r) := fun r =>
      (((inertia_isClosed _).inter (fixesRadicals_isClosed' r)).preimage
        continuous_subtype_val).inter hU'.isClosed_compl
    have anti : Antitone C := fun m n h d hd =>
      ⟨⟨hd.1.1, fixesRadicals_mono h hd.1.2⟩, hd.2⟩
    obtain ⟨d, hd⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
      (fun m n => ⟨max m n, anti (le_max_left _ _), anti (le_max_right _ _)⟩)
      (fun r => by
        obtain ⟨d, h1, h2, h3⟩ := hne r
        exact ⟨d, ⟨h1, h2⟩, h3⟩)
      (fun r => (cl r).isCompact) cl
    rw [Set.mem_iInter] at hd
    apply (hd 0).2
    have hk : d.1 ∈ tameKernel p K L q :=
      (mem_tameKernel p K L q _).mpr ⟨(hd 0).1.1, fun r => (hd r).1.2⟩
    show π d ∈ U
    rw [hπ1 d hk]
    exact U.one_mem
  have hτm : π τ ^ (p ^ r) ∈ U := by
    rw [← map_pow]
    exact hr _ (by rw [Subgroup.coe_pow]; exact pow_mem hτ.1 _)
      (by rw [Subgroup.coe_pow]; exact inertia_pow_fixesRadicals hq hτ.1 r)
  obtain ⟨π0, y, hπ0, hy⟩ := exists_uniformiser_root (L := L) q (pow_pos hp.pos (r + 1))
  have prim := normalised_root_primitive hζ hτ hπ0 r y hy
  have hpowmod : ∀ a : ℕ, (τ.1 y / y) ^ a = (τ.1 y / y) ^ (a % p ^ (r + 1)) := fun a => by
    conv_lhs => rw [← Nat.mod_add_div a (p ^ (r + 1)), pow_add, pow_mul, prim.pow_eq_one,
      one_pow, mul_one]
  let U'' : Subgroup (decomposition L (.inl q)) :=
    U' ⊓ (MulAction.stabilizer Gal(L/K) y).comap (decomposition L (.inl q)).subtype
  have hU'' : IsOpen (U'' : Set (decomposition L (.inl q))) :=
    hU'.inter ((stabilizer_isOpen_of_isIntegral y).preimage continuous_subtype_val)
  have : Finite (decomposition L (.inl q) ⧸ U'') := Subgroup.quotient_finite_of_isOpen U'' hU''
  obtain ⟨k, hk0, -, hk⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := U'')) φ
  have hφk : π φ ^ k ∈ U := by
    rw [← map_pow]
    exact hk.1
  have hφky : φ.1 ^ k ∈ MulAction.stabilizer Gal(L/K) y := by
    have h : ((φ ^ k : decomposition L (.inl q)) : Gal(L/K)) ∈
        MulAction.stabilizer Gal(L/K) y := hk.2
    rwa [Subgroup.coe_pow] at h
  set N := Nat.card (𝓞 K ⧸ q.asIdeal) with hNdef
  have hN2 : 2 ≤ N := by
    have : Finite (𝓞 K ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
    have : q.asIdeal.IsPrime := q.isPrime
    exact Finite.one_lt_card
  have hpk2 : 2 ≤ p * k := by nlinarith [hp.two_le]
  have hpk0 : 0 < p * k := by omega
  set M := N ^ (p * k) - 1 with hMdef
  have hNpk : N ^ (p * k) = M + 1 := by
    rw [hMdef, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]
  have hlt : ∀ c < p * k, N ^ c < M := fun c hc => by
    have h := pow_add_one_lt hN2 hpk2 hc
    rw [hNpk] at h
    exact Nat.lt_of_add_lt_add_right h
  have hM0 : M ≠ 0 := by
    have h := hlt 0 hpk0
    omega
  have hMq : ((M : ℕ) : 𝓞 K) ∉ q.asIdeal := card_pow_sub_one_not_mem q hpk0
  have : NeZero ((M : ℕ) : L) := ⟨by exact_mod_cast hM0⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L M
  have hφpow : ∀ b : ℕ, (φ.1 ^ b) ξ = ξ ^ (N ^ b) := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow,
        frobenius_root_of_unity q _ over.2 hMq φ.1 hφ ξ hξ.pow_eq_one, ← pow_mul, pow_succ']
  have hper : ξ ^ (N ^ (p * k)) = ξ := by rw [hNpk, pow_succ, hξ.pow_eq_one, one_mul]
  have hfix : ∀ c : ℕ, ξ ^ ((N ^ (p * k)) ^ c) = ξ := by
    intro c
    induction c with
    | zero => simp
    | succ c ih => rw [pow_succ, pow_mul, ih, hper]
  have hmod : ∀ b : ℕ, ξ ^ (N ^ b) = ξ ^ (N ^ (b % (p * k))) := by
    intro b
    conv_lhs => rw [← Nat.mod_add_div b (p * k), pow_add, mul_comm, pow_mul, pow_mul, hfix]
  have hIfix : ∀ g ∈ I, ∀ c : ℕ, g (ξ ^ c) = ξ ^ c := fun g hg c => by
    rw [map_pow, inertia_fixes_roots_of_unity q _ over.1 over.2 hMq ξ hξ.pow_eq_one g hg]
  have hT : ∀ d : decomposition L (.inl q), ∃ c < p * k, d.1 ξ = ξ ^ (N ^ c) := by
    intro d
    obtain ⟨s, hs, t, ht, e⟩ := (B0198.RamifiedCharacters.decomposition_by_frobenius K L q
      (primeAbove L q) over.1 over.2 φ.1 hφ d.1).mp (MulAction.mem_stabilizer_iff.mp d.2)
    let T : Set Gal(L/K) := (fun g : Gal(L/K) => g ξ) ⁻¹' {z | ∃ c < p * k, z = ξ ^ (N ^ c)}
    have hTc : IsClosed T :=
      isOpen_compl_iff.mp ((apply_locallyConstant ξ) {z | ∃ c < p * k, z = ξ ^ (N ^ c)}ᶜ)
    have hst : φ.1 ^ (p * k) ∈ MulAction.stabilizer Gal(L/K) ξ := by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, hφpow, hper]
    have hzp : (Subgroup.zpowers φ.1 : Set Gal(L/K)) ⊆ T := by
      rintro _ ⟨z, rfl⟩
      have hne : ((p * k : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpk0.ne'
      have h0 := Int.emod_nonneg z hne
      have h1 := Int.emod_lt_of_pos z (by exact_mod_cast hpk0 : (0 : ℤ) < ((p * k : ℕ) : ℤ))
      have hz : (φ.1 ^ (p * k)) ^ (z / ((p * k : ℕ) : ℤ)) ∈
          MulAction.stabilizer Gal(L/K) ξ := zpow_mem hst _
      have hz' : ((φ.1 ^ (p * k)) ^ (z / ((p * k : ℕ) : ℤ))) ξ = ξ :=
        MulAction.mem_stabilizer_iff.mp hz
      have e1 : φ.1 ^ z = φ.1 ^ (z % ((p * k : ℕ) : ℤ)).toNat *
          (φ.1 ^ (p * k)) ^ (z / ((p * k : ℕ) : ℤ)) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg h0, ← zpow_natCast φ.1 (p * k), ← zpow_mul,
          ← zpow_add, Int.emod_add_mul_ediv]
      refine ⟨(z % ((p * k : ℕ) : ℤ)).toNat, ?_, ?_⟩
      · rw [← Nat.cast_lt (α := ℤ), Int.toNat_of_nonneg h0]
        exact h1
      · change (φ.1 ^ z) ξ = _
        rw [e1, AlgEquiv.mul_apply, hz', hφpow]
    have hcl : t ∈ T := closure_minimal hzp hTc
      (show t ∈ closure (Subgroup.zpowers φ.1 : Set Gal(L/K)) by
        rw [← Subgroup.topologicalClosure_coe]
        exact ht)
    obtain ⟨c, hc, hc''⟩ := hcl
    have hc' : t ξ = ξ ^ (N ^ c) := hc''
    refine ⟨c, hc, ?_⟩
    rw [e, AlgEquiv.mul_apply]
    rw [hc', hIfix s hs]
  have hinj : ∀ c c', c < p * k → c' < p * k → ξ ^ (N ^ c) = ξ ^ (N ^ c') → c = c' :=
    fun c c' hc hc' h => Nat.pow_right_injective hN2 (hξ.pow_inj (hlt c hc) (hlt c' hc') h)
  let J : L → ℕ := fun z => Classical.epsilon (fun c => c < p * k ∧ z = ξ ^ (N ^ c))
  let jD : decomposition L (.inl q) → ℕ := fun d => J (d.1 ξ)
  have hjspec : ∀ d, jD d < p * k ∧ d.1 ξ = ξ ^ (N ^ jD d) := fun d => by
    obtain ⟨c, hc, h⟩ := hT d
    exact Classical.epsilon_spec (p := fun c => c < p * k ∧ d.1 ξ = ξ ^ (N ^ c)) ⟨c, hc, h⟩
  have hjval : ∀ a b : ℕ, jD (τ ^ a * φ ^ b) = b % (p * k) := by
    intro a b
    have h1 := hjspec (τ ^ a * φ ^ b)
    have h2 : (τ ^ a * φ ^ b).1 ξ = ξ ^ (N ^ (b % (p * k))) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_pow, AlgEquiv.mul_apply]
      rw [hφpow, hIfix _ (pow_mem hτ.1 a), hmod]
    exact hinj _ _ h1.1 (Nat.mod_lt _ hpk0) (h1.2.symm.trans h2)
  have hjinv : ∀ d n, n.1 ∈ tameKernel p K L q → jD (d * n) = jD d := by
    intro d n hn
    have h : n.1 ξ = ξ := inertia_fixes_roots_of_unity q _ over.1 over.2 hMq ξ hξ.pow_eq_one _
      (tameKernel_le_inertia hn)
    change J ((d * n).1 ξ) = J (d.1 ξ)
    rw [Subgroup.coe_mul, AlgEquiv.mul_apply, h]
  have hjlc : IsLocallyConstant jD :=
    ((apply_locallyConstant ξ).comp_continuous continuous_subtype_val).comp J
  let E : L → ℕ := fun z => Classical.epsilon (fun e => e < p ^ (r + 1) ∧ (τ.1 y / y) ^ e = z)
  let iD : decomposition L (.inl q) → ℕ := fun d => E (d.1 y / (φ.1 ^ jD d) y)
  have hilc : IsLocallyConstant iD :=
    (((apply_locallyConstant y).comp_continuous continuous_subtype_val).prodMk hjlc).comp
      (fun zc : L × ℕ => E (zc.1 / (φ.1 ^ zc.2) y))
  have hφyper : ∀ b : ℕ, (φ.1 ^ b) y = (φ.1 ^ (b % (p * k))) y := by
    intro b
    have hst : φ.1 ^ (p * k) ∈ MulAction.stabilizer Gal(L/K) y := by
      rw [mul_comm, pow_mul]
      exact pow_mem hφky p
    have h3 : ((φ.1 ^ (p * k)) ^ (b / (p * k))) y = y :=
      MulAction.mem_stabilizer_iff.mp (pow_mem hst _)
    conv_lhs => rw [← Nat.mod_add_div b (p * k), pow_add, pow_mul, AlgEquiv.mul_apply, h3]
  have hival : ∀ a b : ℕ, iD (τ ^ a * φ ^ b) = a % p ^ (r + 1) := by
    intro a b
    have hw : ((φ.1 ^ b) y) ^ (p ^ (r + 1)) = algebraMap K L π0 := by
      rw [← map_pow, hy, AlgEquiv.commutes]
    have hw0 : (φ.1 ^ b) y ≠ 0 := by
      intro h
      rw [h, zero_pow (pow_ne_zero _ hp.ne_zero)] at hw
      exact ((map_ne_zero (algebraMap K L)).mpr π0.ne_zero) hw.symm
    have hratio : (τ ^ a * φ ^ b).1 y / (φ.1 ^ jD (τ ^ a * φ ^ b)) y =
        (τ.1 y / y) ^ (a % p ^ (r + 1)) := by
      rw [hjval, ← hφyper]
      simp only [Subgroup.coe_mul, Subgroup.coe_pow, AlgEquiv.mul_apply]
      rw [inertia_pow_apply hq hτ.1 _ hw hw0, inertia_ratio_eq hq hτ.1 π0.ne_zero hy hw,
        mul_div_assoc, div_self hw0, mul_one]
      exact hpowmod a
    have hlt' : a % p ^ (r + 1) < p ^ (r + 1) := Nat.mod_lt _ (pow_pos hp.pos _)
    have hspec := Classical.epsilon_spec (p := fun e => e < p ^ (r + 1) ∧
      (τ.1 y / y) ^ e = (τ.1 y / y) ^ (a % p ^ (r + 1))) ⟨_, hlt', rfl⟩
    change E ((τ ^ a * φ ^ b).1 y / (φ.1 ^ jD (τ ^ a * φ ^ b)) y) = _
    rw [hratio]
    exact prim.pow_inj hspec.1 hlt' hspec.2
  have hiinv : ∀ d n, n.1 ∈ tameKernel p K L q → iD (d * n) = iD d := by
    intro d n hn
    have hny : n.1 y = y := ((mem_tameKernel p K L q _).mp hn).2 (r + 1) π0 y hπ0 hy
    change E ((d * n).1 y / (φ.1 ^ jD (d * n)) y) = E (d.1 y / (φ.1 ^ jD d) y)
    rw [hjinv d n hn, Subgroup.coe_mul, AlgEquiv.mul_apply, hny]
  refine ⟨p ^ r, k, pow_pos hp.pos r, hk0, hτm, hφk, fun x => iD x.out, fun x => jD x.out,
    hlc iD hilc hiinv, hlc jD hjlc hjinv, fun a b => ?_⟩
  have e : π τ ^ a * π φ ^ b = π (τ ^ a * φ ^ b) := by rw [map_mul, map_pow, map_pow]
  dsimp only
  rw [e, hout iD hiinv, hout jD hjinv, hival, hjval]
  exact ⟨by rw [pow_succ'], rfl⟩

theorem tame_coordinates (hq : (p : 𝓞 K) ∉ q.asIdeal) (hζ : IsPrimitiveRoot ζ p)
    (τ φ : decomposition L (.inl q)) (hτ : IsNormalisedTame p K L ζ q τ.1)
    (hφ : IsFrobenius L q (primeAbove L q) φ.1) :
    Algebra.HasTameCoordinatesP p (QuotientGroup.mk' (tameSubgroup p K L q) φ)
      (QuotientGroup.mk' (tameSubgroup p K L q) τ) :=
  ⟨tame_denseRange hq hζ τ φ hτ hφ, tame_exponents hq hζ τ φ hτ hφ⟩

theorem tame_relation (hq : (p : 𝓞 K) ∉ q.asIdeal) (τ φ : decomposition L (.inl q))
    (hτ : τ.1 ∈ (primeAbove L q).inertia Gal(L/K)) (hφ : IsFrobenius L q (primeAbove L q) φ.1) :
    QuotientGroup.mk' (tameSubgroup p K L q) φ * QuotientGroup.mk' (tameSubgroup p K L q) τ =
      QuotientGroup.mk' (tameSubgroup p K L q) τ ^ Ideal.absNorm q.asIdeal *
        QuotientGroup.mk' (tameSubgroup p K L q) φ := by
  rw [← card_eq_absNorm, ← map_pow, ← map_mul, ← map_mul]
  refine (QuotientGroup.eq.mpr ?_).symm
  rw [mem_tameSubgroup]
  simpa using frobenius_tame_relation hq hτ φ.2 hφ

end B0199.Moment.Local
