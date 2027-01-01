module

public import B0198.Moment.Local.ResidualFields
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedCyclicCharacter
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters
open scoped Pointwise

theorem uniform_locallyConstant {G X Y : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [ZeroDimensionalSpace G] (z : G → G → X)
    (u : G → Y) (hz : IsLocallyConstant (Function.uncurry z)) (hu : IsLocallyConstant u) :
    ∃ U : OpenNormalSubgroup G, ∀ g h w w' : G, w ∈ U → w' ∈ U →
      z (g * w) (h * w') = z g h ∧ u (g * w) = u g := by
  let f : (G × G) × (G × G) → (X × Y) × (X × Y) := fun x =>
    ((z (x.1.1 * x.2.1) (x.1.2 * x.2.2), u (x.1.1 * x.2.1)), (z x.1.1 x.1.2, u x.1.1))
  have lf : IsLocallyConstant f := by
    refine IsLocallyConstant.prodMk (IsLocallyConstant.prodMk ?_ ?_)
      (IsLocallyConstant.prodMk ?_ ?_)
    · exact hz.comp_continuous
        (f := fun x : (G × G) × (G × G) => (x.1.1 * x.2.1, x.1.2 * x.2.2)) (by fun_prop)
    · exact hu.comp_continuous (f := fun x : (G × G) × (G × G) => x.1.1 * x.2.1) (by fun_prop)
    · exact hz.comp_continuous (f := fun x : (G × G) × (G × G) => x.1) (by fun_prop)
    · exact hu.comp_continuous (f := fun x : (G × G) × (G × G) => x.1.1) (by fun_prop)
  let O := f ⁻¹' {x | x.1 = x.2}
  have hO : IsOpen O := lf _
  have sub : (Set.univ : Set (G × G)) ×ˢ {((1 : G), (1 : G))} ⊆ O := by
    rintro ⟨x, y⟩ ⟨-, hy⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    simp [O, f]
  obtain ⟨V₁, V₂, -, o₂, h₁, h₂, hV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hO sub
  obtain ⟨W₁, W₂, oW₁, oW₂, m₁, m₂, hW⟩ :=
    isOpen_prod_iff.mp o₂ 1 1 (h₂ (Set.mem_singleton _))
  obtain ⟨U, hU⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (oW₁.inter oW₂) ⟨m₁, m₂⟩
  refine ⟨U, fun g h w w' hw hw' => ?_⟩
  have mem : ((g, h), (w, w')) ∈ O :=
    hV ⟨h₁ (Set.mem_univ _), hW ⟨(hU hw).1, (hU hw').2⟩⟩
  simp only [O, f, Set.mem_preimage, Set.mem_ofPred_eq, Prod.mk.injEq] at mem
  exact mem

theorem root_reduction_injective {A : Type} [CommRing A] [IsDomain A] {P : Ideal A}
    (prime : P.IsPrime) {M : ℕ} (hM : (M : A) ∉ P) {x y : A} (hx : x ^ M = 1)
    (hy : y ^ M = 1) (eq : x - y ∈ P) : x = y := by
  by_contra ne
  have hs : (∑ i ∈ Finset.range M, x ^ i * y ^ (M - 1 - i)) = 0 := by
    have e := geom_sum₂_mul x y M
    rw [hx, hy, sub_self] at e
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr ne)
  have hxy : Ideal.Quotient.mk P x = Ideal.Quotient.mk P y :=
    Ideal.Quotient.eq.mpr eq
  have hsum := congrArg (Ideal.Quotient.mk P) hs
  rw [map_sum, map_zero] at hsum
  have terms : ∀ i ∈ Finset.range M, Ideal.Quotient.mk P (x ^ i * y ^ (M - 1 - i)) =
      Ideal.Quotient.mk P x ^ (M - 1) := by
    intro i hi
    rw [map_mul, map_pow, map_pow, ← hxy, ← pow_add]
    congr 1
    have := Finset.mem_range.mp hi
    omega
  rw [Finset.sum_congr rfl terms, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have : IsDomain (A ⧸ P) := Ideal.Quotient.isDomain P
  rcases mul_eq_zero.mp hsum with h | h
  · exact hM (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast]; exact h))
  · have h1 : Ideal.Quotient.mk P x ^ (M - 1) * Ideal.Quotient.mk P x = 1 := by
      rw [← pow_succ]
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · subst h0
        rw [Nat.cast_zero] at hM
        exact (hM P.zero_mem).elim
      · rw [Nat.sub_add_cancel h0, ← map_pow, hx, map_one]
    rw [h, zero_mul] at h1
    exact zero_ne_one h1

theorem pow_sub_one_dvd {q K k : ℕ} (hq : 1 < q) (h : q ^ K - 1 ∣ q ^ k - 1) :
    K ∣ k := by
  have g := Nat.pow_sub_one_gcd_pow_sub_one q K k
  rw [Nat.gcd_eq_left h] at g
  have hpow : q ^ K = q ^ Nat.gcd K k := by
    have h1 : 1 ≤ q ^ K := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ q ^ Nat.gcd K k := Nat.one_le_pow _ _ (by omega)
    omega
  have := Nat.pow_right_injective hq hpow
  rw [this]
  exact Nat.gcd_dvd_right K k

theorem inertia_normal {F L : Type} [Field F] [Field L] [Algebra F L] (P : Ideal (𝓞 L)) :
    ((P.inertia Gal(L/F)).subgroupOf (MulAction.stabilizer Gal(L/F) P)).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [Subgroup.mem_subgroupOf, Ideal.mem_inertia] at hn ⊢
  intro x
  have hg : (g : Gal(L/F)) • P = P := g.2
  have h := hn ((g : Gal(L/F))⁻¹ • x)
  have h' := Ideal.smul_mem_pointwise_smul (g : Gal(L/F)) _ P h
  rw [hg] at h'
  simpa [mul_smul, smul_sub] using h'

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

theorem exists_open_period (p : PrimeIdeal F) (φ : decomposition L (.inl p))
    (hφ : φ.1 = selPhi L p) (K : ℕ) (hK : 0 < K) :
    ∃ H : Subgroup (decomposition L (.inl p)), H.Normal ∧
      IsOpen (H : Set (decomposition L (.inl p))) ∧
      (∀ g : decomposition L (.inl p), g.1 ∈ (primeAbove L p).inertia Gal(L/F) → g ∈ H) ∧
      ∀ k : ℕ, φ ^ k ∈ H → K ∣ k := by
  classical
  have over := primeAbove_spec (L := L) p
  have prime := over.1
  have : (primeAbove L p).LiesOver p.asIdeal := over.2
  have : Finite (𝓞 F ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  have : Fintype (𝓞 F ⧸ p.asIdeal) := Fintype.ofFinite _
  set q := Nat.card (𝓞 F ⧸ p.asIdeal)
  have hqf : q = Fintype.card (𝓞 F ⧸ p.asIdeal) := Nat.card_eq_fintype_card
  have hq : 1 < q := by
    rw [hqf]
    exact Fintype.one_lt_card
  have qmem : (q : 𝓞 L) ∈ primeAbove L p := by
    have h0 : Ideal.Quotient.mk p.asIdeal (q : 𝓞 F) = 0 := by
      rw [map_natCast, hqf]
      exact Nat.cast_card_eq_zero _
    have h1 := (Ideal.mem_of_liesOver (primeAbove L p) p.asIdeal (q : 𝓞 F)).mp
      (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    rwa [map_natCast] at h1
  set N := q ^ K - 1
  have hN1 : 1 ≤ q ^ K := Nat.one_le_pow _ _ (by omega)
  have hNpos : 0 < N := by
    have : q ≤ q ^ K := Nat.le_self_pow hK.ne' q
    omega
  have hNP : (N : 𝓞 L) ∉ primeAbove L p := by
    intro hm
    have hqK : ((q ^ K : ℕ) : 𝓞 L) ∈ primeAbove L p := by
      rw [Nat.cast_pow]
      exact Ideal.pow_mem_of_mem _ qmem _ hK
    have e : (1 : 𝓞 L) = ((q ^ K : ℕ) : 𝓞 L) - (N : 𝓞 L) := by
      rw [Nat.cast_sub hN1, Nat.cast_one]
      ring
    exact prime.ne_top ((Ideal.eq_top_iff_one _).mpr (e ▸ Ideal.sub_mem _ hqK hm))
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : NeZero (N : L) := ⟨by exact_mod_cast hNpos.ne'⟩
  obtain ⟨ζ, prim⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L N
  have int : IsIntegral ℤ ζ :=
    IsIntegral.of_pow hNpos (by rw [prim.pow_eq_one]; exact isIntegral_one)
  let x : 𝓞 L := ⟨ζ, int⟩
  have ex : x ^ N = 1 := RingOfIntegers.ext prim.pow_eq_one
  have act : ∀ (σ : Gal(L/F)) (r : ℕ), (∀ a : 𝓞 L, σ • a - a ^ r ∈ primeAbove L p) →
      σ ζ = ζ ^ r := by
    intro σ r hσ
    have a1 : (σ • x) ^ N = 1 := RingOfIntegers.ext
      (show (σ ζ) ^ N = 1 by rw [← map_pow, prim.pow_eq_one, map_one])
    have a2 : (x ^ r) ^ N = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, ex, one_pow]
    exact congrArg Subtype.val (root_reduction_injective prime hNP a1 a2 (hσ x))
  have hy : ∀ a : 𝓞 L, φ.val • a - a ^ q ∈ primeAbove L p := by
    rw [hφ]
    exact (selPhi_spec p).1
  have : CompactSpace (decomposition L (.inl p)) := isCompact_iff_compactSpace.mp
    (decomposition_closed (F := F) (primeAbove L p)).isCompact
  let S : Subgroup (decomposition L (.inl p)) :=
    (MulAction.stabilizer Gal(L/F) ζ).comap (decomposition L (.inl p)).subtype
  have hS : IsOpen (S : Set (decomposition L (.inl p))) :=
    (stabilizer_isOpen_of_isIntegral (K := F) ζ).preimage continuous_subtype_val
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hS S.one_mem
  let I : Subgroup (decomposition L (.inl p)) :=
    ((primeAbove L p).inertia Gal(L/F)).subgroupOf
      (MulAction.stabilizer Gal(L/F) (primeAbove L p))
  have : I.Normal := inertia_normal (primeAbove L p)
  have hIS : I ≤ S := by
    intro g hg
    have e := act g.1 1 (fun a => by rw [pow_one]; exact hg a)
    rw [pow_one] at e
    exact MulAction.mem_stabilizer_iff.mpr e
  refine ⟨I ⊔ U.toSubgroup, inferInstance, Subgroup.isOpen_mono le_sup_right U.isOpen',
    fun g hg => le_sup_left (a := I) hg, fun k hk => ?_⟩
  have hk' : φ ^ k ∈ S := sup_le hIS (fun w hw => hU hw) hk
  have e1 : (φ.1 ^ k) ζ = ζ := MulAction.mem_stabilizer_iff.mp hk'
  have e2 : (φ.1 ^ k) ζ = ζ ^ (q ^ k) := by
    clear e1 hk' hk
    induction k with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, act φ.1 q hy, ← pow_mul, ← pow_succ']
  have e3 : ζ ^ (q ^ k - 1) = 1 := by
    have h1 : 1 ≤ q ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 : ζ ^ (q ^ k - 1) * ζ = ζ := by rw [← pow_succ, Nat.sub_add_cancel h1, ← e2, e1]
    have hz : ζ ≠ 0 := prim.ne_zero hNpos.ne'
    calc ζ ^ (q ^ k - 1) = ζ ^ (q ^ k - 1) * ζ / ζ := by field_simp
      _ = 1 := by rw [h2, div_self hz]
  exact pow_sub_one_dvd hq (prim.pow_eq_one_iff_dvd _ |>.mp e3)

theorem exists_unramified_character (p : PrimeIdeal F) {Q : Type} [Group Q] [Finite Q]
    (q : decomposition L (.inl p) →* Q) (hq : IsLocallyConstant q)
    (hI : ∀ g : decomposition L (.inl p), g.1 ∈ (primeAbove L p).inertia Gal(L/F) → q g = 1)
    (φ : decomposition L (.inl p)) (hφ : φ.1 = selPhi L p) (c : ℕ) (hc : 0 < c) :
    ∃ ψ : decomposition L (.inl p) →* Multiplicative (ZMod (c * orderOf (q φ))),
      IsLocallyConstant ψ ∧ ψ φ = Multiplicative.ofAdd 1 ∧
      (∀ g : decomposition L (.inl p), g.1 ∈ (primeAbove L p).inertia Gal(L/F) → ψ g = 1) ∧
      ∀ g, q g = q φ ^ (ψ g).toAdd.val := by
  classical
  have : CompactSpace (decomposition L (.inl p)) := isCompact_iff_compactSpace.mp
    (decomposition_closed (F := F) (primeAbove L p)).isCompact
  have over := primeAbove_spec (L := L) p
  have hy : ∀ a : 𝓞 L, φ.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ primeAbove L p := by
    rw [hφ]
    exact (selPhi_spec p).1
  have m0 : 0 < orderOf (q φ) := orderOf_pos _
  obtain ⟨H, hHn, hHo, hHI, hHk⟩ := exists_open_period p φ hφ (c * orderOf (q φ)) (by positivity)
  let k := QuotientGroup.mk' H
  have lk : IsLocallyConstant k := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have hn : {x : decomposition L (.inl p) | g⁻¹ * x ∈ H} ∈ nhds g := by
      apply (hHo.preimage (continuous_const.mul continuous_id)).mem_nhds
      show g⁻¹ * g ∈ H
      rw [inv_mul_cancel]
      exact H.one_mem
    filter_upwards [hn] with x hx
    exact ((QuotientGroup.eq (s := H)).mpr hx).symm
  let q' := q.prod k
  have lq' : IsLocallyConstant q' := IsLocallyConstant.prodMk hq lk
  have kill (g : decomposition L (.inl p)) (hg : g.val ∈ (primeAbove L p).inertia Gal(L/F)) :
      q' g = 1 := Prod.ext (hI g hg) ((QuotientGroup.eq_one_iff g).mpr (hHI g hg))
  have span (g : decomposition L (.inl p)) : ∃ r : ℕ, q' g = q' φ ^ r := by
    obtain ⟨s, hs, t, ht, eq⟩ :=
      (decomposition_by_frobenius F L p (primeAbove L p) over.1 over.2 φ.val hy g.val).mp
        g.property
    have e := procyclic_image (decomposition L (.inl p)).subtype continuous_subtype_val φ
    obtain ⟨b, hb, eb⟩ : t ∈ (decomposition L (.inl p)).subtype ''
        (procyclicSubgroup φ : Set (decomposition L (.inl p))) := e.symm ▸ ht
    let a : decomposition L (.inl p) := ⟨s, Ideal.inertia_le_stabilizer _ hs⟩
    have ab : g = a * b := Subtype.ext (eq.trans (congrArg (s * ·) eb.symm))
    rw [ab, map_mul, kill a hs, one_mul]
    rw [procyclic_closure] at hb
    obtain ⟨_, he, r, rfl⟩ := mem_closure_iff.mp hb _ (lq' {q' b}) rfl
    exact ⟨r, (show q' (φ ^ r) = q' b from he).symm.trans (map_pow q' φ r)⟩
  choose r hr using span
  have hK : c * orderOf (q φ) ∣ orderOf (q' φ) := by
    apply hHk
    have h1 := congrArg Prod.snd (pow_orderOf_eq_one (q' φ))
    rw [Prod.pow_snd, Prod.snd_one] at h1
    change k φ ^ orderOf (q' φ) = 1 at h1
    rw [← map_pow] at h1
    exact (QuotientGroup.eq_one_iff _).mp h1
  have value (g : decomposition L (.inl p)) (n : ℕ) (hn : q' g = q' φ ^ n) :
      ((r g : ℕ) : ZMod (c * orderOf (q φ))) = n := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    exact (pow_eq_pow_iff_modEq.mp ((hr g).symm.trans hn)).of_dvd hK
  let ψ : decomposition L (.inl p) →* Multiplicative (ZMod (c * orderOf (q φ))) :=
    { toFun := fun g => Multiplicative.ofAdd ((r g : ℕ) : ZMod (c * orderOf (q φ)))
      map_one' := by
        have := value 1 0 (by simp)
        simp [this]
      map_mul' := fun g h => by
        have := value (g * h) (r g + r h) (by rw [map_mul, hr g, hr h, pow_add])
        rw [← ofAdd_add, ← Nat.cast_add, this] }
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp lq' g] with h e
    exact congrArg Multiplicative.ofAdd (value h (r g) (e.trans (hr g)))
  · have := value φ 1 (pow_one _).symm
    change Multiplicative.ofAdd _ = _
    rw [this, Nat.cast_one]
  · intro g hg
    have := value g 0 (by rw [pow_zero, kill g hg])
    change Multiplicative.ofAdd _ = _
    rw [this, Nat.cast_zero, ofAdd_zero]
  · intro g
    have hg : q g = q φ ^ r g := by
      have := congrArg Prod.fst (hr g)
      rwa [Prod.pow_fst] at this
    change q g = q φ ^ (((r g : ℕ) : ZMod (c * orderOf (q φ)))).val
    rw [ZMod.val_natCast, hg]
    apply pow_eq_pow_iff_modEq.mpr
    exact ((Nat.mod_modEq (r g) _).of_dvd (Dvd.intro_left _ rfl)).symm

end B0198.Moment.Local
