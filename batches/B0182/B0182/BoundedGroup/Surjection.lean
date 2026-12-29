module

public import B0182.BoundedGroup.Primary
public import B0182.BoundedGroup.Injective
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Basic.Denumerable
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0182

open Finset

variable {Γ : Type*} [AddCommGroup Γ]

theorem residues_of_quotient (p : ℕ) (g : Γ) :
    ∃ t ∈ Set.range (fun v : Γ ⧸ (nsmulAddMonoidHom (α := Γ) p).range => v.out),
      ∃ y : Γ, g = t + p • y := by
  refine ⟨(g : Γ ⧸ (nsmulAddMonoidHom (α := Γ) p).range).out, Set.mem_range_self _, ?_⟩
  obtain ⟨y, hy⟩ := QuotientAddGroup.eq.1
    (QuotientAddGroup.out_eq' (g : Γ ⧸ (nsmulAddMonoidHom (α := Γ) p).range))
  change p • y = _ at hy
  refine ⟨y, ?_⟩
  rw [hy]
  abel

theorem primary_finite_of_finite_quotient {m p : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hmΓ : ∀ g : Γ, m • g = 0) (h : Finite (Γ ⧸ (nsmulAddMonoidHom (α := Γ) p).range)) :
    (Statements.primary Γ p).Finite :=
  primary_finite_of_residues hp hm hmΓ (Set.finite_range _) (residues_of_quotient p)

theorem card_primary_le_card_quotient {m p : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hmΓ : ∀ g : Γ, m • g = 0) [Finite (Γ ⧸ (nsmulAddMonoidHom (α := Γ) p).range)] :
    Nat.card (Statements.primary Γ p) ≤
      Nat.card (Γ ⧸ (nsmulAddMonoidHom (α := Γ) p).range) ^ m := by
  refine (card_primary_le_of_residues hp hm hmΓ (Set.finite_range _)
    (residues_of_quotient p)).trans (Nat.pow_le_pow_left ?_ m)
  rw [← Set.image_univ]
  exact (Nat.card_image_le Set.finite_univ).trans (by rw [Nat.card_univ])

theorem image_nsmul_primary_subset (p : ℕ) :
    (p • ·) '' Statements.primary Γ p ⊆
      Subtype.val '' Statements.primary (nsmulAddMonoidHom (α := Γ) p).range p := by
  rintro _ ⟨g, ⟨n, hn⟩, rfl⟩
  refine ⟨⟨p • g, g, rfl⟩, ⟨n, Subtype.ext ?_⟩, rfl⟩
  change p ^ n • p • g = 0
  rw [smul_comm, hn, smul_zero]

theorem residues_of_nsmul_range (p : ℕ) :
    ∃ r : (nsmulAddMonoidHom (α := Γ ⧸ (nsmulAddMonoidHom (α := Γ) (p ^ 2)).range) p).range →
      (nsmulAddMonoidHom (α := Γ) p).range, ∀ g' : (nsmulAddMonoidHom (α := Γ) p).range,
        ∃ t ∈ Set.range r, ∃ y, g' = t + p • y := by
  set K := (nsmulAddMonoidHom (α := Γ) (p ^ 2)).range with hK
  have hsurjU : ∀ u : (nsmulAddMonoidHom (α := Γ ⧸ K) p).range,
      ∃ z : Γ, (QuotientAddGroup.mk (p • z) : Γ ⧸ K) = u := by
    rintro ⟨_, v, rfl⟩
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective v
    exact ⟨z, QuotientAddGroup.mk_nsmul _ z p⟩
  choose w hw using hsurjU
  refine ⟨fun u => ⟨p • w u, w u, rfl⟩, fun g' => ?_⟩
  obtain ⟨z, hz⟩ := g'.2
  change p • z = _ at hz
  let u : (nsmulAddMonoidHom (α := Γ ⧸ K) p).range := ⟨QuotientAddGroup.mk (p • z),
    QuotientAddGroup.mk z, (QuotientAddGroup.mk_nsmul _ z p).symm⟩
  refine ⟨⟨p • w u, w u, rfl⟩, Set.mem_range_self u, ?_⟩
  have hwu : (QuotientAddGroup.mk (p • w u) : Γ ⧸ K) = QuotientAddGroup.mk (p • z) := hw u
  obtain ⟨y0, hy0⟩ := QuotientAddGroup.eq.1 hwu
  change (p ^ 2) • y0 = _ at hy0
  refine ⟨⟨p • y0, y0, rfl⟩, Subtype.ext ?_⟩
  change (g' : Γ) = p • w u + p • p • y0
  rw [← mul_smul, ← pow_two, hy0, ← hz]
  abel

theorem nsmul_pow_two_quotient_eq_zero (p : ℕ)
    (v : Γ ⧸ (nsmulAddMonoidHom (α := Γ) (p ^ 2)).range) : (p ^ 2) • v = 0 := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective v
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  exact ⟨z, rfl⟩

theorem nsmul_range_nsmul_eq_zero (p : ℕ)
    (u : (nsmulAddMonoidHom (α := Γ ⧸ (nsmulAddMonoidHom (α := Γ) (p ^ 2)).range) p).range) :
    p • u = 0 := by
  obtain ⟨_, v, rfl⟩ := u
  apply Subtype.ext
  change p • p • v = 0
  rw [← mul_smul, ← pow_two, nsmul_pow_two_quotient_eq_zero]

theorem exists_surjective_finsupp_of_independent {ι : Type*} {p : ℕ} [hp : Fact p.Prime]
    (x : ι → Γ) (hind : ∀ (s : Finset ι) (a : ι → ℕ),
      (∃ y : Γ, (p ^ 2) • y = ∑ i ∈ s, a i • p • x i) → ∀ i ∈ s, p ∣ a i) :
    ∃ ψ : Γ →+ (ι →₀ ZMod (p ^ 2)), Function.Surjective ψ := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
  set K := (nsmulAddMonoidHom (α := Γ) (p ^ 2)).range with hK
  have : Module (ZMod (p ^ 2)) (Γ ⧸ K) :=
    QuotientAddGroup.zmodModule (n := p ^ 2) fun x => ⟨x, rfl⟩
  have hsum : ∀ (s : Finset ι) (a : ι → ℕ),
      ∑ i ∈ s, a i • (QuotientAddGroup.mk (x i) : Γ ⧸ K) = 0 →
        ∃ y : Γ, (p ^ 2) • y = ∑ i ∈ s, a i • x i := by
    intro s a hs
    have e : ∑ i ∈ s, a i • (QuotientAddGroup.mk (x i) : Γ ⧸ K) =
        QuotientAddGroup.mk (∑ i ∈ s, a i • x i) := by
      rw [← QuotientAddGroup.mk'_apply, map_sum]
      simp only [map_nsmul, QuotientAddGroup.mk'_apply]
    rw [e, QuotientAddGroup.eq_zero_iff] at hs
    exact hs
  have hind2 : ∀ (s : Finset ι) (a : ι → ℕ),
      ∑ i ∈ s, a i • (QuotientAddGroup.mk (x i) : Γ ⧸ K) = 0 → ∀ i ∈ s, p ^ 2 ∣ a i := by
    intro s a hs
    obtain ⟨y, hy⟩ := hsum s a hs
    have hd : ∀ i ∈ s, p ∣ a i := by
      refine hind s a ⟨p • y, ?_⟩
      rw [smul_comm, hy, smul_sum]
      exact sum_congr rfl fun i _ => smul_comm _ _ _
    have h3 : ∃ y' : Γ, (p ^ 2) • y' = ∑ i ∈ s, (a i / p) • p • x i := by
      refine ⟨y, ?_⟩
      rw [hy]
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_smul, Nat.div_mul_cancel (hd i hi)]
    intro i hi
    obtain ⟨c, hc⟩ := hind s _ h3 i hi
    rw [← Nat.div_mul_cancel (hd i hi), hc, pow_two]
    exact ⟨c, by ring⟩
  let L : (ι →₀ ZMod (p ^ 2)) →ₗ[ZMod (p ^ 2)] Γ ⧸ K :=
    Finsupp.linearCombination (ZMod (p ^ 2)) fun i => (QuotientAddGroup.mk (x i) : Γ ⧸ K)
  have hLinj : Function.Injective (L : (ι →₀ ZMod (p ^ 2)) → Γ ⧸ K) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc
    have hc' : ∑ i ∈ c.support, (c i).val • (QuotientAddGroup.mk (x i) : Γ ⧸ K) = 0 := by
      rw [← hc]
      refine sum_congr rfl fun i _ => ?_
      conv_rhs => rw [← ZMod.natCast_zmod_val (c i)]
      rw [Nat.cast_smul_eq_nsmul]
    refine Finsupp.ext fun i => ?_
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hne
    have hi : i ∈ c.support := Finsupp.mem_support_iff.2 hne
    have h0 : (c i).val = 0 :=
      Nat.eq_zero_of_dvd_of_lt (hind2 _ _ hc' i hi) (ZMod.val_lt (c i))
    exact hne ((ZMod.val_eq_zero _).1 h0)
  obtain ⟨r, hr⟩ := (baer_finsupp_zmod_prime_sq hp.out ι).extension_property L hLinj
    LinearMap.id
  refine ⟨r.toAddMonoidHom.comp (QuotientAddGroup.mk' K), fun c => ?_⟩
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (L c)
  refine ⟨z, ?_⟩
  change r (QuotientAddGroup.mk z) = c
  rw [hz]
  exact LinearMap.congr_fun hr c

theorem dvd_of_linearIndependent {p : ℕ} {M ι : Type*} [AddCommGroup M] [Module (ZMod p) M]
    {v : ι → M} (hv : LinearIndependent (ZMod p) v) (s : Finset ι) (a : ι → ℕ)
    (hs : ∑ i ∈ s, a i • v i = 0) : ∀ i ∈ s, p ∣ a i := by
  have h0 : ∑ i ∈ s, ((a i : ℕ) : ZMod p) • v i = 0 := by
    simpa only [Nat.cast_smul_eq_nsmul] using hs
  intro i hi
  exact (ZMod.natCast_eq_zero_iff _ _).1 (linearIndependent_iff'.1 hv s _ h0 i hi)

theorem dvd_of_linearIndependent_subgroup {p : ℕ} {M ι : Type*} [AddCommGroup M]
    {U : AddSubgroup M} [Module (ZMod p) U] {v : ι → U} (hv : LinearIndependent (ZMod p) v)
    (s : Finset ι) (a : ι → ℕ) (hs : ∑ i ∈ s, a i • (v i : M) = 0) : ∀ i ∈ s, p ∣ a i :=
  dvd_of_linearIndependent hv s a (U.subtype_injective (by rw [map_sum, map_zero]; simpa using hs))

theorem independent_of_quotient {ι : Type*} {p : ℕ}
    (u : ι → Γ ⧸ (nsmulAddMonoidHom (α := Γ) (p ^ 2)).range)
    (hu : ∀ (s : Finset ι) (a : ι → ℕ), ∑ i ∈ s, a i • u i = 0 → ∀ i ∈ s, p ∣ a i)
    (x : ι → Γ) (hx : ∀ i, (QuotientAddGroup.mk (p • x i) :
      Γ ⧸ (nsmulAddMonoidHom (α := Γ) (p ^ 2)).range) = u i) (s : Finset ι) (a : ι → ℕ)
    (hs : ∃ y : Γ, (p ^ 2) • y = ∑ i ∈ s, a i • p • x i) : ∀ i ∈ s, p ∣ a i := by
  obtain ⟨y, hy⟩ := hs
  refine hu s a ?_
  have e : ∑ i ∈ s, a i • u i = (QuotientAddGroup.mk ((p ^ 2) • y) :
      Γ ⧸ (nsmulAddMonoidHom (α := Γ) (p ^ 2)).range) := by
    rw [hy, ← QuotientAddGroup.mk'_apply, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_nsmul, QuotientAddGroup.mk'_apply, hx]
  rw [e, QuotientAddGroup.mk_nsmul, nsmul_pow_two_quotient_eq_zero]

theorem exists_surjective_finsupp_zmod_prime [Countable Γ] {m p : ℕ} [hp : Fact p.Prime]
    (hm : 0 < m) (hmΓ : ∀ g : Γ, m • g = 0) (hinf : (Statements.primary Γ p).Infinite) :
    ∃ ψ : Γ →+ (ℕ →₀ ZMod p), Function.Surjective ψ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set K := (nsmulAddMonoidHom (α := Γ) p).range with hK
  have : Module (ZMod p) (Γ ⧸ K) := QuotientAddGroup.zmodModule (n := p) fun x => ⟨x, rfl⟩
  have hinfV : Infinite (Γ ⧸ K) := by
    rw [← not_finite_iff_infinite]
    exact fun hfin => hinf (primary_finite_of_finite_quotient hp.out hm hmΓ hfin)
  have : Countable (Γ ⧸ K) := QuotientAddGroup.mk_surjective.countable
  let b := Module.Basis.ofVectorSpace (ZMod p) (Γ ⧸ K)
  have : Infinite (Module.Basis.ofVectorSpaceIndex (ZMod p) (Γ ⧸ K)) := by
    rw [← not_finite_iff_infinite]
    intro hfin
    have : Module.Finite (ZMod p) (Γ ⧸ K) := Module.Finite.of_basis b
    have : Finite (Γ ⧸ K) := Module.finite_of_finite (ZMod p)
    exact not_finite (Γ ⧸ K)
  have : Countable (Module.Basis.ofVectorSpaceIndex (ZMod p) (Γ ⧸ K)) := b.injective.countable
  obtain ⟨e⟩ : Nonempty (Module.Basis.ofVectorSpaceIndex (ZMod p) (Γ ⧸ K) ≃ ℕ) :=
    nonempty_equiv_of_countable
  refine ⟨((Finsupp.domLCongr e).toLinearMap.comp b.repr.toLinearMap).toAddMonoidHom.comp
    (QuotientAddGroup.mk' K), ?_⟩
  exact ((Finsupp.domLCongr (M := ZMod p) (R := ZMod p) e).surjective.comp
    b.repr.surjective).comp (QuotientAddGroup.mk'_surjective K)

theorem exists_surjective_fun_zmod_prime_of_card_lt [Finite Γ] {m p N : ℕ} [hp : Fact p.Prime]
    (hm : 0 < m) (hmΓ : ∀ g : Γ, m • g = 0)
    (hcard : (p ^ N) ^ m < Nat.card (Statements.primary Γ p)) :
    ∃ ψ : Γ →+ (Fin N → ZMod p), Function.Surjective ψ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set K := (nsmulAddMonoidHom (α := Γ) p).range with hK
  have : Module (ZMod p) (Γ ⧸ K) := QuotientAddGroup.zmodModule (n := p) fun x => ⟨x, rfl⟩
  have : Finite (Γ ⧸ K) := Finite.of_surjective _ QuotientAddGroup.mk_surjective
  have : Fintype (Γ ⧸ K) := Fintype.ofFinite _
  have hle := card_primary_le_card_quotient hp.out hm hmΓ (Γ := Γ) (p := p)
  have hNd : N ≤ Module.finrank (ZMod p) (Γ ⧸ K) := by
    by_contra hlt
    push Not at hlt
    have hV : Nat.card (Γ ⧸ K) = p ^ Module.finrank (ZMod p) (Γ ⧸ K) := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    have h1 : Nat.card (Γ ⧸ K) ^ m ≤ (p ^ N) ^ m := by
      rw [hV]
      exact Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.out.pos hlt.le) m
    exact lt_irrefl _ (hcard.trans_le (hle.trans h1))
  let b := Module.finBasis (ZMod p) (Γ ⧸ K)
  refine ⟨((LinearMap.funLeft (ZMod p) (ZMod p) (Fin.castLE hNd)).comp
    b.equivFun.toLinearMap).toAddMonoidHom.comp (QuotientAddGroup.mk' K), ?_⟩
  exact ((LinearMap.funLeft_surjective_of_injective (R := ZMod p) (M := ZMod p) _
    (Fin.castLE_injective hNd)).comp
    b.equivFun.surjective).comp (QuotientAddGroup.mk'_surjective K)

theorem exists_surjective_finsupp_zmod_prime_sq [Countable Γ] {m p : ℕ} [hp : Fact p.Prime]
    (hm : 0 < m) (hmΓ : ∀ g : Γ, m • g = 0)
    (hinf : ((p • ·) '' Statements.primary Γ p).Infinite) :
    ∃ ψ : Γ →+ (ℕ →₀ ZMod (p ^ 2)), Function.Surjective ψ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set K := (nsmulAddMonoidHom (α := Γ) (p ^ 2)).range with hK
  have : Countable (Γ ⧸ K) := QuotientAddGroup.mk_surjective.countable
  set U := (nsmulAddMonoidHom (α := Γ ⧸ K) p).range with hU
  have : Module (ZMod p) U := AddCommGroup.zmodModule (nsmul_range_nsmul_eq_zero p)
  have hinfU : Infinite U := by
    rw [← not_finite_iff_infinite]
    intro hfin
    apply hinf
    obtain ⟨r, hr⟩ := residues_of_nsmul_range (Γ := Γ) p
    have hmP : ∀ g : (nsmulAddMonoidHom (α := Γ) p).range, m • g = 0 :=
      fun g => Subtype.ext (hmΓ g)
    exact ((primary_finite_of_residues hp.out hm hmP (Set.finite_range r) hr).image
      Subtype.val).subset (image_nsmul_primary_subset p)
  let b := Module.Basis.ofVectorSpace (ZMod p) U
  have : Infinite (Module.Basis.ofVectorSpaceIndex (ZMod p) U) := by
    rw [← not_finite_iff_infinite]
    intro hfin
    have : Module.Finite (ZMod p) U := Module.Finite.of_basis b
    have : Finite U := Module.finite_of_finite (ZMod p)
    exact not_finite U
  have : Countable (Module.Basis.ofVectorSpaceIndex (ZMod p) U) := b.injective.countable
  obtain ⟨e⟩ : Nonempty (ℕ ≃ Module.Basis.ofVectorSpaceIndex (ZMod p) U) :=
    nonempty_equiv_of_countable
  have hx : ∀ n, ∃ z : Γ, (QuotientAddGroup.mk (p • z) : Γ ⧸ K) = b (e n) := by
    intro n
    obtain ⟨v, hv⟩ := (b (e n)).2
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective v
    exact ⟨z, (QuotientAddGroup.mk_nsmul _ z p).trans hv⟩
  choose x hx using hx
  exact exists_surjective_finsupp_of_independent x (independent_of_quotient
    (fun n => (b (e n) : Γ ⧸ K))
    (dvd_of_linearIndependent_subgroup (b.linearIndependent.comp e e.injective)) x hx)

theorem exists_surjective_fun_zmod_prime_sq_of_card_lt [Finite Γ] {m p N : ℕ}
    [hp : Fact p.Prime] (hm : 0 < m) (hmΓ : ∀ g : Γ, m • g = 0)
    (hcard : (p ^ N) ^ m < Nat.card ((p • ·) '' Statements.primary Γ p)) :
    ∃ ψ : Γ →+ (Fin N → ZMod (p ^ 2)), Function.Surjective ψ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set K := (nsmulAddMonoidHom (α := Γ) (p ^ 2)).range with hK
  have : Finite (Γ ⧸ K) := Finite.of_surjective _ QuotientAddGroup.mk_surjective
  set U := (nsmulAddMonoidHom (α := Γ ⧸ K) p).range with hU
  have : Module (ZMod p) U := AddCommGroup.zmodModule (nsmul_range_nsmul_eq_zero p)
  have : Fintype U := Fintype.ofFinite _
  have hNd : N ≤ Module.finrank (ZMod p) U := by
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr⟩ := residues_of_nsmul_range (Γ := Γ) p
    have hmP : ∀ g : (nsmulAddMonoidHom (α := Γ) p).range, m • g = 0 :=
      fun g => Subtype.ext (hmΓ g)
    have h1 := card_primary_le_of_residues hp.out hm hmP (Set.finite_range r) hr
    have h2 : Nat.card (Set.range r) ≤ Nat.card U := by
      rw [← Set.image_univ]
      exact (Nat.card_image_le Set.finite_univ).trans (by rw [Nat.card_univ])
    have hfinP : (Statements.primary (nsmulAddMonoidHom (α := Γ) p).range p).Finite :=
      Set.toFinite _
    have h3 : Nat.card ((p • ·) '' Statements.primary Γ p) ≤
        Nat.card (Statements.primary (nsmulAddMonoidHom (α := Γ) p).range p) :=
      (Nat.card_mono (hfinP.image Subtype.val) (image_nsmul_primary_subset p)).trans
        (Nat.card_image_le hfinP)
    have hV : Nat.card U = p ^ Module.finrank (ZMod p) U := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    have h4 : Nat.card U ^ m ≤ (p ^ N) ^ m := by
      rw [hV]
      exact Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.out.pos hlt.le) m
    have h5 := Nat.pow_le_pow_left h2 m
    exact lt_irrefl _ (hcard.trans_le (h3.trans (h1.trans (h5.trans h4))))
  let b := Module.finBasis (ZMod p) U
  have hx : ∀ n : Fin N, ∃ z : Γ,
      (QuotientAddGroup.mk (p • z) : Γ ⧸ K) = b (Fin.castLE hNd n) := by
    intro n
    obtain ⟨v, hv⟩ := (b (Fin.castLE hNd n)).2
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective v
    exact ⟨z, (QuotientAddGroup.mk_nsmul _ z p).trans hv⟩
  choose x hx using hx
  obtain ⟨ψ, hψ⟩ := exists_surjective_finsupp_of_independent x
    (independent_of_quotient (fun n => (b (Fin.castLE hNd n) : Γ ⧸ K))
      (dvd_of_linearIndependent_subgroup (b.linearIndependent.comp _ (Fin.castLE_injective hNd)))
      x hx)
  let φ := Finsupp.linearEquivFunOnFinite (ZMod (p ^ 2)) (ZMod (p ^ 2)) (Fin N)
  exact ⟨φ.toLinearMap.toAddMonoidHom.comp ψ, φ.surjective.comp hψ⟩

end B0182
