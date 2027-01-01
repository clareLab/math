module

public import B0199.Moment.Arith.SupportPrimes
public import B0199.Moment.Arith.UpperCount
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

def charDiv (χ χ₀ : PChar p F L) : PChar p F L :=
  ⟨χ.1 / χ₀.1, χ.2.div χ₀.2⟩

omit [Fact p.Prime] [NumberField F] in
theorem root_ne_zero (x : Fˣ) (y : L) (hy : y ^ p = algebraMap F L x.val) (hp : 0 < p) :
    y ≠ 0 := by
  intro h
  rw [h, zero_pow hp.ne', eq_comm, map_eq_zero_iff _ (algebraMap F L).injective] at hy
  exact x.ne_zero hy

variable [IsAlgClosure F L]

theorem value_eq_of_ramified (S : Finset (PrimeIdeal F))
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) (ζ : L) (hζ : IsPrimitiveRoot ζ p)
    (x : PrimeIdeal F → Fˣ) (hx : ∀ q, ord q (x q) = 1) (y : PrimeIdeal F → L)
    (hy : ∀ q, y q ^ p = algebraMap F L (x q).val) (τ : PrimeIdeal F → Gal(L/F))
    (hτ : ∀ q, q ∉ S → Ideal.absNorm q.asIdeal ≡ 1 [MOD p] →
      τ q ∈ (primeAbove L q).inertia Gal(L/F) ∧ τ q (y q) = ζ * y q)
    (χ : PChar p F L) (q : PrimeIdeal F) (hq : q ∈ supportSet p L S χ) : χ.1 (τ q) ≠ 1 := by
  intro h1
  obtain ⟨hp, hN⟩ := (supportSet_spec S hS χ).2 q hq
  obtain ⟨hτI, hτy⟩ := hτ q hq.1 hN
  exact not_ramified_of_value_eq_one χ q hp ζ hζ (x q) (hx q) (y q) (hy q) (τ q) hτI hτy h1 hq.2

theorem fibre_encard_le (S : Finset (PrimeIdeal F))
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) (ζ : L) (hζ : IsPrimitiveRoot ζ p)
    (x : PrimeIdeal F → Fˣ) (hx : ∀ q, ord q (x q) = 1) (y : PrimeIdeal F → L)
    (hy : ∀ q, y q ^ p = algebraMap F L (x q).val) (τ : PrimeIdeal F → Gal(L/F))
    (hτ : ∀ q, q ∉ S → Ideal.absNorm q.asIdeal ≡ 1 [MOD p] →
      τ q ∈ (primeAbove L q).inertia Gal(L/F) ∧ τ q (y q) = ζ * y q)
    (h : Finset (PrimeIdeal F)) (γ : PrimeIdeal F → ZMod p) :
    {χ : PChar p F L | supportSet p L S χ = ↑h ∧
      ∀ q ∈ h, Multiplicative.toAdd (χ.1 (τ q)) = γ q}.encard ≤
    {ψ : PChar p F L | ∀ q : PrimeIdeal F, q ∉ S →
      ∀ g ∈ (primeAbove L q).inertia Gal(L/F), ψ.1 g = 1}.encard := by
  have hpos := (Fact.out : p.Prime).pos
  rcases Set.eq_empty_or_nonempty {χ : PChar p F L | supportSet p L S χ = ↑h ∧
      ∀ q ∈ h, Multiplicative.toAdd (χ.1 (τ q)) = γ q} with he | ⟨χ₀, hχ₀⟩
  · rw [he, Set.encard_empty]
    exact bot_le
  refine Set.encard_le_encard_of_injOn (f := fun χ => charDiv χ χ₀) ?_ ?_
  · intro χ hχ q hqS g hg
    show χ.1 g / χ₀.1 g = 1
    rw [div_eq_one]
    by_cases hqh : q ∈ h
    · have hsupp : q ∈ supportSet p L S χ := by
        rw [hχ.1]
        exact hqh
      obtain ⟨hp, hN⟩ := (supportSet_spec S hS χ).2 q hsupp
      obtain ⟨hτI, hτy⟩ := hτ q hqS hN
      obtain ⟨k, -, hk⟩ := exists_root_ratio ζ hζ g (x q).val (y q) (hy q)
        (root_ne_zero (x q) (y q) (hy q) hpos)
      have e1 := character_eq_value_mul χ q hp ζ hζ (x q) (hx q) (y q) (hy q) (τ q) hτI hτy
        g hg k hk
      have e0 := character_eq_value_mul χ₀ q hp ζ hζ (x q) (hx q) (y q) (hy q) (τ q) hτI hτy
        g hg k hk
      rw [hχ.2 q hqh] at e1
      rw [hχ₀.2 q hqh] at e0
      exact Multiplicative.toAdd.injective (e1.trans e0.symm)
    · have hn : ∀ ψ : PChar p F L, supportSet p L S ψ = ↑h → ψ.1 g = 1 := by
        intro ψ hψ
        by_contra hne
        have hmem : q ∈ supportSet p L S ψ := ⟨hqS, g, hg, hne⟩
        rw [hψ] at hmem
        exact hqh hmem
      rw [hn χ hχ.1, hn χ₀ hχ₀.1]
  · intro χ₁ _ χ₂ _ he
    apply Subtype.ext
    refine MonoidHom.ext fun g => ?_
    have e := congrArg (fun ψ : PChar p F L => ψ.1 g) he
    simp only [charDiv, MonoidHom.div_apply] at e
    exact div_left_injective e

theorem supportNorm_eq_setNorm (S : Finset (PrimeIdeal F))
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) (χ : PChar p F L) :
    B0199.Cyclic.supportNorm p L S χ = setNorm (supportSet_spec S hS χ).1.toFinset := by
  unfold B0199.Cyclic.supportNorm
  rw [finprod_mem_eq_finite_toFinset_prod _ (supportSet_spec S hS χ).1]
  rfl

theorem characterFibres : CharacterFibres := by
  intro p _ F L _ _ _ _ _ S hS
  have hpos := (Fact.out : p.Prime).pos
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : NeZero (p : L) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L p
  choose x hx using exists_ord_eq_one (F := F)
  choose y hy using fun q => IsAlgClosed.exists_pow_nat_eq (algebraMap F L (x q).val) hpos
  set U := {ψ : PChar p F L | ∀ q : PrimeIdeal F, q ∉ S →
      ∀ g ∈ (primeAbove L q).inertia Gal(L/F), ψ.1 g = 1} with hUdef
  have hU : U.Finite := finite_unramified S
  set E := U.ncard with hE
  have hUE : U.encard = E := hU.cast_ncard_eq.symm
  obtain ⟨C₁, hC₁, hcount, -⟩ := weightedSupportCounts p F L S hS
  have hsample : ∀ H : ℝ, (charSample p L S H).Finite := by
    intro H
    refine (finite_unramified (S ∪ primesUpTo F (max H 0))).subset ?_
    intro χ hχ q hq g hg
    by_contra hne
    have hqS : q ∉ S := fun h => hq (Finset.mem_union_left _ h)
    have hsupp : q ∈ supportSet p L S χ := ⟨hqS, g, hg, hne⟩
    have hfin := (supportSet_spec S hS χ).1
    have hle : primeNorm q ≤ B0199.Cyclic.supportNorm p L S χ := by
      rw [supportNorm_eq_setNorm S hS]
      exact primeNorm_le_setNorm ((Set.Finite.mem_toFinset hfin).mpr hsupp)
    apply hq
    apply Finset.mem_union_right
    rw [mem_primesUpTo (le_max_right H 0)]
    exact (hle.trans hχ.2).trans (le_max_left H 0)
  have hT : ∀ q : PrimeIdeal F, ∃ t : Gal(L/F), (p : 𝓞 F) ∉ q.asIdeal →
      t ∈ (primeAbove L q).inertia Gal(L/F) ∧ t (y q) = ζ * y q := by
    intro q
    by_cases hq : (p : 𝓞 F) ∉ q.asIdeal
    · obtain ⟨t, ht, hty⟩ := exists_tame_element q hq ζ hζ (x q) (hx q) (y q) (hy q)
      exact ⟨t, fun _ => ⟨ht, hty⟩⟩
    · exact ⟨1, fun h => absurd h hq⟩
  choose T hTspec using hT
  have hTS : ∀ q, q ∉ S → Ideal.absNorm q.asIdeal ≡ 1 [MOD p] →
      T q ∈ (primeAbove L q).inertia Gal(L/F) ∧ T q (y q) = ζ * y q :=
    fun q hqS _ => hTspec q fun h => hqS (hS q h)
  have hiv : ∀ (𝒮 : Set (Set (PrimeIdeal F))) (H : ℝ),
      ({χ | χ ∈ charSample p L S H ∧ supportSet p L S χ ∈ 𝒮}.ncard : ℝ) ≤
        E * ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | (↑h : Set (PrimeIdeal F)) ∈ 𝒮 ∧ setNorm h ≤ H},
          supportWeight p S h := by
    intro 𝒮 H
    by_cases hH : 0 ≤ H
    swap
    · have hA : {χ | χ ∈ charSample p L S H ∧ supportSet p L S χ ∈ 𝒮} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro χ ⟨hχ, -⟩
        have := one_le_setNorm (supportSet_spec S hS χ).1.toFinset
        rw [← supportNorm_eq_setNorm S hS] at this
        linarith [hχ.2]
      have hB : {h : Finset (PrimeIdeal F) | (↑h : Set (PrimeIdeal F)) ∈ 𝒮 ∧ setNorm h ≤ H} =
          ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro h ⟨-, hh⟩
        linarith [one_le_setNorm h]
      rw [hA, hB, Set.ncard_empty, finsum_mem_empty]
      simp
    set A := {χ | χ ∈ charSample p L S H ∧ supportSet p L S χ ∈ 𝒮} with hAdef
    have hA : A.Finite := (hsample H).subset fun χ hχ => hχ.1
    set sf : PChar p F L → Finset (PrimeIdeal F) := fun χ => (supportSet_spec S hS χ).1.toFinset
      with hsfdef
    have hsf : ∀ χ, (↑(sf χ) : Set (PrimeIdeal F)) = supportSet p L S χ :=
      fun χ => Set.Finite.coe_toFinset _
    set s := hA.toFinset with hsdef
    have hcardA : A.ncard = s.card := Set.ncard_eq_toFinset_card A hA
    have hsplit := Finset.card_eq_sum_card_image sf s
    have hterm : ∀ h ∈ s.image sf, (s.filter fun χ => sf χ = h).card ≤
        E * (p - 1) ^ h.card := by
      intro h _
      set sh := s.filter fun χ => sf χ = h with hshdef
      let g : PChar p F L → (h → (ZMod p)ˣ) := fun χ q =>
        if hne : Multiplicative.toAdd (χ.1 (T q.1)) ≠ 0 then Units.mk0 _ hne else 1
      have hfib : ∀ a ∈ sh.image g, (sh.filter fun χ => g χ = a).card ≤ E := by
        intro a ha
        obtain ⟨χ₀, hχ₀, rfl⟩ := Finset.mem_image.mp ha
        have hsub : (↑(sh.filter fun χ => g χ = g χ₀) : Set (PChar p F L)) ⊆
            {χ : PChar p F L | supportSet p L S χ = ↑h ∧ ∀ q ∈ h,
              Multiplicative.toAdd (χ.1 (T q)) = Multiplicative.toAdd (χ₀.1 (T q))} := by
          intro χ hχ
          rw [Finset.coe_filter] at hχ
          obtain ⟨hχs, hgχ⟩ := hχ
          rw [hshdef, Finset.mem_filter] at hχs hχ₀
          refine ⟨by rw [← hsf, hχs.2], fun q hq => ?_⟩
          have hne : ∀ ψ : PChar p F L, sf ψ = h →
              Multiplicative.toAdd (ψ.1 (T q)) ≠ 0 := by
            intro ψ hψ h0
            have hq' : q ∈ supportSet p L S ψ := by
              rw [← hsf, hψ]
              exact hq
            apply value_eq_of_ramified S hS ζ hζ x hx y hy T hTS ψ q hq'
            rw [← ofAdd_toAdd (ψ.1 (T q)), h0, ofAdd_zero]
          have e := congrFun hgχ ⟨q, hq⟩
          simp only [g, dite_eq_left (hne χ hχs.2), dite_eq_left (hne χ₀ hχ₀.2)] at e
          exact congrArg Units.val e
        have h1 := (Set.encard_le_encard hsub).trans
          ((fibre_encard_le S hS ζ hζ x hx y hy T hTS h
            fun q => Multiplicative.toAdd (χ₀.1 (T q))).trans hUE.le)
        rw [Set.encard_coe_eq_coe_finsetCard] at h1
        exact_mod_cast h1
      have h2 := Finset.card_le_mul_card_image sh E hfib
      have h3 : (sh.image g).card ≤ (p - 1) ^ h.card := by
        refine (Finset.card_le_univ _).trans_eq ?_
        rw [Fintype.card_fun, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime),
          Fintype.card_coe]
      exact h2.trans (Nat.mul_le_mul_left E h3)
    have hle : A.ncard ≤ ∑ h ∈ s.image sf, E * (p - 1) ^ h.card := by
      rw [hcardA, hsplit]
      exact Finset.sum_le_sum hterm
    have hHS : ∀ h ∈ s.image sf, (↑h : Set (PrimeIdeal F)) ∈ 𝒮 ∧ setNorm h ≤ H ∧
        supportWeight p S h = ((p : ℝ) - 1) ^ h.card := by
      intro h hh
      obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hh
      rw [hsdef, Set.Finite.mem_toFinset] at hχ
      refine ⟨by rw [hsf]; exact hχ.2, ?_, ?_⟩
      · rw [← supportNorm_eq_setNorm S hS]
        exact hχ.1.2
      · unfold supportWeight
        rw [ite_eq_left]
        intro q hq
        have hq' : q ∈ supportSet p L S χ := by
          rw [← hsf]
          exact hq
        exact ⟨hq'.1, ((supportSet_spec S hS χ).2 q hq').2⟩
    have hsum : ∑ h ∈ s.image sf, supportWeight p S h ≤
        ∑ᶠ h ∈ {h : Finset (PrimeIdeal F) | (↑h : Set (PrimeIdeal F)) ∈ 𝒮 ∧ setNorm h ≤ H},
          supportWeight p S h := by
      rw [finsum_eq_sum_filter _
        (fun h : Finset (PrimeIdeal F) => (↑h : Set (PrimeIdeal F)) ∈ 𝒮 ∧ setNorm h ≤ H) hH
        fun h hh => hh.2]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun h _ _ => supportWeight_nonneg p S h
      intro h hh
      obtain ⟨h1, h2, -⟩ := hHS h hh
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun q hq => (mem_primesUpTo hH q).mpr ((primeNorm_le_setNorm hq).trans h2),
        h1, h2⟩
    have hcast : (A.ncard : ℝ) ≤ ∑ h ∈ s.image sf, (E : ℝ) * ((p : ℝ) - 1) ^ h.card := by
      have := (Nat.cast_le (α := ℝ)).mpr hle
      push_cast [Nat.cast_sub (Fact.out : p.Prime).one_le] at this
      exact this
    calc (A.ncard : ℝ) ≤ ∑ h ∈ s.image sf, (E : ℝ) * ((p : ℝ) - 1) ^ h.card := hcast
      _ = E * ∑ h ∈ s.image sf, supportWeight p S h := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h hh => ?_
          rw [(hHS h hh).2.2]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
  refine ⟨E, ((E : ℝ) + 1) * C₁, by positivity, hsample, supportSet_spec S hS,
    fun ζ' τ hζ' hτ => ?_, hiv, fun H hH => ?_⟩
  · have hζ'' : IsPrimitiveRoot (ζ' : L) p := IsPrimitiveRoot.coe_units_iff.mpr hζ'
    have hτ' : ∀ q, q ∉ S → Ideal.absNorm q.asIdeal ≡ 1 [MOD p] →
        τ q ∈ (primeAbove L q).inertia Gal(L/F) ∧ τ q (y q) = (ζ' : L) * y q :=
      fun q hqS hN => ⟨(hτ q hqS hN).1, (hτ q hqS hN).2 (x q) (y q) (hx q) (hy q)⟩
    exact ⟨value_eq_of_ramified S hS (ζ' : L) hζ'' x hx y hy τ hτ', fun h γ =>
      (fibre_encard_le S hS (ζ' : L) hζ'' x hx y hy τ hτ' h γ).trans hUE.le⟩
  · have h1 := hiv Set.univ H
    have e1 : {χ | χ ∈ charSample p L S H ∧ supportSet p L S χ ∈ (Set.univ : Set _)} =
        charSample p L S H := by
      ext χ
      simp
    have e2 : {h : Finset (PrimeIdeal F) |
        (↑h : Set (PrimeIdeal F)) ∈ (Set.univ : Set _) ∧ setNorm h ≤ H} =
        {h : Finset (PrimeIdeal F) | setNorm h ≤ H} := by
      ext h
      simp
    rw [e1, e2] at h1
    have h2 := hcount H hH
    have hscale : 0 ≤ scale p F L H := by
      unfold scale
      have : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
      positivity
    have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
    nlinarith

end B0199.Moment.Arith
