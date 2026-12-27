module

public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Regular.Category
public import Mathlib.RingTheory.Nakayama

@[expose] public section

universe u

namespace B0169

open IsLocalRing RingTheory.Sequence Ideal Module CategoryTheory Limits Pointwise

variable {A : Type u} [CommRing A]

theorem ringKrullDim_quotient_add_one_le [IsNoetherianRing A] {P Q : Ideal A} [P.IsPrime]
    (hPQ : P < Q) : ringKrullDim (A ⧸ Q) + 1 ≤ ringKrullDim (A ⧸ P) := by
  obtain ⟨x, hxQ, hxP⟩ := IsConcreteLE.exists_of_lt hPQ
  have hx : Ideal.Quotient.mk P x ∈ nonZeroDivisors (A ⧸ P) :=
    mem_nonZeroDivisors_of_ne_zero (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hx
  have hker : ∀ a ∈ Ideal.span {Ideal.Quotient.mk P x},
      Ideal.Quotient.factor hPQ.le a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.2 hxQ, mul_zero]
  have h2 := ringKrullDim_le_of_surjective (Ideal.Quotient.lift _ _ hker)
    (Ideal.Quotient.lift_surjective_of_surjective _ _ (Ideal.Quotient.factor_surjective hPQ.le))
  calc ringKrullDim (A ⧸ Q) + 1
      ≤ ringKrullDim ((A ⧸ P) ⧸ Ideal.span {Ideal.Quotient.mk P x}) + 1 := by gcongr
    _ ≤ ringKrullDim (A ⧸ P) := h1

theorem length_le_ringKrullDim_quotient [IsLocalRing A] [IsNoetherianRing A] (rs : List A)
    {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M] (hrs : IsWeaklyRegular M rs)
    (hmem : ∀ r ∈ rs, r ∈ maximalIdeal A) {P : Ideal A} (hP : IsAssociatedPrime P M) :
    (rs.length : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ P) := by
  induction rs generalizing M P with
  | nil =>
    have := hP.isPrime
    simpa using ringKrullDim_nonneg_of_nontrivial (R := A ⧸ P)
  | cons x rs ih =>
    rw [isWeaklyRegular_cons_iff] at hrs
    obtain ⟨hx, hrs⟩ := hrs
    have := hP.isPrime
    obtain ⟨m₀, hm₀⟩ := ((isAssociatedPrime_iff (R := A)).1 hP).2
    have hmP : ∀ a, a ∈ P ↔ a • m₀ = 0 := fun a => by
      rw [hm₀, Submodule.mem_colon_singleton, Submodule.mem_bot]
    have hm₀0 : m₀ ≠ 0 := by
      intro h
      apply (hP.isPrime).ne_top
      rw [Ideal.eq_top_iff_one, hmP, h, smul_zero]
    have hxP : x ∉ P := by
      intro h
      apply hm₀0
      apply hx
      show x • m₀ = x • 0
      rw [(hmP x).1 h, smul_zero]
    set N := Submodule.torsionBySet A M (P : Set A)
    have hm₀N : m₀ ∈ N := (Submodule.mem_torsionBySet_iff _ _).2 fun a => (hmP a).1 a.2
    have hu : ∃ u ∈ N, u ∉ x • (⊤ : Submodule A M) := by
      by_contra hall
      push Not at hall
      have hle : N ≤ Ideal.span {x} • N := by
        intro u huN
        obtain ⟨v, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 (hall u huN)
        have hv : v ∈ N := by
          refine (Submodule.mem_torsionBySet_iff _ _).2 fun a => hx ?_
          have h := (Submodule.mem_torsionBySet_iff _ _).1 huN a
          show x • ((a : A) • v) = x • 0
          rw [smul_zero, smul_comm, h]
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) hv
      have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {x}) N
        (IsNoetherian.noetherian N) hle (by
          rw [ringJacobson_eq_maximalIdeal]
          exact (Ideal.span_singleton_le_iff_mem _).2 (hmem x List.mem_cons_self))
      rw [hbot, Submodule.mem_bot] at hm₀N
      exact hm₀0 hm₀N
    obtain ⟨u, huN, hux⟩ := hu
    have hu0 : (Submodule.Quotient.mk u : QuotSMulTop x M) ≠ 0 := by
      rwa [Ne, Submodule.Quotient.mk_eq_zero]
    obtain ⟨Q, hQ, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A _ hu0
    have hPQ : P < Q := by
      refine lt_of_lt_of_le (lt_of_le_of_ne ?_ ?_) hle
      · intro a ha
        rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
          (Submodule.mem_torsionBySet_iff _ _).1 huN ⟨a, ha⟩, Submodule.Quotient.mk_zero]
      · intro h
        apply hxP
        rw [h, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
          Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_pointwise_smul u x ⊤ trivial
    have h1 := ih hrs (fun r hr => hmem r (List.mem_cons_of_mem _ hr)) hQ
    have h2 := ringKrullDim_quotient_add_one_le hPQ
    calc ((x :: rs).length : WithBot ℕ∞) = (rs.length : WithBot ℕ∞) + 1 := by simp
      _ ≤ ringKrullDim (A ⧸ Q) + 1 := by gcongr
      _ ≤ ringKrullDim (A ⧸ P) := h2

theorem supportDim_le_supportDim_quotient_add_length [IsLocalRing A] [IsNoetherianRing A]
    (fs : List A) (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hfs : ∀ f ∈ fs, f ∈ maximalIdeal A) :
    supportDim A M ≤ supportDim A (M ⧸ ofList fs • (⊤ : Submodule A M)) + fs.length := by
  induction fs generalizing M with
  | nil =>
    rw [ofList_nil, Submodule.bot_smul]
    simpa using (supportDim_eq_of_equiv (Submodule.quotEquivOfEqBot ⊥ rfl)).ge
  | cons f fs ih =>
    rw [supportDim_eq_of_equiv (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M f fs)]
    have h1 := supportDim_le_supportDim_quotSMulTop_succ (M := M) (hfs f List.mem_cons_self)
    have h2 := ih (QuotSMulTop f M) fun g hg => hfs g (List.mem_cons_of_mem _ hg)
    calc supportDim A M ≤ supportDim A (QuotSMulTop f M) + 1 := h1
      _ ≤ supportDim A (QuotSMulTop f M ⧸ ofList fs • (⊤ : Submodule A (QuotSMulTop f M))) +
            fs.length + 1 := by gcongr
      _ = _ := by simp [add_assoc]

theorem exists_isRegular_quotSMulTop [IsNoetherianRing A] (I : Ideal A) {M : Type u}
    [AddCommGroup M] [Module A M] [Module.Finite A M] {x : A} (hx : IsSMulRegular M x)
    (hlt : I • (⊤ : Submodule A (QuotSMulTop x M)) < ⊤) (rs : List A) (hrs : IsRegular M rs)
    (hrsI : ∀ r ∈ rs, r ∈ I) :
    ∃ rs' : List A, rs'.length = rs.length - 1 ∧ (∀ r ∈ rs', r ∈ I) ∧
      IsRegular (QuotSMulTop x M) rs' := by
  have hltM : I • (⊤ : Submodule A M) < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => (lt_top_iff_ne_top.1 hlt) ?_
    have h' := congrArg (Submodule.map (x • (⊤ : Submodule A M)).mkQ) h
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ] at h'
    exact h'
  have h4 : ∃ rs' : List A, rs'.length = rs.length ∧ (∀ r ∈ rs', r ∈ I) ∧
      IsRegular (ModuleCat.of A M) rs' := ⟨rs, rfl, hrsI, hrs⟩
  have hext := ((ModuleCat.exists_isRegular_tfae I rs.length (ModuleCat.of A M) hltM).out 4 2).mp h4
  have hS := IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of A M) hx
  have hext' : ∀ i < rs.length - 1,
      Subsingleton (Abelian.Ext (ModuleCat.of A (Shrink.{u} (A ⧸ I)))
        (ModuleCat.of A (QuotSMulTop x M)) i) := by
    intro i hi
    have zero2 : IsZero (AddCommGrpCat.of (Abelian.Ext (ModuleCat.of A (Shrink.{u} (A ⧸ I)))
        (ModuleCat.of A M) i)) :=
      AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hext i (by omega))
    have zero1 : IsZero (AddCommGrpCat.of (Abelian.Ext (ModuleCat.of A (Shrink.{u} (A ⧸ I)))
        (ModuleCat.of A M) (i + 1))) :=
      AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hext (i + 1) (by omega))
    exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
      (Abelian.Ext.covariant_sequence_exact₃' _ hS i (i + 1) rfl)
      (zero2.eq_zero_of_src _) (zero1.eq_zero_of_tgt _)
  obtain ⟨rs', h1, h2, h3⟩ :=
    ((ModuleCat.exists_isRegular_tfae I (rs.length - 1) (ModuleCat.of A (QuotSMulTop x M))
      hlt).out 2 4).mp hext'
  exact ⟨rs', h1, h2, h3⟩

theorem withBot_add_succ_le_false (D : WithBot ℕ∞) (hD : D ≠ ⊥) (n L : ℕ)
    (h1 : (L : WithBot ℕ∞) ≤ D + n) (h2 : D + ((n + 1 : ℕ) : WithBot ℕ∞) ≤ L) : False := by
  obtain ⟨e, rfl⟩ := WithBot.ne_bot_iff_exists.1 hD
  induction e using ENat.recTopCoe with
  | top =>
    have h3 : ((⊤ : ℕ∞) : WithBot ℕ∞) + ((n + 1 : ℕ) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
      rw [← WithBot.coe_natCast, ← WithBot.coe_add, top_add]
    have hL : (L : WithBot ℕ∞) < ((⊤ : ℕ∞) : WithBot ℕ∞) := by
      rw [← WithBot.coe_natCast]
      exact WithBot.coe_lt_coe.2 (ENat.natCast_lt_top L)
    rw [h3] at h2
    exact absurd (h2.trans_lt hL) (lt_irrefl _)
  | coe k =>
    have e1 : ((k : ℕ∞) : WithBot ℕ∞) + (n : WithBot ℕ∞) = ((k + n : ℕ) : WithBot ℕ∞) := by
      push_cast
      rfl
    have e2 : ((k : ℕ∞) : WithBot ℕ∞) + ((n + 1 : ℕ) : WithBot ℕ∞) =
        ((k + (n + 1) : ℕ) : WithBot ℕ∞) := by
      push_cast
      rfl
    rw [e1] at h1
    rw [e2] at h2
    have h1' : L ≤ k + n := by exact_mod_cast h1
    have h2' : k + (n + 1) ≤ L := by exact_mod_cast h2
    omega

theorem withBot_add_le_pred (D : WithBot ℕ∞) (hD : D ≠ ⊥) (n L : ℕ)
    (h : D + ((n + 1 : ℕ) : WithBot ℕ∞) ≤ L) :
    D + (n : WithBot ℕ∞) ≤ ((L - 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨e, rfl⟩ := WithBot.ne_bot_iff_exists.1 hD
  induction e using ENat.recTopCoe with
  | top =>
    have h3 : ((⊤ : ℕ∞) : WithBot ℕ∞) + ((n + 1 : ℕ) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
      rw [← WithBot.coe_natCast, ← WithBot.coe_add, top_add]
    have hL : (L : WithBot ℕ∞) < ((⊤ : ℕ∞) : WithBot ℕ∞) := by
      rw [← WithBot.coe_natCast]
      exact WithBot.coe_lt_coe.2 (ENat.natCast_lt_top L)
    rw [h3] at h
    exact absurd (h.trans_lt hL) (lt_irrefl _)
  | coe k =>
    have e1 : ((k : ℕ∞) : WithBot ℕ∞) + (n : WithBot ℕ∞) = ((k + n : ℕ) : WithBot ℕ∞) := by
      push_cast
      rfl
    have e2 : ((k : ℕ∞) : WithBot ℕ∞) + ((n + 1 : ℕ) : WithBot ℕ∞) =
        ((k + (n + 1) : ℕ) : WithBot ℕ∞) := by
      push_cast
      rfl
    rw [e2] at h
    rw [e1]
    have h' : k + (n + 1) ≤ L := by exact_mod_cast h
    exact_mod_cast (by omega : k + n ≤ L - 1)

theorem isWeaklyRegular_of_supportDim_add_length_le [IsLocalRing A] [IsNoetherianRing A]
    (fs : List A) {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M] (rs : List A)
    (hrs : IsRegular M rs) (hrsm : ∀ r ∈ rs, r ∈ maximalIdeal A)
    (hfs : ∀ f ∈ fs, f ∈ maximalIdeal A)
    (hdim : supportDim A (M ⧸ ofList fs • (⊤ : Submodule A M)) + fs.length ≤ rs.length) :
    IsWeaklyRegular M fs := by
  induction fs generalizing M rs with
  | nil => exact IsWeaklyRegular.nil A M
  | cons f fs ih =>
    have := hrs.nontrivial
    have hfm : f ∈ maximalIdeal A := hfs f List.mem_cons_self
    have hfsm : ∀ g ∈ fs, g ∈ maximalIdeal A := fun g hg => hfs g (List.mem_cons_of_mem _ hg)
    have hN : Nontrivial (QuotSMulTop f M) := nontrivial_quotSMulTop_of_mem_maximalIdeal M hfm
    have hNq : Nontrivial (QuotSMulTop f M ⧸ ofList fs • (⊤ : Submodule A (QuotSMulTop f M))) := by
      refine Submodule.Quotient.nontrivial_iff.mpr (Ne.symm ?_)
      refine Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator ?_
      refine le_trans ?_ (maximalIdeal_le_jacobson _)
      exact Ideal.span_le.2 fun g hg => hfsm g hg
    have he := supportDim_eq_of_equiv (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M f fs)
    rw [he] at hdim
    have hD := supportDim_ne_bot_of_nontrivial A
      (QuotSMulTop f M ⧸ ofList fs • (⊤ : Submodule A (QuotSMulTop f M)))
    have hdim' : supportDim A (QuotSMulTop f M ⧸ ofList fs • (⊤ : Submodule A (QuotSMulTop f M))) +
        ((fs.length + 1 : ℕ) : WithBot ℕ∞) ≤ rs.length := by
      simpa using hdim
    have hreg : IsSMulRegular M f := by
      by_contra hf
      have hmem : f ∈ ⋃ p ∈ associatedPrimes A M, (p : Set A) := by
        rw [biUnion_associatedPrimes_eq_compl_regular A M]
        exact hf
      simp only [Set.mem_iUnion, SetLike.mem_coe] at hmem
      obtain ⟨P, hP, hfP⟩ := hmem
      have := hP.isPrime
      have hd := length_le_ringKrullDim_quotient rs hrs.toIsWeaklyRegular hrsm hP
      obtain ⟨m₀, hm₀⟩ := ((isAssociatedPrime_iff (R := A)).1 hP).2
      have hann : annihilator A M ≤ P := by
        intro a ha
        rw [hm₀, Submodule.mem_colon_singleton, Submodule.mem_bot]
        exact Module.mem_annihilator.1 ha m₀
      have hsupp : (⟨P, inferInstance⟩ : PrimeSpectrum A) ∈ support A (QuotSMulTop f M) := by
        rw [support_quotSMulTop]
        refine ⟨mem_support_iff_of_finite.2 hann, ?_⟩
        rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
        exact hfP
      have hannN : annihilator A (QuotSMulTop f M) ≤ P := mem_support_iff_of_finite.1 hsupp
      have h3 : ringKrullDim (A ⧸ P) ≤ supportDim A (QuotSMulTop f M) := by
        rw [supportDim_eq_ringKrullDim_quotient_annihilator]
        exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hannN)
          (Ideal.Quotient.factor_surjective hannN)
      have h4 := supportDim_le_supportDim_quotient_add_length fs (QuotSMulTop f M) hfsm
      exact withBot_add_succ_le_false _ hD fs.length rs.length (hd.trans (h3.trans h4)) hdim'
    obtain ⟨rs', hlen, hrs'm, hrs'⟩ := exists_isRegular_quotSMulTop (maximalIdeal A) hreg
      (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (maximalIdeal_le_jacobson _)).lt_top'
        rs hrs hrsm
    have hdim'' := withBot_add_le_pred _ hD fs.length rs.length hdim'
    rw [← hlen] at hdim''
    rw [isWeaklyRegular_cons_iff]
    exact ⟨hreg, ih rs' hrs' hrs'm hfsm hdim''⟩

end B0169
