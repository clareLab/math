module

public import B0199.Moment.Main.FirstMomentLemmas
public import B0199.Moment.Main.MatchingSets
public import B0198.RamifiedCharacters.Core.SupportCounts
public import B0198.Arithmetic.IdealLattice

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

open scoped Classical

def RegularSet {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    (Ks : List (IntermediateField F L)) (Is : List (ℝ → ℝ × ℝ)) (C₀ w H : ℝ)
    (s : Set (PrimeIdeal F)) : Prop :=
  let b := Real.log (Real.log H)
  let Z := Real.exp (b ^ 8)
  let θ := 1 + Real.exp (-b ^ 2)
  let large : Set (PrimeIdeal F) := {q ∈ s | Z < primeNorm q}
  let small : Set (PrimeIdeal F) := {q ∈ s | primeNorm q ≤ Z}
  let cell : PrimeIdeal F → ℤ := fun q => ⌊Real.log (primeNorm q / Z) / Real.log θ⌋
  let ll : PrimeIdeal F → ℝ := fun q =>
    if primeNorm q ≤ Z then Real.log (Real.log (primeNorm q))
    else Real.log (Real.log (Z * θ ^ cell q))
  let split : IntermediateField F L → PrimeIdeal F → Prop := fun K q =>
    ∀ g ∈ decomposition L (.inl q), g ∈ K.fixingSubgroup
  (s.ncard : ℝ) ≤ C₀ * b ∧ (small.ncard : ℝ) ≤ b ^ (1 / 10 : ℝ) ∧
  (∀ t : ℝ, ({q ∈ s | t ≤ ll q ∧ ll q ≤ t + w}.ncard : ℝ) ≤ b ^ (1 / 5 : ℝ)) ∧
  (∀ q ∈ large, ∀ q' ∈ large, q ≠ q' → cell q ≠ cell q') ∧
  (∏ᶠ q ∈ large, Z * θ ^ (cell q + 1)) * (∏ᶠ q ∈ small, primeNorm q) ≤ H ∧
  ∀ K ∈ Ks, ∀ I ∈ Is, (({q ∈ large | (I b).1 ≤ ll q ∧ ll q < (I b).2 ∧ split K q}.ncard : ℕ)
    : ℝ) ≥ ((I b).2 - (I b).1) / (8 * Module.finrank F K)

theorem regularP_iff_regularSet {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F]
    [Field L] [Algebra F L] (S : Finset (PrimeIdeal F)) (Ks : List (IntermediateField F L))
    (Is : List (ℝ → ℝ × ℝ)) (C₀ w H : ℝ) (χ : PChar p F L) :
    Arith.RegularP p S Ks Is C₀ w H χ ↔ RegularSet Ks Is C₀ w H (supportSet p L S χ) :=
  Iff.rfl

def LowRegularSet (D : Datum) (H : ℝ) (s : Set (PrimeIdeal D.F)) : Prop :=
  RegularSet (lowFields D) lowIntervals (regConst D).1 (regConst D).2 H s ∧ SmallRank D H s

def LowRegular (D : Datum) (H : ℝ) (χ : PChar D.p D.F D.L) : Prop :=
  LowRegularSet D H (supportSet D.p D.L (enlargedSet D) χ)

def lowShapes (D : Datum) (H : ℝ) : Set (PrimeIdeal D.F →₀ ZMod D.p) :=
  {g | (∀ q ∈ g.support, Arith.IsAllowed D.p (enlargedSet D) q) ∧
    Arith.setNorm g.support ≤ H ∧ LowRegularSet D H ↑g.support}

def MatchingBoundP : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (Dstar : ℝ), ∃ C : ℝ, ∀ᶠ H in atTop,
    ∀ (P : Finset (PrimeIdeal D.F)) (γ : PrimeIdeal D.F → ZMod D.p), (∀ q : P, γ q.1 ≠ 0) →
    LowRegularSet D H ↑P → ∀ zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p,
      ∑ s ∈ (Set.toFinite (fullLabels d H P γ zS)).toFinset,
          (((dualTuples d H P).filter fun l => l ∈ matchingSet d H P γ Dstar s).card : ℝ) ≤
        C * ∏ i : LargePosition H P, (kernelCard d i.1.1 : ℝ)

def OffMatchingSumP : Prop :=
  ∀ (D : Datum) (d : LowDatum D), ∃ Dstar C : ℝ, ∀ᶠ H in atTop,
    ∑ᶠ g ∈ lowShapes D H, ∑ᶠ zS ∈ {z | IsUnramifiedCocycle d z},
        offMatching d H g.support g Dstar zS /
          ∏ i : LargePosition H g.support, (kernelCard d i.1.1 : ℝ) ≤
      C * sc D H

theorem lowRegular_of_lowGood {D : Datum} {H : ℝ} {χ : PChar D.p D.F D.L}
    (h : χ ∈ LowGood D H) : LowRegular D H χ := by
  obtain ⟨⟨χ', hχ', hreg⟩, -, hsr⟩ := h
  refine ⟨?_, hsr⟩
  have e : supportSet D.p D.L (enlargedSet D) χ' = supportSet D.p D.L (enlargedSet D) χ := hχ'
  rw [← e]
  exact hreg

theorem labelSet_le_of_matching {D : Datum} (d : LowDatum D) {H : ℝ}
    {P : Finset (PrimeIdeal D.F)} {γ : PrimeIdeal D.F → ZMod D.p} {Dstar C : ℝ}
    {zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p}
    (h : ∑ s ∈ (Set.toFinite (fullLabels d H P γ zS)).toFinset,
        (((dualTuples d H P).filter fun l => l ∈ matchingSet d H P γ Dstar s).card : ℝ) ≤
      C * ∏ i : LargePosition H P, (kernelCard d i.1.1 : ℝ)) :
    ((labelSet d H P γ zS).ncard : ℝ) ≤
      C + offMatching d H P γ Dstar zS / ∏ i : LargePosition H P, (kernelCard d i.1.1 : ℝ) := by
  have hP : 0 < ∏ i : LargePosition H P, (kernelCard d i.1.1 : ℝ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast kernelCard_pos d i.1.1
  have h1 := card_labelSet_mul_le d H P γ Dstar zS
  rw [← sub_le_iff_le_add', le_div_iff₀ hP, sub_mul]
  linarith

theorem primeNorm_le_setNorm {F : Type} [Field F] [NumberField F] {h : Finset (PrimeIdeal F)}
    {q : PrimeIdeal F} (hq : q ∈ h) : primeNorm q ≤ Arith.setNorm h := by
  unfold Arith.setNorm
  rw [← Finset.mul_prod_erase h _ hq]
  have h1 : ∏ x ∈ h.erase q, (1 : ℝ) ≤ ∏ x ∈ h.erase q, primeNorm x :=
    Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun x _ => B0198.Moment.one_le_primeNorm x
  rw [Finset.prod_const_one] at h1
  exact le_mul_of_one_le_right (zero_le_one.trans (B0198.Moment.one_le_primeNorm q)) h1

theorem finite_setNorm_le {F : Type} [Field F] [NumberField F] (H : ℝ) :
    {h : Finset (PrimeIdeal F) | Arith.setNorm h ≤ H}.Finite := by
  refine (primesUpTo F (max H 0)).powerset.finite_toSet.subset fun h hh => ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro q hq
  rw [B0198.Arithmetic.mem_primesUpTo (le_max_right H 0)]
  exact (primeNorm_le_setNorm hq).trans ((show Arith.setNorm h ≤ H from hh).trans
    (le_max_left H 0))

theorem finite_finsupp_support_subset {α M : Type} [Zero M] [Finite M] (A : Finset α) :
    {g : α →₀ M | g.support ⊆ A}.Finite := by
  let e : (A → M) → α →₀ M := fun f =>
    Finsupp.onFinset A (fun a => if h : a ∈ A then f ⟨a, h⟩ else 0)
      (fun a ha => by
        by_contra h
        exact ha (dite_eq_right h))
  refine (Set.finite_range e).subset fun g hg => ⟨fun a => g a.1, ?_⟩
  ext a
  simp only [e, Finsupp.onFinset_apply]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 fun h' => h (hg h')).symm

theorem finite_lowShapes (D : Datum) (H : ℝ) : (lowShapes D H).Finite := by
  refine (finite_finsupp_support_subset (primesUpTo D.F (max H 0))).subset fun g hg => ?_
  intro q hq
  rw [B0198.Arithmetic.mem_primesUpTo (le_max_right H 0)]
  exact (primeNorm_le_setNorm hq).trans (hg.2.1.trans (le_max_left H 0))

theorem card_filter_support_le {p : ℕ} [Fact p.Prime] {α : Type}
    (s : Finset (α →₀ ZMod p)) (P : Finset α) :
    (s.filter fun g => g.support = P).card ≤ (p - 1) ^ P.card := by
  let f : (α →₀ ZMod p) → P → (ZMod p)ˣ := fun g q =>
    if h : g q.1 = 0 then 1 else Units.mk0 (g q.1) h
  have hinj : Set.InjOn f ↑(s.filter fun g => g.support = P) := by
    intro g hg g' hg' e
    have hg1 : g.support = P := (Finset.mem_filter.1 hg).2
    have hg1' : g'.support = P := (Finset.mem_filter.1 hg').2
    ext q
    by_cases hq : q ∈ P
    · have h1 : g q ≠ 0 := Finsupp.mem_support_iff.1 (by rw [hg1]; exact hq)
      have h2 : g' q ≠ 0 := Finsupp.mem_support_iff.1 (by rw [hg1']; exact hq)
      have h3 := congrFun e ⟨q, hq⟩
      simp only [f, dite_eq_right h1, dite_eq_right h2] at h3
      simpa using congrArg Units.val h3
    · rw [Finsupp.notMem_support_iff.1 (by rw [hg1]; exact hq),
        Finsupp.notMem_support_iff.1 (by rw [hg1']; exact hq)]
  calc (s.filter fun g => g.support = P).card ≤ (Finset.univ : Finset (P → (ZMod p)ˣ)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = (p - 1) ^ P.card := by
        rw [Finset.card_univ, Fintype.card_fun, ZMod.card_units, Fintype.card_coe]

theorem supportWeight_nonneg (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    (S h : Finset (PrimeIdeal F)) : 0 ≤ Arith.supportWeight p S h := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  unfold Arith.supportWeight
  split_ifs
  · exact pow_nonneg (by linarith) _
  · exact le_refl 0

theorem sum_le_mul_sum_of_fibres {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → β)
    (hf : ∀ a ∈ s, f a ∈ t) (E : ℕ) (hE : ∀ b ∈ t, (s.filter fun a => f a = b).card ≤ E)
    (G : β → ℝ) (hG : ∀ b ∈ t, 0 ≤ G b) : ∑ a ∈ s, G (f a) ≤ E * ∑ b ∈ t, G b := by
  rw [← Finset.sum_fiberwise_of_maps_to hf, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], Finset.sum_const,
    nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hE b hb) (hG b hb)

def charShape {D : Datum} (χ : PChar D.p D.F D.L) : PrimeIdeal D.F →₀ ZMod D.p :=
  Finsupp.onFinset (supportFinset D χ)
    (fun q => if q ∈ supportFinset D χ then inertiaCoordinate χ q else 0)
    (fun q hq => by
      by_contra h
      exact hq (ite_eq_right h))

theorem charShape_apply {D : Datum} (χ : PChar D.p D.F D.L) (q : PrimeIdeal D.F) :
    charShape χ q = if q ∈ supportFinset D χ then inertiaCoordinate χ q else 0 :=
  Finsupp.onFinset_apply

theorem support_charShape {D : Datum} (hfib : Arith.CharacterFibres)
    (hbig : Arith.EnlargedSetSpec) (χ : PChar D.p D.F D.L) :
    (charShape χ).support = supportFinset D χ := by
  ext q
  rw [Finsupp.mem_support_iff, charShape_apply]
  constructor
  · intro h
    by_contra hq
    exact h (ite_eq_right hq)
  · intro hq
    rw [ite_eq_left hq]
    exact toAdd_selTau_ne_zero hfib hbig ((mem_supportFinset hfib hbig).1 hq)

theorem labelSet_congr {D : Datum} (d : LowDatum D) (H : ℝ) {P : Finset (PrimeIdeal D.F)}
    {γ γ' : PrimeIdeal D.F → ZMod D.p} (hγ : ∀ q ∈ P, γ q = γ' q)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) :
    labelSet d H P γ zS = labelSet d H P γ' zS := by
  have h : ∀ q : P, γ q.1 = γ' q.1 := fun q => hγ q.1 q.2
  simp only [labelSet, h]

theorem labelSet_ncard_charShape {D : Datum} (hfib : Arith.CharacterFibres)
    (hbig : Arith.EnlargedSetSpec) (d : LowDatum D) (H : ℝ) (χ : PChar D.p D.F D.L)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) :
    (labelSet d H (supportFinset D χ) (inertiaCoordinate χ) zS).ncard =
      (labelSet d H (charShape χ).support (charShape χ) zS).ncard := by
  rw [labelSet_congr d H (γ' := ⇑(charShape χ))
    (fun q hq => by rw [charShape_apply, ite_eq_left hq]) zS, support_charShape hfib hbig χ]

set_option linter.deprecated false in
theorem firstMoment_of_split (hwsc : Arith.WeightedSupportCounts)
    (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (hsec : Local.SectionFamiliesP) (htg : Local.TameGeneratorP) (hcount : Arith.CocycleCountP)
    (hmb : MatchingBoundP) (hoff : OffMatchingSumP) : FirstMomentP := by
  intro D d
  obtain ⟨Dstar, C₁, hC₁⟩ := hoff D d
  obtain ⟨C₂, hC₂⟩ := hmb D d Dstar
  obtain ⟨E, -, -, -, -, htame, -, -⟩ := hfib D.p D.F D.L (enlargedSet D) (hbig D).2.1
  have hfibre := (htame (zetaL D) (selTau D) (zetaL_spec D)
    (fun q hq _ => selTau_spec D q (notMem_S_of_enlarged hbig hq))).2
  obtain ⟨Cw, -, hCw, -⟩ := hwsc D.p D.F D.L (enlargedSet D) (hbig D).2.1
  set Zf := (extendedCocycles_finite d hcount hbig).toFinset
  set K := max C₂ 0
  refine ⟨(E : ℝ) * (K * (Zf.card : ℝ) * Cw + C₁), ?_⟩
  filter_upwards [hC₁, hC₂, eventually_ge_atTop (3 : ℝ)] with H hH₁ hH₂ hH3
  have hS := charSample_finite hfib hbig D H
  set cs := charSample D.p D.L (enlargedSet D) H
  set Slow := {χ | χ ∈ cs ∧ χ ∈ LowGood D H}
  have hlowf : Slow.Finite := hS.subset fun _ h => h.1
  have hYf := finite_lowShapes D H
  set Y := hYf.toFinset
  let Pl : Finset (PrimeIdeal D.F) → ℝ := fun P =>
    ∏ i : LargePosition H P, (kernelCard d i.1.1 : ℝ)
  let G : (PrimeIdeal D.F →₀ ZMod D.p) → ℝ := fun g =>
    ∑ zS ∈ Zf, ((labelSet d H g.support g zS).ncard : ℝ)
  have hG : ∀ g ∈ Y,
      G g ≤ ∑ zS ∈ Zf, (K + offMatching d H g.support g Dstar zS / Pl g.support) := by
    intro g hg
    have hg' := (Set.Finite.mem_toFinset _).1 hg
    refine Finset.sum_le_sum fun zS _ => ?_
    have hγ : ∀ q : g.support, g q.1 ≠ 0 := fun q => Finsupp.mem_support_iff.1 q.2
    exact labelSet_le_of_matching d ((hH₂ g.support g hγ hg'.2.2 zS).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _)))
  have hG0 : ∀ g, 0 ≤ G g := fun g => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hsupp : ∀ χ : PChar D.p D.F D.L,
      (↑(supportFinset D χ) : Set (PrimeIdeal D.F)) = supportSet D.p D.L (enlargedSet D) χ :=
    fun χ => Set.ext fun q => mem_supportFinset hfib hbig
  have hmaps : ∀ χ ∈ hlowf.toFinset, charShape χ ∈ Y := by
    intro χ hχ
    obtain ⟨⟨-, hnorm⟩, hlow⟩ := (Set.Finite.mem_toFinset _).1 hχ
    rw [Set.Finite.mem_toFinset]
    simp only [lowShapes, Set.mem_setOf_eq]
    rw [support_charShape hfib hbig χ]
    refine ⟨fun q hq => ?_, ?_, ?_⟩
    · have hq' := (mem_supportFinset hfib hbig).1 hq
      exact ⟨hq'.1, support_norm hfib hbig hq'⟩
    · have e : supportNorm D.p D.L (enlargedSet D) χ = Arith.setNorm (supportFinset D χ) := by
        unfold supportNorm Arith.setNorm
        rw [← hsupp χ, finprod_mem_coe_finset]
      rw [← e]
      exact hnorm
    · have h := lowRegular_of_lowGood hlow
      rw [hsupp χ]
      exact h
  have hfib' : ∀ g ∈ Y, (hlowf.toFinset.filter fun χ => charShape χ = g).card ≤ E := by
    intro g _
    have hsub : (↑(hlowf.toFinset.filter fun χ => charShape χ = g) :
        Set (PChar D.p D.F D.L)) ⊆
        {χ : PChar D.p D.F D.L | supportSet D.p D.L (enlargedSet D) χ = ↑g.support ∧
          ∀ q ∈ g.support, Multiplicative.toAdd (χ.1 (selTau D q)) = g q} := by
      intro χ hχ
      rw [Finset.coe_filter] at hχ
      obtain ⟨-, rfl⟩ := hχ
      refine ⟨by rw [support_charShape hfib hbig χ, hsupp χ], fun q hq => ?_⟩
      rw [support_charShape hfib hbig χ] at hq
      rw [charShape_apply, ite_eq_left hq]
      rfl
    have h := (Set.encard_le_encard hsub).trans (hfibre g.support g)
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  have hsum1 : ∑ᶠ χ ∈ Slow, (fullCount d H χ : ℝ) ≤ ∑ χ ∈ hlowf.toFinset, G (charShape χ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hlowf]
    refine Finset.sum_le_sum fun χ _ => ?_
    have h1 := fullCount_le_sum_labelSet hfib hbig hsec htg hcount d H χ
    calc (fullCount d H χ : ℝ) ≤ ∑ zS ∈ Zf,
          ((labelSet d H (supportFinset D χ) (inertiaCoordinate χ) zS).ncard : ℝ) := by
          exact_mod_cast h1
      _ = G (charShape χ) := Finset.sum_congr rfl fun zS _ => by
          rw [labelSet_ncard_charShape hfib hbig d H χ zS]
  have hsum2 := sum_le_mul_sum_of_fibres hlowf.toFinset Y charShape hmaps E hfib' G
    (fun g _ => hG0 g)
  have hcardY : (Y.card : ℝ) ≤ Cw * sc D H := by
    have h1 := Finset.card_eq_sum_card_image (fun g : PrimeIdeal D.F →₀ ZMod D.p => g.support) Y
    have h2 : ∀ P ∈ Y.image (fun g => g.support), ((Y.filter fun g => g.support = P).card : ℝ) ≤
        Arith.supportWeight D.p (enlargedSet D) P := by
      intro P hP
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hP
      have hall : ∀ q ∈ g.support, Arith.IsAllowed D.p (enlargedSet D) q :=
        ((Set.Finite.mem_toFinset _).1 hg).1
      rw [Arith.supportWeight, ite_eq_left hall]
      have h := card_filter_support_le Y g.support
      have hp1 : 1 ≤ D.p := (Fact.out : D.p.Prime).one_lt.le
      calc ((Y.filter fun g' => g'.support = g.support).card : ℝ) ≤
            (((D.p - 1) ^ g.support.card : ℕ) : ℝ) := by exact_mod_cast h
        _ = ((D.p : ℝ) - 1) ^ g.support.card := by
            rw [Nat.cast_pow, Nat.cast_sub hp1, Nat.cast_one]
    have h3 : Y.image (fun g => g.support) ⊆ (finite_setNorm_le (F := D.F) H).toFinset := by
      intro P hP
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hP
      rw [Set.Finite.mem_toFinset]
      exact ((Set.Finite.mem_toFinset _).1 hg).2.1
    have h4 := hCw H hH3
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_setNorm_le H)] at h4
    calc (Y.card : ℝ) = ∑ P ∈ Y.image (fun g => g.support),
          ((Y.filter fun g => g.support = P).card : ℝ) := by
          rw [h1, Nat.cast_sum]
      _ ≤ ∑ P ∈ Y.image (fun g => g.support), Arith.supportWeight D.p (enlargedSet D) P :=
          Finset.sum_le_sum h2
      _ ≤ ∑ P ∈ (finite_setNorm_le (F := D.F) H).toFinset,
            Arith.supportWeight D.p (enlargedSet D) P :=
          Finset.sum_le_sum_of_subset_of_nonneg h3 fun P _ _ => supportWeight_nonneg _ _ _
      _ ≤ _ := h4
  have hoffY : ∑ g ∈ Y, ∑ zS ∈ Zf, offMatching d H g.support g Dstar zS / Pl g.support ≤
      C₁ * sc D H := by
    have e : ∑ᶠ g ∈ lowShapes D H, ∑ᶠ zS ∈ {z | IsUnramifiedCocycle d z},
        offMatching d H g.support g Dstar zS /
          ∏ i : LargePosition H g.support, (kernelCard d i.1.1 : ℝ) =
        ∑ g ∈ Y, ∑ zS ∈ Zf, offMatching d H g.support g Dstar zS / Pl g.support := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hYf]
      refine Finset.sum_congr rfl fun g _ => ?_
      exact finsum_mem_eq_finite_toFinset_sum _ (extendedCocycles_finite d hcount hbig)
    rw [← e]
    exact hH₁
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hKZ : 0 ≤ K * (Zf.card : ℝ) := mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  calc ∑ᶠ χ ∈ Slow, (fullCount d H χ : ℝ) ≤ ∑ χ ∈ hlowf.toFinset, G (charShape χ) := hsum1
    _ ≤ E * ∑ g ∈ Y, G g := hsum2
    _ ≤ E * ∑ g ∈ Y, ∑ zS ∈ Zf, (K + offMatching d H g.support g Dstar zS / Pl g.support) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hG) hE0
    _ = E * ((Y.card : ℝ) * (K * Zf.card) +
          ∑ g ∈ Y, ∑ zS ∈ Zf, offMatching d H g.support g Dstar zS / Pl g.support) := by
        congr 1
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ E * (Cw * sc D H * (K * Zf.card) + C₁ * sc D H) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hcardY hKZ) hoffY) hE0
    _ = _ := by ring

end B0199.Moment.Main
