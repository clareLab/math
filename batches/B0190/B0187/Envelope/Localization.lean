module

public import B0187.Envelope.Generators
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

namespace B0187

noncomputable section

open Finsupp MulOpposite

universe u v

variable {A : Type u} [Ring A]

def translate (y : ℤ) : (ℤ →₀ A) →ₗ[Aᵐᵒᵖ] (ℤ →₀ A) := lmapDomain A Aᵐᵒᵖ (· + y)

theorem translate_single (y d : ℤ) (a : A) : translate y (single d a) = single (d + y) a := by
  simp [translate]

theorem translate_translate (y d : ℤ) (h : ℤ →₀ A) :
    translate y (translate d h) = translate (d + y) h := by
  simp only [translate, lmapDomain_apply, ← mapDomain_comp]
  congr 1
  funext z
  simp [add_assoc]

theorem translate_apply (y : ℤ) (g : ℤ →₀ A) (z : ℤ) : translate y g z = g (z - y) := by
  have h : z = (z - y) + y := by ring
  rw [translate, lmapDomain_apply, h, mapDomain_apply_of_injective (add_left_injective y),
    add_sub_cancel_right]

theorem Operator.apply_apply (F : Operator A) (v : ℤ →₀ A) (z : ℤ) :
    F v z = v.sum fun w a => F (single w 1) z * a := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, Finsupp.add_apply, hv, hw, sum_add_index' (fun _ => by simp)
      fun _ _ _ => by rw [mul_add]]
  | single w a =>
    rw [sum_single_index (by simp), F.apply_single, Finsupp.smul_apply, op_smul_eq_mul]

theorem diagonal_apply (c : ℤ → A) (v : ℤ →₀ A) (z : ℤ) : diagonal c v z = c z * v z := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hv, hw, mul_add]
  | single w a =>
    rw [diagonal_single, single_apply, single_apply]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]

theorem translation_apply (n : ℤ) (v : ℤ →₀ A) (z : ℤ) : translation n v z = v (z - n) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hv, hw]
  | single w a =>
    rw [translation_single, single_apply, single_apply]
    exact if_congr ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩ rfl rfl

def IsLocallyConstant (F : Operator A) : Prop :=
  ∀ x : ℤ, ∃ (m : ℕ) (g : ℤ →₀ A), ∀ y, (2 : ℤ) ^ m ∣ y - x → F (single y 1) = translate y g

theorem IsLocallyConstant.add {F G : Operator A} (hF : IsLocallyConstant F)
    (hG : IsLocallyConstant G) : IsLocallyConstant (F + G) := by
  intro x
  obtain ⟨m, g, hg⟩ := hF x
  obtain ⟨m', g', hg'⟩ := hG x
  refine ⟨max m m', g + g', fun y hy => ?_⟩
  rw [LinearMap.add_apply, hg y ((pow_dvd_pow 2 (le_max_left _ _)).trans hy),
    hg' y ((pow_dvd_pow 2 (le_max_right _ _)).trans hy), map_add]

theorem IsLocallyConstant.neg {F : Operator A} (hF : IsLocallyConstant F) :
    IsLocallyConstant (-F) := by
  intro x
  obtain ⟨m, g, hg⟩ := hF x
  exact ⟨m, -g, fun y hy => by rw [LinearMap.neg_apply, hg y hy, map_neg]⟩

theorem IsLocallyConstant.mul {F G : Operator A} (hF : IsLocallyConstant F)
    (hG : IsLocallyConstant G) : IsLocallyConstant (F * G) := by
  intro x
  obtain ⟨m, g, hg⟩ := hG x
  choose mF gF hgF using hF
  refine ⟨max m (g.support.sup fun d => mF (x + d)),
    ∑ d ∈ g.support, op (g d) • translate d (gF (x + d)), fun y hy => ?_⟩
  rw [mul_apply_eq_comp, hg y ((pow_dvd_pow 2 (le_max_left _ _)).trans hy)]
  conv_lhs => rw [← g.sum_single]
  rw [Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdiv : (2 : ℤ) ^ mF (x + d) ∣ d + y - (x + d) := by
    rw [show d + y - (x + d) = y - x by ring]
    exact (pow_dvd_pow 2 ((Finset.le_sup (f := fun d => mF (x + d)) hd).trans
      (le_max_right _ _))).trans hy
  rw [translate_single, F.apply_single, hgF (x + d) (d + y) hdiv, map_smul, translate_translate]

theorem isLocallyConstant_weightedShift (d : ℤ → ℤ) (c : ℤ → A)
    (h : ∀ x, ∃ m : ℕ, ∀ y, (2 : ℤ) ^ m ∣ y - x → d y = d x ∧ c y = c x) :
    IsLocallyConstant (weightedShift d c) := by
  intro x
  obtain ⟨m, hm⟩ := h x
  refine ⟨m, single (d x) (c x), fun y hy => ?_⟩
  rw [weightedShift_single, translate_single, (hm y hy).1, (hm y hy).2, mul_one, add_comm]

theorem isLocallyConstant_translation (n : ℤ) : IsLocallyConstant (translation n : Operator A) :=
  isLocallyConstant_weightedShift _ _ fun _ => ⟨0, fun _ _ => ⟨rfl, rfl⟩⟩

theorem isLocallyConstant_scalar (a : A) : IsLocallyConstant (scalar a) :=
  isLocallyConstant_weightedShift _ _ fun _ => ⟨0, fun _ _ => ⟨rfl, rfl⟩⟩

theorem isLocallyConstant_parityProjection :
    IsLocallyConstant (parityProjection : Operator A) :=
  isLocallyConstant_weightedShift _ _ fun x => ⟨twoAdicValuation x + 1, fun y hy => by
    simp only [twoAdicValuation_eq_of_dvd hy, Pi.zero_apply, and_self]⟩

theorem isLocallyConstant_dyadicShift (β : ℕ → A) : IsLocallyConstant (dyadicShift β) :=
  isLocallyConstant_weightedShift _ _ fun x => ⟨twoAdicValuation x + 2, fun y hy => by
    have hv : twoAdicValuation y = twoAdicValuation x :=
      twoAdicValuation_eq_of_dvd ((pow_dvd_pow 2 (Nat.le_succ _)).trans hy)
    simp only [hv, isShiftClass_iff_of_dvd hy, and_self]⟩

def locallyConstantSubring : Subring (Operator A) where
  carrier := {F | IsLocallyConstant F}
  zero_mem' x := ⟨0, 0, fun y _ => by simp⟩
  one_mem' x := ⟨0, single 0 1, fun y _ => by rw [one_apply_eq_self, translate_single, zero_add]⟩
  add_mem' hF hG := hF.add hG
  neg_mem' hF := hF.neg
  mul_mem' hF hG := hF.mul hG

theorem envelopeGenerators_subset (β : ℕ → A) :
    envelopeGenerators β ⊆ (locallyConstantSubring : Subring (Operator A)) := by
  intro F hF
  simp only [envelopeGenerators, Set.mem_insert_iff, Set.mem_singleton_iff] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact isLocallyConstant_translation 1
  · exact isLocallyConstant_translation (-1)
  · exact isLocallyConstant_parityProjection
  · exact isLocallyConstant_dyadicShift β

theorem envelopeSubring_le_locallyConstant (β : ℕ → A) :
    envelopeSubring β ≤ locallyConstantSubring :=
  Subring.closure_le.2 (envelopeGenerators_subset β)

theorem envelopeSubalgebra_le_locallyConstant (k : Type v) [CommRing k] [Algebra k A]
    (β : ℕ → A) : (envelopeSubalgebra k β).toSubring ≤ locallyConstantSubring := by
  rw [envelopeSubalgebra, Algebra.adjoin_eq_ring_closure]
  refine Subring.closure_le.2 (Set.union_subset ?_ (envelopeGenerators_subset β))
  rintro _ ⟨c, rfl⟩
  rw [algebraMap_operator]
  exact isLocallyConstant_scalar _

theorem lt_two_pow_self' (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem scalar_mul_residueProjection_sum (b : A) (m : ℕ) (x : ℤ) :
    ∑ t ∈ Finset.range (2 ^ m), translation (t : ℤ) * (scalar b * residueProjection m x) *
      translation (-(t : ℤ)) = scalar b := by
  simp only [← mul_assoc, translation_mul_scalar]
  simp only [mul_assoc, ← Finset.mul_sum]
  simp only [← mul_assoc]
  rw [residueProjection, diagonal_residue_sum, mul_one]

theorem localization_identity {F : Operator A} {x : ℤ} {m M : ℕ} {g : ℤ →₀ A} {d : ℤ}
    (hg : ∀ y, (2 : ℤ) ^ m ∣ y - x → F (single y 1) = translate y g) (hmM : m ≤ M)
    (hsep : ∀ d' ∈ g.support, (2 : ℤ) ^ M ∣ d' - d → d' = d) :
    translation (-d) * residueProjection M (x + d) * F * residueProjection M x =
      scalar (g d) * residueProjection M x := by
  refine Operator.ext_single fun y => Finsupp.ext fun z => ?_
  simp only [mul_apply_eq_comp, translation_apply, residueProjection, diagonal_apply,
    diagonal_single, scalar_single, mul_one]
  by_cases hy : (2 : ℤ) ^ M ∣ y - x
  · rw [ite_eq_left hy, hg y ((pow_dvd_pow 2 hmM).trans hy), translate_apply, single_apply]
    by_cases hz : y = z
    · subst hz
      rw [ite_eq_left (by rw [show y - -d - (x + d) = y - x by ring]; exact hy),
        ite_eq_left rfl, one_mul, show y - -d - y = d by ring, mul_one]
    · rw [ite_eq_right hz]
      split_ifs with hz'
      · rw [one_mul]
        by_contra hne
        have hmem : z - -d - y ∈ g.support := Finsupp.mem_support_iff.2 hne
        have h₁ := hsep _ hmem (by
          have := dvd_sub hz' hy
          rw [show z - -d - (x + d) - (y - x) = z - -d - y - d by ring] at this
          exact this)
        exact hz (by linarith)
      · rw [zero_mul]
  · simp [ite_eq_right hy]

theorem exists_scalar_eq_sum (S : Subring (Operator A)) (h₁ : translation 1 ∈ S)
    (h₂ : translation (-1) ∈ S) (hE : parityProjection ∈ S)
    (hLC : S ≤ locallyConstantSubring) {F : Operator A} (hF : F ∈ S) (hF0 : F ≠ 0) :
    ∃ c : A, c ≠ 0 ∧ ∃ (n : ℕ) (L R : ℕ → Operator A), (∀ t, L t ∈ S) ∧ (∀ t, R t ∈ S) ∧
      scalar c = ∑ t ∈ Finset.range n, L t * F * R t := by
  obtain ⟨x, hx⟩ : ∃ x, F (single x 1) ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (Operator.eq_zero_of_single h)
  have hFl : IsLocallyConstant F := hLC hF
  obtain ⟨m, g, hg⟩ := hFl x
  obtain ⟨d, hd⟩ : ∃ d, g d ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    rw [hg x (by simp), show g = 0 from Finsupp.ext h, map_zero]
  set N := ∑ d' ∈ g.support, (d' - d).natAbs
  have hsep : ∀ d' ∈ g.support, (2 : ℤ) ^ (m + N) ∣ d' - d → d' = d := by
    intro d' hd' hdiv
    have hle : (d' - d).natAbs ≤ N :=
      Finset.single_le_sum (f := fun d' => (d' - d).natAbs) (fun _ _ => Nat.zero_le _) hd'
    have hlt : (d' - d).natAbs < 2 ^ (m + N) := lt_of_le_of_lt hle
      ((lt_two_pow_self' N).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)))
    have h0 := Int.eq_zero_of_abs_lt_dvd hdiv (by rw [Int.abs_eq_natAbs]; exact_mod_cast hlt)
    linarith
  have hloc := localization_identity hg (Nat.le_add_right m N) hsep
  refine ⟨g d, hd, 2 ^ (m + N),
    fun t => translation (t : ℤ) * translation (-d) * residueProjection (m + N) (x + d),
    fun t => residueProjection (m + N) x * translation (-(t : ℤ)), fun t => ?_, fun t => ?_, ?_⟩
  · exact S.mul_mem (S.mul_mem (translation_mem S h₁ h₂ _) (translation_mem S h₁ h₂ _))
      (residueProjection_mem S h₁ h₂ hE _ _)
  · exact S.mul_mem (residueProjection_mem S h₁ h₂ hE _ _) (translation_mem S h₁ h₂ _)
  · rw [← scalar_mul_residueProjection_sum (g d) (m + N) x, ← hloc]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [mul_assoc]

theorem isSimpleRing_subring (S : Subring (Operator A)) (h₁ : translation 1 ∈ S)
    (h₂ : translation (-1) ∈ S) (hE : parityProjection ∈ S)
    (hsc : ∀ a, scalar a ∈ S) (hLC : S ≤ locallyConstantSubring) [IsSimpleRing A] :
    IsSimpleRing S := by
  have : Nontrivial S := ⟨⟨0, 1, fun h => by
    have h' := congrArg (fun F : S => (F : Operator A) (single 0 1) 0) h
    simp [one_apply_eq_self] at h'⟩⟩
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : ∀ F ∈ I, F = 0
  · exact Or.inl (le_bot_iff.1 fun F hF => (TwoSidedIdeal.mem_bot _).2 (hI F hF))
  · right
    push Not at hI
    obtain ⟨⟨F, hFS⟩, hFI, hF0⟩ := hI
    have hF0' : F ≠ 0 := fun h => hF0 (Subtype.ext h)
    obtain ⟨c, hc, n, L, R, hL, hR, hsum⟩ := exists_scalar_eq_sum S h₁ h₂ hE hLC hFS hF0'
    set φ : A →+* S := (scalar : A →+* Operator A).codRestrict S hsc
    have hcJ : c ∈ TwoSidedIdeal.comap φ I := by
      rw [TwoSidedIdeal.mem_comap]
      have hφ : φ c = ∑ t ∈ Finset.range n,
          (⟨L t, hL t⟩ : S) * ⟨F, hFS⟩ * ⟨R t, hR t⟩ := Subtype.ext (by simp [φ, hsum])
      rw [hφ]
      exact sum_mem fun t _ => I.mul_mem_right _ _ (I.mul_mem_left _ _ hFI)
    have h1 := IsSimpleRing.one_mem_of_ne_zero_mem _ hc hcJ
    rw [TwoSidedIdeal.mem_comap, map_one] at h1
    exact (TwoSidedIdeal.one_mem_iff I).1 h1

def coefficientIdeal (S : Subring (Operator A)) (I : TwoSidedIdeal A) : TwoSidedIdeal S :=
  TwoSidedIdeal.mk' {F | ∀ y z, (F : Operator A) (single y 1) z ∈ I}
    (fun y z => by simp [zero_mem I])
    (fun {F G} hF hG y z => by
      rw [Subring.coe_add, LinearMap.add_apply, Finsupp.add_apply]
      exact add_mem (hF y z) (hG y z))
    (fun {F} hF y z => by
      rw [Subring.coe_neg, LinearMap.neg_apply, Finsupp.neg_apply]
      exact neg_mem (hF y z))
    (fun {F G} hG y z => by
      rw [Subring.coe_mul, mul_apply_eq_comp, Operator.apply_apply]
      exact sum_mem fun w _ => I.mul_mem_left _ _ (hG y w))
    (fun {F G} hF y z => by
      rw [Subring.coe_mul, mul_apply_eq_comp, Operator.apply_apply]
      exact sum_mem fun w _ => I.mul_mem_right _ _ (hF w z))

theorem mem_coefficientIdeal (S : Subring (Operator A)) (I : TwoSidedIdeal A) (F : S) :
    F ∈ coefficientIdeal S I ↔ ∀ y z, (F : Operator A) (single y 1) z ∈ I :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ F

theorem isSimpleRing_of_isSimpleRing_subring (S : Subring (Operator A))
    (hsc : ∀ a, scalar a ∈ S) [IsSimpleRing S] : IsSimpleRing A := by
  have hA : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : Subsingleton S :=
      ⟨fun a b => Subtype.ext (Operator.ext_single fun y => Subsingleton.elim _ _)⟩
    exact not_subsingleton S this
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_contra hI
  push Not at hI
  obtain ⟨hIb, hIt⟩ := hI
  rcases IsSimpleOrder.eq_bot_or_eq_top (coefficientIdeal S I) with h | h
  · obtain ⟨i, hi, hi0⟩ : ∃ i ∈ I, i ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hIb (le_bot_iff.1 fun i hi => (TwoSidedIdeal.mem_bot _).2 (h' i hi))
    have hmem : (⟨scalar i, hsc i⟩ : S) ∈ coefficientIdeal S I := by
      rw [mem_coefficientIdeal]
      intro y z
      simp only [scalar_single, mul_one, single_apply]
      split_ifs
      · exact hi
      · exact zero_mem I
    rw [h, TwoSidedIdeal.mem_bot] at hmem
    exact hi0 (scalar_injective (by simpa using congrArg Subtype.val hmem))
  · have h1 := (mem_coefficientIdeal S I 1).1 ((TwoSidedIdeal.one_mem_iff _).2 h) 0 0
    simp only [Subring.coe_one, one_apply_eq_self, single_eq_same] at h1
    exact hIt ((TwoSidedIdeal.one_mem_iff I).1 h1)

theorem scalar_commute_generator (β : ℕ → A) {a : A} (ha : a ∈ Set.center A) :
    ∀ G ∈ envelopeGenerators β ∪ Set.range (scalar : A → Operator A),
      G * scalar a = scalar a * G := by
  rw [Semigroup.mem_center_iff] at ha
  intro G hG
  simp only [envelopeGenerators, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range] at hG
  rcases hG with (rfl | rfl | rfl | rfl) | ⟨b, rfl⟩
  · exact translation_mul_scalar 1 a
  · exact translation_mul_scalar (-1) a
  · refine diagonal_mul_scalar _ a fun y => ?_
    split_ifs <;> simp
  · refine Operator.ext_single fun y => ?_
    simp only [dyadicShift, mul_apply_eq_comp, scalar_single, weightedShift_single, mul_one]
    split_ifs
    · rw [ha]
    · rw [zero_mul, mul_zero]
  · rw [← map_mul, ← map_mul, ha]

theorem mem_center_subring_iff (β : ℕ → A) (S : Subring (Operator A)) (h₁ : translation 1 ∈ S)
    (h₂ : translation (-1) ∈ S) (hE : parityProjection ∈ S) (hsc : ∀ a, scalar a ∈ S)
    (hS : S ≤ Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A)))
    (F : S) :
    F ∈ Set.center S ↔ ∃ a ∈ Set.center A, (scalar : A →+* Operator A).codRestrict S hsc a = F := by
  constructor
  · intro hF
    rw [Semigroup.mem_center_iff] at hF
    have hcomm : ∀ G ∈ S, G * (F : Operator A) = F * G :=
      fun G hG => congrArg Subtype.val (hF ⟨G, hG⟩)
    have hcol : ∀ y, (F : Operator A) (single y 1) =
        single y ((F : Operator A) (single y 1) y) := by
      intro y
      ext z
      rw [single_apply]
      split_ifs with h
      · rw [h]
      · have hM : ¬ (2 : ℤ) ^ (z - y).natAbs ∣ z - y := fun hdiv => h (by
          have := Int.eq_zero_of_abs_lt_dvd hdiv (by
            rw [Int.abs_eq_natAbs]
            exact_mod_cast lt_two_pow_self' _)
          linarith)
        have := congrArg (fun G : Operator A => G (single y 1) z)
          (hcomm _ (residueProjection_mem S h₁ h₂ hE (z - y).natAbs y))
        simp only [mul_apply_eq_comp, residueProjection, diagonal_apply, diagonal_single,
          sub_self, dvd_zero, ite_true, one_mul, ite_eq_right hM, zero_mul] at this
        exact this.symm
    set a : ℤ → A := fun y => (F : Operator A) (single y 1) y
    have hstep : ∀ y, a (y + 1) = a y := by
      intro y
      have := congrArg (fun G : Operator A => G (single y 1) (y + 1))
        (hcomm _ h₁)
      simp only [mul_apply_eq_comp, translation_single] at this
      rw [hcol y, translation_single, single_eq_same] at this
      exact this.symm
    have hconst : ∀ y, a y = a 0 := by
      intro y
      induction y using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [hstep, ih]
      | pred n ih => rw [← ih, ← hstep, sub_add_cancel]
    have hFeq : (F : Operator A) = scalar (a 0) := Operator.ext_single fun y => by
      rw [hcol y, scalar_single, mul_one]
      exact congrArg _ (hconst y)
    refine ⟨a 0, Semigroup.mem_center_iff.2 fun b => ?_, Subtype.ext ?_⟩
    · apply scalar_injective (A := A)
      rw [map_mul, map_mul, ← hFeq]
      exact hcomm _ (hsc b)
    · simp [hFeq]
  · rintro ⟨a, ha, rfl⟩
    rw [Semigroup.mem_center_iff]
    intro G
    apply Subtype.ext
    have hle : Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A)) ≤
        Subring.centralizer {scalar a} := Subring.closure_le.2 fun G hG =>
      Subring.mem_centralizer_iff.2 fun g hg => by
        rw [Set.mem_singleton_iff.1 hg]
        exact (scalar_commute_generator β ha G hG).symm
    have hG := Subring.mem_centralizer_iff.1 (hle (hS G.2)) (scalar a) rfl
    simpa using hG.symm

end

end B0187
