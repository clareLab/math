module

public import B0113.Addressing
public import B0113.Independence
public import B0113.Table
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace B0113

open Finset

def SignatureSeparation (h w t E : ℕ) (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2) : Prop :=
  ∀ (m0 : Fin h) (d : Fin h → ZMod 2), (∀ m : Fin h, m.val < m0.val → d m = 0) → d m0 ≠ 0 →
    2 ^ 16 * (univ.filter fun π : Fin h ⊕ Fin w => m0.val < level h t π ∧
      ∀ i, ∑ m : Fin h, (if m.val < level h t π then Λ (π, i) m * d m else 0) = 0).card ≤
    laterCount h t m0.val

theorem card_dot_eq_zero_mul_two {h : ℕ} (v : Fin h → ZMod 2) (m1 : Fin h) (hv : v m1 ≠ 0) :
    (univ.filter fun row : Fin h → ZMod 2 => ∑ m, row m * v m = 0).card * 2 = 2 ^ h := by
  have hv1 : v m1 = 1 := by
    revert hv
    generalize v m1 = a
    revert a
    decide
  let τ : (Fin h → ZMod 2) → (Fin h → ZMod 2) := fun row => row + Pi.single m1 1
  have hτ : ∀ row, ∑ m, τ row m * v m = ∑ m, row m * v m + 1 := by
    intro row
    simp only [τ, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single m1]
    · simp [hv1]
    · intro b _ hb
      simp [hb]
    · simp
  have hττ : ∀ row, τ (τ row) = row := by
    intro row
    funext m
    simp only [τ, Pi.add_apply]
    rw [add_assoc]
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [h2, add_zero]
  have hcard : (univ.filter fun row : Fin h → ZMod 2 => ∑ m, row m * v m = 0).card =
      (univ.filter fun row : Fin h → ZMod 2 => ¬ ∑ m, row m * v m = 0).card := by
    refine card_nbij' τ τ ?_ ?_ (fun a _ => hττ a) (fun a _ => hττ a)
    · intro row hrow
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hrow ⊢
      rw [hτ, hrow]
      decide
    · intro row hrow
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hrow ⊢
      rw [hτ]
      revert hrow
      generalize ∑ m, row m * v m = a
      revert a
      decide
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin h → ZMod 2)))
    (p := fun row => ∑ m, row m * v m = 0)
  rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at htot
  omega

section Count

variable {h w t E : ℕ}

def separationEvent (h w t E : ℕ) (d : Fin h → ZMod 2) (J : Finset (Fin h ⊕ Fin w)) :
    Finset ((Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2) :=
  univ.filter fun Λ => ∀ π ∈ J, ∀ i,
    ∑ m : Fin h, (if m.val < level h t π then Λ (π, i) m * d m else 0) = 0

theorem card_separationEvent (m0 : Fin h) (d : Fin h → ZMod 2) (hd : d m0 ≠ 0)
    (J : Finset (Fin h ⊕ Fin w)) (hJ : ∀ π ∈ J, m0.val < level h t π) :
    (separationEvent h w t E d J).card * 2 ^ (J.card * E) =
      Fintype.card ((Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2) := by
  set T : Finset ((Fin h ⊕ Fin w) × Fin E) := J ×ˢ univ with hT
  let φ : (Fin h ⊕ Fin w) × Fin E → (Fin h → ZMod 2) → ℝ := fun c row =>
    if ∑ m : Fin h, (if m.val < level h t c.1 then row m * d m else 0) = 0 then 1 else 0
  have hrow : ∀ c ∈ T, ∑ row, φ c row = 2 ^ h / 2 := by
    intro c hc
    have hc1 : c.1 ∈ J := (mem_product.mp hc).1
    set v : Fin h → ZMod 2 := fun m => if m.val < level h t c.1 then d m else 0 with hv
    have hvm : v m0 ≠ 0 := by
      simp only [hv, ite_eq_left (hJ c.1 hc1)]
      exact hd
    have key := card_dot_eq_zero_mul_two v m0 hvm
    have e : ∀ row : Fin h → ZMod 2, (∑ m : Fin h,
        (if m.val < level h t c.1 then row m * d m else 0)) = ∑ m, row m * v m := by
      intro row
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [hv]
      split_ifs <;> ring
    simp only [φ, e]
    rw [Finset.sum_boole]
    have : ((univ.filter fun row : Fin h → ZMod 2 => ∑ m, row m * v m = 0).card : ℝ) * 2 =
        2 ^ h := by exact_mod_cast key
    linarith
  have hsum : ((separationEvent h w t E d J).card : ℝ) =
      ∑ Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2, ∏ c ∈ T, φ c (Λ c) := by
    rw [separationEvent, card_filter]
    push_cast
    refine Finset.sum_congr rfl fun Λ _ => ?_
    rw [Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro hΛ c hc
      exact hΛ c.1 (mem_product.mp hc).1 c.2
    · intro hΛ π hπ i
      exact hΛ (π, i) (mem_product.mpr ⟨hπ, mem_univ i⟩)
  rw [sum_prod_coord T φ, Finset.prod_congr rfl hrow, Finset.prod_const] at hsum
  have hTc : T.card = J.card * E := by
    rw [hT, card_product, card_univ, Fintype.card_fin]
  have hTI : T.card ≤ Fintype.card ((Fin h ⊕ Fin w) × Fin E) := by
    rw [← card_univ]
    exact card_le_card (subset_univ _)
  have hX : Fintype.card (Fin h → ZMod 2) = 2 ^ h := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [hX] at hsum
  push_cast at hsum
  have hfin : ((Fintype.card ((Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2) : ℕ) : ℝ) =
      ((2 : ℝ) ^ h) ^ Fintype.card ((Fin h ⊕ Fin w) × Fin E) := by
    rw [Fintype.card_fun, hX]
    push_cast
    ring
  have hgoal : ((separationEvent h w t E d J).card : ℝ) * 2 ^ (J.card * E) =
      ((2 : ℝ) ^ h) ^ Fintype.card ((Fin h ⊕ Fin w) × Fin E) := by
    rw [hsum, ← hTc]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hTI
    rw [hk, Nat.add_sub_cancel_left, pow_add]
    have h2 : (2 : ℝ) ^ h / 2 * 2 = 2 ^ h := by ring
    calc (2 ^ h / 2 : ℝ) ^ T.card * (((2 : ℝ) ^ h) ^ k) * 2 ^ T.card
        = (2 ^ h / 2 * 2 : ℝ) ^ T.card * ((2 : ℝ) ^ h) ^ k := by rw [mul_pow]; ring
      _ = ((2 : ℝ) ^ h) ^ T.card * ((2 : ℝ) ^ h) ^ k := by rw [h2]
  rw [← hfin] at hgoal
  exact_mod_cast hgoal

def zeroPositions (h w t E : ℕ) (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2) (m0 : Fin h)
    (d : Fin h → ZMod 2) : Finset (Fin h ⊕ Fin w) :=
  univ.filter fun π => m0.val < level h t π ∧
    ∀ i, ∑ m : Fin h, (if m.val < level h t π then Λ (π, i) m * d m else 0) = 0

theorem card_bad_le (m0 : Fin h) (d : Fin h → ZMod 2) (hd : d m0 ≠ 0) :
    (univ.filter fun Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2 =>
        laterCount h t m0.val < 2 ^ 16 * (zeroPositions h w t E Λ m0 d).card).card *
      2 ^ ((laterCount h t m0.val / 2 ^ 16 + 1) * E) ≤
      (h + w) ^ (laterCount h t m0.val / 2 ^ 16 + 1) *
        Fintype.card ((Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2) := by
  set c := laterCount h t m0.val / 2 ^ 16 + 1 with hc
  set P : Finset (Fin h ⊕ Fin w) := univ.filter fun π => m0.val < level h t π with hP
  have hsub : (univ.filter fun Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2 =>
      laterCount h t m0.val < 2 ^ 16 * (zeroPositions h w t E Λ m0 d).card) ⊆
      (P.powersetCard c).biUnion fun J => separationEvent h w t E d J := by
    intro Λ hΛ
    simp only [mem_filter, mem_univ, true_and] at hΛ
    have hcz : c ≤ (zeroPositions h w t E Λ m0 d).card := by
      rw [hc, Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul (by positivity)]
      linarith
    obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq hcz
    rw [mem_biUnion]
    refine ⟨J, mem_powersetCard.mpr ⟨fun π hπ => ?_, hJc⟩, ?_⟩
    · have := hJ hπ
      simp only [zeroPositions, mem_filter, mem_univ, true_and] at this
      simp only [hP, mem_filter, mem_univ, true_and]
      exact this.1
    · simp only [separationEvent, mem_filter, mem_univ, true_and]
      intro π hπ
      have := hJ hπ
      simp only [zeroPositions, mem_filter, mem_univ, true_and] at this
      exact this.2
  have hev : ∀ J ∈ P.powersetCard c, (separationEvent h w t E d J).card * 2 ^ (c * E) =
      Fintype.card ((Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2) := by
    intro J hJ
    have hJ' := mem_powersetCard.mp hJ
    rw [← hJ'.2]
    refine card_separationEvent m0 d hd J fun π hπ => ?_
    have := hJ'.1 hπ
    simp only [hP, mem_filter, mem_univ, true_and] at this
    exact this
  have hPc : (P.powersetCard c).card ≤ (h + w) ^ c := by
    rw [card_powersetCard]
    refine (choose_le_pow' _ _).trans (Nat.pow_le_pow_left ?_ c)
    calc P.card ≤ (univ : Finset (Fin h ⊕ Fin w)).card := card_le_card (subset_univ _)
      _ = h + w := by rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  calc _ ≤ ((P.powersetCard c).biUnion fun J => separationEvent h w t E d J).card *
        2 ^ (c * E) := Nat.mul_le_mul_right _ (card_le_card hsub)
    _ ≤ (∑ J ∈ P.powersetCard c, (separationEvent h w t E d J).card) * 2 ^ (c * E) :=
        Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ J ∈ P.powersetCard c, Fintype.card ((Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl hev
    _ = (P.powersetCard c).card * Fintype.card ((Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (h + w) ^ c * Fintype.card ((Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2) :=
        Nat.mul_le_mul_right _ hPc

theorem card_lowZero_le (m0 : Fin h) :
    (univ.filter fun d : Fin h → ZMod 2 => ∀ m : Fin h, m.val < m0.val → d m = 0).card ≤
      2 ^ (h - m0.val) := by
  calc _ ≤ (univ : Finset ({m : Fin h // m0.val ≤ m.val} → ZMod 2)).card := by
        refine card_le_card_of_injOn (fun d m => d m.1) (fun _ _ => by simp) ?_
        intro d1 hd1 d2 hd2 he
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hd1 hd2
        funext m
        by_cases hm : m.val < m0.val
        · rw [hd1 m hm, hd2 m hm]
        · exact congrFun he ⟨m, not_lt.mp hm⟩
    _ = 2 ^ (h - m0.val) := by
        rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_subtype, card_filter_le_val]
        have := m0.isLt
        congr 1
        omega

theorem bad_mul_le (ht : 1 ≤ t) (hq : h + w ≤ 2 ^ t) (hE : 2 ^ 26 * t ≤ E) (m0 : Fin h)
    (d : Fin h → ZMod 2) (hd : d m0 ≠ 0) :
    (univ.filter fun Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2 =>
        laterCount h t m0.val < 2 ^ 16 * (zeroPositions h w t E Λ m0 d).card).card *
      (2 ^ (h - m0.val) * (2 * h)) ≤
      Fintype.card ((Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2) := by
  set a := laterCount h t m0.val with ha
  set c := a / 2 ^ 16 + 1 with hc
  have key := card_bad_le (w := w) (t := t) (E := E) m0 d hd
  rw [← ha, ← hc] at key
  have hpos : 0 < (h + w) ^ c := pow_pos (by have := m0.isLt; omega) _
  have hac : a < 2 ^ 16 * c := by
    rw [hc, mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hla := le_laterCount (h := h) (t := t) (by omega) m0.val
  rw [← ha] at hla
  have hc1 : 1 ≤ c := by omega
  have htc1 : c ≤ t * c := Nat.le_mul_of_pos_left c (by omega)
  have htc2 : t ≤ t * c := Nat.le_mul_of_pos_right t (by omega)
  have hexp : h - m0.val + (t + 1) + t * c ≤ c * E := by
    have : 2 ^ 26 * (t * c) ≤ c * E := by
      calc 2 ^ 26 * (t * c) = c * (2 ^ 26 * t) := by ring
        _ ≤ c * E := Nat.mul_le_mul_left c hE
    have h16 : 2 ^ 16 * c ≤ 2 ^ 16 * (t * c) := Nat.mul_le_mul_left _ htc1
    omega
  have hnum : 2 ^ (h - m0.val) * (2 * h) * (h + w) ^ c ≤ 2 ^ (c * E) := by
    have h1 : 2 * h ≤ 2 ^ (t + 1) := by
      rw [pow_succ]
      omega
    have h2 : (h + w) ^ c ≤ 2 ^ (t * c) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hq c
    calc 2 ^ (h - m0.val) * (2 * h) * (h + w) ^ c
        ≤ 2 ^ (h - m0.val) * 2 ^ (t + 1) * 2 ^ (t * c) := by gcongr
      _ = 2 ^ (h - m0.val + (t + 1) + t * c) := by ring
      _ ≤ 2 ^ (c * E) := Nat.pow_le_pow_right (by norm_num) hexp
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc _ * (2 ^ (h - m0.val) * (2 * h)) * (h + w) ^ c
      = _ * (2 ^ (h - m0.val) * (2 * h) * (h + w) ^ c) := by ring
    _ ≤ _ * 2 ^ (c * E) := Nat.mul_le_mul_left _ hnum
    _ ≤ (h + w) ^ c * Fintype.card ((Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2) := key
    _ = Fintype.card ((Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2) * (h + w) ^ c := mul_comm _ _

theorem exists_signatureSeparation (ht : 1 ≤ t) (hq : h + w ≤ 2 ^ t) (hE : 2 ^ 26 * t ≤ E) :
    ∃ Λ, SignatureSeparation h w t E Λ := by
  set Tot := Fintype.card ((Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2) with hTot
  let D : Fin h → Finset (Fin h → ZMod 2) := fun m0 =>
    univ.filter fun d => (∀ m : Fin h, m.val < m0.val → d m = 0) ∧ d m0 ≠ 0
  let Bad : Fin h → (Fin h → ZMod 2) → Finset ((Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2) :=
    fun m0 d => univ.filter fun Λ =>
      laterCount h t m0.val < 2 ^ 16 * (zeroPositions h w t E Λ m0 d).card
  have hTpos : 0 < Tot := Fintype.card_pos
  have hm0 : ∀ m0 : Fin h, (∑ d ∈ D m0, (Bad m0 d).card) * (2 * h) ≤ Tot := by
    intro m0
    have hD : (D m0).card ≤ 2 ^ (h - m0.val) := by
      refine le_trans (card_le_card ?_) (card_lowZero_le m0)
      intro d hd
      simp only [D, mem_filter, mem_univ, true_and] at hd ⊢
      exact hd.1
    have hpow : 0 < 2 ^ (h - m0.val) := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpow
    calc 2 ^ (h - m0.val) * ((∑ d ∈ D m0, (Bad m0 d).card) * (2 * h))
        = ∑ d ∈ D m0, (Bad m0 d).card * (2 ^ (h - m0.val) * (2 * h)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ ∑ _d ∈ D m0, Tot := by
          refine Finset.sum_le_sum fun d hd => ?_
          simp only [D, mem_filter, mem_univ, true_and] at hd
          exact bad_mul_le ht hq hE m0 d hd.2
      _ = (D m0).card * Tot := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ (h - m0.val) * Tot := Nat.mul_le_mul_right _ hD
  have htotal : (∑ m0 : Fin h, ∑ d ∈ D m0, (Bad m0 d).card) * (2 * h) ≤ h * Tot := by
    calc (∑ m0 : Fin h, ∑ d ∈ D m0, (Bad m0 d).card) * (2 * h)
        = ∑ m0 : Fin h, (∑ d ∈ D m0, (Bad m0 d).card) * (2 * h) := Finset.sum_mul _ _ _
      _ ≤ ∑ _m0 : Fin h, Tot := Finset.sum_le_sum fun m0 _ => hm0 m0
      _ = h * Tot := by rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hlt : (∑ m0 : Fin h, ∑ d ∈ D m0, (Bad m0 d).card) < Tot := by
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · subst h0
      simp only [univ_eq_empty, sum_empty]
      exact hTpos
    · have : (∑ m0 : Fin h, ∑ d ∈ D m0, (Bad m0 d).card) * 2 * h ≤ Tot * h := by
        rw [mul_assoc, mul_comm Tot]
        exact htotal
      have h2 := Nat.le_of_mul_le_mul_right this hpos
      omega
  have hU : (univ.biUnion fun m0 => (D m0).biUnion fun d => Bad m0 d).card < Tot := by
    refine lt_of_le_of_lt (card_biUnion_le.trans (Finset.sum_le_sum fun m0 _ => card_biUnion_le))
      hlt
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ ∉ univ.biUnion fun m0 => (D m0).biUnion fun d => Bad m0 d := by
    by_contra hc
    push Not at hc
    have : (univ : Finset ((Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)).card ≤
        (univ.biUnion fun m0 => (D m0).biUnion fun d => Bad m0 d).card :=
      card_le_card fun Λ _ => hc Λ
    rw [card_univ] at this
    omega
  refine ⟨Λ, fun m0 d hd0 hd => ?_⟩
  have hnot : Λ ∉ Bad m0 d := by
    intro hb
    apply hΛ
    rw [mem_biUnion]
    refine ⟨m0, mem_univ _, ?_⟩
    rw [mem_biUnion]
    refine ⟨d, ?_, hb⟩
    simp only [D, mem_filter, mem_univ, true_and]
    exact ⟨hd0, hd⟩
  simp only [Bad, mem_filter, mem_univ, true_and, not_lt] at hnot
  exact hnot

end Count

section AddressCollision

variable {h w t B E : ℕ}

noncomputable def addressCollisions (t B : ℕ) (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (σg : Fin h × Word (Fin h) → Word (Fin E)) (σv : Fin w × Word (Fin h) → Word (Fin E))
    (x y : Word (Fin h)) : Finset (Fin h ⊕ Fin w) :=
  univ.filter fun π => firstDiff x y < level h t π ∧
    (address t B Λ σg σv π x : Address B E) = address t B Λ σg σv π y

theorem addressCollisions_le {Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2}
    (hΛ : SignatureSeparation h w t E Λ) (σg : Fin h × Word (Fin h) → Word (Fin E))
    (σv : Fin w × Word (Fin h) → Word (Fin E)) {x y : Word (Fin h)} (hxy : x ≠ y) :
    2 ^ 16 * (addressCollisions t B Λ σg σv x y).card ≤ laterCount h t (firstDiff x y) := by
  obtain ⟨m0, hm0, hne⟩ := firstDiff_spec hxy
  let d : Fin h → ZMod 2 := fun m => bitValue (x m) - bitValue (y m)
  have hd0 : ∀ m : Fin h, m.val < m0.val → d m = 0 := by
    intro m hm
    simp only [d, eq_of_lt_firstDiff (x := x) (y := y) (m := m) (by omega), sub_self]
  have hd : d m0 ≠ 0 := bitValue_sub_ne hne
  have key := hΛ m0 d hd0 hd
  rw [hm0] at key
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) key
  intro π hπ
  simp only [addressCollisions, mem_filter, mem_univ, true_and] at hπ ⊢
  refine ⟨by omega, fun i => ?_⟩
  exact signature_sub (signature_eq_address Λ σg σv π hπ.2) i

end AddressCollision

end B0113
