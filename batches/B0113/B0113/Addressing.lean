module

public import B0113.Transcript
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace B0113

open Finset

abbrev Address (B E : ℕ) := Word (Fin B) × (Fin E → ZMod 2) × Word (Fin E)

instance instDecidableEqAddress (B E : ℕ) : DecidableEq (Address B E) := inferInstance

def batchStart (t m : ℕ) : ℕ := t * (m / t)

theorem batchStart_le (t m : ℕ) : batchStart t m ≤ m := Nat.mul_div_le m t

theorem lt_batchStart_add {t : ℕ} (ht : 0 < t) (m : ℕ) : m < batchStart t m + t := by
  have h1 := Nat.div_add_mod m t
  have h2 := Nat.mod_lt m ht
  unfold batchStart
  generalize t * (m / t) = c at *
  omega

theorem batchStart_mono (t : ℕ) {m m' : ℕ} (hm : m ≤ m') : batchStart t m ≤ batchStart t m' :=
  Nat.mul_le_mul_left _ (Nat.div_le_div_right hm)

def level (h t : ℕ) {w : ℕ} : Fin h ⊕ Fin w → ℕ
  | .inl ν => batchStart t ν.val
  | .inr _ => h

theorem level_le {h t w : ℕ} (π : Fin h ⊕ Fin w) : level h t π ≤ h := by
  rcases π with ν | j
  · exact (batchStart_le t ν.val).trans ν.isLt.le
  · exact le_refl h

def bitValue (b : Bool) : ZMod 2 := if b then 1 else 0

def bitAt {h : ℕ} (x : Word (Fin h)) (m : ℕ) : Bool := if hm : m < h then x ⟨m, hm⟩ else false

def truncate {h : ℕ} (L : ℕ) (x : Word (Fin h)) : Word (Fin h) :=
  fun m => decide (m.val < L) && x m

def window (B L : ℕ) {h : ℕ} (x : Word (Fin h)) : Word (Fin B) :=
  fun i => if B ≤ L + i.val then bitAt x (L + i.val - B) else false

def signature {h E : ℕ} (M : Fin E → Fin h → ZMod 2) (L : ℕ) (x : Word (Fin h)) :
    Fin E → ZMod 2 :=
  fun i => ∑ m : Fin h, if m.val < L then M i m * bitValue (x m) else 0

section Addresses

variable {h w t B E : ℕ}

def queryAddress (t B : ℕ) (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (σg : Fin h × Word (Fin h) → Word (Fin E)) (ν : Fin h) (x : Word (Fin h)) : Address B E :=
  (window B (batchStart t ν.val) x, signature (fun i => Λ (Sum.inl ν, i)) (batchStart t ν.val) x,
    σg (ν, truncate (batchStart t ν.val) x))

def majorityAddress (B : ℕ) (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (σv : Fin w × Word (Fin h) → Word (Fin E)) (j : Fin w) (x : Word (Fin h)) : Address B E :=
  (window B h x, signature (fun i => Λ (Sum.inr j, i)) h x, σv (j, x))

def address (t B : ℕ) (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (σg : Fin h × Word (Fin h) → Word (Fin E)) (σv : Fin w × Word (Fin h) → Word (Fin E)) :
    Fin h ⊕ Fin w → Word (Fin h) → Address B E
  | .inl ν, x => queryAddress t B Λ σg ν x
  | .inr j, x => majorityAddress B Λ σv j x

theorem bitAt_val (x : Word (Fin h)) (m : Fin h) : bitAt x m.val = x m := by
  simp [bitAt, m.isLt]

theorem window_apply {L : ℕ} (x : Word (Fin h)) (i : Fin B) (hi : B ≤ L + i.val) :
    window B L x i = bitAt x (L + i.val - B) := by
  simp [window, hi]

theorem window_congr {L : ℕ} {x y : Word (Fin h)} (hxy : ∀ m : Fin h, m.val < L → x m = y m) :
    window B L x = window B L y := by
  funext i
  by_cases h1 : B ≤ L + i.val
  · rw [window_apply x i h1, window_apply y i h1]
    unfold bitAt
    by_cases h2 : L + i.val - B < h
    · rw [dite_eq_left h2, dite_eq_left h2]
      exact hxy ⟨L + i.val - B, h2⟩ (by have := i.isLt; show L + i.val - B < L; omega)
    · rw [dite_eq_right h2, dite_eq_right h2]
  · simp [window, h1]

theorem signature_congr {M : Fin E → Fin h → ZMod 2} {L : ℕ} {x y : Word (Fin h)}
    (hxy : ∀ m : Fin h, m.val < L → x m = y m) : signature M L x = signature M L y := by
  funext i
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · rw [hxy m hm]
  · rfl

theorem truncate_congr {L : ℕ} {x y : Word (Fin h)} (hxy : ∀ m : Fin h, m.val < L → x m = y m) :
    truncate L x = truncate L y := by
  funext m
  unfold truncate
  by_cases hm : m.val < L
  · rw [hxy m hm]
  · simp [hm]

theorem queryAddress_congr (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (σg : Fin h × Word (Fin h) → Word (Fin E)) (ν : Fin h) {x y : Word (Fin h)}
    (hxy : ∀ m : Fin h, m.val < batchStart t ν.val → x m = y m) :
    (queryAddress t B Λ σg ν x : Address B E) = queryAddress t B Λ σg ν y := by
  unfold queryAddress
  rw [window_congr hxy, signature_congr hxy, truncate_congr hxy]

theorem signature_eq_address (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (σg : Fin h × Word (Fin h) → Word (Fin E)) (σv : Fin w × Word (Fin h) → Word (Fin E))
    (π : Fin h ⊕ Fin w) {x y : Word (Fin h)}
    (he : (address t B Λ σg σv π x : Address B E) = address t B Λ σg σv π y) :
    signature (fun i => Λ (π, i)) (level h t π) x =
      signature (fun i => Λ (π, i)) (level h t π) y := by
  rcases π with ν | j
  · exact congrArg (fun p : Address B E => p.2.1) he
  · exact congrArg (fun p : Address B E => p.2.1) he

theorem window_eq_address (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (σg : Fin h × Word (Fin h) → Word (Fin E)) (σv : Fin w × Word (Fin h) → Word (Fin E))
    (π : Fin h ⊕ Fin w) {x y : Word (Fin h)}
    (he : (address t B Λ σg σv π x : Address B E) = address t B Λ σg σv π y) :
    window B (level h t π) x = window B (level h t π) y := by
  rcases π with ν | j
  · exact congrArg (fun p : Address B E => p.1) he
  · exact congrArg (fun p : Address B E => p.1) he

theorem window_ne {L : ℕ} {x y : Word (Fin h)} (m : Fin h) (hm : m.val < L) (hL : L ≤ m.val + B)
    (hne : x m ≠ y m) : window B L x ≠ window B L y := by
  intro he
  have hi : m.val + B - L < B := by omega
  have h1 := congrFun he ⟨m.val + B - L, hi⟩
  rw [window_apply x _ (by show B ≤ L + (m.val + B - L); omega),
    window_apply y _ (by show B ≤ L + (m.val + B - L); omega)] at h1
  have e1 : L + (m.val + B - L) - B = m.val := by omega
  simp only [e1, bitAt_val] at h1
  exact hne h1

theorem signature_sub {M : Fin E → Fin h → ZMod 2} {L : ℕ} {x y : Word (Fin h)}
    (he : signature M L x = signature M L y) (i : Fin E) :
    ∑ m : Fin h, (if m.val < L then M i m * (bitValue (x m) - bitValue (y m)) else 0) = 0 := by
  have := congrFun he i
  unfold signature at this
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at this
  refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) this
  split_ifs <;> ring

theorem bitValue_sub_ne {a b : Bool} (hab : a ≠ b) : bitValue a - bitValue b ≠ 0 := by
  cases a <;> cases b
  · exact absurd rfl hab
  · decide
  · decide
  · exact absurd rfl hab

end Addresses

section FirstDifference

variable {h : ℕ}

noncomputable def firstDiff (x y : Word (Fin h)) : ℕ :=
  sInf {n | ∃ m : Fin h, m.val = n ∧ x m ≠ y m}

theorem firstDiff_spec {x y : Word (Fin h)} (hxy : x ≠ y) :
    ∃ m : Fin h, m.val = firstDiff x y ∧ x m ≠ y m := by
  have hne : ({n | ∃ m : Fin h, m.val = n ∧ x m ≠ y m} : Set ℕ).Nonempty := by
    by_contra hc
    apply hxy
    funext m
    by_contra hm
    exact hc ⟨m.val, m, rfl, hm⟩
  exact Nat.sInf_mem hne

theorem eq_of_lt_firstDiff {x y : Word (Fin h)} {m : Fin h} (hm : m.val < firstDiff x y) :
    x m = y m := by
  by_contra hne
  have hmem : m.val ∈ {n | ∃ m : Fin h, m.val = n ∧ x m ≠ y m} := ⟨m, rfl, hne⟩
  have h1 : firstDiff x y ≤ m.val := Nat.sInf_le hmem
  omega

theorem firstDiff_comm (x y : Word (Fin h)) : firstDiff x y = firstDiff y x := by
  unfold firstDiff
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun m => and_congr_right fun _ => ne_comm

theorem firstDiff_lt {x y : Word (Fin h)} (hxy : x ≠ y) : firstDiff x y < h := by
  obtain ⟨m, hm, _⟩ := firstDiff_spec hxy
  rw [← hm]
  exact m.isLt

def laterCount (h t m0 : ℕ) : ℕ := (univ.filter fun ν : Fin h => m0 < batchStart t ν.val).card

theorem card_filter_le_val (c : ℕ) :
    (univ.filter fun ν : Fin h => c ≤ ν.val).card = h - min h c := by
  have e : (univ.filter fun ν : Fin h => c ≤ ν.val) =
      univ \ univ.filter fun ν : Fin h => ν.val < c := by
    ext ν
    simp
  rw [e, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  congr 1
  exact Fin.card_filter_val_lt

theorem le_laterCount {t : ℕ} (ht : 0 < t) (m0 : ℕ) : h ≤ laterCount h t m0 + m0 + t := by
  have hsub : (univ.filter fun ν : Fin h => batchStart t m0 + t ≤ ν.val) ⊆
      univ.filter fun ν : Fin h => m0 < batchStart t ν.val := by
    intro ν hν
    simp only [mem_filter, mem_univ, true_and] at hν ⊢
    have h1 := lt_batchStart_add ht m0
    have h2 := lt_batchStart_add ht ν.val
    unfold batchStart at h1 h2 hν ⊢
    have h3 : m0 / t < ν.val / t := by
      by_contra hc
      push Not at hc
      have := Nat.mul_le_mul_left t hc
      omega
    have h4 := Nat.mul_le_mul_left t (Nat.succ_le_of_lt h3)
    rw [Nat.mul_succ] at h4
    omega
  have := card_le_card hsub
  rw [card_filter_le_val] at this
  unfold laterCount
  have h1 := batchStart_le t m0
  omega

theorem address_ne_of_window (t B E : ℕ) {w : ℕ} (ht : 0 < t)
    (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (σg : Fin h × Word (Fin h) → Word (Fin E)) (σv : Fin w × Word (Fin h) → Word (Fin E))
    {x y : Word (Fin h)} (hxy : x ≠ y) (hB : laterCount h t (firstDiff x y) + t ≤ B)
    (π : Fin h ⊕ Fin w) (hπ : firstDiff x y < level h t π) :
    (address t B Λ σg σv π x : Address B E) ≠ address t B Λ σg σv π y := by
  intro he
  obtain ⟨m, hm, hne⟩ := firstDiff_spec hxy
  have hl := le_laterCount (h := h) ht (firstDiff x y)
  have hle := level_le (t := t) π
  exact window_ne (B := B) m (by omega) (by omega) hne (window_eq_address Λ σg σv π he)

end FirstDifference

end B0113
