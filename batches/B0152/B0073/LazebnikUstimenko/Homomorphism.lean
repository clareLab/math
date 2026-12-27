module

public import B0073.LazebnikUstimenko.Basic

@[expose] public section

namespace B0073

variable {F : Type*} [Field F]

def colorTranslationLeft (b : F) (l : ℕ → F) (t : ℕ) : F :=
  if t % 4 = 1 then l t + b * l (t - 1)
  else if t % 4 = 2 then l t + b * l (t - 2)
  else if t % 4 = 3 then l t + b * l (t - 2) + b * l (t - 1) + b ^ 2 * l (t - 3)
  else l t

def colorTranslationRight (b : F) (r : ℕ → F) (t : ℕ) : F :=
  if t = 0 then r 0 + b else if t % 2 = 1 ∧ 3 ≤ t then r t + b * r (t - 1) else r t

section ColorTranslation

variable (b : F) (l r : ℕ → F) {t : ℕ}

theorem colorTranslationLeft_of_mod_one (h : t % 4 = 1) :
    colorTranslationLeft b l t = l t + b * l (t - 1) := by
  unfold colorTranslationLeft
  rw [ite_eq_left h]

theorem colorTranslationLeft_of_mod_two (h : t % 4 = 2) :
    colorTranslationLeft b l t = l t + b * l (t - 2) := by
  unfold colorTranslationLeft
  rw [ite_eq_right (by omega), ite_eq_left h]

theorem colorTranslationLeft_of_mod_three (h : t % 4 = 3) :
    colorTranslationLeft b l t = l t + b * l (t - 2) + b * l (t - 1) + b ^ 2 * l (t - 3) := by
  unfold colorTranslationLeft
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]

theorem colorTranslationLeft_of_mod_zero (h : t % 4 = 0) : colorTranslationLeft b l t = l t := by
  unfold colorTranslationLeft
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem colorTranslationRight_zero : colorTranslationRight b r 0 = r 0 + b := by
  unfold colorTranslationRight
  rw [ite_eq_left rfl]

theorem colorTranslationRight_of_odd (h₁ : t % 2 = 1) (h₃ : 3 ≤ t) :
    colorTranslationRight b r t = r t + b * r (t - 1) := by
  unfold colorTranslationRight
  rw [ite_eq_right (by omega), ite_eq_left ⟨h₁, h₃⟩]

theorem colorTranslationRight_of_even (h₀ : t ≠ 0) (h : t % 2 = 0) :
    colorTranslationRight b r t = r t := by
  unfold colorTranslationRight
  rw [ite_eq_right h₀, ite_eq_right (by omega)]

end ColorTranslation

theorem isColorInjectiveHom_colorTranslation (k : ℕ) (b : F) :
    IsColorInjectiveHom k (colorTranslationLeft b) (colorTranslationRight b) := by
  refine ⟨fun l hl => ?_, fun r hr => ?_, fun l r hl hr h => ?_, fun l l' h => ?_,
    fun r r' h => ?_⟩
  · rw [colorTranslationLeft_of_mod_one _ _ (by norm_num),
      colorTranslationLeft_of_mod_two _ _ (by norm_num), hl]
  · unfold colorTranslationRight
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hr]
  · intro t ht2 htk
    have ht := h t ht2 htk
    rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h4 | h4 | h4 | h4
    · rw [ite_eq_right (by omega)] at ht ⊢
      rw [colorTranslationLeft_of_mod_zero _ _ h4, colorTranslationRight_of_even _ _ (by omega)
        (by omega), colorTranslationLeft_of_mod_zero _ _ (by norm_num),
        colorTranslationRight_of_even _ _ (by omega) (by omega)]
      linear_combination ht
    · have ht1 := h (t - 1) (by omega) (by omega)
      rw [ite_eq_right (by omega)] at ht ht1 ⊢
      rw [colorTranslationLeft_of_mod_one _ _ h4, colorTranslationRight_of_odd _ _ (by omega)
        (by omega), colorTranslationLeft_of_mod_zero _ _ (by norm_num),
        colorTranslationRight_of_odd _ _ (by omega) (by omega),
        show t - 2 - 1 = t - 1 - 2 by omega]
      linear_combination ht + b * ht1
    · rw [ite_eq_left (by omega)] at ht ⊢
      rw [colorTranslationLeft_of_mod_two _ _ h4, colorTranslationRight_of_even _ _ (by omega)
        (by omega), colorTranslationRight_zero,
        colorTranslationLeft_of_mod_zero _ _ (by omega)]
      linear_combination ht
    · have ht1 := h (t - 1) (by omega) (by omega)
      rw [ite_eq_left (by omega)] at ht ht1 ⊢
      rw [colorTranslationLeft_of_mod_three _ _ h4, colorTranslationRight_of_odd _ _ (by omega)
        (by omega), colorTranslationRight_zero, colorTranslationLeft_of_mod_one _ _ (by omega),
        show t - 2 - 1 = t - 3 by omega]
      rw [show t - 1 - 2 = t - 3 by omega] at ht1
      linear_combination ht + b * ht1
  · rwa [colorTranslationLeft_of_mod_zero _ _ (by norm_num),
      colorTranslationLeft_of_mod_zero _ _ (by norm_num)]
  · rw [colorTranslationRight_zero, colorTranslationRight_zero]
    exact fun e => h (add_right_cancel e)

def IsTangent (k : ℕ) (l r a b : ℕ → F) : Prop :=
  a 0 = 0 ∧ b 0 = 0 ∧ ∀ t, 2 ≤ t → t ≤ k → a t + b t =
    if t % 4 = 2 ∨ t % 4 = 3 then r 0 * a (t - 2) else l 0 * b (t - 2)

theorem IsTangent.add {k : ℕ} {l r a b a' b' : ℕ → F} (h : IsTangent k l r a b)
    (h' : IsTangent k l r a' b') : IsTangent k l r (a + a') (b + b') := by
  refine ⟨by simp [h.1, h'.1], by simp [h.2.1, h'.2.1], fun t ht2 htk => ?_⟩
  have e := h.2.2 t ht2 htk
  have e' := h'.2.2 t ht2 htk
  simp only [Pi.add_apply]
  split_ifs at e e' ⊢
  · linear_combination e + e'
  · linear_combination e + e'

theorem isTangent_zero (k : ℕ) (l r : ℕ → F) : IsTangent k l r 0 0 :=
  ⟨rfl, rfl, fun t _ _ => by simp⟩

theorem IsTangent.isIncident {k : ℕ} {l r a b : ℕ → F} (h : IsIncident k l r)
    (ht : IsTangent k l r a b) (c : F) :
    IsIncident k (fun t => l t + c * a t) (fun t => r t + c * b t) := by
  intro t ht2 htk
  have e := h t ht2 htk
  have e' := ht.2.2 t ht2 htk
  simp only [ht.1, ht.2.1, mul_zero, add_zero]
  split_ifs at e e' ⊢
  · linear_combination e + c * e'
  · linear_combination e + c * e'

def correctionLeftA (i : ℕ) (l : ℕ → F) (t : ℕ) : F :=
  if t = i then -1 else if i + 2 ≤ t ∧ (t - i) % 2 = 0 then l (t - i - 2) else 0

def correctionRightA (i : ℕ) (r : ℕ → F) (t : ℕ) : F :=
  if t = i then 1 else if i + 4 ≤ t ∧ (t - i) % 2 = 0 then r (t - i - 2) else 0

def correctionLeftB (i : ℕ) (l : ℕ → F) (t : ℕ) : F :=
  if t = i then -1 else if i + 4 ≤ t ∧ (t - i) % 2 = 0 then -l (t - i - 3) else 0

def correctionRightB (i : ℕ) (r : ℕ → F) (t : ℕ) : F :=
  if t = i then (if 2 ≤ i then 1 else 0) else if t = i + 2 then -r 0
  else if t = i + 4 then -r 2 else if i + 6 ≤ t ∧ (t - i) % 2 = 0 then -r (t - i - 3) else 0

theorem isTangent_correctionA {k i : ℕ} {l r : ℕ → F} (hi : 2 ≤ i)
    (hi4 : i % 4 = 2 ∨ i % 4 = 3) (h : IsIncident k l r) :
    IsTangent k l r (correctionLeftA i l) (correctionRightA i r) := by
  refine ⟨?_, ?_, fun t ht2 htk => ?_⟩
  · unfold correctionLeftA
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · unfold correctionRightA
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · unfold correctionLeftA correctionRightA
    split_ifs <;> first
      | (exfalso; omega)
      | ring1
      | (rw [show t - i - 2 = 0 by omega]; ring1)
      | (rw [h (t - i - 2) (by omega) (by omega)]
         split_ifs <;> first | (exfalso; omega) | (congr 2; omega))

theorem isTangent_correctionB {k i : ℕ} {l r : ℕ → F} (hi : 1 ≤ i)
    (hi4 : i % 4 = 0 ∨ i % 4 = 1) (hl : l 1 = l 2) (h : IsIncident k l r) :
    IsTangent k l r (correctionLeftB i l) (correctionRightB i r) := by
  refine ⟨?_, ?_, fun t ht2 htk => ?_⟩
  · unfold correctionLeftB
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · unfold correctionRightB
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  · have h2 : l 2 + r 2 = r 0 * l 0 := by
      have := h 2 le_rfl (by omega)
      simpa using this
    unfold correctionLeftB correctionRightB
    split_ifs <;> first
      | (exfalso; omega)
      | ring1
      | (rw [show t - i - 3 = 1 by omega, hl]; linear_combination -h2)
      | (rw [← neg_add, h (t - i - 3) (by omega) (by omega)]
         split_ifs <;> first
           | (exfalso; omega)
           | (rw [show t - 2 - i - 3 = t - i - 3 - 2 by omega]; ring1))

def correctionLeft (i : ℕ) (l : ℕ → F) (t : ℕ) : F :=
  (if i % 4 = 2 ∨ i % 4 = 3 then correctionLeftA i l t else correctionLeftB i l t) +
    if i = 2 then correctionLeftB 1 l t else 0

def correctionRight (i : ℕ) (r : ℕ → F) (t : ℕ) : F :=
  (if i % 4 = 2 ∨ i % 4 = 3 then correctionRightA i r t else correctionRightB i r t) +
    if i = 2 then correctionRightB 1 r t else 0

def coordinateTranslationLeft (i : ℕ) (c : F) (l : ℕ → F) (t : ℕ) : F :=
  l t + c * correctionLeft i l t

def coordinateTranslationRight (i : ℕ) (c : F) (r : ℕ → F) (t : ℕ) : F :=
  r t + c * correctionRight i r t

theorem isTangent_correction {k i : ℕ} {l r : ℕ → F} (hi : 2 ≤ i) (hl : l 1 = l 2)
    (h : IsIncident k l r) : IsTangent k l r (correctionLeft i l) (correctionRight i r) := by
  have hA : IsTangent k l r
      (fun t => if i % 4 = 2 ∨ i % 4 = 3 then correctionLeftA i l t else correctionLeftB i l t)
      (fun t => if i % 4 = 2 ∨ i % 4 = 3 then correctionRightA i r t
        else correctionRightB i r t) := by
    split_ifs with h4
    · exact isTangent_correctionA hi h4 h
    · exact isTangent_correctionB (by omega) (by omega) hl h
  have hB : IsTangent k l r (fun t => if i = 2 then correctionLeftB 1 l t else 0)
      (fun t => if i = 2 then correctionRightB 1 r t else 0) := by
    split_ifs
    · exact isTangent_correctionB le_rfl (by norm_num) hl h
    · exact isTangent_zero k l r
  exact hA.add hB

theorem correctionLeft_zero (i : ℕ) (hi : 2 ≤ i) (l : ℕ → F) : correctionLeft i l 0 = 0 := by
  unfold correctionLeft correctionLeftA correctionLeftB
  split_ifs <;> first | (exfalso; omega) | ring1

theorem correctionRight_lt (i : ℕ) (hi : 2 ≤ i) (r : ℕ → F) {t : ℕ} (ht : t < i) :
    correctionRight i r t = 0 := by
  unfold correctionRight correctionRightA correctionRightB
  split_ifs <;> first | (exfalso; omega) | ring1

theorem correctionRight_self (i : ℕ) (hi : 2 ≤ i) (r : ℕ → F) : correctionRight i r i = 1 := by
  unfold correctionRight correctionRightA correctionRightB
  split_ifs <;> first | (exfalso; omega) | ring1

theorem isColorInjectiveHom_coordinateTranslation (k : ℕ) {i : ℕ} (hi : 2 ≤ i) (c : F) :
    IsColorInjectiveHom k (coordinateTranslationLeft i c) (coordinateTranslationRight i c) := by
  refine ⟨fun l hl => ?_, fun r hr => ?_, fun l r hl hr h => ?_, fun l l' h => ?_,
    fun r r' h => ?_⟩
  · unfold coordinateTranslationLeft correctionLeft correctionLeftA correctionLeftB
    rw [hl]
    split_ifs <;> first | (exfalso; omega) | ring1
  · unfold coordinateTranslationRight
    rw [correctionRight_lt i hi r (by omega), hr, mul_zero, add_zero]
  · exact (isTangent_correction hi hl h).isIncident h c
  · unfold coordinateTranslationLeft
    rwa [correctionLeft_zero i hi, correctionLeft_zero i hi, mul_zero, add_zero, add_zero]
  · unfold coordinateTranslationRight
    rwa [correctionRight_lt i hi r (by omega), correctionRight_lt i hi r' (by omega), mul_zero,
      add_zero, add_zero]

theorem exists_isColorInjectiveHom_eq_zero (k : ℕ) (ρ : ℕ → F) (hρ : ρ 1 = 0) :
    ∃ fL fR : (ℕ → F) → ℕ → F, IsColorInjectiveHom k fL fR ∧ ∀ t, t ≤ k → fR ρ t = 0 := by
  have key : ∀ j, ∃ fL fR : (ℕ → F) → ℕ → F, IsColorInjectiveHom k fL fR ∧
      ∀ t, t ≤ j + 1 → fR ρ t = 0 := by
    intro j
    induction j with
    | zero =>
      refine ⟨_, _, isColorInjectiveHom_colorTranslation k (-ρ 0), fun t ht => ?_⟩
      interval_cases t
      · rw [colorTranslationRight_zero, add_neg_cancel]
      · unfold colorTranslationRight
        rw [ite_eq_right (by omega), ite_eq_right (by omega), hρ]
    | succ j ih =>
      obtain ⟨fL, fR, hf, hz⟩ := ih
      refine ⟨coordinateTranslationLeft (j + 2) (-fR ρ (j + 2)) ∘ fL,
        coordinateTranslationRight (j + 2) (-fR ρ (j + 2)) ∘ fR,
        hf.comp (isColorInjectiveHom_coordinateTranslation k (by omega) _), fun t ht => ?_⟩
      simp only [Function.comp_apply, coordinateTranslationRight]
      rcases Nat.lt_or_ge t (j + 2) with h | h
      · rw [correctionRight_lt _ (by omega) _ h, hz t (by omega), mul_zero, add_zero]
      · have : t = j + 2 := by omega
        subst this
        rw [correctionRight_self _ (by omega), mul_one, add_neg_cancel]
  obtain ⟨fL, fR, hf, hz⟩ := key k
  exact ⟨fL, fR, hf, fun t ht => hz t (by omega)⟩

end B0073
