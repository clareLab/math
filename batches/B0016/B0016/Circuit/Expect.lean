module

public import B0016.Defs.Distr
public import B0016.Defs.Circuit

@[expose] public section

namespace B0016

open B0016.Statements

theorem instrsWidth_nil : instrsWidth [] = 0 := rfl

theorem instrsWidth_cons (a : Instr) (gs : List Instr) :
    instrsWidth (a :: gs) = instrWidth a + instrsWidth gs := by
  simp [instrsWidth]

theorem instrsWidth_append (gs hs : List Instr) :
    instrsWidth (gs ++ hs) = instrsWidth gs + instrsWidth hs := by
  simp [instrsWidth]

theorem bitAt_append_left (w u : Word) (i : ℕ) (h : i < w.length) :
    bitAt (w ++ u) i = bitAt w i := by
  simp [bitAt, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem bitAt_append_right (w u : Word) (i : ℕ) :
    bitAt (w ++ u) (w.length + i) = bitAt u i := by
  simp only [bitAt, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  simp

theorem bitAt_of_le (w : Word) (i : ℕ) (h : w.length ≤ i) : bitAt w i = false := by
  simp [bitAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem expect_nil (A : Approximator) (w : Word) (f : Word → ℝ) : expect A [] w f = f w := rfl

theorem expect_append (A : Approximator) (gs hs : List Instr) (w : Word) (f : Word → ℝ) :
    expect A (gs ++ hs) w f = expect A gs w (fun v => expect A hs v f) := by
  induction gs generalizing w with
  | nil => rfl
  | cons a gs ih =>
    cases a <;> simp only [List.cons_append, expect, ih]

theorem expect_congr (A : Approximator) (gs : List Instr) (w : Word) (f g : Word → ℝ)
    (h : ∀ v : Word, v.length = instrsWidth gs → f (w ++ v) = g (w ++ v)) :
    expect A gs w f = expect A gs w g := by
  induction gs generalizing w with
  | nil => simpa [expect] using h [] rfl
  | cons a gs ih =>
    have e : ∀ u : Word, u.length = instrWidth a →
        expect A gs (w ++ u) f = expect A gs (w ++ u) g := fun u hu =>
      ih (w ++ u) fun v hv => by
        simpa using h (u ++ v) (by rw [List.length_append, hu, hv, instrsWidth_cons])
    cases a with
    | coin => simp only [expect, e [false] rfl, e [true] rfl]
    | const b => simp only [expect]; exact e [b] rfl
    | nand i j => simp only [expect]; exact e _ rfl
    | oracle N body r => simp only [expect]; exact e _ (by simp [instrWidth])

theorem expect_congr_append (A : Approximator) (gs : List Instr) (w : Word) (f g : Word → ℝ)
    (h : ∀ v : Word, f (w ++ v) = g (w ++ v)) : expect A gs w f = expect A gs w g :=
  expect_congr A gs w f g fun v _ => h v

theorem expect_add (A : Approximator) (gs : List Instr) (w : Word) (f g : Word → ℝ) :
    expect A gs w (fun v => f v + g v) = expect A gs w f + expect A gs w g := by
  induction gs generalizing w with
  | nil => rfl
  | cons a gs ih =>
    cases a with
    | coin => simp only [expect, ih]; ring
    | const b => simp only [expect, ih]
    | nand i j => simp only [expect, ih]
    | oracle N body r => simp only [expect, ih]

theorem expect_smul (A : Approximator) (gs : List Instr) (w : Word) (c : ℝ) (f : Word → ℝ) :
    expect A gs w (fun v => c * f v) = c * expect A gs w f := by
  induction gs generalizing w with
  | nil => rfl
  | cons a gs ih =>
    cases a with
    | coin => simp only [expect, ih]; ring
    | const b => simp only [expect, ih]
    | nand i j => simp only [expect, ih]
    | oracle N body r => simp only [expect, ih]

theorem expect_const (A : Approximator) (gs : List Instr) (w : Word) (c : ℝ) :
    expect A gs w (fun _ => c) = c := by
  induction gs generalizing w with
  | nil => rfl
  | cons a gs ih =>
    cases a with
    | coin => simp only [expect, ih]; ring
    | const b => simp only [expect, ih]
    | nand i j => simp only [expect, ih]
    | oracle N body r => simp only [expect, ih]

theorem expect_mono (A : Approximator) (gs : List Instr) (w : Word) (f g : Word → ℝ)
    (h : ∀ v, f v ≤ g v) : expect A gs w f ≤ expect A gs w g := by
  induction gs generalizing w with
  | nil => exact h w
  | cons a gs ih =>
    cases a with
    | coin =>
      simp only [expect]
      have h₀ := ih (w ++ [false])
      have h₁ := ih (w ++ [true])
      linarith
    | const b => exact ih _
    | nand i j => exact ih _
    | oracle N body r => exact ih _

theorem expect_nonneg (A : Approximator) (gs : List Instr) (w : Word) (f : Word → ℝ)
    (h : ∀ v, 0 ≤ f v) : 0 ≤ expect A gs w f := by
  have := expect_mono A gs w (fun _ => 0) f h
  rwa [expect_const] at this

theorem expect_sum {ι : Type} (A : Approximator) (gs : List Instr) (w : Word) (s : Finset ι)
    (F : ι → Word → ℝ) :
    expect A gs w (fun v => ∑ i ∈ s, F i v) = ∑ i ∈ s, expect A gs w (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using expect_const A gs w 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [expect_add, ih]

theorem mem_words (m : ℕ) (l : Word) : l ∈ words m ↔ l.length = m := by
  simp only [words, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    simp
  · rintro rfl
    exact ⟨l.get, List.ofFn_get l⟩

theorem prob_nonneg (A : Approximator) (C : Sampler) (y : Word) : 0 ≤ prob A C y :=
  expect_nonneg A C.instrs [] _ fun v => by split_ifs <;> norm_num

theorem prob_eq_zero (A : Approximator) (C : Sampler) (y : Word)
    (h : y.length ≠ C.out.length) : prob A C y = 0 := by
  unfold prob
  have e : (fun w => if C.out.map (bitAt w) = y then (1 : ℝ) else 0) = fun _ => 0 :=
    funext fun w => by
      split_ifs with hw
      · exact (h (by rw [← hw, List.length_map])).elim
      · rfl
  rw [e, expect_const]

theorem sum_prob (A : Approximator) (C : Sampler) :
    ∑ y ∈ words C.out.length, prob A C y = 1 := by
  unfold prob
  rw [← expect_sum]
  have e : (fun w => ∑ y ∈ words C.out.length,
      if C.out.map (bitAt w) = y then (1 : ℝ) else 0) = fun _ => 1 := by
    funext w
    rw [Finset.sum_ite_eq]
    simp [mem_words]
  rw [e, expect_const]

theorem outDistr_nonneg (A : Approximator) (C : Sampler) (y : Fin C.out.length → Bool) :
    0 ≤ outDistr A C y :=
  prob_nonneg A C _

theorem sum_outDistr (A : Approximator) (C : Sampler) : ∑ y, outDistr A C y = 1 := by
  rw [← sum_prob A C]
  unfold outDistr words
  rw [Finset.sum_image]
  intro x _ y _ h
  exact List.ofFn_injective h

theorem outDistr_isDistr (A : Approximator) (C : Sampler) : IsDistr (outDistr A C) :=
  ⟨outDistr_nonneg A C, sum_outDistr A C⟩

def detInstr : Instr → Bool
  | .const _ => true
  | .nand _ _ => true
  | _ => false

def Deterministic (gs : List Instr) : Prop := ∀ g ∈ gs, detInstr g = true

def detVals : List Instr → Word → Word
  | [], _ => []
  | .const b :: gs, w => b :: detVals gs (w ++ [b])
  | .nand i j :: gs, w =>
    (!(bitAt w i && bitAt w j)) :: detVals gs (w ++ [!(bitAt w i && bitAt w j)])
  | _ :: _, _ => []

theorem deterministic_nil : Deterministic [] := fun _ h => absurd h List.not_mem_nil

theorem deterministic_cons {a : Instr} {gs : List Instr} :
    Deterministic (a :: gs) ↔ detInstr a = true ∧ Deterministic gs := by
  simp [Deterministic]

theorem deterministic_append {gs hs : List Instr} :
    Deterministic (gs ++ hs) ↔ Deterministic gs ∧ Deterministic hs := by
  simp only [Deterministic, List.mem_append]
  constructor
  · intro h
    exact ⟨fun g hg => h g (Or.inl hg), fun g hg => h g (Or.inr hg)⟩
  · rintro ⟨h₁, h₂⟩ g (hg | hg)
    · exact h₁ g hg
    · exact h₂ g hg

theorem expect_det (A : Approximator) (gs : List Instr) (w : Word) (f : Word → ℝ)
    (h : Deterministic gs) : expect A gs w f = f (w ++ detVals gs w) := by
  induction gs generalizing w with
  | nil => simp [expect, detVals]
  | cons a gs ih =>
    rw [deterministic_cons] at h
    obtain ⟨ha, hgs⟩ := h
    cases a with
    | coin => simp [detInstr] at ha
    | const b =>
      simp only [expect, detVals]
      rw [ih _ hgs]
      simp
    | nand i j =>
      simp only [expect, detVals]
      rw [ih _ hgs]
      simp
    | oracle N body r => simp [detInstr] at ha

theorem detVals_length (gs : List Instr) (w : Word) (h : Deterministic gs) :
    (detVals gs w).length = instrsWidth gs := by
  induction gs generalizing w with
  | nil => rfl
  | cons a gs ih =>
    rw [deterministic_cons] at h
    obtain ⟨ha, hgs⟩ := h
    cases a with
    | coin => simp [detInstr] at ha
    | const b => simp [detVals, ih _ hgs, instrsWidth_cons, instrWidth, add_comm]
    | nand i j => simp [detVals, ih _ hgs, instrsWidth_cons, instrWidth, add_comm]
    | oracle N body r => simp [detInstr] at ha

theorem bitAt_cons_zero (b : Bool) (u : Word) : bitAt (b :: u) 0 = b := rfl

theorem bitAt_append_length (w u : Word) : bitAt (w ++ u) w.length = bitAt u 0 := by
  simpa using bitAt_append_right w u 0

end B0016
