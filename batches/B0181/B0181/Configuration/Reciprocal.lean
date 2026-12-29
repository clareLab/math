module

public import B0181.Configuration.Gates
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open B0178

namespace B0181

inductive ReciprocalName (n : ℕ) : Type
  | one
  | parameter (i : Fin (n + 1))
  | shifted (i : Fin (n + 1))
  | star (j : Fin n)
  | initial (j : Fin n)
  | terminal (j : Fin n)
  deriving DecidableEq, Fintype

inductive ReciprocalGate (n : ℕ) : Type
  | star₁ (j : Fin n)
  | star₂ (j : Fin n)
  | initial (j : Fin n)
  | terminal (j : Fin n)
  | final
  deriving DecidableEq, Fintype

namespace ReciprocalName

variable {n : ℕ}

def form : ReciprocalName n → Finset (Fin (n + 1)) × ℕ
  | one => (∅, n + 1)
  | parameter i => ({i}, 0)
  | shifted i => ({i}, 1)
  | star j => ({0, j.succ}, 1)
  | initial j => (Finset.Iic j.succ, (j : ℕ) + 2)
  | terminal j => (Finset.Ici j.castSucc, 0)

def prefixName : Fin (n + 1) → ReciprocalName n := Fin.cases (shifted 0) initial

def suffixName : Fin (n + 1) → ReciprocalName n := Fin.lastCases (parameter (Fin.last n)) terminal

theorem form_prefixName (i : Fin (n + 1)) :
    (prefixName i).form = (Finset.Iic i, (i : ℕ) + 1) := by
  cases i using Fin.cases with
  | zero =>
    refine Prod.ext ?_ ?_
    · ext x
      have := x.isLt
      simp only [prefixName, Fin.cases_zero, form, Finset.mem_singleton, Finset.mem_Iic,
        Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_zero]
      omega
    · simp [prefixName, form]
  | succ j =>
    simp only [prefixName, Fin.cases_succ, form, Fin.val_succ]

theorem form_suffixName (i : Fin (n + 1)) : (suffixName i).form = (Finset.Ici i, 0) := by
  cases i using Fin.lastCases with
  | last =>
    refine Prod.ext ?_ ?_
    · ext x
      have := x.isLt
      simp only [suffixName, Fin.lastCases_last, form, Finset.mem_singleton, Finset.mem_Ici,
        Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_last]
      omega
    · simp [suffixName, form]
  | cast j =>
    simp only [suffixName, Fin.lastCases_castSucc, form]

theorem form_ne (r : ReciprocalName n) : r.form ≠ (∅, 0) := by
  intro h
  cases r with
  | one => simp [form] at h
  | parameter i => simp [form] at h
  | shifted i => simp [form] at h
  | star j => simp [form] at h
  | initial j =>
    have h1 := congrArg Prod.snd h
    simp [form] at h1
  | terminal j =>
    have h1 := congrArg Prod.fst h
    have h2 : j.castSucc ∈ Finset.Ici j.castSucc := Finset.mem_Ici.2 le_rfl
    simp only [form] at h1
    rw [h1] at h2
    simp at h2

theorem card_form_one : (one : ReciprocalName n).form.1.card = 0 := by simp [form]

theorem card_form_parameter (i : Fin (n + 1)) :
    (parameter i : ReciprocalName n).form.1.card = 1 := by simp [form]

theorem card_form_shifted (i : Fin (n + 1)) :
    (shifted i : ReciprocalName n).form.1.card = 1 := by simp [form]

theorem card_form_star (j : Fin n) : (star j : ReciprocalName n).form.1.card = 2 := by
  simp only [form]
  exact Finset.card_pair (Fin.succ_ne_zero j).symm

theorem card_form_initial (j : Fin n) :
    (initial j : ReciprocalName n).form.1.card = j + 1 + 1 := by
  simp only [form, Fin.card_Iic, Fin.val_succ]

theorem card_form_terminal (j : Fin n) :
    (terminal j : ReciprocalName n).form.1.card = n + 1 - j := by
  simp only [form, Fin.card_Ici, Fin.val_castSucc]

theorem eq_of_form (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ n + 1) {r s : ReciprocalName n}
    (h₁ : r.form.1 = s.form.1) (h₂ : (r.form.2 : ZMod p) = s.form.2) : r = s := by
  have hc := congrArg Finset.card h₁
  have hN : ((n + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
    exact hp
  have h01 : ((0 : ℕ) : ZMod p) ≠ ((1 : ℕ) : ZMod p) := by simp
  have h12 : ((1 : ℕ) : ZMod p) ≠ ((2 : ℕ) : ZMod p) := by
    intro h
    have h3 : ((2 : ℕ) : ZMod p) - ((1 : ℕ) : ZMod p) = 1 := by
      push_cast
      ring
    rw [← h, sub_self] at h3
    exact zero_ne_one h3
  have hmem : ∀ {S T : Finset (Fin (n + 1))}, S = T → ∀ x, x ∈ S → x ∈ T :=
    fun h x hx => h ▸ hx
  cases r with
  | one =>
    cases s with
    | one => rfl
    | parameter i => simp [card_form_one, card_form_parameter] at hc
    | shifted i => simp [card_form_one, card_form_shifted] at hc
    | star j => simp [card_form_one, card_form_star] at hc
    | initial j => simp [card_form_one, card_form_initial] at hc
    | terminal j =>
      rw [card_form_one, card_form_terminal] at hc
      have := j.isLt
      omega
  | parameter i =>
    cases s with
    | one => simp [card_form_one, card_form_parameter] at hc
    | parameter i' =>
      simp only [form, Finset.singleton_inj] at h₁
      rw [h₁]
    | shifted i' => exact (h01 h₂).elim
    | star j => simp [card_form_star, card_form_parameter] at hc
    | initial j =>
      rw [card_form_parameter, card_form_initial] at hc
      omega
    | terminal j =>
      rw [card_form_parameter, card_form_terminal] at hc
      have := j.isLt
      omega
  | shifted i =>
    cases s with
    | one => simp [card_form_one, card_form_shifted] at hc
    | parameter i' => exact (h01 h₂.symm).elim
    | shifted i' =>
      simp only [form, Finset.singleton_inj] at h₁
      rw [h₁]
    | star j => simp [card_form_star, card_form_shifted] at hc
    | initial j =>
      rw [card_form_shifted, card_form_initial] at hc
      omega
    | terminal j =>
      rw [card_form_shifted, card_form_terminal] at hc
      have := j.isLt
      omega
  | star j =>
    cases s with
    | one => simp [card_form_one, card_form_star] at hc
    | parameter i' => simp [card_form_star, card_form_parameter] at hc
    | shifted i' => simp [card_form_star, card_form_shifted] at hc
    | star j' =>
      have hm := hmem h₁ j.succ (by simp [form])
      simp only [form, Finset.mem_insert, Finset.mem_singleton, Fin.succ_ne_zero, false_or,
        Fin.succ_inj] at hm
      rw [hm]
    | initial j' =>
      rw [card_form_star, card_form_initial] at hc
      have hj : (j' : ℕ) + 2 = 2 := by omega
      simp only [form] at h₂
      rw [hj] at h₂
      exact (h12 h₂).elim
    | terminal j' =>
      simp only [form] at h₂
      exact (h01 h₂.symm).elim
  | initial j =>
    cases s with
    | one => simp [card_form_one, card_form_initial] at hc
    | parameter i' =>
      rw [card_form_parameter, card_form_initial] at hc
      omega
    | shifted i' =>
      rw [card_form_shifted, card_form_initial] at hc
      omega
    | star j' =>
      rw [card_form_star, card_form_initial] at hc
      have hj : (j : ℕ) + 2 = 2 := by omega
      simp only [form] at h₂
      rw [hj] at h₂
      exact (h12 h₂.symm).elim
    | initial j' =>
      rw [card_form_initial, card_form_initial] at hc
      rw [Fin.ext_iff.2 (show (j : ℕ) = j' by omega)]
    | terminal j' =>
      have hm := hmem h₁ 0 (by simp [form])
      simp only [form, Finset.mem_Ici, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_zero]
        at hm
      rw [card_form_initial, card_form_terminal] at hc
      have hj : (j : ℕ) + 2 = n + 1 := by omega
      simp only [form] at h₂
      rw [hj] at h₂
      exact (hN (h₂.trans Nat.cast_zero)).elim
  | terminal j =>
    cases s with
    | one =>
      rw [card_form_one, card_form_terminal] at hc
      have := j.isLt
      omega
    | parameter i' =>
      rw [card_form_parameter, card_form_terminal] at hc
      have := j.isLt
      omega
    | shifted i' =>
      rw [card_form_shifted, card_form_terminal] at hc
      have := j.isLt
      omega
    | star j' =>
      simp only [form] at h₂
      exact (h01 h₂).elim
    | initial j' =>
      have hm := hmem h₁.symm 0 (by simp [form])
      simp only [form, Finset.mem_Ici, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_zero]
        at hm
      rw [card_form_initial, card_form_terminal] at hc
      have hj : (j' : ℕ) + 2 = n + 1 := by omega
      simp only [form] at h₂
      rw [hj] at h₂
      exact (hN (h₂.symm.trans Nat.cast_zero)).elim
    | terminal j' =>
      rw [card_form_terminal, card_form_terminal] at hc
      have := j.isLt
      have := j'.isLt
      rw [Fin.ext_iff.2 (show (j : ℕ) = j' by omega)]

end ReciprocalName

namespace ReciprocalGate

open ReciprocalName

variable {n : ℕ}

def summand₁ : ReciprocalGate n → ReciprocalName n
  | star₁ j => .shifted j.succ
  | star₂ _ => .shifted 0
  | initial j => prefixName j.castSucc
  | terminal j => suffixName j.succ
  | final => .one

def summand₂ : ReciprocalGate n → ReciprocalName n
  | star₁ _ => .parameter 0
  | star₂ j => .parameter j.succ
  | initial j => .shifted j.succ
  | terminal j => .parameter j.castSucc
  | final => suffixName 0

def sum : ReciprocalGate n → ReciprocalName n
  | star₁ j => .star j
  | star₂ j => .star j
  | initial j => .initial j
  | terminal j => .terminal j
  | final => prefixName (Fin.last n)

theorem disjoint_form (g : ReciprocalGate n) :
    Disjoint (summand₁ g).form.1 (summand₂ g).form.1 := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  cases g with
  | star₁ j =>
    simp only [summand₁, summand₂, form, Finset.mem_singleton] at hx hx'
    exact Fin.succ_ne_zero j (hx.symm.trans hx')
  | star₂ j =>
    simp only [summand₁, summand₂, form, Finset.mem_singleton] at hx hx'
    exact Fin.succ_ne_zero j (hx'.symm.trans hx)
  | initial j =>
    have h1 : x ∈ Finset.Iic j.castSucc := by
      rw [summand₁, form_prefixName] at hx
      exact hx
    simp only [summand₂, form, Finset.mem_singleton] at hx'
    rw [Finset.mem_Iic, hx', Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc] at h1
    omega
  | terminal j =>
    have h1 : x ∈ Finset.Ici j.succ := by
      rw [summand₁, form_suffixName] at hx
      exact hx
    simp only [summand₂, form, Finset.mem_singleton] at hx'
    rw [Finset.mem_Ici, hx', Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc] at h1
    omega
  | final => simp [summand₁, form] at hx

theorem form_sum (g : ReciprocalGate n) :
    (sum g).form = ((summand₁ g).form.1 ∪ (summand₂ g).form.1,
      (summand₁ g).form.2 + (summand₂ g).form.2) := by
  cases g with
  | star₁ j =>
    refine Prod.ext ?_ rfl
    ext x
    have := x.isLt
    simp only [sum, summand₁, summand₂, form, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  | star₂ j =>
    refine Prod.ext ?_ rfl
    ext x
    have := x.isLt
    simp only [sum, summand₁, summand₂, form, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
  | initial j =>
    rw [summand₁, form_prefixName]
    refine Prod.ext ?_ ?_
    · ext x
      have := x.isLt
      simp only [sum, summand₂, form, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_Iic, Fin.le_iff_val_le_val, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ]
      omega
    · rfl
  | terminal j =>
    rw [summand₁, form_suffixName]
    refine Prod.ext ?_ rfl
    · ext x
      have := x.isLt
      simp only [sum, summand₂, form, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_Ici, Fin.le_iff_val_le_val, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ]
      omega
  | final =>
    rw [sum, summand₂, form_prefixName, form_suffixName]
    refine Prod.ext ?_ rfl
    · ext x
      have := x.isLt
      simp only [summand₁, form,
        Finset.mem_union, Finset.notMem_empty, false_or, Finset.mem_Ici, Finset.mem_Iic,
        Fin.le_iff_val_le_val, Fin.val_zero, Fin.val_last]
      omega

theorem summand₁_ne_sum (g : ReciprocalGate n) : summand₁ g ≠ sum g := by
  intro h
  have hs := form_sum g
  rw [← h] at hs
  have h2 : (summand₂ g).form.2 = 0 := by
    have := congrArg Prod.snd hs
    simp only at this
    omega
  have h1 : (summand₂ g).form.1 = ∅ := by
    have hu := congrArg Prod.fst hs
    simp only at hu
    have hsub : (summand₂ g).form.1 ⊆ (summand₁ g).form.1 := by
      rw [hu]
      exact Finset.subset_union_right
    exact Finset.disjoint_self_iff_empty _ |>.1
      (Finset.disjoint_of_subset_left hsub (disjoint_form g))
  exact form_ne _ (Prod.ext h1 h2)

theorem summand₂_ne_sum (g : ReciprocalGate n) : summand₂ g ≠ sum g := by
  intro h
  have hs := form_sum g
  rw [← h] at hs
  have h2 : (summand₁ g).form.2 = 0 := by
    have := congrArg Prod.snd hs
    simp only at this
    omega
  have h1 : (summand₁ g).form.1 = ∅ := by
    have hu := congrArg Prod.fst hs
    simp only at hu
    have hsub : (summand₁ g).form.1 ⊆ (summand₂ g).form.1 := by
      rw [hu]
      exact Finset.subset_union_left
    exact Finset.disjoint_self_iff_empty _ |>.1
      (Finset.disjoint_of_subset_left hsub (disjoint_form g).symm)
  exact form_ne _ (Prod.ext h1 h2)

end ReciprocalGate

abbrev ReciprocalOrdinary (n : ℕ) : Type := {r : ReciprocalName n // r ≠ .one}

abbrev ReciprocalPoint (n : ℕ) : Type :=
  GatePoint (ReciprocalName n ⊕ (ReciprocalOrdinary n × Fin 4)) (ReciprocalGate n)
    (ReciprocalOrdinary n × Fin 3)

def reciprocalSystem (n : ℕ) :
    GateSystem (ReciprocalName n ⊕ (ReciprocalOrdinary n × Fin 4)) (ReciprocalGate n)
      (ReciprocalOrdinary n × Fin 3) where
  one := .inl .one
  summand₁ g := .inl (ReciprocalGate.summand₁ g)
  summand₂ g := .inl (ReciprocalGate.summand₂ g)
  sum g := .inl (ReciprocalGate.sum g)
  factor₁ g := ![.inr (g.1, 0), .inr (g.1, 1), .inl g.1.1] g.2
  factor₂ g := ![.inr (g.1, 1), .inr (g.1, 0), .inr (g.1, 3)] g.2
  product g := ![.inr (g.1, 2), .inr (g.1, 3), .inr (g.1, 2)] g.2

theorem reciprocalSystem_isAdmissible (n : ℕ) : (reciprocalSystem n).IsAdmissible := by
  refine ⟨fun g => ⟨fun h => ReciprocalGate.summand₁_ne_sum g (Sum.inl_injective h),
    fun h => ReciprocalGate.summand₂_ne_sum g (Sum.inl_injective h)⟩, fun g => ?_⟩
  obtain ⟨r, i⟩ := g
  fin_cases i <;> simp [reciprocalSystem, r.2]

end B0181
