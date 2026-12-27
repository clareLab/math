module

public import B0155.Tableau.Connected
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0155

open Finset

open Classical

noncomputable section

def addBox (ν : ℕ → ℕ) (x : ℕ) : ℕ → ℕ := fun r => ν r + if x = r then 1 else 0

def removeBox (ν : ℕ → ℕ) (x : ℕ) : ℕ → ℕ := fun r => ν r - if x = r then 1 else 0

def tableauCount (n : ℕ) (ν : ℕ → ℕ) : ℕ :=
  ∑ w ∈ latticeWords n, if shape w = ν then 1 else 0

def upCount (B n : ℕ) (ν : ℕ → ℕ) : ℕ :=
  ∑ x ∈ range (B + 1), if IsAddable ν x then tableauCount n (addBox ν x) else 0

theorem shape_appendLetter_eq {k : ℕ} (u : Fin k → ℕ) (x : ℕ) :
    shape (appendLetter u x) = addBox (shape u) x :=
  funext (shape_appendLetter u x)

theorem sum_latticeWords_succ {R : Type*} [AddCommMonoid R] (n M : ℕ) (hM : n + 1 ≤ M)
    (F : (Fin (n + 1) → ℕ) → R) :
    ∑ w ∈ latticeWords (n + 1), F w = ∑ u ∈ latticeWords n, ∑ x ∈ range M,
      if IsAddable (shape u) x then F (appendLetter u x) else 0 := by
  calc ∑ w ∈ latticeWords (n + 1), F w
      = ∑ p ∈ (latticeWords n ×ˢ range M).filter (fun p => IsAddable (shape p.1) p.2),
          F (appendLetter p.1 p.2) := by
        refine Finset.sum_nbij' (fun w => (Fin.init w, w (Fin.last n)))
          (fun p => appendLetter p.1 p.2) ?_ ?_ ?_ ?_ ?_
        · intro w hw
          have hY := mem_latticeWords.1 hw
          rw [← appendLetter_init w, isYamanouchi_appendLetter_iff] at hY
          have hl := le_of_isYamanouchi (mem_latticeWords.1 hw) (Fin.last n)
          simp only [Fin.val_last] at hl
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨mem_latticeWords.2 hY.1, by omega⟩, hY.2⟩
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp
          exact mem_latticeWords.2 ((isYamanouchi_appendLetter_iff _ _).2
            ⟨mem_latticeWords.1 hp.1.1, hp.2⟩)
        · intro w _
          exact appendLetter_init w
        · intro p _
          simp [appendLetter, Fin.init_snoc]
        · intro w _
          rw [appendLetter_init]
    _ = ∑ p ∈ latticeWords n ×ˢ range M,
          if IsAddable (shape p.1) p.2 then F (appendLetter p.1 p.2) else 0 :=
        Finset.sum_filter _ _
    _ = _ := Finset.sum_product _ _ _

theorem addBox_eq_iff (ν μ : ℕ → ℕ) (x : ℕ) :
    addBox ν x = μ ↔ 0 < μ x ∧ ν = removeBox μ x := by
  constructor
  · rintro rfl
    refine ⟨by simp [addBox], funext fun r => ?_⟩
    simp only [removeBox, addBox]
    split_ifs <;> omega
  · rintro ⟨h1, rfl⟩
    funext r
    simp only [removeBox, addBox]
    split_ifs with h
    · subst h
      omega
    · omega

theorem tableauCount_succ (n M : ℕ) (hM : n + 1 ≤ M) (μ : ℕ → ℕ) :
    tableauCount (n + 1) μ = ∑ x ∈ range M,
      if 0 < μ x ∧ IsAddable (removeBox μ x) x then tableauCount n (removeBox μ x) else 0 := by
  unfold tableauCount
  rw [sum_latticeWords_succ n M hM, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [shape_appendLetter_eq, addBox_eq_iff]
  by_cases hc : 0 < μ x ∧ IsAddable (removeBox μ x) x
  · rw [ite_eq_left hc]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : shape u = removeBox μ x
    · rw [ite_eq_left (by rw [hu]; exact hc.2), ite_eq_left ⟨hc.1, hu⟩, ite_eq_left hu]
    · simp [hu]
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h1 h2
    · exact absurd ⟨h2.1, by rw [← h2.2]; exact h1⟩ hc
    · rfl
    · rfl

theorem antitone_of_tableauCount_ne_zero {n : ℕ} {ρ : ℕ → ℕ} (h : tableauCount n ρ ≠ 0) :
    Antitone ρ := by
  obtain ⟨w, hw, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hs : shape w = ρ := by
    by_contra hc
    exact hne (ite_eq_right hc)
  rw [← hs]
  exact fun a b hab => shape_antitone (mem_latticeWords.1 hw) hab

theorem tableauCount_succ_of_antitone (n M : ℕ) (hM : n + 1 ≤ M) {μ : ℕ → ℕ}
    (hμ : Antitone μ) :
    tableauCount (n + 1) μ = ∑ x ∈ range M,
      if μ (x + 1) < μ x then tableauCount n (removeBox μ x) else 0 := by
  rw [tableauCount_succ n M hM]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : μ (x + 1) < μ x
  · have h2 : 0 < μ x ∧ IsAddable (removeBox μ x) x := by
      refine ⟨by omega, fun t ht => ?_⟩
      subst ht
      have := hμ (Nat.le_add_right t 1)
      simp only [removeBox]
      split_ifs <;> omega
    rw [ite_eq_left h2, ite_eq_left h1]
  · rw [ite_eq_right h1]
    split_ifs with h2
    · by_contra hne
      have ha := antitone_of_tableauCount_ne_zero hne (Nat.le_add_right x 1)
      have := hμ (Nat.le_add_right x 1)
      simp only [removeBox] at ha
      split_ifs at ha <;> omega
    · rfl

theorem antitone_addBox {ν : ℕ → ℕ} (hν : Antitone ν) {x : ℕ} (hx : IsAddable ν x) :
    Antitone (addBox ν x) := by
  refine antitone_nat_of_succ_le fun r => ?_
  have := hν (Nat.le_add_right r 1)
  simp only [addBox]
  by_cases h : x = r + 1
  · have := hx r h
    split_ifs <;> omega
  · split_ifs <;> omega

theorem antitone_removeBox {ν : ℕ → ℕ} (hν : Antitone ν) {x : ℕ} (hx : ν (x + 1) < ν x) :
    Antitone (removeBox ν x) := by
  refine antitone_nat_of_succ_le fun r => ?_
  have := hν (Nat.le_add_right r 1)
  simp only [removeBox]
  by_cases h : x = r
  · subst h
    split_ifs <;> omega
  · split_ifs <;> omega

theorem upCount_succ_expand (B n : ℕ) (hn : n ≤ B) {ν : ℕ → ℕ} (hν : Antitone ν) :
    upCount B (n + 1) ν = (∑ x ∈ range (B + 1), if IsAddable ν x then 1 else 0) *
        tableauCount n ν +
      ∑ x ∈ range (B + 1), ∑ y ∈ range (B + 1),
        if x ≠ y ∧ IsAddable ν x ∧ addBox ν x (y + 1) < addBox ν x y then
          tableauCount n (removeBox (addBox ν x) y) else 0 := by
  unfold upCount
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases ha : IsAddable ν x
  · rw [ite_eq_left ha, ite_eq_left ha, one_mul,
      tableauCount_succ_of_antitone n (B + 1) (by omega) (antitone_addBox hν ha)]
    have hsplit : ∀ y, (if addBox ν x (y + 1) < addBox ν x y then
        tableauCount n (removeBox (addBox ν x) y) else 0) =
        (if y = x then tableauCount n ν else 0) +
        (if x ≠ y ∧ IsAddable ν x ∧ addBox ν x (y + 1) < addBox ν x y then
          tableauCount n (removeBox (addBox ν x) y) else 0) := by
      intro y
      by_cases hy : y = x
      · rw [hy]
        have h1 : addBox ν x (x + 1) < addBox ν x x := by
          have := hν (Nat.le_add_right x 1)
          simp only [addBox]
          split_ifs <;> omega
        have h2 : removeBox (addBox ν x) x = ν := by
          funext r
          simp only [removeBox, addBox]
          split_ifs <;> omega
        simp [h1, h2]
      · have hxy : x ≠ y := fun h => hy h.symm
        simp [hy, hxy, ha]
    rw [Finset.sum_congr rfl fun y _ => hsplit y, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [ite_eq_left hx]
  · rw [ite_eq_right ha, ite_eq_right ha, zero_mul, zero_add]
    symm
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [ha]

theorem upCount_down_expand (B n : ℕ) {ν : ℕ → ℕ} (hν : Antitone ν) :
    (∑ r ∈ range (B + 1), if ν (r + 1) < ν r then upCount B n (removeBox ν r) else 0) =
      (∑ r ∈ range (B + 1), if ν (r + 1) < ν r then 1 else 0) * tableauCount n ν +
      ∑ r ∈ range (B + 1), ∑ y ∈ range (B + 1),
        if r ≠ y ∧ ν (r + 1) < ν r ∧ IsAddable (removeBox ν r) y then
          tableauCount n (addBox (removeBox ν r) y) else 0 := by
  unfold upCount
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  by_cases hrem : ν (r + 1) < ν r
  · rw [ite_eq_left hrem, ite_eq_left hrem, one_mul]
    have hsplit : ∀ y, (if IsAddable (removeBox ν r) y then
        tableauCount n (addBox (removeBox ν r) y) else 0) =
        (if y = r then tableauCount n ν else 0) +
        (if r ≠ y ∧ ν (r + 1) < ν r ∧ IsAddable (removeBox ν r) y then
          tableauCount n (addBox (removeBox ν r) y) else 0) := by
      intro y
      by_cases hy : y = r
      · rw [hy]
        have h1 : IsAddable (removeBox ν r) r := by
          intro t ht
          subst ht
          have := hν (Nat.le_add_right t 1)
          simp only [removeBox]
          split_ifs <;> omega
        have h2 : addBox (removeBox ν r) r = ν := by
          funext s
          simp only [removeBox, addBox]
          by_cases hs : r = s
          · subst hs
            rw [ite_eq_left rfl]
            omega
          · simp only [hs, ite_false]
            omega
        simp [h1, h2]
      · have hry : r ≠ y := fun h => hy h.symm
        simp [hy, hry, hrem]
    rw [Finset.sum_congr rfl fun y _ => hsplit y, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [ite_eq_left hr]
  · rw [ite_eq_right hrem, ite_eq_right hrem, zero_mul, zero_add]
    symm
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [hrem]

theorem conditions_of_antitone {ν : ℕ → ℕ} (_hν : Antitone ν) {x y : ℕ} (hxy : x ≠ y)
    (hy : 0 < ν y) (hρ : Antitone (removeBox (addBox ν x) y)) :
    (IsAddable ν x ∧ addBox ν x (y + 1) < addBox ν x y) ∧
      (ν (y + 1) < ν y ∧ IsAddable (removeBox ν y) x) := by
  have hy1 := hρ (Nat.le_add_right y 1)
  simp only [removeBox, addBox] at hy1
  have hyy : ν (y + 1) + (if x = y + 1 then 1 else 0) + 1 ≤ ν y := by
    split_ifs at hy1 ⊢ <;> omega
  refine ⟨⟨fun t ht => ?_, ?_⟩, ⟨?_, fun t ht => ?_⟩⟩
  · have := hρ (Nat.le_add_right t 1)
    simp only [removeBox, addBox] at this
    split_ifs at this <;> omega
  · simp only [addBox]
    split_ifs at hyy ⊢ <;> omega
  · split_ifs at hyy <;> omega
  · have := hρ (Nat.le_add_right t 1)
    simp only [removeBox, addBox] at this
    simp only [removeBox]
    split_ifs at this ⊢ <;> omega

theorem cross_terms_eq {ν : ℕ → ℕ} (hν : Antitone ν) (n x y : ℕ) :
    (if x ≠ y ∧ IsAddable ν x ∧ addBox ν x (y + 1) < addBox ν x y then
      tableauCount n (removeBox (addBox ν x) y) else 0) =
    (if y ≠ x ∧ ν (y + 1) < ν y ∧ IsAddable (removeBox ν y) x then
      tableauCount n (addBox (removeBox ν y) x) else 0) := by
  by_cases hxy : x = y
  · simp [hxy]
  · have hyx : y ≠ x := fun h => hxy h.symm
    have heq : 0 < ν y → removeBox (addBox ν x) y = addBox (removeBox ν y) x := by
      intro hy
      funext r
      simp only [removeBox, addBox]
      by_cases hr : y = r
      · subst hr
        split_ifs <;> omega
      · split_ifs <;> omega
    by_cases hL : IsAddable ν x ∧ addBox ν x (y + 1) < addBox ν x y
    · have hy : 0 < ν y := by
        have := hL.2
        simp only [addBox] at this
        split_ifs at this <;> omega
      rw [ite_eq_left ⟨hxy, hL⟩, heq hy]
      by_cases hR : ν (y + 1) < ν y ∧ IsAddable (removeBox ν y) x
      · rw [ite_eq_left ⟨hyx, hR⟩]
      · rw [ite_eq_right (fun h => hR h.2)]
        by_contra hne
        exact hR (conditions_of_antitone hν hxy hy (by
          rw [heq hy]; exact antitone_of_tableauCount_ne_zero hne)).2
    · rw [ite_eq_right (fun h => hL h.2)]
      by_cases hR : ν (y + 1) < ν y ∧ IsAddable (removeBox ν y) x
      · rw [ite_eq_left ⟨hyx, hR⟩]
        have hy : 0 < ν y := by have := hR.1; omega
        by_contra hne
        exact hL (conditions_of_antitone hν hxy hy (by
          rw [heq hy]; exact antitone_of_tableauCount_ne_zero (Ne.symm hne))).1
      · rw [ite_eq_right (fun h => hR h.2)]

theorem addable_count (B : ℕ) {ν : ℕ → ℕ} (hB : ν B = 0) :
    (∑ x ∈ range (B + 1), if IsAddable ν x then 1 else 0) =
      (∑ r ∈ range (B + 1), if ν (r + 1) < ν r then 1 else 0) + 1 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have h0 : IsAddable ν 0 := fun t ht => by omega
  have hlast : ¬ ν (B + 1) < ν B := by omega
  rw [ite_eq_left h0, ite_eq_right hlast, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have hiff : IsAddable ν (r + 1) ↔ ν (r + 1) < ν r :=
    ⟨fun h => h r rfl, fun h t ht => by
      have : t = r := by omega
      subst this
      exact h⟩
  by_cases h : ν (r + 1) < ν r
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.1 h')), ite_eq_right h]

theorem upCount_zero (B : ℕ) (ρ : ℕ → ℕ) : upCount B 0 ρ = 0 := by
  unfold upCount
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs
  · unfold tableauCount
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [ite_eq_right]
    intro h
    have := congrFun h x
    simp [addBox] at this
    have h0 : shape w x = 0 := by
      unfold shape prefixCount
      exact Finset.sum_eq_zero fun l _ => absurd l.isLt (Nat.not_lt_zero _)
    omega
  · rfl

theorem upCount_succ_of_down (n B : ℕ) (hn : n ≤ B) {ν : ℕ → ℕ} (hν : Antitone ν)
    (hsupp : ∀ r, B ≤ r → ν r = 0)
    (hdown : (∑ r ∈ range (B + 1), if ν (r + 1) < ν r then upCount B n (removeBox ν r) else 0) =
      n * tableauCount n ν) :
    upCount B (n + 1) ν = (n + 1) * tableauCount n ν := by
  rw [upCount_down_expand B n hν] at hdown
  rw [upCount_succ_expand B n hn hν, addable_count B (hsupp B le_rfl)]
  have hZ : (∑ x ∈ range (B + 1), ∑ y ∈ range (B + 1),
      if x ≠ y ∧ IsAddable ν x ∧ addBox ν x (y + 1) < addBox ν x y then
        tableauCount n (removeBox (addBox ν x) y) else 0) =
      ∑ r ∈ range (B + 1), ∑ y ∈ range (B + 1),
        if r ≠ y ∧ ν (r + 1) < ν r ∧ IsAddable (removeBox ν r) y then
          tableauCount n (addBox (removeBox ν r) y) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    exact cross_terms_eq hν n x y
  rw [hZ]
  linarith [hdown]

theorem upCount_eq : ∀ n B, n ≤ B → ∀ ν : ℕ → ℕ, Antitone ν → (∀ r, B ≤ r → ν r = 0) →
    upCount B (n + 1) ν = (n + 1) * tableauCount n ν := by
  intro n
  induction n with
  | zero =>
    intro B _ ν hν hsupp
    refine upCount_succ_of_down 0 B (Nat.zero_le B) hν hsupp ?_
    rw [zero_mul]
    exact Finset.sum_eq_zero fun r _ => by rw [upCount_zero]; split_ifs <;> rfl
  | succ n ih =>
    intro B hn ν hν hsupp
    refine upCount_succ_of_down (n + 1) B hn hν hsupp ?_
    rw [tableauCount_succ_of_antitone n (B + 1) (by omega) hν, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : ν (r + 1) < ν r
    · rw [ite_eq_left h, ite_eq_left h]
      exact ih B (by omega) (removeBox ν r) (antitone_removeBox hν h) fun s hs => by
        simp only [removeBox]
        have := hsupp s hs
        omega
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]

theorem shape_eq_zero_of_le {n : ℕ} {u : Fin n → ℕ} (hu : IsYamanouchi u) {r : ℕ} (hr : n ≤ r) :
    shape u r = 0 := by
  unfold shape prefixCount
  refine Finset.sum_eq_zero fun l _ => ?_
  have := le_of_isYamanouchi hu l
  have : u l ≠ r := by have := l.isLt; omega
  simp [this]

def samePairs (n : ℕ) : ℕ := ∑ w ∈ latticeWords n, tableauCount n (shape w)

theorem samePairs_succ (n : ℕ) : samePairs (n + 1) = (n + 1) * samePairs n := by
  unfold samePairs
  rw [sum_latticeWords_succ n (n + 1) le_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hY := mem_latticeWords.1 hu
  rw [← upCount_eq n n le_rfl (shape u) (fun a b h => shape_antitone hY h)
    (fun r hr => shape_eq_zero_of_le hY hr)]
  unfold upCount
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [shape_appendLetter_eq]

theorem latticeWords_zero : latticeWords 0 = {fun i => i.elim0} := by
  ext w
  simp only [Finset.mem_singleton]
  constructor
  · intro _
    funext i
    exact i.elim0
  · rintro rfl
    exact mem_latticeWords.2 fun m => m.elim0

theorem samePairs_eq (n : ℕ) : samePairs n = n.factorial := by
  induction n with
  | zero =>
    rw [Nat.factorial_zero]
    unfold samePairs tableauCount
    rw [latticeWords_zero, Finset.sum_singleton, Finset.sum_singleton, ite_eq_left rfl]
  | succ n ih => rw [samePairs_succ, ih, Nat.factorial_succ]

theorem card_sameShape (k : ℕ) :
    Fintype.card {p : StandardTableau k × StandardTableau k // shape p.1.1 = shape p.2.1} =
      k.factorial := by
  rw [← samePairs_eq, Fintype.card_subtype]
  unfold samePairs tableauCount
  rw [Finset.card_filter, Fintype.sum_prod_type]
  rw [← Finset.sum_coe_sort (latticeWords k)]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← Finset.sum_coe_sort (latticeWords k)]
  refine Finset.sum_congr rfl fun V _ => ?_
  by_cases h : shape U.1 = shape V.1
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

end

end B0155
