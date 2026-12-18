module

public import B0021.Tensor.Flag
public import B0021.Lists.Identity
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0021

open Statements Finset

noncomputable section

abbrev Slot (s : ℕ) := ZMod s × ZMod s

def blank (s : ℕ) (a : Slot s) : ℕ := if a.2 = 0 then 1 else 0

def column (s : ℕ) : Option (Fin 6) → (Fin 4 → Slot s) → ℕ
  | none, y => ∏ i, blank s (y i)
  | some e, y => (if y (ends e).1 = y (ends e).2 then 1 else 0) *
      ∏ i, if touches e i then 1 else blank s (y i)

def rowTensor (s : ℕ) {R : Type*} [Fintype R] (lay : R → Option (Fin 6)) :
    Tensor (R → Slot s) ℕ :=
  fun y => ∏ r, column s (lay r) fun i => y i r

def degree {R : Type*} [Fintype R] (lay : R → Option (Fin 6)) (v : Fin 4) : ℕ :=
  #{r | ∃ e, lay r = some e ∧ touches e v = true}

def graphLayout (D : ℕ) (g : Graph) : Fin 6 × Fin D → Option (Fin 6) :=
  fun r => if r.2.val < g r.1 then some r.1 else none

def listTensor (s D : ℕ) {N : ℕ} (p : Fin N → Graph) :
    Tensor (Fin N × (Fin 6 × Fin D → Slot s)) ℕ :=
  flagSum fun k => rowTensor s (graphLayout D (p k))

variable {R R' : Type*} [Fintype R] [Fintype R']

private theorem prod_le_one_nat {α : Type*} (t : Finset α) (f : α → ℕ) (h : ∀ a, f a ≤ 1) :
    ∏ a ∈ t, f a ≤ 1 :=
  Finset.prod_induction f (· ≤ 1) (fun _ _ ha hb => (Nat.mul_le_mul ha hb).trans_eq (one_mul 1))
    le_rfl fun a _ => h a

private theorem blank_le_one (s : ℕ) (a : Slot s) : blank s a ≤ 1 := by
  unfold blank
  split <;> omega

private theorem column_le_one (s : ℕ) (t : Option (Fin 6)) (y : Fin 4 → Slot s) :
    column s t y ≤ 1 := by
  cases t with
  | none => exact prod_le_one_nat _ _ fun i => blank_le_one s (y i)
  | some e =>
    have h₁ : (if y (ends e).1 = y (ends e).2 then 1 else 0) ≤ 1 := by
      split <;> omega
    have h₂ : (∏ i, if touches e i then 1 else blank s (y i)) ≤ 1 :=
      prod_le_one_nat _ _ fun i => by
        split
        · exact le_rfl
        · exact blank_le_one s (y i)
    exact (Nat.mul_le_mul h₁ h₂).trans_eq (one_mul 1)

theorem rowTensor_le_one (s : ℕ) (lay : R → Option (Fin 6)) (y : Fin 4 → R → Slot s) :
    rowTensor s lay y ≤ 1 :=
  prod_le_one_nat _ _ fun r => column_le_one s (lay r) _

theorem listTensor_le_one (s D : ℕ) {N : ℕ} (p : Fin N → Graph)
    (x : Fin 4 → Fin N × (Fin 6 × Fin D → Slot s)) : listTensor s D p x ≤ 1 := by
  unfold listTensor flagSum
  split
  · exact rowTensor_le_one s _ _
  · exact Nat.zero_le 1

theorem kronFamily_rowTensor (s : ℕ) {m : ℕ} (lay : Fin m → R → Option (Fin 6)) :
    kronFamily (fun j => rowTensor s (lay j)) =
      reindex (Equiv.curry (Fin m) R (Slot s)) (rowTensor s fun r : Fin m × R => lay r.1 r.2) :=
  by
  funext x
  simp only [kronFamily, rowTensor, reindex, Fintype.prod_prod_type]
  rfl

private theorem restricts_of_map {α β : Type*} [Fintype α] (S : Tensor α ℕ) {T : Tensor β ℕ}
    (f : Fin 4 → β → α) (hT : ∀ y, T y = S fun i => f i (y i)) : Restricts S T := by
  classical
  refine ⟨fun i y x => if x = f i y then 1 else 0, fun y => ?_⟩
  rw [hT y, Fintype.sum_eq_single (fun i => f i (y i))]
  · simp
  · intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [Finset.prod_eq_zero (mem_univ i) (by simp [hi]), zero_mul]

theorem restricts_rowTensor_drop (s : ℕ) [NeZero s] [DecidableEq R] [DecidableEq R']
    {lay : R → Option (Fin 6)} {lay' : R' → Option (Fin 6)} (ρ : R' ↪ R)
    (h₁ : ∀ r, lay (ρ r) = lay' r) (h₂ : ∀ r, (∀ r', ρ r' ≠ r) → lay r = none) :
    Restricts (rowTensor s lay) (rowTensor s lay') := by
  refine restricts_of_map _ (fun _ z => Function.extend ρ z fun _ => 0) fun y => ?_
  simp only [rowTensor]
  rw [← Finset.prod_mul_prod_compl (univ.map ρ), Finset.prod_map]
  have hc : ∏ r ∈ (univ.map ρ)ᶜ,
      column s (lay r) (fun i => Function.extend ρ (y i) (fun _ => 0) r) = 1 := by
    refine Finset.prod_eq_one fun r hr => ?_
    have hn : ¬∃ r', ρ r' = r := by
      rintro ⟨r', rfl⟩
      exact (Finset.mem_compl.mp hr) (Finset.mem_map_of_mem ρ (mem_univ r'))
    rw [h₂ r fun r' h => hn ⟨r', h⟩]
    show ∏ i, blank s (Function.extend ρ (y i) (fun _ => 0) r) = 1
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Function.extend_apply' _ _ _ hn]
    simp [blank]
  rw [hc, mul_one]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [h₁ r]
  simp only [ρ.injective.extend_apply]

private theorem ends_edgeOf :
    ∀ a b : Fin 4, a ≠ b → ends (edgeOf a b) = (a, b) ∨ ends (edgeOf a b) = (b, a) := by
  decide

private theorem ends_ne : ∀ e : Fin 6, (ends e).1 ≠ (ends e).2 := by
  decide

private theorem column_comp (s : ℕ) (π : Equiv.Perm (Fin 4)) (t : Option (Fin 6))
    (z : Fin 4 → Slot s) : column s t (fun i => z (π i)) = column s (t.map (edgeMap π)) z := by
  cases t with
  | none => exact Equiv.prod_comp π fun i => blank s (z i)
  | some e =>
    show (if z (π (ends e).1) = z (π (ends e).2) then 1 else 0) *
        (∏ i, if touches e i then 1 else blank s (z (π i))) =
      (if z (ends (edgeMap π e)).1 = z (ends (edgeMap π e)).2 then 1 else 0) *
        ∏ i, if touches (edgeMap π e) i then 1 else blank s (z i)
    congr 1
    · rcases ends_edgeOf (π (ends e).1) (π (ends e).2) (π.injective.ne (ends_ne e)) with h | h
      · rw [edgeMap, h]
      · rw [edgeMap, h]
        exact if_congr eq_comm rfl rfl
    · rw [← Equiv.prod_comp π fun i => if touches (edgeMap π e) i then 1 else blank s (z i)]
      simp only [touches_edgeMap]

theorem relabel_rowTensor (s : ℕ) (π : Equiv.Perm (Fin 4)) (lay : R → Option (Fin 6)) :
    relabel π (rowTensor s lay) = rowTensor s fun r => (lay r).map (edgeMap π) := by
  funext y
  exact Finset.prod_congr rfl fun r _ => column_comp s π (lay r) fun i => y i r

theorem degree_prod {m : ℕ} (lay : Fin m → R → Option (Fin 6)) (v : Fin 4) :
    degree (fun r : Fin m × R => lay r.1 r.2) v = ∑ j, degree (lay j) v := by
  simp only [degree, Finset.card_filter]
  exact Fintype.sum_prod_type _

theorem degree_map_edgeMap (π : Equiv.Perm (Fin 4)) (lay : R → Option (Fin 6)) (v : Fin 4) :
    degree (fun r => (lay r).map (edgeMap π)) v = degree lay (π.symm v) := by
  refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
  cases h : lay r with
  | none => simp [h]
  | some e =>
    have ht := touches_edgeMap π e (π.symm v)
    rw [Equiv.apply_symm_apply] at ht
    simp [h, ht]

private theorem card_lt (D k : ℕ) (h : k ≤ D) : #{c : Fin D | c.val < k} = k := by
  rw [Fin.card_filter_val_lt, min_eq_right h]

private theorem graphLayout_apply (D : ℕ) (g : Graph) (e : Fin 6) (c : Fin D) :
    graphLayout D g (e, c) = if c.val < g e then some e else none :=
  rfl

theorem degree_graphLayout (D : ℕ) (g : Graph) (hg : ∀ e, g e ≤ D) (v : Fin 4) :
    degree (graphLayout D g) v = degrees g v := by
  have hd : degrees g v = ∑ e, if touches e v then g e else 0 := by
    fin_cases v <;> simp [degrees, Fin.sum_univ_six, touches, ends]
  rw [hd, degree, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases ht : touches e v = true
  · simp only [ht, ↓reduceIte]
    rw [← card_lt D (g e) (hg e), Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c.val < g e <;> simp [graphLayout_apply, hc, ht]
  · simp only [ht]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c.val < g e <;> simp [graphLayout_apply, hc, ht]

theorem count_prod {m : ℕ} (lay : Fin m → R → Option (Fin 6)) (t : Option (Fin 6)) :
    #{r : Fin m × R | lay r.1 r.2 = t} = ∑ j, #{r | lay j r = t} := by
  simp only [Finset.card_filter]
  exact Fintype.sum_prod_type _

theorem count_map_edgeMap (π : Equiv.Perm (Fin 4)) (lay : R → Option (Fin 6)) (e : Fin 6) :
    #{r | (lay r).map (edgeMap π) = some e} = #{r | lay r = some (edgeMap π.symm e)} := by
  refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
  cases lay r with
  | none => simp
  | some e₀ =>
    show some (edgeMap π e₀) = some e ↔ some e₀ = some (edgeMap π.symm e)
    rw [Option.some_inj, Option.some_inj]
    constructor
    · rintro rfl
      exact (edgeMap_symm_edgeMap π e₀).symm
    · rintro rfl
      have h := edgeMap_symm_edgeMap π.symm e
      rwa [Equiv.symm_symm] at h

theorem count_graphLayout (D : ℕ) (g : Graph) (hg : ∀ e, g e ≤ D) (e : Fin 6) :
    #{r | graphLayout D g r = some e} = g e := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_eq_single e]
  · rw [← card_lt D (g e) (hg e), Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c.val < g e <;> simp [graphLayout_apply, hc]
  · intro e' _ he'
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c.val < g e' <;> simp [graphLayout_apply, hc, he']
  · simp

theorem count_none_graphLayout (D : ℕ) (g : Graph) (hg : ∀ e, g e ≤ D) :
    #{r | graphLayout D g r = none} + ∑ e, g e = 6 * D := by
  have h₁ : ∀ e, g e = ∑ c : Fin D, if c.val < g e then 1 else 0 := fun e => by
    rw [← Finset.card_filter, card_lt D (g e) (hg e)]
  have h₂ : ∀ e (c : Fin D),
      ((if graphLayout D g (e, c) = none then 1 else 0) + if c.val < g e then 1 else 0) = 1 := by
    intro e c
    by_cases hc : c.val < g e <;> simp [graphLayout_apply, hc]
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_congr rfl fun e _ => h₁ e,
    ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, h₂]
  simp

theorem exists_layout_embedding [DecidableEq R] [DecidableEq R'] {lay : R → Option (Fin 6)}
    {lay' : R' → Option (Fin 6)}
    (h₁ : ∀ e, #{r | lay r = some e} = #{r | lay' r = some e})
    (h₂ : #{r | lay' r = none} ≤ #{r | lay r = none}) :
    ∃ ρ : R' ↪ R, (∀ r, lay (ρ r) = lay' r) ∧ ∀ r, (∀ r', ρ r' ≠ r) → lay r = none := by
  have hcard : ∀ t, Fintype.card {r' // lay' r' = t} ≤ Fintype.card {r // lay r = t} := by
    intro t
    rw [Fintype.card_subtype, Fintype.card_subtype]
    cases t with
    | none => exact h₂
    | some e => exact (h₁ e).ge
  let emb : ∀ t, {r' // lay' r' = t} ↪ {r // lay r = t} := fun t =>
    (Function.Embedding.nonempty_of_card_le (hcard t)).some
  let f : R' → R := fun r' => (emb (lay' r') ⟨r', rfl⟩).val
  have hf : ∀ t (x : {r' // lay' r' = t}), f x.val = (emb t x).val := by
    rintro t ⟨x, rfl⟩
    rfl
  have hlay : ∀ r', lay (f r') = lay' r' := fun r' => (emb (lay' r') ⟨r', rfl⟩).property
  refine ⟨⟨f, fun a b hab => ?_⟩, hlay, fun r hr => ?_⟩
  · have hl : lay' b = lay' a := by rw [← hlay a, ← hlay b, hab]
    have ha := hf (lay' a) ⟨a, rfl⟩
    have hb := hf (lay' a) ⟨b, hl⟩
    exact congrArg Subtype.val
      ((emb (lay' a)).injective (Subtype.ext (ha.symm.trans (hab.trans hb))))
  · cases ht : lay r with
    | none => rfl
    | some e =>
      exfalso
      have hle : Fintype.card {r // lay r = some e} ≤ Fintype.card {r' // lay' r' = some e} := by
        rw [Fintype.card_subtype, Fintype.card_subtype]
        exact (h₁ e).le
      obtain ⟨x, hx⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨(emb (some e)).injective, le_antisymm (hcard _) hle⟩).2 ⟨r, ht⟩
      exact hr x.val ((hf _ x).trans (congrArg Subtype.val hx))

end

end B0021
