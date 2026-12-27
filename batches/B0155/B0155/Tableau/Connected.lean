module

public import B0155.Tableau.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace B0155

open Finset

section Append

variable {k : ℕ} (u : Fin k → ℕ) (x : ℕ)

def appendLetter : Fin (k + 1) → ℕ := Fin.snoc u x

theorem appendLetter_castSucc (m : Fin k) : appendLetter u x m.castSucc = u m := by
  simp [appendLetter]

theorem appendLetter_last : appendLetter u x (Fin.last k) = x := by
  simp [appendLetter]

theorem prefixCount_appendLetter (r m : ℕ) (hm : m ≤ k) :
    prefixCount (appendLetter u x) r m = prefixCount u r m := by
  unfold prefixCount
  rw [Fin.sum_univ_castSucc]
  simp only [appendLetter_castSucc, appendLetter_last, Fin.val_castSucc, Fin.val_last]
  have : ¬ k < m := by omega
  simp [this]

theorem shape_appendLetter (r : ℕ) :
    shape (appendLetter u x) r = shape u r + if x = r then 1 else 0 := by
  unfold shape prefixCount
  rw [Fin.sum_univ_castSucc]
  simp only [appendLetter_castSucc, appendLetter_last, Fin.val_castSucc, Fin.val_last]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : i.val < k + 1 := by omega
    simp [h1, i.isLt]
  · simp

def IsAddable (ν : ℕ → ℕ) (x : ℕ) : Prop := ∀ t, x = t + 1 → ν (t + 1) < ν t

theorem isYamanouchi_appendLetter_iff :
    IsYamanouchi (appendLetter u x) ↔ IsYamanouchi u ∧ IsAddable (shape u) x := by
  rw [isYamanouchi_iff, isYamanouchi_iff]
  constructor
  · intro h
    refine ⟨fun m t ht => ?_, fun t ht => ?_⟩
    · have := h m.castSucc t (by rw [appendLetter_castSucc]; exact ht)
      rwa [Fin.val_castSucc, prefixCount_appendLetter u x _ _ m.isLt.le,
        prefixCount_appendLetter u x _ _ m.isLt.le] at this
    · have := h (Fin.last k) t (by rw [appendLetter_last]; exact ht)
      rwa [Fin.val_last, prefixCount_appendLetter u x _ _ le_rfl,
        prefixCount_appendLetter u x _ _ le_rfl, prefixCount_of_le u _ le_rfl,
        prefixCount_of_le u _ le_rfl] at this
  · rintro ⟨h1, h2⟩ m t ht
    induction m using Fin.lastCases with
    | last =>
      rw [appendLetter_last] at ht
      rw [Fin.val_last, prefixCount_appendLetter u x _ _ le_rfl,
        prefixCount_appendLetter u x _ _ le_rfl, prefixCount_of_le u _ le_rfl,
        prefixCount_of_le u _ le_rfl]
      exact h2 t ht
    | cast m =>
      rw [appendLetter_castSucc] at ht
      rw [Fin.val_castSucc, prefixCount_appendLetter u x _ _ m.isLt.le,
        prefixCount_appendLetter u x _ _ m.isLt.le]
      exact h1 m t ht

theorem comp_swap_appendLetter (a b : Fin k) :
    appendLetter u x ∘ Equiv.swap a.castSucc b.castSucc = appendLetter (u ∘ Equiv.swap a b) x := by
  funext m
  induction m using Fin.lastCases with
  | last =>
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (Fin.castSucc_lt_last a))
      (ne_of_gt (Fin.castSucc_lt_last b)), appendLetter_last, appendLetter_last]
  | cast m =>
    rw [Function.comp_apply, (Fin.castSucc_injective k).swap_apply, appendLetter_castSucc,
      appendLetter_castSucc]
    rfl

theorem appendLetter_init (w : Fin (k + 1) → ℕ) :
    appendLetter (Fin.init w) (w (Fin.last k)) = w := Fin.snoc_init_self w

end Append

def AdjacentSwapStep {k : ℕ} (w v : Fin k → ℕ) : Prop :=
  IsYamanouchi w ∧ ∃ a b : Fin k, b.val = a.val + 1 ∧ IsAdmissibleSwap w a b ∧
    v = w ∘ Equiv.swap a b

variable {k : ℕ}

theorem shape_eq_of_eqvGen {w v : Fin k → ℕ} (h : Relation.EqvGen AdjacentSwapStep w v) :
    shape w = shape v := by
  induction h with
  | rel w v hs =>
    obtain ⟨_, a, b, hab, _, rfl⟩ := hs
    funext r
    exact (shape_comp_swap w hab r).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem isYamanouchi_iff_of_eqvGen {w v : Fin k → ℕ} (h : Relation.EqvGen AdjacentSwapStep w v) :
    IsYamanouchi w ↔ IsYamanouchi v := by
  induction h with
  | rel w v hs =>
    obtain ⟨hw, a, b, hab, hadm, rfl⟩ := hs
    exact ⟨fun _ => hadm.1, fun _ => hw⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem eqvGen_appendLetter {w v : Fin k → ℕ} (h : Relation.EqvGen AdjacentSwapStep w v) :
    ∀ x, IsAddable (shape w) x →
      Relation.EqvGen AdjacentSwapStep (appendLetter w x) (appendLetter v x) := by
  induction h with
  | rel w v hs =>
    intro x hx
    obtain ⟨hw, a, b, hab, hadm, rfl⟩ := hs
    refine Relation.EqvGen.rel _ _ ⟨(isYamanouchi_appendLetter_iff w x).2 ⟨hw, hx⟩,
      a.castSucc, b.castSucc, by simp [hab], ⟨?_, ?_⟩, (comp_swap_appendLetter w x a b).symm⟩
    · rw [comp_swap_appendLetter]
      refine (isYamanouchi_appendLetter_iff _ x).2 ⟨hadm.1, ?_⟩
      intro t ht
      rw [shape_comp_swap w hab, shape_comp_swap w hab]
      exact hx t ht
    · rw [appendLetter_castSucc, appendLetter_castSucc]
      exact hadm.2
  | refl => intro x _; exact Relation.EqvGen.refl _
  | symm w v h ih =>
    intro x hx
    exact Relation.EqvGen.symm _ _ (ih x (by rwa [shape_eq_of_eqvGen h]))
  | trans w v z h1 _ ih1 ih2 =>
    intro x hx
    exact Relation.EqvGen.trans _ _ _ (ih1 x hx) (ih2 x (by rwa [← shape_eq_of_eqvGen h1]))

theorem isAdmissibleSwap_of_lt {w : Fin k → ℕ} (hw : IsYamanouchi w) {a b : Fin k}
    (hab : b.val = a.val + 1) (h : w b < w a) : IsAdmissibleSwap w a b := by
  have hY := (isYamanouchi_iff w).1 hw
  refine ⟨(isYamanouchi_comp_swap_iff hw hab).2 ⟨fun t ht => ?_, fun t ht => ?_⟩, by omega⟩
  · have := hY b t ht
    rw [prefixCount_at_succ w hab, prefixCount_at_succ w hab] at this
    have h1 : w a ≠ t + 1 := by omega
    have h2 : w a ≠ t := by omega
    simpa [h1, h2] using this
  · have := hY a t ht
    have h1 : w b ≠ t + 1 := by omega
    simp only [h1, ite_false]
    split_ifs <;> omega

theorem exists_eqvGen_last (R : ℕ) : ∀ d, ∀ w : Fin (k + 1) → ℕ, IsYamanouchi w →
    (∀ m, w m ≤ R) → ∀ p : Fin (k + 1), w p = R → p.val + d = k →
    (∀ m : Fin (k + 1), p.val < m.val → w m ≠ R) →
    ∃ v, Relation.EqvGen AdjacentSwapStep w v ∧ v (Fin.last k) = R := by
  intro d
  induction d with
  | zero =>
    intro w _ _ p hp hpd _
    have : p = Fin.last k := Fin.ext (by simp; omega)
    exact ⟨w, Relation.EqvGen.refl _, by rw [← this, hp]⟩
  | succ d ih =>
    intro w hw hR p hp hpd hafter
    set q : Fin (k + 1) := ⟨p.val + 1, by omega⟩ with hq
    have hpq : q.val = p.val + 1 := rfl
    have hwq : w q ≠ R := hafter q (by simp [hq])
    have hlt : w q < w p := by have := hR q; omega
    have hadm := isAdmissibleSwap_of_lt hw hpq hlt
    obtain ⟨v, hv, hvl⟩ := ih (w ∘ Equiv.swap p q) hadm.1
      (fun m => by simp only [Function.comp_apply]; exact hR _) q
      (by simp [Equiv.swap_apply_right, hp]) (by simp [hq]; omega) (fun m hm => by
        have hmp : m ≠ p := Fin.ne_of_val_ne (by simp [hq] at hm; omega)
        have hmq : m ≠ q := Fin.ne_of_val_ne (by omega)
        simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hmp hmq]
        exact hafter m (by simp [hq] at hm; omega))
    exact ⟨v, Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ ⟨hw, p, q, hpq, hadm, rfl⟩) hv, hvl⟩

theorem shape_pos_of_eq {w : Fin k → ℕ} (m : Fin k) : 0 < shape w (w m) := by
  unfold shape prefixCount
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun l _ => Nat.zero_le _) (Finset.mem_univ m))
  simp

theorem eqvGen_of_shape_eq : ∀ k, ∀ w v : Fin k → ℕ, IsYamanouchi w → IsYamanouchi v →
    shape w = shape v → Relation.EqvGen AdjacentSwapStep w v
  | 0 => fun w v _ _ _ => by
    rw [Subsingleton.elim w v]
    exact Relation.EqvGen.refl _
  | k + 1 => by
    intro w v hw hv hs
    set R := Finset.univ.sup w with hRdef
    have hwR : ∀ m, w m ≤ R := fun m => Finset.le_sup (Finset.mem_univ m)
    obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty w
    have hvR : ∀ m, v m ≤ R := by
      intro m
      by_contra hm
      have h1 := shape_pos_of_eq (w := v) m
      rw [← hs] at h1
      obtain ⟨l, _, hl⟩ := exists_of_prefixCount_pos h1
      have := hwR l
      omega
    have hvp : ∃ m, v m = R := by
      have h1 := shape_pos_of_eq (w := w) p₀
      rw [← hp₀, hs] at h1
      obtain ⟨l, _, hl⟩ := exists_of_prefixCount_pos h1
      exact ⟨l, hl⟩
    have last_of : ∀ u : Fin (k + 1) → ℕ, IsYamanouchi u → (∀ m, u m ≤ R) → (∃ m, u m = R) →
        ∃ u', Relation.EqvGen AdjacentSwapStep u u' ∧ u' (Fin.last k) = R := by
      intro u hu huR ⟨m₀, hm₀⟩
      have hne : (Finset.univ.filter fun m => u m = R).Nonempty := ⟨m₀, by simp [hm₀]⟩
      set p := (Finset.univ.filter fun m => u m = R).max' hne
      have hp : u p = R := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
      refine exists_eqvGen_last R (k - p.val) u hu huR p hp (by have := p.isLt; omega)
        fun m hm hmR => ?_
      have := Finset.le_max' (Finset.univ.filter fun m => u m = R) m
        (Finset.mem_filter.2 ⟨Finset.mem_univ m, hmR⟩)
      exact absurd (Fin.lt_def.2 hm) (not_lt.2 this)
    obtain ⟨w', hw', hw'l⟩ := last_of w hw hwR ⟨p₀, hp₀.symm⟩
    obtain ⟨v', hv', hv'l⟩ := last_of v hv hvR hvp
    have hYw' := (isYamanouchi_iff_of_eqvGen hw').1 hw
    have hYv' := (isYamanouchi_iff_of_eqvGen hv').1 hv
    have ew : appendLetter (Fin.init w') R = w' := by rw [← hw'l]; exact appendLetter_init w'
    have ev : appendLetter (Fin.init v') R = v' := by rw [← hv'l]; exact appendLetter_init v'
    rw [← ew] at hYw'
    rw [← ev] at hYv'
    have hsh : shape (Fin.init w') = shape (Fin.init v') := by
      funext r
      have h1 := shape_appendLetter (Fin.init w') R r
      have h2 := shape_appendLetter (Fin.init v') R r
      rw [ew] at h1
      rw [ev] at h2
      have h3 : shape w' r = shape v' r := by
        rw [← shape_eq_of_eqvGen hw', ← shape_eq_of_eqvGen hv', hs]
      omega
    have hrec := eqvGen_of_shape_eq k (Fin.init w') (Fin.init v')
      ((isYamanouchi_appendLetter_iff _ R).1 hYw').1 ((isYamanouchi_appendLetter_iff _ R).1 hYv').1
      hsh
    have hlift := eqvGen_appendLetter hrec R ((isYamanouchi_appendLetter_iff _ R).1 hYw').2
    rw [ew, ev] at hlift
    exact Relation.EqvGen.trans _ _ _ hw'
      (Relation.EqvGen.trans _ _ _ hlift (Relation.EqvGen.symm _ _ hv'))

end B0155
