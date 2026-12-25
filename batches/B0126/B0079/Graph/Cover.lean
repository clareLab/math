module

public import B0073.Statements.Main
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace B0079

open B0073

section Labelling

variable {V A X Q : Type*} [Group Q]

def cycleLetter [DecidableEq V] (ends : A → V × V) (gen : A → X) {m : ℕ} (c : Fin (m + 1) → A)
    (v : Fin (m + 1) → V) (i : Fin (m + 1)) : X × Bool :=
  (gen (c i), decide (ends (c i) = (v i, v (i + 1))))

def cycleWord [DecidableEq V] (ends : A → V × V) (gen : A → X) {m : ℕ} (c : Fin (m + 1) → A)
    (v : Fin (m + 1) → V) (k : ℕ) : List (X × Bool) :=
  (List.range k).map fun i => cycleLetter ends gen c v (Fin.ofNat (m + 1) i)

variable [DecidableEq V] {ends : A → V × V} (gen : A → X) (lab : V → Q) (φ : FreeGroup X →* Q)
  {m : ℕ} {c : Fin (m + 1) → A} {v : Fin (m + 1) → V}

theorem cycleLetter_cases (hc : IsCycle ends c v) (i : Fin (m + 1)) :
    ((cycleLetter ends gen c v i).2 = true ∧ ends (c i) = (v i, v (i + 1))) ∨
      ((cycleLetter ends gen c v i).2 = false ∧ ends (c i) = (v (i + 1), v i)) := by
  by_cases h : ends (c i) = (v i, v (i + 1))
  · exact Or.inl ⟨decide_eq_true h, h⟩
  · exact Or.inr ⟨decide_eq_false h, (hc.2.2 i).resolve_left h⟩

theorem lab_cycleLetter (hlab : ∀ a, lab (ends a).2 = lab (ends a).1 * φ (FreeGroup.of (gen a)))
    (hc : IsCycle ends c v) (i : Fin (m + 1)) :
    lab (v (i + 1)) = lab (v i) * φ (FreeGroup.mk [cycleLetter ends gen c v i]) := by
  have hl := hlab (c i)
  rcases cycleLetter_cases gen hc i with ⟨h0, h⟩ | ⟨h0, h⟩ <;> rw [h] at hl
  · rw [show cycleLetter ends gen c v i = (gen (c i), true) from Prod.ext rfl h0]
    exact hl
  · rw [show cycleLetter ends gen c v i = (gen (c i), false) from Prod.ext rfl h0]
    have hinv : FreeGroup.mk [(gen (c i), false)] = (FreeGroup.mk [(gen (c i), true)])⁻¹ := by
      rw [FreeGroup.inv_mk]
      rfl
    rw [hinv, map_inv]
    exact eq_mul_inv_of_mul_eq hl.symm

theorem ofNat_succ (k : ℕ) : Fin.ofNat (m + 1) (k + 1) = Fin.ofNat (m + 1) k + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Fin.val_one', Nat.add_mod]

theorem lab_cycleWord (hlab : ∀ a, lab (ends a).2 = lab (ends a).1 * φ (FreeGroup.of (gen a)))
    (hc : IsCycle ends c v) (k : ℕ) :
    lab (v (Fin.ofNat (m + 1) k)) = lab (v 0) * φ (FreeGroup.mk (cycleWord ends gen c v k)) := by
  induction k with
  | zero =>
    rw [cycleWord, List.range_zero, List.map_nil, ← FreeGroup.one_eq_mk, map_one, mul_one]
    rfl
  | succ k ih =>
    rw [ofNat_succ, lab_cycleLetter gen lab φ hlab hc, ih]
    simp only [cycleWord]
    rw [List.range_succ, List.map_append, ← FreeGroup.mul_mk, map_mul, mul_assoc]
    rfl

theorem map_cycleWord_eq_one
    (hlab : ∀ a, lab (ends a).2 = lab (ends a).1 * φ (FreeGroup.of (gen a)))
    (hc : IsCycle ends c v) : φ (FreeGroup.mk (cycleWord ends gen c v (m + 1))) = 1 := by
  have h := lab_cycleWord gen lab φ hlab hc (m + 1)
  have h0 : Fin.ofNat (m + 1) (m + 1) = 0 :=
    Fin.ext (by rw [Fin.val_ofNat, Nat.mod_self]; rfl)
  rw [h0] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem isReduced_cycleWord (htail : ∀ a a', gen a = gen a' → (ends a).1 = (ends a').1 → a = a')
    (hhead : ∀ a a', gen a = gen a' → (ends a).2 = (ends a').2 → a = a')
    (hc : IsCycle ends c v) : FreeGroup.IsReduced (cycleWord ends gen c v (m + 1)) := by
  rw [FreeGroup.IsReduced, List.isChain_iff_getElem]
  intro i hi
  simp only [cycleWord, List.length_map, List.length_range] at hi
  simp only [cycleWord, List.getElem_map, List.getElem_range]
  rw [ofNat_succ]
  intro hgen
  set a : Fin (m + 1) := Fin.ofNat (m + 1) i with ha
  have hav : (a : ℕ) = i := by
    rw [ha, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hne : a ≠ a + 1 := by
    have hlt : a < Fin.last m := by
      rw [Fin.lt_def, hav, Fin.val_last]
      omega
    intro h
    have h' := congrArg Fin.val h
    rw [Fin.val_add_one_of_lt hlt] at h'
    omega
  rcases cycleLetter_cases gen hc a with ⟨h0, h⟩ | ⟨h0, h⟩ <;>
    rcases cycleLetter_cases gen hc (a + 1) with ⟨h0', h'⟩ | ⟨h0', h'⟩
  · rw [h0, h0']
  · exact absurd (hc.1 (hhead (c a) (c (a + 1)) hgen
      ((congrArg Prod.snd h).trans (congrArg Prod.snd h').symm))) hne
  · exact absurd (hc.1 (htail (c a) (c (a + 1)) hgen
      ((congrArg Prod.fst h).trans (congrArg Prod.fst h').symm))) hne
  · rw [h0, h0']

omit [DecidableEq V] in
theorem le_length_of_isCycle
    (hlab : ∀ a, lab (ends a).2 = lab (ends a).1 * φ (FreeGroup.of (gen a)))
    (htail : ∀ a a', gen a = gen a' → (ends a).1 = (ends a').1 → a = a')
    (hhead : ∀ a a', gen a = gen a' → (ends a).2 = (ends a').2 → a = a') {g : ℕ}
    (hφ : ∀ w : List (X × Bool), w ≠ [] → FreeGroup.IsReduced w → w.length < g →
      φ (FreeGroup.mk w) ≠ 1)
    (hc : IsCycle ends c v) : g ≤ m + 1 := by
  classical
  by_contra hlt
  have hlen : (cycleWord ends gen c v (m + 1)).length = m + 1 := by
    simp [cycleWord]
  refine hφ _ ?_ (isReduced_cycleWord gen htail hhead hc) (by omega)
    (map_cycleWord_eq_one gen lab φ hlab hc)
  intro h
  rw [h] at hlen
  simp at hlen

end Labelling

variable {I S Q : Type*} [Group Q]

def gluingEnds (g : I × S → Q) (ω : (I × Q) × S) : (I × Q ⊕ S × Q) × (I × Q ⊕ S × Q) :=
  (.inl ω.1, .inr (ω.2, ω.1.2 * g (ω.1.1, ω.2)))

def coverCoordinate : I × Q ⊕ S × Q → Q :=
  Sum.elim Prod.snd Prod.snd

theorem cycle_length_ge_of_words {g : I × S → Q} {G : ℕ}
    (hw : ∀ ws : List ((I × S) × Bool), ws ≠ [] → FreeGroup.IsReduced ws → ws.length < G →
      FreeGroup.lift g (FreeGroup.mk ws) ≠ 1)
    (n : ℕ) (c : Fin (n + 1) → (I × Q) × S) (v : Fin (n + 1) → I × Q ⊕ S × Q)
    (hc : IsCycle (gluingEnds g) c v) : G ≤ n + 1 :=
  le_length_of_isCycle (ends := gluingEnds g) (fun ω => (ω.1.1, ω.2)) coverCoordinate
    (FreeGroup.lift g)
    (fun ω => by simp [gluingEnds, coverCoordinate, FreeGroup.lift_apply_of])
    (fun _ _ h1 h2 => Prod.ext (Sum.inl_injective h2) (Prod.ext_iff.mp h1).2)
    (fun ⟨⟨i, q⟩, σ⟩ ⟨⟨i', q'⟩, σ'⟩ h1 h2 => by
      simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simp only [gluingEnds, Sum.inr.injEq, Prod.mk.injEq, mul_left_inj, true_and] at h2
      rw [h2])
    hw hc

theorem eq_of_two_common_neighbours [DecidableEq I] [DecidableEq S] {g : I × S → Q} {G : ℕ}
    (hw : ∀ ws : List ((I × S) × Bool), ws ≠ [] → FreeGroup.IsReduced ws → ws.length < G →
      FreeGroup.lift g (FreeGroup.mk ws) ≠ 1) (hG : 4 < G) {u u' : I × Q} (hu : u ≠ u')
    {σ τ : S} (h₁ : u.2 * g (u.1, σ) = u'.2 * g (u'.1, σ))
    (h₂ : u.2 * g (u.1, τ) = u'.2 * g (u'.1, τ)) : σ = τ := by
  by_contra hστ
  by_cases hι : u.1 = u'.1
  · rw [hι, mul_left_inj] at h₁
    exact hu (Prod.ext hι h₁)
  · let ws : List ((I × S) × Bool) :=
      [((u.1, σ), true), ((u'.1, σ), false), ((u'.1, τ), true), ((u.1, τ), false)]
    have hred : FreeGroup.IsReduced ws := by
      rw [FreeGroup.IsReduced, List.isChain_iff_getElem]
      intro i hi
      simp only [ws, List.length_cons, List.length_nil] at hi
      have hi3 : i < 3 := by omega
      interval_cases i <;> simp [ws, hι, hστ, Ne.symm hι]
    refine hw ws (by simp [ws]) hred (by simp [ws]; omega) ?_
    have e1 : g (u.1, σ) = u.2⁻¹ * (u'.2 * g (u'.1, σ)) := by
      rw [← h₁]
      group
    have e3 : g (u'.1, τ) = u'.2⁻¹ * (u.2 * g (u.1, τ)) := by
      rw [h₂]
      group
    simp only [ws, FreeGroup.lift_mk, List.map_cons, List.map_nil, Bool.cond_true, Bool.cond_false,
      List.prod_cons, List.prod_nil, mul_one]
    rw [e1, e3]
    group

end B0079
