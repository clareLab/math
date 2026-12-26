-- Modified for clarelab/math batch B0062: adapted from
-- GroupApproximation/Sofic/FreeGroupResiduallyFinite.lean of SauersML/group-approximation
-- (Apache-2.0), commit 3f71a3a50735aa2e0557e087760fb2bde109d95b; see NOTICE.
module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Group.End
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace B0062

namespace FreeWord

open scoped Classical

noncomputable section

variable {α : Type*} (L : List (α × Bool))

def PlusAt (a : α) (i : ℕ) : Prop :=
  ∃ h : i < L.length, L[i]'h = (a, true)

def MinusAt (a : α) (i : ℕ) : Prop :=
  ∃ h : i < L.length, L[i]'h = (a, false)

theorem not_plus_minus (hred : FreeGroup.IsReduced L) {a : α} {i : ℕ}
    (h1 : PlusAt L a i) (h2 : MinusAt L a (i + 1)) : False := by
  obtain ⟨hi1, hget1⟩ := h1
  obtain ⟨hi2, hget2⟩ := h2
  have hc := List.IsChain.getElem hred i hi2
  rw [hget1, hget2] at hc
  simpa using hc rfl

theorem not_minus_plus (hred : FreeGroup.IsReduced L) {a : α} {i : ℕ}
    (h1 : MinusAt L a i) (h2 : PlusAt L a (i + 1)) : False := by
  obtain ⟨hi1, hget1⟩ := h1
  obtain ⟨hi2, hget2⟩ := h2
  have hc := List.IsChain.getElem hred i hi2
  rw [hget1, hget2] at hc
  simpa using hc rfl

def IsSource (a : α) (x : Fin (L.length + 1)) : Prop :=
  (x.val < L.length ∧ PlusAt L a (L.length - 1 - x.val)) ∨
    (0 < x.val ∧ MinusAt L a (L.length - x.val))

def IsTarget (a : α) (y : Fin (L.length + 1)) : Prop :=
  (0 < y.val ∧ PlusAt L a (L.length - y.val)) ∨
    (y.val < L.length ∧ MinusAt L a (L.length - 1 - y.val))

def fwd (a : α) (x : Fin (L.length + 1)) : Fin (L.length + 1) :=
  if h : x.val < L.length ∧ PlusAt L a (L.length - 1 - x.val) then
    ⟨x.val + 1, by omega⟩
  else if h' : 0 < x.val ∧ MinusAt L a (L.length - x.val) then
    ⟨x.val - 1, by omega⟩
  else x

def bwd (a : α) (y : Fin (L.length + 1)) : Fin (L.length + 1) :=
  if h : 0 < y.val ∧ PlusAt L a (L.length - y.val) then
    ⟨y.val - 1, by omega⟩
  else if h' : y.val < L.length ∧ MinusAt L a (L.length - 1 - y.val) then
    ⟨y.val + 1, by omega⟩
  else y

variable {L}

theorem fwd_mem_target (hred : FreeGroup.IsReduced L) (a : α)
    {x : Fin (L.length + 1)} (hx : IsSource L a x) :
    IsTarget L a (fwd L a x) := by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [fwd, dite_eq_left ⟨h1, h2⟩]
    exact Or.inl ⟨Nat.succ_pos _,
      by rwa [show L.length - (x.val + 1) = L.length - 1 - x.val from by omega]⟩
  · have hneg : ¬ (x.val < L.length ∧ PlusAt L a (L.length - 1 - x.val)) := by
      rintro ⟨hc1, hc2⟩
      exact not_plus_minus L hred hc2
        (by rwa [show (L.length - 1 - x.val) + 1 = L.length - x.val from by omega])
    rw [fwd, dite_eq_right hneg, dite_eq_left ⟨h1, h2⟩]
    refine Or.inr ⟨by show x.val - 1 < L.length; omega, ?_⟩
    rwa [show L.length - 1 - (x.val - 1) = L.length - x.val from by omega]

theorem bwd_mem_source (hred : FreeGroup.IsReduced L) (a : α)
    {y : Fin (L.length + 1)} (hy : IsTarget L a y) :
    IsSource L a (bwd L a y) := by
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [bwd, dite_eq_left ⟨h1, h2⟩]
    refine Or.inl ⟨by show y.val - 1 < L.length; omega, ?_⟩
    rwa [show L.length - 1 - (y.val - 1) = L.length - y.val from by omega]
  · have hneg : ¬ (0 < y.val ∧ PlusAt L a (L.length - y.val)) := by
      rintro ⟨-, hpl⟩
      exact not_minus_plus L hred h2
        (by rwa [show (L.length - 1 - y.val) + 1 = L.length - y.val from by omega])
    rw [bwd, dite_eq_right hneg, dite_eq_left ⟨h1, h2⟩]
    exact Or.inr ⟨Nat.succ_pos _,
      by rwa [show L.length - (y.val + 1) = L.length - 1 - y.val from by omega]⟩

theorem bwd_fwd (hred : FreeGroup.IsReduced L) (a : α)
    {x : Fin (L.length + 1)} (hx : IsSource L a x) :
    bwd L a (fwd L a x) = x := by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [fwd, dite_eq_left ⟨h1, h2⟩, bwd,
      dite_eq_left ⟨Nat.succ_pos _,
        by rwa [show L.length - (x.val + 1) = L.length - 1 - x.val from by omega]⟩]
    exact Fin.ext (by show x.val + 1 - 1 = x.val; omega)
  · have hneg : ¬ (x.val < L.length ∧ PlusAt L a (L.length - 1 - x.val)) := by
      rintro ⟨hc1, hc2⟩
      exact not_plus_minus L hred hc2
        (by rwa [show (L.length - 1 - x.val) + 1 = L.length - x.val from by omega])
    rw [fwd, dite_eq_right hneg, dite_eq_left ⟨h1, h2⟩, bwd]
    have hneg' : ¬ (0 < (x.val - 1 : ℕ) ∧ PlusAt L a (L.length - (x.val - 1))) := by
      rintro ⟨-, hpl⟩
      exact not_minus_plus L hred h2
        (by rwa [show L.length - (x.val - 1) = (L.length - x.val) + 1 from by omega] at hpl)
    rw [dite_eq_right hneg',
      dite_eq_left ⟨by show x.val - 1 < L.length; omega,
        by rwa [show L.length - 1 - (x.val - 1) = L.length - x.val from by omega]⟩]
    exact Fin.ext (by show x.val - 1 + 1 = x.val; omega)

theorem fwd_bwd (hred : FreeGroup.IsReduced L) (a : α)
    {y : Fin (L.length + 1)} (hy : IsTarget L a y) :
    fwd L a (bwd L a y) = y := by
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [bwd, dite_eq_left ⟨h1, h2⟩, fwd,
      dite_eq_left ⟨by show y.val - 1 < L.length; omega,
        by rwa [show L.length - 1 - (y.val - 1) = L.length - y.val from by omega]⟩]
    exact Fin.ext (by show y.val - 1 + 1 = y.val; omega)
  · have hneg : ¬ (0 < y.val ∧ PlusAt L a (L.length - y.val)) := by
      rintro ⟨-, hpl⟩
      exact not_minus_plus L hred h2
        (by rwa [show (L.length - 1 - y.val) + 1 = L.length - y.val from by omega])
    rw [bwd, dite_eq_right hneg, dite_eq_left ⟨h1, h2⟩, fwd]
    have hneg' : ¬ ((y.val + 1 : ℕ) < L.length ∧ PlusAt L a (L.length - 1 - (y.val + 1))) := by
      rintro ⟨hc1, hc2⟩
      exact not_plus_minus L hred hc2
        (by rwa [show (L.length - 1 - (y.val + 1)) + 1 = L.length - 1 - y.val from by omega])
    rw [dite_eq_right hneg',
      dite_eq_left ⟨Nat.succ_pos _,
        by rwa [show L.length - (y.val + 1) = L.length - 1 - y.val from by omega]⟩]
    exact Fin.ext (by show y.val + 1 - 1 = y.val; omega)

def sourceTargetEquiv (hred : FreeGroup.IsReduced L) (a : α) :
    {x : Fin (L.length + 1) // IsSource L a x} ≃ {y : Fin (L.length + 1) // IsTarget L a y} where
  toFun x := ⟨fwd L a x.1, fwd_mem_target hred a x.2⟩
  invFun y := ⟨bwd L a y.1, bwd_mem_source hred a y.2⟩
  left_inv x := Subtype.ext (bwd_fwd hred a x.2)
  right_inv y := Subtype.ext (fwd_bwd hred a y.2)

theorem card_compl_eq (hred : FreeGroup.IsReduced L) (a : α) :
    Fintype.card {x : Fin (L.length + 1) // ¬ IsSource L a x} =
      Fintype.card {y : Fin (L.length + 1) // ¬ IsTarget L a y} := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
    Fintype.card_congr (sourceTargetEquiv hred a)]

def letterPerm (hred : FreeGroup.IsReduced L) (a : α) : Equiv.Perm (Fin (L.length + 1)) :=
  (Equiv.sumCompl (IsSource L a)).symm.trans
    (((sourceTargetEquiv hred a).sumCongr
        (Fintype.equivOfCardEq (card_compl_eq hred a))).trans
      (Equiv.sumCompl (IsTarget L a)))

theorem letterPerm_apply_of_isSource (hred : FreeGroup.IsReduced L)
    (a : α) {x : Fin (L.length + 1)} (hx : IsSource L a x) :
    letterPerm hred a x = fwd L a x := by
  rw [letterPerm, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.sumCompl_symm_apply_of_pos hx]
  rfl

theorem letterPerm_symm_apply_of_isTarget (hred : FreeGroup.IsReduced L)
    (a : α) {y : Fin (L.length + 1)} (hy : IsTarget L a y) :
    (letterPerm hred a).symm y = bwd L a y := by
  rw [letterPerm, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    Equiv.sumCompl_symm_apply_of_pos hy]
  rfl

variable (L)

def toLetterPerm (hred : FreeGroup.IsReduced L) (x : α × Bool) :
    Equiv.Perm (Fin (L.length + 1)) :=
  cond x.2 (letterPerm hred x.1) (letterPerm hred x.1)⁻¹

variable {L}

theorem toLetterPerm_getElem_apply (hred : FreeGroup.IsReduced L)
    {k : ℕ} (hk : k < L.length) {x y : Fin (L.length + 1)}
    (hx : x.val = L.length - 1 - k) (hy : y.val = L.length - k) :
    toLetterPerm L hred (L[k]'hk) x = y := by
  cases hb : (L[k]'hk).2 with
  | true =>
      simp only [toLetterPerm, hb, Bool.cond_true]
      have hplus : PlusAt L (L[k]'hk).1 k := ⟨hk, by rw [← hb]⟩
      have hc : x.val < L.length ∧ PlusAt L (L[k]'hk).1 (L.length - 1 - x.val) :=
        ⟨by omega, by
          rw [hx, show L.length - 1 - (L.length - 1 - k) = k from by omega]
          exact hplus⟩
      rw [letterPerm_apply_of_isSource hred _ (Or.inl hc), fwd, dite_eq_left hc]
      exact Fin.ext (by show x.val + 1 = y.val; omega)
  | false =>
      simp only [toLetterPerm, hb, Bool.cond_false]
      have hminus : MinusAt L (L[k]'hk).1 k := ⟨hk, by rw [← hb]⟩
      have hc : x.val < L.length ∧ MinusAt L (L[k]'hk).1 (L.length - 1 - x.val) :=
        ⟨by omega, by
          rw [hx, show L.length - 1 - (L.length - 1 - k) = k from by omega]
          exact hminus⟩
      have hneg : ¬ (0 < x.val ∧ PlusAt L (L[k]'hk).1 (L.length - x.val)) := by
        rintro ⟨-, hpl⟩
        exact not_minus_plus L hred hminus
          (by rwa [show L.length - x.val = k + 1 from by omega] at hpl)
      rw [show (letterPerm hred (L[k]'hk).1)⁻¹ = (letterPerm hred (L[k]'hk).1).symm from rfl,
        letterPerm_symm_apply_of_isTarget hred _ (Or.inr hc), bwd, dite_eq_right hneg,
        dite_eq_left hc]
      exact Fin.ext (by show x.val + 1 = y.val; omega)

theorem prod_map_drop_apply (hred : FreeGroup.IsReduced L) :
    ∀ j : ℕ, ∀ hj : j ≤ L.length,
      ((L.drop (L.length - j)).map (toLetterPerm L hred)).prod ⟨0, Nat.succ_pos _⟩ =
        ⟨j, by omega⟩ := by
  intro j
  induction j with
  | zero =>
      intro _
      rw [Nat.sub_zero, List.drop_length]
      rfl
  | succ j ih =>
      intro hj
      have hk : L.length - (j + 1) < L.length := by omega
      rw [List.drop_eq_getElem_cons hk, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
        show L.length - (j + 1) + 1 = L.length - j from by omega, ih (by omega)]
      exact toLetterPerm_getElem_apply hred hk
        (by show j = L.length - 1 - (L.length - (j + 1)); omega)
        (by show j + 1 = L.length - (L.length - (j + 1)); omega)

def wordHom (hred : FreeGroup.IsReduced L) : FreeGroup α →* Equiv.Perm (Fin (L.length + 1)) :=
  FreeGroup.lift fun a => letterPerm hred a

theorem wordHom_apply_zero (w : FreeGroup α) :
    wordHom (L := w.toWord) FreeGroup.isReduced_toWord w ⟨0, Nat.succ_pos _⟩ =
      ⟨w.toWord.length, Nat.lt_succ_self _⟩ := by
  have hkey : wordHom (L := w.toWord) FreeGroup.isReduced_toWord
      (FreeGroup.mk w.toWord) ⟨0, Nat.succ_pos _⟩ = ⟨w.toWord.length, Nat.lt_succ_self _⟩ := by
    rw [wordHom, FreeGroup.lift_mk]
    have h := prod_map_drop_apply (L := w.toWord) FreeGroup.isReduced_toWord w.toWord.length le_rfl
    rwa [Nat.sub_self, List.drop_zero] at h
  rwa [FreeGroup.mk_toWord] at hkey

theorem wordHom_ne_one (w : FreeGroup α) (hw : w ≠ 1) :
    wordHom (L := w.toWord) FreeGroup.isReduced_toWord w ≠ 1 := by
  intro hcon
  have h0 := wordHom_apply_zero w
  rw [hcon, Equiv.Perm.one_apply] at h0
  have hlen : (0 : ℕ) = w.toWord.length := congrArg Fin.val h0
  exact hw (FreeGroup.toWord_eq_nil_iff.mp (List.length_eq_zero_iff.mp hlen.symm))

end

end FreeWord

theorem freeGroup_exists_hom_perm_ne_one {α : Type*} (w : FreeGroup α) (hw : w ≠ 1) :
    ∃ (n : ℕ) (φ : FreeGroup α →* Equiv.Perm (Fin n)), φ w ≠ 1 := by
  classical
  exact ⟨_, FreeWord.wordHom (L := w.toWord) FreeGroup.isReduced_toWord,
    FreeWord.wordHom_ne_one w hw⟩

private theorem exists_hom_sum {α : Type*} {n₁ n₂ : ℕ} (φ₁ : FreeGroup α →* Equiv.Perm (Fin n₁))
    (φ₂ : FreeGroup α →* Equiv.Perm (Fin n₂)) :
    ∃ φ : FreeGroup α →* Equiv.Perm (Fin (n₁ + n₂)), ∀ w, φ w = 1 → φ₁ w = 1 ∧ φ₂ w = 1 := by
  refine ⟨finSumFinEquiv.permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp (φ₁.prod φ₂)), fun w hw => ?_⟩
  have h1 : Equiv.Perm.sumCongrHom _ _ (φ₁ w, φ₂ w) = Equiv.Perm.sumCongrHom _ _ 1 := by
    apply finSumFinEquiv.permCongrHom.injective
    rw [map_one, map_one]
    exact hw
  exact Prod.mk_eq_one.mp (Equiv.Perm.sumCongrHom_injective h1)

theorem freeGroup_exists_hom_perm_forall_ne_one {α : Type*} (W : Finset (FreeGroup α))
    (hW : ∀ w ∈ W, w ≠ 1) :
    ∃ (n : ℕ) (φ : FreeGroup α →* Equiv.Perm (Fin n)), ∀ w ∈ W, φ w ≠ 1 := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨0, 1, fun w hw => absurd hw (Finset.notMem_empty w)⟩
  | insert a s _ ih =>
    obtain ⟨n₁, φ₁, h₁⟩ := freeGroup_exists_hom_perm_ne_one a (hW a (Finset.mem_insert_self a s))
    obtain ⟨n₂, φ₂, h₂⟩ := ih (fun w hw => hW w (Finset.mem_insert_of_mem hw))
    obtain ⟨φ, hφ⟩ := exists_hom_sum φ₁ φ₂
    refine ⟨n₁ + n₂, φ, fun w hw h1 => ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact h₁ (hφ _ h1).1
    · exact h₂ w hw' (hφ w h1).2

end B0062
