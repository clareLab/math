module

public import B0190.Pictures.Edges
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace B0190.Statements.Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} {a b : List α}
  (Δ : Diagram P G a b)

def IsCut (S : Finset (Fin Δ.cells)) : Prop :=
  ∀ (s : Site (P.sourceWord a Δ.rule)) i j, s.val.1 = some i →
    (Δ.edge s).val.1 = some j → j ∈ S → i ∈ S

def Ready (S : Finset (Fin Δ.cells)) (j : Fin Δ.cells) : Prop :=
  j ∉ S ∧ ∀ (s : Site (P.sourceWord a Δ.rule)) i, s.val.1 = some i →
    (Δ.edge s).val.1 = some j → i ∈ S

inductive CellOrder (Δ : Diagram P G a b) : Finset (Fin Δ.cells) → List (Fin Δ.cells) → Prop
  | nil : CellOrder Δ Finset.univ []
  | cons {S i l} : Δ.Ready S i → CellOrder Δ (insert i S) l →
      CellOrder Δ S (i :: l)

variable {Δ} {S : Finset (Fin Δ.cells)} {i j : Fin Δ.cells} {l r : List (Fin Δ.cells)}

theorem isCut_empty (Δ : Diagram P G a b) : Δ.IsCut ∅ := by
  intro _ _ _ _ _ h
  simp at h

theorem IsCut.insert (h : Δ.IsCut S) (hi : Δ.Ready S i) : Δ.IsCut (insert i S) := by
  intro s u v hu hv hmem
  apply Finset.mem_insert_of_mem
  rcases Finset.mem_insert.mp hmem with rfl | hv'
  · exact hi.2 s u hu hv
  · exact h s u v hu hv hv'

theorem Ready.insert_of_ne (hi : Δ.Ready S i) (hne : i ≠ j) : Δ.Ready (insert j S) i :=
  ⟨by simp [hne, hi.1], fun s u hu hv => Finset.mem_insert_of_mem (hi.2 s u hu hv)⟩

theorem exists_ready (h : S ≠ Finset.univ) : ∃ i, Δ.Ready S i := by
  obtain ⟨d, hd⟩ := Δ.acyclic
  have hn : Sᶜ.Nonempty := by
    by_contra he
    apply h
    ext x
    simp only [Finset.mem_univ, iff_true]
    by_contra hx
    exact he ⟨x, Finset.mem_compl.mpr hx⟩
  obtain ⟨j, hj, hm⟩ := Finset.exists_min_image _ d hn
  refine ⟨j, Finset.mem_compl.mp hj, ?_⟩
  intro s i hi hj'
  by_contra hn'
  exact (not_lt.mpr (hm i (Finset.mem_compl.mpr hn'))) (hd s i j hi hj')

theorem exists_cellOrder (Δ : Diagram P G a b) (S : Finset (Fin Δ.cells)) :
    ∃ l, Δ.CellOrder S l := by
  by_cases hs : S = Finset.univ
  · subst S
    exact ⟨_, .nil⟩
  obtain ⟨i, hi⟩ := exists_ready (Δ := Δ) hs
  obtain ⟨l, hl⟩ := exists_cellOrder Δ (insert i S)
  exact ⟨_, .cons hi hl⟩
termination_by Sᶜ.card
decreasing_by
  rw [Finset.card_compl, Finset.card_compl, Finset.card_insert_of_notMem hi.1]
  have h := Finset.card_le_univ (insert i S)
  rw [Finset.card_insert_of_notMem hi.1] at h
  omega

theorem CellOrder.length (h : Δ.CellOrder S l) : l.length + S.card = Δ.cells := by
  induction h with
  | nil => simp
  | cons hi _ ih =>
    rw [Finset.card_insert_of_notMem hi.1] at ih
    rw [List.length_cons]
    omega

inductive Exchanges (Δ : Diagram P G a b) :
    Finset (Fin Δ.cells) → List (Fin Δ.cells) → List (Fin Δ.cells) → ℕ → Prop
  | refl {S : _} {l : _} : Δ.CellOrder S l → Exchanges Δ S l l 0
  | cons {S : _} {i : _} {l r : _} {n : ℕ} : Δ.Ready S i → Exchanges Δ (insert i S) l r n →
      Exchanges Δ S (i :: l) (i :: r) n
  | swap {S : _} {i j : _} {l : _} : Δ.Ready S i → Δ.Ready S j → i ≠ j →
      Δ.CellOrder (insert j (insert i S)) l → Exchanges Δ S (i :: j :: l) (j :: i :: l) 1
  | trans {S : _} {l m r : _} {n k : ℕ} : Exchanges Δ S l m n →
      Exchanges Δ S m r k →
      Exchanges Δ S l r (n + k)

theorem CellOrder.move_first (hl : Δ.CellOrder S l) (hi : Δ.Ready S i) :
    ∃ r n, Δ.CellOrder (insert i S) r ∧ Δ.Exchanges S l (i :: r) n ∧ n < l.length := by
  induction hl with
  | nil => exact (hi.1 (Finset.mem_univ i)).elim
  | @cons S j l hj ht ih =>
    by_cases h : i = j
    · subst j
      exact ⟨l, 0, ht, .refl (.cons hi ht), by simp⟩
    obtain ⟨r, n, hr, he, hn⟩ := ih (hi.insert_of_ne h)
    refine ⟨j :: r, n + 1, .cons (hj.insert_of_ne (Ne.symm h)) ?_,
      .trans (.cons hj he) (.swap hj hi (Ne.symm h) hr), by simpa using hn⟩
    rw [Finset.insert_comm]
    exact hr

theorem CellOrder.exchanges (hl : Δ.CellOrder S l) (hr : Δ.CellOrder S r) :
    ∃ n, Δ.Exchanges S l r n ∧ 2 * n ≤ r.length * (r.length - 1) := by
  induction hr generalizing l with
  | nil =>
    cases hl with
    | nil => exact ⟨0, .refl .nil, by simp⟩
    | cons h => exact (h.1 (Finset.mem_univ _)).elim
  | @cons S i r hi ht ih =>
    obtain ⟨m, k, hm, he, hk⟩ := hl.move_first hi
    obtain ⟨n, hn, hb⟩ := ih hm
    refine ⟨k + n, .trans he (.cons hi hn), ?_⟩
    have h₁ := hl.length
    have h₂ := ht.length
    rw [Finset.card_insert_of_notMem hi.1] at h₂
    rw [List.length_cons, Nat.add_sub_cancel]
    have h₃ : r.length * (r.length - 1) + r.length = r.length * r.length := by
      cases r.length with
      | zero => simp
      | succ t => simp only [Nat.succ_sub_one, Nat.mul_succ]
    rw [Nat.add_mul, one_mul]
    omega

end B0190.Statements.Diagram
