module

public import B0190.Pictures.EdgeValues

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep

variable {α I : Type*} {P : Presentation α} {G : α → Type*} {a b : List α}
  {V : Type} {M D N : ℕ} {d : I → Fin (M + 1) → ℕ} {Δ : Diagram P G a b}

inductive EvaluationPath (A : ∀ i, Δ.CellTable V d N i) (u : Δ.EdgeValues V) :
    List (Fin Δ.cells) → Auxiliary d → Auxiliary d → Prop
  | nil (p) : EvaluationPath A u [] p p
  | cons {i l p q r} : (A i).Applies u p q → EvaluationPath A u l q r →
      EvaluationPath A u (i :: l) p r

variable {S T : Finset (Fin Δ.cells)} {l : List (Fin Δ.cells)}
  {A : ∀ i, Δ.CellTable V d N i} {u v : Δ.EdgeValues V} {p q : Auxiliary d}

theorem EvaluationPath.congr (h : EvaluationPath A u l p q) (hl : Δ.CellOrder S l)
    (hs : Δ.IsCut S) (he : ∀ w, (∀ i, (Δ.edge w).val.1 = some i → i ∉ S) → u w = v w) :
    EvaluationPath A v l p q := by
  induction hl generalizing p with
  | nil =>
    cases h
    exact .nil _
  | @cons S i l hi _ ih =>
    cases h with
    | cons h ht =>
      apply EvaluationPath.cons _ (ih ht (hs.insert hi) fun w hw =>
        he w fun j hj hj' => hw j hj (Finset.mem_insert_of_mem hj'))
      have hx : Δ.inputValues i u = Δ.inputValues i v := by
        funext j
        apply he
        intro k hk
        simp at hk
        exact hk ▸ hi.1
      have hy : Δ.outputValues i u = Δ.outputValues i v := by
        funext j
        exact he _ (hs.target_notMem hi.1 _ rfl)
      unfold CellTable.Applies at h ⊢
      rwa [← hx, ← hy]

namespace CutPermutations

variable [Fintype I] [Fintype V] (C : CutPermutations A D)

abbrev state (S : Finset (Fin Δ.cells)) (x : Fin D) := (C.index S).symm x

def Solves (S : Finset (Fin Δ.cells)) (l : List (Fin Δ.cells)) (x y : Fin D) : Prop :=
  ∃ u : Δ.EdgeValues V, (C.state S x).1.1 = Δ.restrictValues u S ∧
    (C.state Finset.univ y).1.1 = Δ.restrictValues u Finset.univ ∧
    EvaluationPath A u l (C.state S x).1.2 (C.state Finset.univ y).1.2 ∧
    (C.state Finset.univ y).2.val = (C.state S x).2.val

theorem inv_orderProduct_apply_eq (hs : Δ.IsCut S) (hl : Δ.CellOrder S l) (x y : Fin D)
    (h : C.Solves S l x y) : (orderProduct C.perm S l)⁻¹ x = y := by
  obtain ⟨u, hx, hy, hp, hc⟩ := h
  induction hl generalizing x with
  | nil =>
    have he : (C.state Finset.univ x).1.2 = (C.state Finset.univ y).1.2 := by
      generalize (C.state Finset.univ x).1.2 = a at hp ⊢
      generalize (C.state Finset.univ y).1.2 = b at hp ⊢
      cases hp
      rfl
    change x = y
    exact (C.index Finset.univ).symm.injective
      (copies_ext D _ _ (Prod.ext (hx.trans hy.symm) he) hc.symm)
  | @cons S i l hi _ ih =>
    have h : Δ.CutStep S i (insert i S) := ⟨hs, hi, rfl⟩
    obtain ⟨F, hf, he⟩ := C.action h
    have hh : C.state (insert i S) ((C.perm S i)⁻¹ x) = F (C.state S x) := by
      apply (C.index _).injective
      simp only [state, Equiv.apply_symm_apply, ← he]
    cases hp with
    | cons ht htl =>
      obtain ⟨h₁, h₂, h₃⟩ := ht.step h hf _ hx
      rw [orderProduct, mul_inv_rev, Equiv.Perm.mul_apply]
      apply ih (hs.insert hi)
      · rw [hh, h₁]
      · rw [hh, h₂]
        exact htl
      · rw [hh, h₃, hc]

end CutPermutations

end

end B0190.Statements.Diagram
