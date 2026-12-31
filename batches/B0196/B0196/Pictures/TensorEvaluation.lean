module

public import B0196.Pictures.Values
public import B0196.Pictures.Monoidal

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram

noncomputable section

namespace Interpretation

variable {α V : Type*} {P : Presentation α} {G : α → Type*} [∀ s, Group (G s)]
  (M : Diagram.Interpretation P G V) [Inhabited V] {a b c d : List α}

def concatValues {m n : ℕ} (k : ℕ) (u : Values m V) (u' : Values n V) : Values (m + n) V
  | none => fun i => if i < k then u none i else u' none (i - k)
  | some j => Fin.addCases (fun i => u (some i)) (fun i => u' (some i)) j

omit [∀ s, Group (G s)] [Inhabited V] in
theorem concatValues_castAdd {m n : ℕ} (k : ℕ) (u : Values m V) (u' : Values n V) (j : Fin m) :
    concatValues k u u' (some (Fin.castAdd n j)) = u (some j) := by
  simp [concatValues]

omit [∀ s, Group (G s)] [Inhabited V] in
theorem concatValues_natAdd {m n : ℕ} (k : ℕ) (u : Values m V) (u' : Values n V) (j : Fin n) :
    concatValues k u u' (some (Fin.natAdd m j)) = u' (some j) := by
  simp [concatValues]

omit [∀ s, Group (G s)] [Inhabited V] in
theorem concatValues_tensorSource (Δ : Diagram P G a b) (Γ : Diagram P G c d)
    (u : Values Δ.cells V) (u' : Values Γ.cells V)
    (σ : Site (P.sourceWord a Δ.rule) ⊕ Site (P.sourceWord c Γ.rule)) :
    concatValues a.length u u' (tensorSource Δ Γ σ).1.1 (tensorSource Δ Γ σ).1.2 =
      Sum.elim (fun t => u t.1.1 t.1.2) (fun t => u' t.1.1 t.1.2) σ := by
  rcases σ with ⟨⟨_ | p, k⟩, hk⟩ | ⟨⟨_ | p, k⟩, hk⟩
  · change (if k < a.length then u none k else u' none (k - a.length)) = u none k
    simp [show k < a.length from hk]
  · exact concatValues_castAdd _ u u' p ▸ rfl
  · change (if a.length + k < a.length then u none (a.length + k)
      else u' none (a.length + k - a.length)) = u' none k
    simp
  · exact concatValues_natAdd _ u u' p ▸ rfl

omit [∀ s, Group (G s)] [Inhabited V] in
theorem concatValues_tensorTarget (Δ : Diagram P G a b) (Γ : Diagram P G c d)
    (v : Values Δ.cells V) (v' : Values Γ.cells V)
    (σ : Site (P.targetWord b Δ.rule) ⊕ Site (P.targetWord d Γ.rule)) :
    concatValues b.length v v' (tensorTarget Δ Γ σ).1.1 (tensorTarget Δ Γ σ).1.2 =
      Sum.elim (fun t => v t.1.1 t.1.2) (fun t => v' t.1.1 t.1.2) σ := by
  rcases σ with ⟨⟨_ | p, k⟩, hk⟩ | ⟨⟨_ | p, k⟩, hk⟩
  · change (if k < b.length then v none k else v' none (k - b.length)) = v none k
    simp [show k < b.length from hk]
  · exact concatValues_castAdd _ v v' p ▸ rfl
  · change (if b.length + k < b.length then v none (b.length + k)
      else v' none (b.length + k - b.length)) = v' none k
    simp
  · exact concatValues_natAdd _ v v' p ▸ rfl

def leftValues (w : Fin (a ++ c).length → V) : Fin a.length → V :=
  fun i => w ⟨i, by simp only [List.length_append]; omega⟩

def rightValues (w : Fin (a ++ c).length → V) : Fin c.length → V :=
  fun i => w ⟨a.length + i, by simp only [List.length_append]; omega⟩

def joinedValues (y : Fin b.length → V) (y' : Fin d.length → V) : Fin (b ++ d).length → V :=
  fun j => if h : (j : ℕ) < b.length then y ⟨j, h⟩
    else y' ⟨j - b.length, by have := j.isLt; simp only [List.length_append] at this; omega⟩

theorem evaluate_tensor (Δ : Diagram P G a b) (Γ : Diagram P G c d)
    (w : Fin (a ++ c).length → V) :
    M.evaluate (tensor Δ Γ) w =
      joinedValues (M.evaluate Δ (leftValues w)) (M.evaluate Γ (rightValues (a := a) w)) := by
  apply M.evaluate_eq
  obtain ⟨u, v, hu, hv, he, hc⟩ := M.evaluates Δ (leftValues w)
  obtain ⟨u', v', hu', hv', he', hc'⟩ := M.evaluates Γ (rightValues (a := a) w)
  refine ⟨concatValues a.length u u', concatValues b.length v v', fun i => ?_, fun j => ?_,
    fun s => ?_, fun k => ?_⟩
  · have hi : (i : ℕ) < a.length + c.length := by
      have := i.isLt
      change (i : ℕ) < (a ++ c).length at this
      simpa only [List.length_append] using this
    change (if (i : ℕ) < a.length then u none i else u' none (i - a.length)) = w i
    split_ifs with h
    · exact (hu ⟨i, h⟩).trans rfl
    · refine (hu' ⟨i - a.length, show (i : ℕ) - a.length < c.length by omega⟩).trans ?_
      exact congrArg w (Fin.ext (by simp only; omega))
  · have hj : (j : ℕ) < b.length + d.length := by
      have := j.isLt
      change (j : ℕ) < (b ++ d).length at this
      simpa only [List.length_append] using this
    change (if (j : ℕ) < b.length then v none j else v' none (j - b.length)) = _
    unfold joinedValues
    split_ifs with h
    · exact hv ⟨j, h⟩
    · exact hv' ⟨j - b.length, show (j : ℕ) - b.length < d.length by omega⟩
  · obtain ⟨σ, rfl⟩ := (tensorSource Δ Γ).surjective s
    change concatValues b.length v v' (tensorTarget Δ Γ (Equiv.sumCongr Δ.edge Γ.edge
        ((tensorSource Δ Γ).symm (tensorSource Δ Γ σ)))).1.1
      (tensorTarget Δ Γ (Equiv.sumCongr Δ.edge Γ.edge
        ((tensorSource Δ Γ).symm (tensorSource Δ Γ σ)))).1.2 =
      M.edgeMap (Sum.elim Δ.label Γ.label ((tensorSource Δ Γ).symm (tensorSource Δ Γ σ)))
        (concatValues a.length u u' (tensorSource Δ Γ σ).1.1 (tensorSource Δ Γ σ).1.2)
    rw [Equiv.symm_apply_apply, concatValues_tensorSource, concatValues_tensorTarget]
    rcases σ with t | t
    · exact he t
    · exact he' t
  · induction k using Fin.addCases with
    | left k =>
      intro i hi
      have hk := hc k i (by simpa [Presentation.sourceWord, tensor, tensorRule] using hi)
      erw [concatValues_castAdd, concatValues_castAdd]
      refine hk.trans ?_
      simp [tensor, tensorRule]
    | right k =>
      intro i hi
      have hk := hc' k i (by simpa [Presentation.sourceWord, tensor, tensorRule] using hi)
      erw [concatValues_natAdd, concatValues_natAdd]
      refine hk.trans ?_
      simp [tensor, tensorRule]

end Interpretation

end

end B0196
