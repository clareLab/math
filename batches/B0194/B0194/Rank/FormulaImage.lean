module

public import B0194.Rank.FormulaBlocks
public import B0194.Rank.RelationInequalities

@[expose] public noncomputable section

namespace B0194.PP

open Matrix

universe u

variable {R : Type u} [Ring R] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  (p : SylvesterRank R) (A : Matrix ι κ R) (B : Matrix ι μ R) {P : Formula R κ}

def outputRelation (P : Formula R κ) : Relation R κ ι :=
  fun M x y => P M x ∧ ∃ z, act A x + act B z = y

theorem definable_outputRelation (hp : Definable P) :
    Definable (graph (outputRelation A B P)) := by
  classical
  have he : graph (outputRelation A B P) =
      (fun M x => P M (x ∘ Sum.inl)) ⊓ system (fromCols A (-(1 : Matrix ι ι R))) B := by
    funext M x
    have h (y : Tuple M ι) : act (-(1 : Matrix ι ι R)) y = -y := by
      ext i
      simp [act, Matrix.one_apply, ite_smul]
    apply propext
    change (_ ∧ ∃ _, _ = _) ↔ (_ ∧ ∃ _, _ = _)
    refine and_congr_right fun _ => exists_congr fun z => ?_
    rw [cols_act, h, add_right_comm, ← sub_eq_add_neg, sub_eq_zero]
  rw [he]
  exact (hp.substitute (coordinates Sum.inl)).inf (definable_system _ _)

theorem length_output (hp : Definable P) :
    length p (image (outputRelation A B P)) =
      length p P + p.rankOf B - length p (P ⊓ system A B) := by
  have ht := definable_outputRelation A B hp
  have hd : domain (outputRelation A B P) = P := by
    funext M x
    exact propext ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨_, hx, 0, rfl⟩⟩
  have hv : vertical (outputRelation A B P) = image (linearRelation B) := by
    funext M y
    simp [vertical, outputRelation, hp.zero, image, linearRelation]
  have hk : kernel (outputRelation A B P) = P ⊓ system A B := rfl
  have h := (split_image p ht).2.2.symm.trans (split_domain p ht).2.2
  rw [hd, hv, hk, show length p (image (linearRelation B)) = p.rankOf B from
    rank_ofMatrix p B] at h
  exact eq_sub_iff_add_eq.mpr h

theorem length_output_le (hp : Definable P) {Q : Formula R ι} (hq : Definable Q)
    (ha : ∀ M x, P M x → Q M (act A x)) (hb : ∀ M x, Q M (act B x)) :
    length p P + p.rankOf B - length p (P ⊓ system A B) ≤ length p Q := by
  rw [← length_output p A B hp]
  apply length_mono p (split_image p (definable_outputRelation A B hp)).1 hq
  rintro M _ ⟨x, hx, z, rfl⟩
  exact hq.add (ha M x hx) (hb M z)

theorem codim_proj {X : Formula R (κ ⊕ μ)} (hx : Definable X) :
    (Fintype.card κ : ℝ) - length p (proj X) ≤ Fintype.card (κ ⊕ μ) - length p X := by
  obtain ⟨_, hf, he⟩ := split p hx
  rw [he, Fintype.card_sum, Nat.cast_add]
  linarith [(length_bounds p hf).2]

end B0194.PP
