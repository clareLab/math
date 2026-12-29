module

public import B0190.Pictures.Propagation
public import B0190.Pictures.MatrixTests
public import B0190.Groups.PermutationRank

@[expose] public section

namespace B0190

noncomputable section

open scoped Classical
open Statements Diagram Matrix

variable {k : Type*} [Field k] {D : ℕ}

def IsBasisColumn (A : GL (Fin D) k) (x y : Fin D) : Prop :=
  ∀ z, A.val z x = if z = y then 1 else 0

theorem IsBasisColumn.mul {A B : GL (Fin D) k} {x y z : Fin D}
    (h : IsBasisColumn A y z) (g : IsBasisColumn B x y) : IsBasisColumn (A * B) x z := by
  intro i
  rw [Units.val_mul, Matrix.mul_apply]
  simp [g _, h _]

theorem isBasisColumn_one (x : Fin D) : IsBasisColumn (1 : GL (Fin D) k) x x := by
  intro y
  rw [Units.val_one, Matrix.one_apply]

theorem isBasisColumn_perm (σ : Equiv.Perm (Fin D)) (x : Fin D) :
    IsBasisColumn ((pmatHom k).toHomUnits σ) x (σ x) := by
  intro y
  change B0062.pmat k σ y x = _
  by_cases h : σ x = y
  · simp [B0062.pmat_apply, h]
  · simp [B0062.pmat_apply, h, Ne.symm h]

theorem rank_basis_columns (A : GL (Fin D) k) (X : Finset (Fin D))
    (h : ∀ x ∈ X, ∃ y ∉ X, IsBasisColumn A x y) : X.card ≤ (A.val - 1).rank := by
  apply B0062.card_le_rank_of_diag _ _ id
  · intro x hx z hz hne
    obtain ⟨y, hy, he⟩ := h x hx
    have hh : z ≠ y := fun h => hy (h ▸ hz)
    simp [he z, hh, hne.symm]
  · intro x hx
    obtain ⟨y, hy, he⟩ := h x hx
    have hh : x ≠ y := fun h => hy (h ▸ hx)
    simp [he x, hh]

namespace Statements.Diagram.CutPermutations

open CutStep

variable {α I : Type*} {P : Presentation α} {G : α → Type*} {a b : List α}
  {M N : ℕ} {Δ : Diagram P G a b} {S : Finset (Fin Δ.cells)} {l : List (Fin Δ.cells)}
  {V : Type} {d : I → Fin (M + 1) → ℕ} [Fintype I] [Fintype V] [Nonempty V]
  {B : ∀ i, Δ.CellTable V d N i} (C : CutPermutations B D)
  (U : Site (P.sourceWord a Δ.rule) → Set V)
  (Q : Finset (Fin Δ.cells) → Fin Δ.cells → GL (Fin D) k)
  (hd : ∀ S, IsCommonMultiple (Assignments Δ V S) (LevelFibre d) D)
  (ha : ∀ i, (B i).Preserves U)
  (hq : ∀ S i, Δ.IsCut S → Δ.Ready S i → ∀ x, C.rectangleAt U S x →
    IsBasisColumn (Q S i)⁻¹ x ((C.perm S i)⁻¹ x))

def IsFinalBasisColumn (S : Finset (Fin Δ.cells)) (l : List (Fin Δ.cells)) (x : Fin D) :=
  ∃ y, C.rectangleAt U Finset.univ y ∧ IsBasisColumn (orderProduct Q S l)⁻¹ x y

include hd ha hq in
theorem card_not_isFinalBasisColumn (hs : Δ.IsCut S) (hl : Δ.CellOrder S l) :
    (Finset.univ.filter fun p => C.rectangleAt U S p ∧ ¬ C.IsFinalBasisColumn U Q S l p).card *
      (M + 1) ≤ l.length * D := by
  induction hl with
  | nil =>
    have hh (p) (hp : C.rectangleAt U Finset.univ p) : C.IsFinalBasisColumn U Q Finset.univ [] p :=
      ⟨p, hp, by rw [orderProduct, inv_one]; exact isBasisColumn_one _⟩
    have he : (Finset.univ.filter fun p => C.rectangleAt U Finset.univ p ∧
        ¬ C.IsFinalBasisColumn U Q Finset.univ [] p) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hp).2
      exact hb (hh p ha)
    rw [he, Finset.card_empty, zero_mul]
    exact Nat.zero_le _
  | @cons S i l hi _ ih =>
    let T := insert i S
    let E := Finset.univ.filter fun p => C.rectangleAt U S p ∧
      ¬ C.rectangleAt U T ((C.perm S i)⁻¹ p)
    let F := Finset.univ.filter fun p => C.rectangleAt U T p ∧ ¬ C.IsFinalBasisColumn U Q T l p
    have he : E.card * (M + 1) ≤ D := C.one_step U ⟨hs, hi, rfl⟩ (ha i) (hd S)
    have hk : (Finset.univ.filter fun p => C.rectangleAt U S p ∧
        ¬ C.IsFinalBasisColumn U Q S (i :: l) p) ⊆ E ∪ F.image (C.perm S i) := by
      intro p hp
      obtain ⟨hp', hn⟩ := (Finset.mem_filter.mp hp).2
      by_cases h : C.rectangleAt U T ((C.perm S i)⁻¹ p)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, ?_⟩, Equiv.apply_symm_apply _ _⟩)
        rintro ⟨y, hy, hy'⟩
        apply hn
        refine ⟨y, hy, ?_⟩
        rw [orderProduct, _root_.mul_inv_rev]
        exact hy'.mul (hq S i hs hi p hp')
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp', h⟩)
    have h := (Finset.card_le_card hk).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_image_le _))
    apply le_trans (Nat.mul_le_mul_right _ h)
    rw [add_mul, List.length_cons, Nat.succ_mul, add_comm _ D]
    exact Nat.add_le_add he (ih (hs.insert hi))

end Statements.Diagram.CutPermutations

end

end B0190
