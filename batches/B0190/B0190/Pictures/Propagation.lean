module

public import B0190.Pictures.CutRectangles

@[expose] public section

namespace B0190.Statements.Diagram.CutPermutations

noncomputable section

open scoped Classical
open CutStep B0062

variable {α I : Type*} {P : Presentation α} {G : α → Type*} {a b : List α}
  {M D N : ℕ} {Δ : Diagram P G a b} {S : Finset (Fin Δ.cells)} {l : List (Fin Δ.cells)}
  {V : Type} {d : I → Fin (M + 1) → ℕ} [Fintype I] [Fintype V] [Nonempty V]
  {B : ∀ i, Δ.CellTable V d N i} (C : CutPermutations B D)
  (U : Site (P.sourceWord a Δ.rule) → Set V)
  (hd : ∀ S, IsCommonMultiple (Assignments Δ V S) (LevelFibre d) D)
  (ha : ∀ i, (B i).Preserves U)

def failures (S : Finset (Fin Δ.cells)) (l : List (Fin Δ.cells)) : Finset (Fin D) :=
  Finset.univ.filter fun p => C.rectangleAt U S p ∧
    ¬ C.rectangleAt U Finset.univ ((orderProduct C.perm S l)⁻¹ p)

include hd ha in
theorem card_failures (hs : Δ.IsCut S) (hl : Δ.CellOrder S l) :
    (C.failures U S l).card * (M + 1) ≤ l.length * D := by
  induction hl with
  | nil => simp [failures, orderProduct]
  | @cons S i l hi _ ih =>
    let T := insert i S
    let E := Finset.univ.filter fun p => C.rectangleAt U S p ∧
      ¬ C.rectangleAt U T ((C.perm S i)⁻¹ p)
    have he : E.card * (M + 1) ≤ D := C.one_step U ⟨hs, hi, rfl⟩ (ha i) (hd S)
    have hk : C.failures U S (i :: l) ⊆ E ∪ (C.failures U T l).image (C.perm S i) := by
      intro p hp
      obtain ⟨hp', hn⟩ := (Finset.mem_filter.mp hp).2
      rw [orderProduct, mul_inv_rev, Equiv.Perm.mul_apply] at hn
      by_cases h : C.rectangleAt U T ((C.perm S i)⁻¹ p)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hn⟩, Equiv.apply_symm_apply _ _⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp', h⟩)
    have h := (Finset.card_le_card hk).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_image_le _))
    apply le_trans (Nat.mul_le_mul_right _ h)
    rw [add_mul, List.length_cons, Nat.succ_mul, add_comm _ D]
    exact Nat.add_le_add he (ih (hs.insert hi))

include hd ha in
theorem fixCount_bound (hl : Δ.CellOrder ∅ l) (e : Equiv.Perm (Fin D))
    (hsep : ∀ p, C.rectangleAt U Finset.univ p → ¬ C.rectangleAt U ∅ (e⁻¹ p)) :
    let m := (Finset.univ.filter (C.rectangleAt U ∅)).card
    (fixCount (orderProduct C.perm ∅ l * e) + m) * (M + 1) ≤
      D * (M + 1) + Δ.cells * D := by
  let σ := orderProduct C.perm ∅ l * e
  let A := Finset.univ.filter (C.rectangleAt U ∅)
  let F := Finset.univ.filter fun p => σ p = p
  have hh : F ∩ A ⊆ C.failures U ∅ l := by
    intro p hp
    obtain ⟨hf, hp'⟩ := Finset.mem_inter.mp hp
    have hu := (Finset.mem_filter.mp hp').2
    have he : σ⁻¹ p = p := by
      exact σ.symm_apply_eq.mpr (Finset.mem_filter.mp hf).2.symm
    unfold σ at he
    rw [mul_inv_rev, Equiv.Perm.mul_apply] at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, fun h => hsep _ h (by rwa [he])⟩
  have hb := C.card_failures U hd ha Δ.isCut_empty hl
  have hl' : l.length = Δ.cells := by simpa using hl.length
  rw [hl'] at hb
  have he := Finset.card_le_univ (F ∪ A)
  rw [Fintype.card_fin] at he
  change (F.card + A.card) * (M + 1) ≤ _
  rw [← Finset.card_union_add_card_inter, add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ he)
    ((Nat.mul_le_mul_right _ (Finset.card_le_card hh)).trans hb)

end

end B0190.Statements.Diagram.CutPermutations
