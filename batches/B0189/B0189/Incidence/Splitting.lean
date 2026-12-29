module

public import B0189.Incidence.DiagonalRank

@[expose] public section

namespace B0189.Length

open CategoryTheory CategoryTheory.Limits

variable {C : Type} [SmallCategory C] [Abelian C] {W D : C} {ι : Type}
  {T : W ⟶ W} {a b : W ⟶ D} {u v : D ⟶ W} {P Q : End D}

structure IsSplitting (T : W ⟶ W) (a : W ⟶ D) (u : D ⟶ W) (P : End D) : Prop where
  split : ∃ (z : image T ⟶ D) (p : D ⟶ image T), factorThruImage T ≫ z = a ∧
    p ≫ image.ι T = u ∧ z ≫ p = 𝟙 (image T) ∧ p ≫ z = P.asHom

theorem IsSplitting.idempotent (h : IsSplitting T a u P) : P * P = P := by
  obtain ⟨z, p, _, _, he, hf⟩ := h.split
  apply End.ext
  rw [End.mul_asHom, ← hf, Category.assoc, ← Category.assoc z, he, Category.id_comp]

theorem IsSplitting.dim (h : IsSplitting T a u P) (l : Length C) :
    (l.endDimension D).dim P = l.val (image T) := by
  obtain ⟨z, p, _, _, he, hf⟩ := h.split
  exact l.image_split p z hf he

theorem IsSplitting.column {Y : C} {b : Y ⟶ D} (h : IsSplitting T a u P) (hz : b ≫ u = 0) :
    b ≫ P.asHom = 0 := by
  obtain ⟨z, p, _, hu, _, hf⟩ := h.split
  have he : b ≫ p = 0 := by
    apply (cancel_mono (image.ι T)).mp
    rw [Category.assoc, hu, hz, zero_comp]
  rw [← hf, ← Category.assoc, he, zero_comp]

theorem IsSplitting.row {Y : C} {v : D ⟶ Y} (h : IsSplitting T a u P) (hz : a ≫ v = 0) :
    P.asHom ≫ v = 0 := by
  obtain ⟨z, p, ha, _, _, hf⟩ := h.split
  have he : z ≫ v = 0 := by
    apply (cancel_epi (factorThruImage T)).mp
    rw [← Category.assoc, ha, hz, comp_zero]
  rw [← hf, Category.assoc, he, comp_zero]

theorem IsSplitting.disjoint (h : IsSplitting T a u P) (k : IsSplitting T b v Q)
    (hz : b ≫ u = 0) : P * Q = 0 := by
  apply End.ext
  exact k.row (h.column hz)

variable [Fintype ι] {f : ι → (W ⟶ D)} {g : ι → (D ⟶ W)}

theorem IsDiagonal.splitting (h : IsDiagonal T f g) (l : Length C)
    (hd : l.val D ≤ (Fintype.card ι : ℝ) * l.val (image T)) (i : ι) :
    ∃ P : End D, IsSplitting T (f i) (g i) P := by
  have hc : kernel.ι (factorThruImage T) ≫ f i = 0 := by
    apply h.joint_mono l hd
    intro j
    rw [Category.assoc]
    by_cases hij : i = j
    · subst j
      rw [h.diag]
      conv_lhs => rhs; rw [← image.fac T]
      rw [← Category.assoc, kernel.condition, zero_comp]
    · rw [h.off i j hij, comp_zero]
  have hr : g i ≫ cokernel.π (image.ι T) = 0 := by
    apply h.joint_epi l hd
    intro j
    rw [← Category.assoc]
    by_cases hji : j = i
    · subst j
      rw [h.diag]
      conv_lhs => lhs; rw [← image.fac T]
      rw [Category.assoc, cokernel.condition, comp_zero]
    · rw [h.off j i hji, zero_comp]
  let z := Abelian.epiDesc (factorThruImage T) (f i) hc
  let p := Abelian.monoLift (image.ι T) (g i) hr
  have hz : factorThruImage T ≫ z = f i := Abelian.comp_epiDesc _ _ _
  have hp : p ≫ image.ι T = g i := Abelian.monoLift_comp _ _ _
  refine ⟨End.of (p ≫ z), ⟨z, p, hz, hp, ?_, rfl⟩⟩
  apply (cancel_epi (factorThruImage T)).mp
  apply (cancel_mono (image.ι T)).mp
  rw [← Category.assoc, hz, Category.assoc, hp, h.diag, Category.comp_id, image.fac]

end B0189.Length
