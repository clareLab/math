module

public import B0194.Rank.RowRelations
public import B0194.Rank.SeparatingCoordinates

@[expose] public noncomputable section

namespace B0194

open Module Matrix MulOpposite
open scoped Classical

variable {D : Type*} [DivisionRing D]

theorem exists_right_projection (K : Subfield D) :
    ∃ f : D →+ D, f 1 = 1 ∧ (∀ x, f x ∈ K) ∧ ∀ x, ∀ y ∈ K, f (x * y) = f x * y := by
  let j := K.subtype.op
  let : Module (Kᵐᵒᵖ) (Dᵐᵒᵖ) := Module.compHom _ j
  let i : Kᵐᵒᵖ →ₗ[Kᵐᵒᵖ] Dᵐᵒᵖ :=
    { toFun := j
      map_add' := map_add j
      map_smul' := fun x y => map_mul j x y }
  have hi : Function.Injective i := fun x y h =>
    unop_injective (Subtype.ext (congrArg unop h))
  obtain ⟨g, hg⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let f : D →+ D :=
    { toFun := fun x => (g (op x)).unop.val
      map_zero' := by simp
      map_add' := fun _ _ => by simp }
  refine ⟨f, ?_, fun x => (g (op x)).unop.property, ?_⟩
  · have he : g (i 1) = 1 := DFunLike.congr_fun hg 1
    exact congrArg (fun z : Kᵐᵒᵖ => z.unop.val) he
  intro x y hy
  exact congrArg (fun z : Kᵐᵒᵖ => z.unop.val) (g.map_smul (op (⟨y, hy⟩ : K)) (op x))

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ]
  (A : Matrix ι κ D) (B : Matrix ι μ D)

omit [Fintype κ] in
theorem rowRelations_map (f : D →+ D)
    (ha : ∀ i j x, f (x * A i j) = f x * A i j)
    (hb : ∀ i j x, f (x * B i j) = f x * B i j)
    {v : κ → D} (hv : v ∈ rowRelations A B) : f ∘ v ∈ rowRelations A B := by
  obtain ⟨x, hx, rfl⟩ := (mem_rowRelations A B).mp hv
  refine (mem_rowRelations A B).mpr ⟨f ∘ x, ?_, ?_⟩
  · funext i
    have hh := congrArg f (congrFun hx i)
    simpa [vecMul, dotProduct, map_sum, hb] using hh
  · funext i
    simp [vecMul, dotProduct, map_sum, ha]

theorem exists_normalized_rows (V : Submodule D (κ → D)) :
    ∃ (T : Finset κ) (C : Matrix T κ D),
      (∀ i, C i ∈ V) ∧ (∀ i j : T, C i j.val = if i = j then 1 else 0) ∧
      (∀ v ∈ V, ∀ w ∈ V, (∀ j : T, v j.val = w j.val) → v = w) ∧
      LinearMap.range C.vecMulLinear = V := by
  obtain ⟨T, ht, hs⟩ := exists_separating_coordinates V
  let L : V →ₗ[D] (T → D) :=
    { toFun := fun x j => x.val j.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun x hx => Subtype.ext (hs x x.property ?_)
    exact fun j hj => congrFun hx ⟨j, hj⟩
  have he : finrank D V = finrank D (T → D) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) ?_
    simpa [Module.finrank_pi] using ht
  have hl := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  choose v hv using fun i : T => hl ((1 : Matrix T T D) i)
  let C : Matrix T κ D := fun i => (v i).val
  have hm (i) : C i ∈ V := (v i).property
  have hd (i j : T) : C i j.val = if i = j then 1 else 0 :=
    (congrFun (hv i) j).trans Matrix.one_apply
  have hu (x) (hx : x ∈ V) (y) (hy : y ∈ V) (h : ∀ j : T, x j.val = y j.val) : x = y :=
    congrArg Subtype.val (hi (show L ⟨x, hx⟩ = L ⟨y, hy⟩ from funext h))
  refine ⟨T, C, hm, hd, hu, ?_⟩
  have hc : LinearMap.range C.vecMulLinear ≤ V := by
    rw [range_vecMulLinear]
    exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hm i)
  refine le_antisymm hc fun x hx => ?_
  let y (i : T) := x i.val
  refine ⟨y, hu _ (hc ⟨y, rfl⟩) _ hx ?_⟩
  intro j
  change (y ᵥ* C) j.val = _
  simp [vecMul, dotProduct, hd, mul_ite, y]

end B0194
