module

public import B0194.Rank.PPClosure

@[expose] public noncomputable section

namespace B0194

abbrev PPSubspace (ι G : Type*) [Group G] [Fintype ι] :=
  {X : InvariantSubspace ι G // PPClosure X}

namespace PPSubspace

open InvariantSubspace

variable {ι G : Type*} [Group G] [Fintype ι]

instance : InfSet (PPSubspace ι G) where
  sInf s := ⟨sInf (Subtype.val '' s), PPClosure.of_sInf _ (by
    rintro _ ⟨x, _, rfl⟩
    exact x.2)⟩

instance : CompleteLattice (PPSubspace ι G) :=
  completeLatticeOfInf _ fun s =>
    ⟨fun x hx => show sInf (Subtype.val '' s) ≤ x.1 from sInf_le ⟨x, hx, rfl⟩,
      fun y hy => show y.1 ≤ sInf (Subtype.val '' s) from le_sInf (by
        rintro _ ⟨x, hx, rfl⟩
        exact hy hx)⟩

theorem coe_sup (x y : PPSubspace ι G) : (x ⊔ y).1 = x.1 ⊔ y.1 := by
  let z : PPSubspace ι G := ⟨x.1 ⊔ y.1, DimClosure.binary isDimension x.2 y.2 (· ⊔ ·)
    (fun _ _ => IsPP.sup) sup_comm isDimension.dimDist_sup_le⟩
  have hx : x ≤ z := show x.1 ≤ x.1 ⊔ y.1 from le_sup_left
  have hy : y ≤ z := show y.1 ≤ x.1 ⊔ y.1 from le_sup_right
  exact le_antisymm (show x ⊔ y ≤ z from sup_le hx hy)
    (sup_le (le_sup_left : x ≤ x ⊔ y) (le_sup_right : y ≤ x ⊔ y))

theorem coe_inf (x y : PPSubspace ι G) : (x ⊓ y).1 = x.1 ⊓ y.1 := by
  let z : PPSubspace ι G := ⟨x.1 ⊓ y.1, DimClosure.binary isDimension x.2 y.2 (· ⊓ ·)
    (fun _ _ => IsPP.inf) inf_comm isDimension.dimDist_inf_le⟩
  have hx : z ≤ x := show x.1 ⊓ y.1 ≤ x.1 from inf_le_left
  have hy : z ≤ y := show x.1 ⊓ y.1 ≤ y.1 from inf_le_right
  exact le_antisymm (le_inf (inf_le_left : x ⊓ y ≤ x) (inf_le_right : x ⊓ y ≤ y))
    (show z ≤ x ⊓ y from le_inf hx hy)

theorem coe_top : (⊤ : PPSubspace ι G).1 = ⊤ :=
  top_unique (show (⟨⊤, IsPP.top.closure⟩ : PPSubspace ι G) ≤ ⊤ from le_top)

theorem coe_bot : (⊥ : PPSubspace ι G).1 = ⊥ :=
  bot_unique (show ⊥ ≤ (⟨⊥, IsPP.bot.closure⟩ : PPSubspace ι G) from bot_le)

theorem coe_iSup {J : Type*} (a : J → PPSubspace ι G) : (⨆ i, a i).1 = ⨆ i, (a i).1 := by
  let z : PPSubspace ι G := ⟨⨆ i, (a i).1, PPClosure.of_sSup _ (by
    rintro _ ⟨i, rfl⟩
    exact (a i).2)⟩
  have hx (i) : a i ≤ z := show (a i).1 ≤ ⨆ j, (a j).1 from le_iSup (fun j => (a j).1) i
  exact le_antisymm (show (⨆ i, a i) ≤ z from iSup_le hx)
    (iSup_le fun i => (le_iSup a i : a i ≤ ⨆ j, a j))

theorem coe_iInf {J : Type*} (a : J → PPSubspace ι G) : (⨅ i, a i).1 = ⨅ i, (a i).1 := by
  let z : PPSubspace ι G := ⟨⨅ i, (a i).1, PPClosure.of_sInf _ (by
    rintro _ ⟨i, rfl⟩
    exact (a i).2)⟩
  have hx (i) : z ≤ a i := show (⨅ j, (a j).1) ≤ (a i).1 from iInf_le _ i
  exact le_antisymm (le_iInf fun i => (iInf_le a i : (⨅ j, a j) ≤ a i))
    (show z ≤ (⨅ i, a i) from le_iInf hx)

def length (x : PPSubspace ι G) : ℝ := dim x.1

theorem dimension : IsDimension (length : PPSubspace ι G → ℝ) where
  mono _ _ h := isDimension.mono h
  modular x y := by
    unfold length
    rw [coe_sup, coe_inf, isDimension.modular]
  eq_of_le_of_le _ _ h h' := Subtype.ext (eq_of_le_of_dim_le _ _ h h')
  tendsto_iSup a ha := by
    unfold length
    rw [coe_iSup]
    exact isDimension.tendsto_iSup (fun n => (a n).1) fun _ _ h => ha h
  tendsto_iInf a ha := by
    unfold length
    rw [coe_iInf]
    exact isDimension.tendsto_iInf (fun n => (a n).1) fun _ _ h => ha h

def overlap (W : InvariantSubspace ι G) (x : PPSubspace ι G) : ℝ := dim (W ⊓ x.1)

theorem selectionProblem (W : InvariantSubspace ι G) : IsSelectionProblem length (overlap W) where
  dimension := dimension
  mono _ _ h := (isDimension.isSelectionProblem_inf W).mono h
  supermodular x y := by
    unfold overlap
    rw [coe_sup, coe_inf]
    exact (isDimension.isSelectionProblem_inf W).supermodular x.1 y.1
  sub_le x y h := (isDimension.isSelectionProblem_inf W).sub_le x.1 y.1 h

def selection (W : InvariantSubspace ι G) (t : ℝ) : InvariantSubspace ι G :=
  ((selectionProblem W).greatestMaximizer t).1

theorem selection_mem (W : InvariantSubspace ι G) (t : ℝ) : PPClosure (selection W t) :=
  ((selectionProblem W).greatestMaximizer t).2

theorem selection_bounds (W : InvariantSubspace ι G) (n : ℕ) (hn : 0 < n) :
    (∑ k ∈ Finset.range n, dim (selection W (((k + 1 : ℕ) : ℝ) / n))) / n ≤ dim W ∧
    dim W ≤ (∑ k ∈ Finset.range n, dim (selection W ((k : ℝ) / n))) / n := by
  have h := (selectionProblem W).average_le_and_le n hn
  have ht : overlap W ⊤ = dim W := by rw [overlap, coe_top, inf_top_eq]
  have hb : overlap W ⊥ = length (⊥ : PPSubspace ι G) := by
    rw [overlap, length, coe_bot, inf_bot_eq]
  rw [ht, hb, sub_add_cancel] at h
  exact h

end PPSubspace

end B0194
