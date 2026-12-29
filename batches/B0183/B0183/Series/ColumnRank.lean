module

public import B0183.Series.TensorRank

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series.FiniteAction

open LinearMap Module

universe u w

variable {k : Type u} [Field k] {X : Type w} (P : FiniteAction k X)
  {a c l : ℕ} (A : Mat (Series k X) a c)

def imageSpace := range (operatorMatrixMap (A.map P.action))

def augmentedRank (y : Fin a → Series k X) : ℕ :=
  finrank k (P.imageSpace A ⊔ range (columnAction P.action y) : Submodule k _)

def augmentedRatio (y : Fin a → Series k X) : ℝ := (P.augmentedRank A y : ℝ) / P.dim

def adjoin (u : Fin l → Fin a → Series k X) : Mat (Series k X) a (c + l) :=
  Matrix.of fun i => Fin.append (A i) (fun j => u j i)

omit [Field k] in
theorem adjoin_right (u : Fin l → Fin a → Series k X) (j : Fin l) (i : Fin a) :
    adjoin A u i (Fin.natAdd c j) = u j i := by simp [adjoin]

theorem imageSpace_adjoin (u : Fin l → Fin a → Series k X) :
    P.imageSpace (adjoin A u) =
      P.imageSpace A ⊔ ⨆ j, range (columnAction P.action (u j)) := by
  let T := operatorMatrixMap (A.map P.action)
  let S := operatorMatrixMap ((adjoin A u).map P.action)
  have he (z : Fin (c + l) → P.V) :
      S z = T (fun j => z (Fin.castAdd l j)) +
        ∑ j, columnAction P.action (u j) (z (Fin.natAdd c j)) := by
    funext i
    simp only [S, T, operatorMatrixMap_apply, Matrix.map_apply, adjoin, Matrix.of_apply,
      Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.add_apply, Finset.sum_apply]
    rfl
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    change S z ∈ _
    rw [he]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right ?_)
    exact Submodule.sum_mem _ fun j _ =>
      (le_iSup (fun t => range (columnAction P.action (u t))) j) (mem_range_self _ _)
  · refine sup_le ?_ (iSup_le fun j => ?_)
    · rintro _ ⟨z, rfl⟩
      exact ⟨Fin.append z 0, by
        change S _ = T z
        simp [he]⟩
    · rintro _ ⟨z, rfl⟩
      refine ⟨Fin.append 0 (Pi.single j z), ?_⟩
      change S _ = _
      simp [he, Pi.single_apply, apply_ite]
      exact map_zero T

theorem augmentedRatio_eq (y : Fin a → Series k X) :
    P.augmentedRatio A y = P.ratio (adjoin A (fun _ : Fin 1 => y)) := by
  unfold augmentedRatio augmentedRank ratio rank
  change _ = (finrank k (P.imageSpace (adjoin A (fun _ : Fin 1 => y))) : ℝ) / P.dim
  rw [imageSpace_adjoin, iSup_const]

theorem augmentedRank_le (y : Fin a → Series k X) :
    P.augmentedRank A y ≤ finrank k (range (columnActionMod P.action A y)) + P.rank A := by
  let W := P.imageSpace A
  let f := columnAction P.action y
  let U := W ⊔ range f
  have he : range (W.mkQ ∘ₗ U.subtype) = range (W.mkQ ∘ₗ f) := by
    rw [range_comp, range_comp, Submodule.range_subtype, show U = W ⊔ range f from rfl,
      Submodule.map_sup, show W.map W.mkQ = ⊥ from by
        apply bot_unique
        rintro _ ⟨z, hz, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero W).mpr hz, bot_sup_eq]
  have h := finrank_range_le_quotient U.subtype W
  rw [he, Submodule.range_subtype] at h
  exact h

theorem finrank_sup_iSup_le {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ι : Type*} [Fintype ι] (W : Submodule k V)
    (L : ι → Submodule k V) (s δ : ℝ) (hw : (finrank k W : ℝ) ≤ s)
    (hu : ∀ i, (finrank k (W ⊔ L i : Submodule k V) : ℝ) ≤ finrank k W + δ) :
    (finrank k (W ⊔ ⨆ i, L i : Submodule k V) : ℝ) ≤ s + Fintype.card ι * δ := by
  classical
  suffices ∀ t : Finset ι, (finrank k (W ⊔ ⨆ i ∈ t, L i : Submodule k V) : ℝ) ≤
      s + t.card * δ by
    have hu' : (⨆ i ∈ (Finset.univ : Finset ι), L i) = ⨆ i, L i := by
      exact le_antisymm (iSup_le fun i => iSup_le fun _ => le_iSup L i)
        (iSup_le fun i => le_iSup₂_of_le i (Finset.mem_univ _) le_rfl)
    have h := this Finset.univ
    rw [hu', Finset.card_univ] at h
    exact h
  intro t
  induction t using Finset.induction_on with
  | empty =>
    have he : (⨆ i ∈ (∅ : Finset ι), L i) = ⊥ :=
      bot_unique (iSup_le fun i => iSup_le fun hi => absurd hi (Finset.notMem_empty _))
    rw [he, sup_bot_eq]
    simpa using hw
  | @insert i t hi ih =>
    let U := W ⊔ ⨆ j ∈ t, L j
    let B := W ⊔ L i
    have h : W ≤ U ⊓ B := le_inf le_sup_left le_sup_left
    have ha := Submodule.finrank_sup_add_finrank_inf_eq U B
    have hb : finrank k (U ⊔ B : Submodule k V) + finrank k W ≤
        finrank k U + finrank k B := by
      rw [← ha]
      exact Nat.add_le_add_left (Submodule.finrank_mono h) _
    have hc : (finrank k (U ⊔ B : Submodule k V) : ℝ) + finrank k W ≤
        finrank k U + finrank k B := by exact_mod_cast hb
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, Finset.iSup_insert]
    change (finrank k (W ⊔ (L i ⊔ ⨆ j ∈ t, L j) : Submodule k V) : ℝ) ≤ _
    rw [show W ⊔ (L i ⊔ ⨆ j ∈ t, L j) = U ⊔ B by
      unfold U B
      simp [sup_assoc, sup_left_comm, sup_comm]]
    change (finrank k U : ℝ) ≤ _ at ih
    have hd : (finrank k B : ℝ) ≤ finrank k W + δ := hu i
    linarith

end B0183.Series.FiniteAction
