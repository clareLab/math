module

public import B0034.Basic.Monomial

@[expose] public section

namespace B0174

open Finset Matrix B0034.Statements Classical

noncomputable section

variable {F : Type*} [Field F] {n : ℕ}

def weightedPerm (σ : Equiv.Perm (Fin n)) (w : Fin n → Fˣ) : Matrix (Fin n) (Fin n) F :=
  of fun y x => if y = σ x then (w x : F) else 0

theorem weightedPerm_ne_zero (σ : Equiv.Perm (Fin n)) (w : Fin n → Fˣ) (y x : Fin n) :
    weightedPerm σ w y x ≠ 0 ↔ y = σ x := by
  simp [weightedPerm]

theorem weightedPerm_monomial (σ : Equiv.Perm (Fin n)) (w : Fin n → Fˣ) :
    IsMonomial (weightedPerm σ w) := by
  simp only [IsMonomial, weightedPerm_ne_zero]
  exact ⟨fun y => ⟨σ.symm y, (σ.apply_symm_apply y).symm, fun x h =>
    (σ.eq_symm_apply).mpr h.symm⟩, fun x => ⟨σ x, rfl, fun _ h => h⟩⟩

theorem exists_weightedPerm {M : Matrix (Fin n) (Fin n) F} (h : IsMonomial M) :
    ∃ (σ : Equiv.Perm (Fin n)) (w : Fin n → Fˣ), M = weightedPerm σ w := by
  have ht : IsMonomial Mᵀ := ⟨h.2, h.1⟩
  obtain ⟨σ, w, hw, he⟩ := B0034.exists_perm_of_isMonomial ht
  refine ⟨σ, fun x => Units.mk0 _ (hw x), ?_⟩
  ext y x
  exact he x y

theorem weightedPerm_mul (σ τ : Equiv.Perm (Fin n)) (w v : Fin n → Fˣ) :
    weightedPerm σ w * weightedPerm τ v =
      weightedPerm (σ * τ) (fun x => v x * w (τ x)) := by
  ext y x
  rw [Matrix.mul_apply, sum_eq_single (τ x)]
  · by_cases h : y = σ (τ x) <;> simp [weightedPerm, h, mul_comm]
  · intro j _ hj
    simp [weightedPerm, hj]
  · simp

theorem weightedPerm_unit (σ : Equiv.Perm (Fin n)) (w : Fin n → Fˣ) :
    IsUnit (weightedPerm σ w) :=
  B0034.isUnit_of_isMonomial (weightedPerm_monomial σ w)

theorem rank_weightedPerm_sub_le (σ τ : Equiv.Perm (Fin n)) (w v : Fin n → Fˣ) :
    (weightedPerm σ w - weightedPerm τ v).rank ≤
      (univ.filter fun x => (σ x, w x) ≠ (τ x, v x)).card := by
  apply B0034.rank_le_of_zero_cols
  intro x hx y
  simp only [mem_filter, mem_univ, true_and, not_not, Prod.mk.injEq] at hx
  simp [weightedPerm, hx.1, hx.2]

theorem card_weightedPerm_ne_le (σ τ : Equiv.Perm (Fin n)) (w v : Fin n → Fˣ) :
    (univ.filter fun x => (σ x, w x) ≠ (τ x, v x)).card ≤
      2 * (weightedPerm σ w - weightedPerm τ v).rank := by
  let M := weightedPerm σ w - weightedPerm τ v
  obtain ⟨b, _, _, hspan, hli⟩ := exists_linearIndepOn_extension (K := F) (v := M.row)
    (linearIndepOn_empty F M.row) (Set.empty_subset Set.univ)
  have hc : b.toFinset.card ≤ M.rank := by
    rw [rank_eq_finrank_span_row, Set.toFinset_card, ← finrank_span_eq_card hli.linearIndependent]
    exact Submodule.finrank_mono (Submodule.span_mono
      (by rintro _ ⟨i, rfl⟩; exact ⟨i.val, rfl⟩))
  let U := b.toFinset.image σ.symm ∪ b.toFinset.image τ.symm
  have hU : U.card ≤ 2 * M.rank :=
    (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans hc)
      (card_image_le.trans hc)).trans (by omega))
  refine le_trans (card_le_card ?_) hU
  intro x hx
  have hn := (mem_filter.mp hx).2
  by_contra h
  have he : ∀ y, M y x = 0 := by
    intro y
    have hy : M.row y ∈ Submodule.span F (M.row '' b) := hspan ⟨y, Set.mem_univ _, rfl⟩
    let L : (Fin n → F) →ₗ[F] F := LinearMap.proj x
    have hs : Submodule.span F (M.row '' b) ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro _ ⟨z, hz, rfl⟩
      have hz' := Set.mem_toFinset.mpr hz
      have hσ : z ≠ σ x := fun e => h (mem_union_left _
        (mem_image.mpr ⟨z, hz', by rw [e, Equiv.symm_apply_apply]⟩))
      have hτ : z ≠ τ x := fun e => h (mem_union_right _
        (mem_image.mpr ⟨z, hz', by rw [e, Equiv.symm_apply_apply]⟩))
      change M z x = 0
      simp [M, weightedPerm, hσ, hτ]
    exact hs hy
  have eq := sub_eq_zero.mp (show weightedPerm σ w (σ x) x - weightedPerm τ v (σ x) x = 0
    from he (σ x))
  have hστ := (weightedPerm_ne_zero τ v _ _).mp
    (eq ▸ (weightedPerm_ne_zero σ w (σ x) x).mpr rfl)
  apply hn
  refine Prod.ext hστ (Units.ext ?_)
  simpa [weightedPerm, hστ] using eq

end

end B0174
