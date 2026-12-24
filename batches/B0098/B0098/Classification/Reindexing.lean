module

public import B0098.Classification.Corollaries

@[expose] public section

namespace B0098

open Matrix Statements B0036.Statements
open scoped ComplexOrder MatrixOrder

theorem extend_dotProduct_mulVec : ExtendDotProduct := by
  intro V V' _ _ f hf σ u u'
  have hz : ∀ (w : V' → ℂ) (x : V), x ∉ Set.range f → Function.extend f w 0 x = 0 :=
    fun w x hx => by
      rw [Function.extend_apply' _ _ _ fun h => hx h]
      rfl
  have hinner : ∀ x, (σ *ᵥ Function.extend f u' 0) x = ∑ y', σ x (f y') * u' y' := by
    intro x
    simp only [mulVec, dotProduct]
    exact (Fintype.sum_of_injective f hf _ _ (fun y hy => by rw [hz u' y hy, mul_zero])
      (fun y' => by rw [hf.extend_apply])).symm
  unfold dotProduct
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) (fun x' => ?_)).symm
  · simp only [Pi.star_apply, hz u x hx, star_zero, zero_mul]
  · simp only [Pi.star_apply]
    rw [hf.extend_apply, hinner]
    simp only [mulVec, dotProduct, submatrix_apply]

theorem cut_marginals : CutMarginals := by
  intro κ _ _ a b c d S T haS haT hbS hbT hcT hcS hdS hdT n σ hσ
  have h := (crossingPoints_distinct κ a b c d S T haS haT hbS hbT hcT hcS hdS hdT).1
  obtain ⟨h1, h2⟩ := B0036.marginal_posSemidef_and_le S σ hcS hdS h.cd hσ
    (B0036.place_cutAB h haS hbS hcS hdS)
  obtain ⟨h3, h4⟩ := B0036.marginal_posSemidef_and_le T σ hbT hdT h.bd hσ
    (B0036.place_cutAC h haT hcT hbT hdT)
  exact ⟨h1, h2, h3, h4⟩

variable {κ : Type} [Fintype κ] [DecidableEq κ]

def glueEquiv (S : Finset κ) (n : ℕ) :
    (Fin n → {i // i ∈ S} → Fin 2) × (Fin n → {i // i ∉ S} → Fin 2) ≃ (Fin n → Config κ) where
  toFun p := fun k => glue S (p.1 k) (p.2 k)
  invFun x := (fun k i => x k i.1, fun k i => x k i.1)
  left_inv p := by
    obtain ⟨u, v⟩ := p
    refine Prod.ext (funext fun k => funext fun i => ?_) (funext fun k => funext fun i => ?_)
    · simp [glue, i.2]
    · simp [glue, i.2]
  right_inv x := by
    funext k i
    by_cases h : i ∈ S <;> simp [glue, h]

theorem trace_marginalOn (S : Finset κ) {n : ℕ}
    (σ : Matrix (Fin n → Config κ) (Fin n → Config κ) ℂ) : (marginalOn S σ).trace = σ.trace := by
  simp only [Matrix.trace, diag, marginalOn]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (glueEquiv S n) _ _ fun p => rfl

def outsideSwapEquiv (S : Finset κ) (n : ℕ) :
    CfgOut (fun _ : κ => Fin n → Fin 2) S ≃ (Fin n → {i // i ∉ S} → Fin 2) where
  toFun v k i := v i k
  invFun v i k := v k i
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype κ] in
theorem swapCopies_join (S : Finset κ) {n : ℕ} (w : CfgIn (fun _ : κ => Fin n → Fin 2) S)
    (v : CfgOut (fun _ : κ => Fin n → Fin 2) S) :
    swapCopies n (join (fun _ : κ => Fin n → Fin 2) S w v) =
      fun k => glue S (fun i => w i k) (outsideSwapEquiv S n v k) := by
  funext k i
  simp only [swapCopies, join, glue, outsideSwapEquiv, Equiv.coe_fn_mk]
  split_ifs <;> rfl

theorem marginal_swapCopies : MarginalSwapCopies := by
  intro κ _ _ S n σ
  refine ⟨?_, trace_marginalOn S σ, (glueEquiv S n).bijective⟩
  ext u u'
  simp only [marginal, marginalOn, submatrix_apply]
  refine Fintype.sum_equiv (outsideSwapEquiv S n) _ _ fun v => ?_
  rw [swapCopies_join, swapCopies_join]

end B0098
