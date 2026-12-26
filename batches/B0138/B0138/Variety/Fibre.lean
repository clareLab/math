module

public import B0138.Bias.Jensen
public import B0138.Variety.Basic

@[expose] public section

namespace B0138

open Finset B0055 Function

open scoped Classical

namespace MultilinearSystem

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] {k : ℕ}

theorem fibre_inf_le_fibre (Γ : MultilinearSystem K W k) (z : Fin k → W) {i c : Fin k}
    (hci : c ≠ i) (u : W) :
    Γ.fibre (update z c u) i ⊓ Γ.fibre (update z c (z c - u)) i ≤ Γ.fibre z i := by
  rintro v ⟨h1, h2⟩
  rw [SetLike.mem_coe, mem_fibre] at h1 h2
  rw [mem_fibre]
  intro j hj
  have e1 : update (update z c u) i v = update (update z i v) c u := update_comm hci _ _ _
  have e2 : update (update z c (z c - u)) i v = update (update z i v) c (z c - u) :=
    update_comm hci _ _ _
  have hw : update z i v c = z c := update_of_ne hci _ _
  rw [e1] at h1
  rw [e2] at h2
  by_cases hc : c ∈ Γ.support j
  · have h3 := (Γ.isMultilinearOn j).map_add (update z i v) c hc u (z c - u)
    have e3 : update (update z i v) c (u + (z c - u)) = update z i v := by
      rw [show u + (z c - u) = z c by rw [add_comm, sub_add_cancel], ← hw, update_eq_self]
    rw [e3] at h3
    rw [h3, h1 j hj, h2 j hj, add_zero]
  · rw [← form_update_eq_of_notMem Γ (update z i v) hc u]
    exact h1 j hj

theorem card_filter_update_eq [Fintype W] {Γ : MultilinearSystem K W k} {z : Fin k → W}
    (hz : z ∈ Γ.variety) (i : Fin k) :
    #(univ.filter fun u => update z i u ∈ Γ.variety) = Nat.card (Γ.fibre z i) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact congrArg card (filter_congr fun u _ => (mem_fibre_iff hz).symm)

theorem card_le_card_inf_fibre_mul [Fintype K] [Fintype W] (P : Submodule K W)
    (Γ : MultilinearSystem K W k) (z : Fin k → W) (i : Fin k) :
    Nat.card P ≤ Nat.card (P ⊓ Γ.fibre z i : Submodule K W) *
      Fintype.card K ^ #(univ.filter fun j => i ∈ Γ.support j) := by
  let φ : W →ₗ[K] ({j // i ∈ Γ.support j} → K) :=
    { toFun := fun u j => Γ.form j (update z i u)
      map_add' := fun u v => funext fun j => (Γ.isMultilinearOn j).map_add z i j.2 u v
      map_smul' := fun c u => funext fun j => (Γ.isMultilinearOn j).map_smul z i j.2 c u }
  let ψ := φ.comp P.subtype
  have hker : ∀ p : P, p ∈ LinearMap.ker ψ ↔ (p : W) ∈ Γ.fibre z i := by
    intro p
    rw [LinearMap.mem_ker, mem_fibre]
    constructor
    · intro h j hj
      exact congr_fun h ⟨j, hj⟩
    · intro h
      funext j
      exact h j j.2
  have e : LinearMap.ker ψ ≃ (P ⊓ Γ.fibre z i : Submodule K W) :=
    { toFun := fun p => ⟨p.1.1, p.1.2, (hker p.1).1 p.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, (hker _).2 x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker ψ)
  have h2 : Nat.card (P ⧸ LinearMap.ker ψ) ≤
      Fintype.card K ^ #(univ.filter fun j => i ∈ Γ.support j) := by
    rw [Nat.card_congr ψ.quotKerEquivRange.toEquiv]
    calc Nat.card (LinearMap.range ψ) ≤ Nat.card ({j // i ∈ Γ.support j} → K) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_subtype]
  rw [h1, ← Nat.card_congr e]
  exact Nat.mul_le_mul_left _ h2

theorem card_filter_support_sigma {m : ℕ} (Γ : Fin m → MultilinearSystem K W k) (c : Fin k) :
    #(univ.filter fun j => c ∈ (sigma Γ).support j) =
      ∑ i, #(univ.filter fun j => c ∈ (Γ i).support j) := by
  set e := Fintype.equivFin ((i : Fin m) × Fin (Γ i).size)
  have h1 : #(univ.filter fun j => c ∈ (sigma Γ).support j) =
      #(univ.filter fun p : (i : Fin m) × Fin (Γ i).size => c ∈ (Γ p.1).support p.2) := by
    refine card_equiv e.symm fun j => ?_
    simp only [mem_filter, mem_univ, true_and]
    exact Iff.rfl
  rw [h1, ← card_sigma]
  congr 1
  ext p
  simp

theorem card_filter_support_lift_eq_zero (Γ : MultilinearSystem K W k) (i : Fin (k + 1)) :
    #(univ.filter fun j => i ∈ (Γ.lift i).support j) = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun j _ => notMem_support_lift Γ i j

theorem card_filter_support_le_size (Γ : MultilinearSystem K W k) (c : Fin k) :
    #(univ.filter fun j => c ∈ Γ.support j) ≤ Γ.size :=
  (card_le_card (filter_subset _ _)).trans (by rw [card_univ, Fintype.card_fin])

theorem card_filter_variety_eq_sum [Fintype W] (Γ : MultilinearSystem K W (k + 1))
    (i : Fin (k + 1)) :
    #(univ.filter fun z => z ∈ Γ.variety) =
      ∑ x : Fin k → W, #(univ.filter fun u => i.insertNth u x ∈ Γ.variety) := by
  rw [← card_filter_prod_eq_sum (fun (u : W) (x : Fin k → W) => i.insertNth u x ∈ Γ.variety)]
  symm
  refine card_equiv (Fin.insertNthEquiv (fun _ => W) i) fun p => ?_
  simp [Fin.insertNthEquiv_apply]

end MultilinearSystem

theorem sum_card_filter_comm {A B : Type} [Fintype A] [Fintype B] (P : A → B → Prop)
    [∀ a b, Decidable (P a b)] :
    ∑ a, #(univ.filter fun b => P a b) = ∑ b, #(univ.filter fun a => P a b) := by
  simp only [card_filter]
  exact sum_comm

end B0138
