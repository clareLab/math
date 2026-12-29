module

public import B0063.Filtered.Morphism

@[expose] public section

namespace B0063

open Finset Function B0058

variable {A : Type*} [AddCommGroup A]

theorem mobius_univ_sumElim {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (φ : (α → Fin 2) → ℤ) (ψ : (β → Fin 2) → ℤ) (a : A) :
    mobius (fun v : α ⊕ β → Fin 2 =>
      (φ (fun i => v (Sum.inl i)) * ψ (fun j => v (Sum.inr j))) • a) univ =
      (mobius φ univ * mobius ψ univ) • a := by
  rw [mobius_univ_eq_sum, mobius_univ_eq_sum, mobius_univ_eq_sum,
    ← (Equiv.sumArrowEquivProdArrow α β (Fin 2)).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hs : vertexSign ((Equiv.sumArrowEquivProdArrow α β (Fin 2)).symm (w, u)) =
      vertexSign w * vertexSign u := vertexSign_sumElim w u
  rw [hs]
  simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr, smul_eq_mul, smul_smul]
  congr 1
  ring

theorem mobius_univ_prod_val {β : Type*} [Fintype β] [DecidableEq β] {p : ℕ} (hp : 2 ≤ p) :
    mobius (fun u : β → Fin 2 => ∏ j, ((((u j : ℕ) : ℤ) : ZMod p).val : ℤ)) univ = 1 := by
  have : Fact (1 < p) := ⟨by omega⟩
  have e : (fun u : β → Fin 2 => ∏ j, ((((u j : ℕ) : ℤ) : ZMod p).val : ℤ)) =
      fun u => if u = 1 then 1 else 0 := by
    funext u
    by_cases hu : u = 1
    · subst hu
      simp [ZMod.val_one]
    · rw [ite_eq_right hu]
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hu
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [(fin_two_cases _).resolve_right hj]
      simp
  rw [e, mobius_univ_single_one]

theorem mobius_const_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℤ)
    (f : (ι → Fin 2) → ℤ) (S : Finset ι) : mobius (fun v => c * f v) S = c * mobius f S := by
  simp only [mobius, Finset.mul_sum, zsmul_eq_mul]
  refine Finset.sum_congr rfl fun T _ => ?_
  ring

theorem mobius_univ_val_card {p : ℕ} (hp : 2 ≤ p) :
    mobius (fun w : Fin p → Fin 2 => ((((∑ j, ((w j : ℕ) : ℤ)) : ℤ) : ZMod p).val : ℤ)) univ =
      -(p : ℤ) := by
  have : NeZero p := ⟨by omega⟩
  have e : (fun w : Fin p → Fin 2 => ((((∑ j, ((w j : ℕ) : ℤ)) : ℤ) : ZMod p).val : ℤ)) =
      fun w => ∑ j, ((w j : ℕ) : ℤ) + (-(p : ℤ)) * (if w = 1 then 1 else 0) := by
    funext w
    by_cases hw : w = 1
    · subst hw
      simp
    · rw [ite_eq_right hw, mul_zero, add_zero]
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
      have hlt : ∑ i, ((w i : ℕ) : ℤ) < p := sum_val_lt_of_ne_one hj
      have hnn : 0 ≤ ∑ i, ((w i : ℕ) : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
      rw [ZMod.val_intCast, Int.emod_eq_of_lt hnn hlt]
  rw [e, mobius_add, mobius_const_mul, mobius_univ_single_one, mul_one,
    mobius_univ_eq_zero (IsDegreeLT.sum univ fun j _ => IsDegreeLT.coord j)
      (by rw [Fintype.card_fin]; exact hp), zero_add]

variable {G : ℕ → AddSubgroup A}

theorem nsmul_mem_of_isHomogeneous {p : ℕ} (hp : p.Prime) (hG : IsFiltration G)
    (hX : (Nilspace.ofFiltration G hG).IsHomogeneous p) (r : ℕ) {a : A} (ha : a ∈ G (r + 1)) :
    p • a ∈ G (p + r) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 := hp.two_le
  have hf : (Nilspace.ofFiltration G hG).IsPolynomialMap
      (fun x : Fin (r + 1) → ℤ => (∏ i, x i) • a) :=
    isPolynomialMap_smul_const hG
      (by simpa using isPolynomialLT_prod (univ : Finset (Fin (r + 1)))) ha
  have hF := (Nilspace.isHomogeneous_iff.1 hX) _ _ hf
  let h : Fin p ⊕ Fin r → Fin (r + 1) → ℤ :=
    Sum.elim (fun _ => unitVector 0) (fun i => unitVector i.succ)
  have hc := mem_cubeOn_ofFiltration_iff hG |>.1 (hF.mem_cubeOn 0 h)
  have hm := (isHostKraCube_iff.1 hc) univ
  rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hm
  have hz : ∀ i : Fin r, (0 : Fin (r + 1)) ≠ i.succ := fun i => (Fin.succ_ne_zero i).symm
  have hpt : ∀ v : Fin p ⊕ Fin r → Fin 2,
      (fun i => (((parallelepiped (0 : Fin (r + 1) → ℤ) h v i : ℤ) : ZMod p).val : ℤ)) =
        Fin.cons ((((∑ j, ((v (Sum.inl j) : ℕ) : ℤ)) : ℤ) : ZMod p).val : ℤ)
          (fun i => ((((v (Sum.inr i) : ℕ) : ℤ) : ZMod p).val : ℤ)) := by
    intro v
    funext l
    induction l using Fin.cases with
    | zero => simp [parallelepiped, h, unitVector, Finset.sum_apply, Fintype.sum_sum_type, hz]
    | succ i => simp [parallelepiped, h, unitVector, Finset.sum_apply, Fintype.sum_sum_type,
        Fin.succ_ne_zero, Fin.succ_inj]
  have he : (fun v : Fin p ⊕ Fin r → Fin 2 => (∏ i, (((parallelepiped (0 : Fin (r + 1) → ℤ)
      h v i : ℤ) : ZMod p).val : ℤ)) • a) = fun v =>
      (((((∑ j, ((v (Sum.inl j) : ℕ) : ℤ)) : ℤ) : ZMod p).val : ℤ) *
        ∏ i, ((((v (Sum.inr i) : ℕ) : ℤ) : ZMod p).val : ℤ)) • a := by
    funext v
    have := congrArg (fun y : Fin (r + 1) → ℤ => ∏ i, y i) (hpt v)
    rw [this, Fin.prod_cons]
  change mobius (fun v : Fin p ⊕ Fin r → Fin 2 => (∏ i, (((parallelepiped
    (0 : Fin (r + 1) → ℤ) h v i : ℤ) : ZMod p).val : ℤ)) • a) univ ∈ G (p + r) at hm
  have hsum := mobius_univ_sumElim (fun w : Fin p → Fin 2 =>
      ((((∑ j, ((w j : ℕ) : ℤ)) : ℤ) : ZMod p).val : ℤ))
      (fun u : Fin r → Fin 2 => ∏ i, ((((u i : ℕ) : ℤ) : ZMod p).val : ℤ)) a
  beta_reduce at hsum
  rw [he, hsum, mobius_univ_val_card hp2, mobius_univ_prod_val hp2, mul_one, neg_smul,
    neg_mem_iff, natCast_zsmul] at hm
  exact hm

theorem isHomogeneousFiltration_of_isHomogeneous {p : ℕ} (hp : p.Prime) (hG : IsFiltration G)
    (hX : (Nilspace.ofFiltration G hG).IsHomogeneous p) : IsHomogeneousFiltration p G := by
  intro i a ha
  rcases i with _ | r
  · have h1 : a ∈ G (0 + 1) := by
      rw [zero_add, hG.2.1]
      exact AddSubgroup.mem_top a
    exact hG.antitone (by omega) (nsmul_mem_of_isHomogeneous hp hG hX 0 h1)
  · have := nsmul_mem_of_isHomogeneous hp hG hX r ha
    rwa [show r + 1 + p - 1 = p + r by omega]

end B0063
