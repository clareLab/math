module

public import B0063.Extension.Basic
public import B0058.Lattice.Polynomial

@[expose] public section

namespace B0063

open Finset Function B0058

variable {A : Type*} [AddCommGroup A] {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
  [DecidableEq β]

def blockDerivative (f : (α ⊕ β → Fin 2) → A) (y : β → Fin 2) : A :=
  ∑ w : α → Fin 2, vertexSign w • f (Sum.elim w y)

theorem mobius_univ_eq_mobius_blockDerivative
    (f : (α ⊕ β → Fin 2) → A) : mobius f univ = mobius (blockDerivative f) univ := by
  rw [mobius_univ_eq_sum, mobius_univ_eq_sum,
    ← (Equiv.sumArrowEquivProdArrow α β (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [blockDerivative, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => ?_
  show vertexSign (Sum.elim w y) • f (Sum.elim w y) =
    vertexSign y • vertexSign w • f (Sum.elim w y)
  rw [vertexSign_sumElim, smul_smul, mul_comm (vertexSign w)]

omit [Fintype β] [DecidableEq α] in
theorem IsDiscreteCubeMorphism.sumElimFaceMap (S : Finset β) :
    IsDiscreteCubeMorphism (fun u : α ⊕ S → Fin 2 =>
      (Sum.elim (fun a => u (Sum.inl a)) (B0058.faceMap S 0 (fun s => u (Sum.inr s))) :
        α ⊕ β → Fin 2)) := by
  refine IsDiscreteCubeMorphism.of_forall fun l => ?_
  rcases l with a | b
  · exact Or.inr ⟨Sum.inl a, fun x => x, fun _ => rfl⟩
  · by_cases hb : b ∈ S
    · exact Or.inr ⟨Sum.inr ⟨b, hb⟩, fun x => x, fun u => by simp [B0058.faceMap, hb]⟩
    · exact Or.inl ⟨0, fun u => by simp [B0058.faceMap, hb]⟩

theorem mobius_blockDerivative (f : (α ⊕ β → Fin 2) → A)
    (S : Finset β) : mobius (blockDerivative f) S = mobius (fun u : α ⊕ S → Fin 2 =>
      f (Sum.elim (fun a => u (Sum.inl a)) (faceMap S 0 (fun s => u (Sum.inr s))))) univ := by
  rw [mobius_eq_mobius_univ_faceMap]
  conv_rhs => rw [mobius_univ_eq_mobius_blockDerivative]
  rfl

theorem IsDegreeLT.blockDerivative {r : ℕ}
    {f : (α ⊕ β → Fin 2) → A} (hf : IsDegreeLT (α ⊕ β) r f) :
    IsDegreeLT β (r - Fintype.card α) (B0063.blockDerivative f) := by
  rw [isDegreeLT_iff]
  intro S hS
  rw [mobius_blockDerivative]
  exact mobius_univ_eq_zero (hf.comp (IsDiscreteCubeMorphism.sumElimFaceMap S))
    (by simp [Fintype.card_sum]; omega)

omit [Fintype β] [DecidableEq β] in
theorem blockDerivative_ite (h : (β → Fin 2) → A) :
    blockDerivative (fun v : α ⊕ β → Fin 2 =>
      if ∀ a, v (Sum.inl a) = 1 then h (fun b => v (Sum.inr b)) else 0) = h := by
  funext y
  unfold blockDerivative
  rw [Finset.sum_eq_single 1]
  · simp [vertexSign]
  · intro w _ hw
    have : ¬ ∀ a, w a = 1 := fun h' => hw (funext h')
    simp [this]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

theorem IsDegreeLT.ite_block {r : ℕ}
    (hr : Fintype.card α ≤ r) {h : (β → Fin 2) → A}
    (hh : IsDegreeLT β (r - Fintype.card α) h) :
    IsDegreeLT (α ⊕ β) r (fun v => if ∀ a, v (Sum.inl a) = 1 then h (fun b => v (Sum.inr b))
      else 0) := by
  have h1 := isDegreeLT_prod_inl (α := α) (β := β)
  have h2 : IsDegreeLT (α ⊕ β) (r - Fintype.card α) (fun v => h (fun b => v (Sum.inr b))) :=
    hh.comp (IsDiscreteCubeMorphism.reindex Sum.inr)
  have h3 := (h1.smul h2).mono (show Fintype.card α + 1 + (r - Fintype.card α) - 1 ≤ r by omega)
  convert h3 using 1
  funext v
  by_cases hv : ∀ a, v (Sum.inl a) = 1
  · rw [ite_eq_left hv, Finset.prod_eq_one (fun a _ => by simp [hv a]), one_smul]
  · rw [ite_eq_right hv]
    obtain ⟨a, ha⟩ := not_forall.1 hv
    rw [Finset.prod_eq_zero (Finset.mem_univ a)
      (by rw [(fin_two_cases _).resolve_right ha]; rfl), zero_smul]

theorem isDegreeLT_of_ite_block {r : ℕ}
    {h : (β → Fin 2) → A} (hh : IsDegreeLT (α ⊕ β) r
      (fun v => if ∀ a, v (Sum.inl a) = 1 then h (fun b => v (Sum.inr b)) else 0)) :
    IsDegreeLT β (r - Fintype.card α) h := by
  have := IsDegreeLT.blockDerivative hh
  rwa [blockDerivative_ite] at this

def blockCompletion (e : (α ⊕ β → Fin 2) → A) (v : α ⊕ β → Fin 2) : A :=
  if ∀ a, v (Sum.inl a) = 1 then e v - blockDerivative e (fun b => v (Sum.inr b)) else e v

omit [Fintype β] [DecidableEq β] in
theorem blockCompletion_of_not {e : (α ⊕ β → Fin 2) → A} {v : α ⊕ β → Fin 2}
    (hv : ¬ ∀ a, v (Sum.inl a) = 1) : blockCompletion e v = e v := by
  simp [blockCompletion, hv]

theorem isDegreeLT_blockCompletion {t : ℕ} (ht : 1 ≤ t)
    (hα : Fintype.card α ≤ t + 1) {e : (α ⊕ β → Fin 2) → A}
    (he : ∀ a, IsDegreeLT (α ⊕ β) (t + 1) (fun v => e (Function.update v (Sum.inl a) 0))) :
    IsDegreeLT (α ⊕ β) (t + 1) (blockCompletion e) := by
  obtain ⟨e₀, he₀, he₀e⟩ := exists_isDegreeLT_extend ht e he
  have hcorr := IsDegreeLT.ite_block hα (h := fun y => -blockDerivative e₀ y)
    (IsDegreeLT.blockDerivative he₀).neg
  have hsum := he₀.add hcorr
  convert hsum using 1
  funext v
  by_cases hv : ∀ a, v (Sum.inl a) = 1
  · rw [blockCompletion, ite_eq_left hv, ite_eq_left hv]
    have hd : blockDerivative e (fun b => v (Sum.inr b)) -
        blockDerivative e₀ (fun b => v (Sum.inr b)) = e v - e₀ v := by
      unfold blockDerivative
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
      · have h1v : (Sum.elim (1 : α → Fin 2) (fun b => v (Sum.inr b)) : α ⊕ β → Fin 2) = v :=
          Nilspace.sumElim_eq_of_forall hv
        rw [← smul_sub, h1v]
        simp [vertexSign]
      · intro w _ hw
        have hw' : ¬ ∀ a,
            (Sum.elim w (fun b => v (Sum.inr b)) : α ⊕ β → Fin 2) (Sum.inl a) = 1 :=
          fun h' => hw (funext h')
        rw [← smul_sub, he₀e _ hw', sub_self, smul_zero]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    have : e v - blockDerivative e (fun b => v (Sum.inr b)) =
        e₀ v - blockDerivative e₀ (fun b => v (Sum.inr b)) := by
      rw [sub_eq_sub_iff_sub_eq_sub, ← hd]
    rw [this, sub_eq_add_neg]
  · rw [blockCompletion_of_not hv, ite_eq_right hv, add_zero, he₀e v hv]

end B0063
