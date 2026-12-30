module

public import B0194.Rank.MatrixRelation

@[expose] public noncomputable section

namespace B0194.PP

open Matrix

universe u

variable {R S : Type u} [Ring R] [Ring S] {κ μ : Type}
  [Fintype κ] [Fintype μ] (ρ : SylvesterRank R) {P : Formula R κ} {Q : Formula R μ}

def scalars (f : R →+* S) (M : TestModule S) : TestModule R where
  carrier := M.carrier
  module' := Module.compHom M.carrier f

omit [Fintype μ] in
theorem act_map (f : R →+* S) (M : TestModule S) (A : Matrix μ κ R) (x : Tuple M κ) :
    act (A.map f) x = act (M := scalars f M) A x := rfl

theorem length_precomp (A : Matrix μ κ R) (hq : Definable Q) :
    (Fintype.card κ : ℝ) - length ρ (fun M x => Q M (act A x)) ≤
      Fintype.card μ - length ρ Q := by
  let T := linearRelation A
  have ht := admissible_linearRelation ρ A
  have hs := ht.pp.corestrict hq
  have he : domain (corestrict T Q) = (fun M x => Q M (act A x)) := by
    funext M x
    simp [domain, corestrict, T, linearRelation]
  have hv := length_zero_of_le ρ (split_domain ρ hs).2.1
    (split_domain ρ ht.pp).2.1 ht.vert (fun _ _ h => h.1)
  have hl := hq.substitute (coordinates (Sum.inr : μ → κ ⊕ μ))
  have hi := length_inf_le ρ ht.pp hl definable_top le_top le_top
  rw [length_top, Fintype.card_sum, Nat.cast_add, ht.length_graph, length_preimage_snd ρ hq] at hi
  have hh := (split_domain ρ hs).2.2
  rw [he, hv, add_zero] at hh
  change _ ≤ _ + length ρ (graph (corestrict T Q)) at hi
  linarith

def product (P : Formula R κ) (Q : Formula R μ) : Formula R (κ ⊕ μ) :=
  fun M x => P M (x ∘ Sum.inl) ∧ Q M (x ∘ Sum.inr)

theorem Definable.product (hp : Definable P) (hq : Definable Q) :
    Definable (PP.product P Q) :=
  (hp.substitute (coordinates Sum.inl)).inf (hq.substitute (coordinates Sum.inr))

theorem length_product (hp : Definable P) (hq : Definable Q) :
    length ρ (product P Q) = length ρ P + length ρ Q := by
  have he : proj (product P Q) = P := by
    funext M x
    exact propext ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨0, h, hq.zero M⟩⟩
  have hf : fiber (product P Q) = Q := by
    funext M y
    exact propext ⟨And.right, fun h => ⟨hp.zero M, h⟩⟩
  rw [(split ρ (hp.product hq)).2.2, he, hf]

def nullSpace (A : Matrix μ κ R) : Formula R κ := fun _ x => act A x = 0

include ρ in
theorem definable_nullSpace (A : Matrix μ κ R) : Definable (nullSpace A) :=
  (split_image ρ (admissible_linearRelation ρ A).pp).2.1

theorem definable_zero : Definable (fun (M : TestModule R) (x : Tuple M κ) => x = 0) := by
  classical
  convert definable_system (1 : Matrix κ κ R) (0 : Matrix κ κ R) using 1
  funext M x
  simp [system]

omit [Fintype μ] in
theorem act_sum (A B : Matrix μ κ R) {M : TestModule R} (x : Tuple M κ) :
    act (A + B) x = act A x + act B x := by
  ext i
  simp [act, add_smul, Finset.sum_add_distrib]

end B0194.PP
