module

public import B0194.Groups.FreeTree
public import B0194.Rank.DoubleKernel

@[expose] public noncomputable section

namespace B0194

open SimpleGraph SemidirectProduct

universe u

variable {α G H : Type u} [Group G] [Group H]

namespace PermutedBasis

variable (ρ : G →* MulAut (FreeGroup α))

@[instance_reducible] def action : MulAction (FreeGroup α ⋊[ρ] G) (FreeGroup α) where
  smul g x := g.left * ρ g.right x
  one_smul x := by
    change 1 * ρ 1 x = x
    rw [map_one, one_mul]
    rfl
  mul_smul g h x := by
    change g.left * ρ g.right h.left * ρ (g.right * h.right) x =
      g.left * ρ g.right (h.left * ρ h.right x)
    rw [map_mul, MulAut.mul_apply, map_mul, mul_assoc]

variable (hp : ∀ (g : G) (a : α), ∃ b : α, ρ g (FreeGroup.of a) = FreeGroup.of b)

include hp

theorem maps_edge (g : FreeGroup α ⋊[ρ] G) (x : FreeGroup α) (a : α) :
    ∃ b : α, g.left * ρ g.right (x * FreeGroup.of a) =
      g.left * ρ g.right x * FreeGroup.of b := by
  obtain ⟨b, hb⟩ := hp g.right a
  exact ⟨b, by rw [map_mul, hb, mul_assoc]⟩

theorem preserves_adjacency (g : FreeGroup α ⋊[ρ] G) {x y : FreeGroup α}
    (h : (freeCayleyGraph α).Adj x y) :
    (freeCayleyGraph α).Adj (g.left * ρ g.right x) (g.left * ρ g.right y) := by
  obtain ⟨_, _, ⟨a, rfl⟩, he | he⟩ := (mulCayley_adj' _ _ _).mp h
  · subst y
    obtain ⟨b, hb⟩ := maps_edge ρ hp g x a
    rw [hb]
    exact freeCayleyGraph_adj _ _
  subst x
  obtain ⟨b, hb⟩ := maps_edge ρ hp g y a
  rw [hb]
  exact (freeCayleyGraph_adj _ _).symm

theorem no_inversion (g : FreeGroup α ⋊[ρ] G) {x y : FreeGroup α}
    (h : (freeCayleyGraph α).Adj x y)
    (hx : g.left * ρ g.right x = y) (hy : g.left * ρ g.right y = x) : False := by
  have he (z : FreeGroup α) (a : α) (h₁ : g.left * ρ g.right z = z * FreeGroup.of a)
      (h₂ : g.left * ρ g.right (z * FreeGroup.of a) = z) : False := by
    obtain ⟨b, hb⟩ := maps_edge ρ hp g z a
    rw [h₁, h₂] at hb
    have hc := edgeCount_mul a b z (z * FreeGroup.of a)
    rw [← hb, edgeCount_mul, ite_eq_left ⟨rfl, rfl⟩] at hc
    split at hc <;> omega
  obtain ⟨_, _, ⟨a, rfl⟩, ha | ha⟩ := (mulCayley_adj' _ _ _).mp h
  · subst ha
    exact he _ a hx hy
  subst ha
  exact he _ a hy hx

def tree (h : ∀ (g : G) (a : α), ∃ b : α, ρ g (FreeGroup.of a) = FreeGroup.of b) :
    TreeAction (FreeGroup α ⋊[ρ] G) where
  V := FreeGroup α
  graph := freeCayleyGraph α
  isTree := freeCayleyGraph_isTree α
  act := action ρ
  adj_smul g _ _ := preserves_adjacency ρ h g
  not_inversion g _ _ := no_inversion ρ h g

theorem injective_on_stabilizers (x : (tree ρ hp).V) :
    Function.Injective (rightHom.comp ((tree ρ hp).stab x).subtype) := by
  intro g h he
  change g.val.right = h.val.right at he
  have hg : g.val.left * ρ g.val.right x = x := g.property
  have hh : h.val.left * ρ h.val.right x = x := h.property
  rw [he] at hg
  exact Subtype.ext (SemidirectProduct.ext (mul_right_cancel (hg.trans hh.symm)) he)

end PermutedBasis

namespace GroupDouble

variable (i : H →* G)

theorem inclusion_injective : Function.Injective (inclusion i) := by
  intro x y he
  have hf : fold i x = fold i y := congrArg SemidirectProduct.right he
  have hx := evaluate_inclusion i x 1
  rw [he, evaluate_inclusion, hf] at hx
  exact (mul_left_cancel (mul_right_cancel hx)).symm

theorem action_permuted (g : G) (a : G ⧸ i.range) :
    ∃ b, action i g (FreeGroup.of a) = FreeGroup.of b :=
  ⟨g • a, rfl⟩

end GroupDouble

end B0194
