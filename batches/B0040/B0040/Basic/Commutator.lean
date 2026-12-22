module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group

@[expose] public section

namespace B0040

open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]

def rnest : List G → G
  | [] => 1
  | [g] => g
  | g :: gs => ⁅g, rnest gs⁆

@[simp] theorem rnest_nil : rnest ([] : List G) = 1 := rfl

@[simp] theorem rnest_singleton (g : G) : rnest [g] = g := rfl

theorem rnest_cons_cons (g h : G) (gs : List G) :
    rnest (g :: h :: gs) = ⁅g, rnest (h :: gs)⁆ :=
  rfl

theorem rnest_cons {g : G} {gs : List G} (h : gs ≠ []) : rnest (g :: gs) = ⁅g, rnest gs⁆ := by
  cases gs with
  | nil => exact absurd rfl h
  | cons k gs => rfl

theorem map_rnest (f : G →* H) : ∀ gs : List G, f (rnest gs) = rnest (gs.map f)
  | [] => by simp
  | [g] => by simp
  | g :: h :: gs => by
    rw [rnest_cons_cons, map_commutatorElement, map_rnest f (h :: gs)]
    rfl

theorem conj_eq_comm_mul (g h : G) : g * h * g⁻¹ = ⁅g, h⁆ * h := by
  rw [commutatorElement_def]
  group

theorem commute_comm {x g h : G} (hg : Commute x g) (hh : Commute x h) : Commute x ⁅g, h⁆ := by
  rw [commutatorElement_def]
  exact ((hg.mul_right hh).mul_right hg.inv_right).mul_right hh.inv_right

theorem commute_rnest {x : G} : ∀ {gs : List G}, (∀ g ∈ gs, Commute x g) → Commute x (rnest gs)
  | [], _ => Commute.one_right x
  | [g], h => h g (List.mem_singleton_self g)
  | g :: k :: gs, h => by
    rw [rnest_cons_cons]
    exact commute_comm (h g List.mem_cons_self)
      (commute_rnest fun y hy => h y (List.mem_cons_of_mem g hy))

theorem conj_pow_eq {α β : G} (h₁ : Commute ⁅α, β⁆ α) (i : ℕ) :
    α ^ i * β * (α ^ i)⁻¹ = ⁅α, β⁆ ^ i * β := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : α * β * α⁻¹ = ⁅α, β⁆ * β := conj_eq_comm_mul α β
    have c : α * ⁅α, β⁆ ^ i * α⁻¹ = ⁅α, β⁆ ^ i := by
      rw [(h₁.pow_left i).symm.eq]
      group
    calc α ^ (i + 1) * β * (α ^ (i + 1))⁻¹ = α * (α ^ i * β * (α ^ i)⁻¹) * α⁻¹ := by group
      _ = α * ⁅α, β⁆ ^ i * α⁻¹ * (α * β * α⁻¹) := by rw [ih]; group
      _ = ⁅α, β⁆ ^ (i + 1) * β := by rw [c, e, pow_succ, mul_assoc]

theorem comm_pow_eq_one {α β : G} {n : ℕ} (h₁ : Commute ⁅α, β⁆ α) (hα : α ^ n = 1) :
    ⁅α, β⁆ ^ n = 1 := by
  have h := conj_pow_eq h₁ n
  rw [hα] at h
  simpa using h

theorem comm_comm_eq_comm_comm {A B C : G} (hAC : Commute A C) (hDE : Commute ⁅A, B⁆ ⁅B, C⁆)
    (hEC : Commute ⁅B, C⁆ C) : ⁅A, ⁅B, C⁆⁆ = ⁅⁅A, B⁆, C⁆ := by
  have hD : A * B * A⁻¹ = ⁅A, B⁆ * B := conj_eq_comm_mul A B
  have hE : B * C * B⁻¹ = ⁅B, C⁆ * C := conj_eq_comm_mul B C
  have hC : A * C * A⁻¹ = C := by
    rw [hAC.eq]
    group
  have hcomm : Commute ⁅B, C⁆ ⁅⁅A, B⁆, C⁆ := commute_comm hDE.symm hEC
  have h1 : A * ⁅B, C⁆ * A⁻¹ = ⁅B, C⁆ * ⁅⁅A, B⁆, C⁆ := by
    rw [conjugate_commutatorElement, hD, hC]
    generalize ⁅A, B⁆ = D at hDE ⊢
    generalize ⁅B, C⁆ = E at hDE hE ⊢
    calc ⁅D * B, C⁆ = D * (B * C * B⁻¹) * D⁻¹ * C⁻¹ := by group
      _ = D * E * C * D⁻¹ * C⁻¹ := by rw [hE]; group
      _ = E * D * C * D⁻¹ * C⁻¹ := by rw [hDE.eq]
      _ = E * ⁅D, C⁆ := by rw [commutatorElement_def D C]; group
  rw [commutatorElement_def A ⁅B, C⁆, h1, hcomm.eq, mul_inv_cancel_right]

theorem mul_mul_mul_inv_mul_inv {a b k : G} (ha : Commute k a) (hb : Commute k b) :
    a * b * k * a⁻¹ * b⁻¹ = ⁅a, b⁆ * k := by
  have e := (ha.inv_right.mul_right hb.inv_right).eq
  calc a * b * k * a⁻¹ * b⁻¹ = a * b * (k * (a⁻¹ * b⁻¹)) := by group
    _ = a * b * (a⁻¹ * b⁻¹ * k) := by rw [e]
    _ = ⁅a, b⁆ * k := by rw [commutatorElement_def]; group

theorem comm_eq_of_commute_mul {α α' β β' : G} (h₁ : Commute α α') (h₂ : Commute β β')
    (h₃ : Commute α β') (h₄ : Commute α' β) (h : Commute (α * α') (β * β'⁻¹)) :
    ⁅α', β'⁆ = ⁅α, β⁆ ∧ Commute ⁅α, β⁆ α ∧ Commute ⁅α, β⁆ β ∧ Commute ⁅α, β⁆ α' ∧
      Commute ⁅α, β⁆ β' := by
  have hKα : Commute (α' * β'⁻¹ * α'⁻¹ * β') α :=
    ((h₁.symm.mul_left h₃.symm.inv_left).mul_left h₁.symm.inv_left).mul_left h₃.symm
  have hKβ : Commute (α' * β'⁻¹ * α'⁻¹ * β') β :=
    ((h₄.mul_left h₂.symm.inv_left).mul_left h₄.inv_left).mul_left h₂.symm
  have key : ⁅α, β⁆ * (α' * β'⁻¹ * α'⁻¹ * β') = 1 := by
    rw [← mul_mul_mul_inv_mul_inv hKα hKβ]
    calc α * β * (α' * β'⁻¹ * α'⁻¹ * β') * α⁻¹ * β⁻¹
        = α * (β * α') * β'⁻¹ * α'⁻¹ * (β' * α⁻¹) * β⁻¹ := by group
      _ = α * (α' * β) * β'⁻¹ * α'⁻¹ * (α⁻¹ * β') * β⁻¹ := by
          rw [← h₄.eq, ← h₃.inv_left.eq]
      _ = ⁅α * α', β * β'⁻¹⁆ := by rw [commutatorElement_def]; group
      _ = 1 := commutatorElement_eq_one_iff_commute.mpr h
  have hc : ⁅α, β⁆ = (α' * β'⁻¹ * α'⁻¹ * β')⁻¹ := eq_inv_of_mul_eq_one_left key
  have hcα' : Commute ⁅α, β⁆ α' := (commute_comm h₁.symm h₄).symm
  have hcβ' : Commute ⁅α, β⁆ β' := (commute_comm h₃.symm h₂.symm).symm
  refine ⟨?_, hc ▸ hKα.inv_left, hc ▸ hKβ.inv_left, hcα', hcβ'⟩
  have e : ⁅α', β'⁆ = β' * (α' * β'⁻¹ * α'⁻¹ * β')⁻¹ * β'⁻¹ := by
    rw [commutatorElement_def]
    group
  rw [e, ← hc, hcβ'.symm.eq, mul_inv_cancel_right]

end B0040
