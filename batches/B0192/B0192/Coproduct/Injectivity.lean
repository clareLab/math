module

public import B0192.Coproduct.Coefficient
public import B0192.Sylvester.Stabilization

@[expose] public section

namespace B0192.AmalgamatedProduct

universe u

open Matrix Finsupp ReducedWord

variable {E A B : Type u} [DivisionRing E] [Ring A] [Ring B] [Nontrivial A] [Nontrivial B]
  {f : E →+* A} {g : E →+* B} {ι μ κ : Type*} [Fintype κ]
  {P : Matrix ι κ A} {Q : Matrix μ κ B}

theorem eq_zero_of_constant_left
    (hp : ∀ c : κ → E, (∀ a, ∑ j, P a j * f (c j) = 0) → ∀ j, c j = 0)
    (hq : ∀ c : κ → E, (∀ b, ∑ j, Q b j * g (c j) = 0) → ∀ j, c j = 0)
    (x : κ → AmalgamatedProduct f g)
    (hx : ∀ a, ∃ d : A, ∑ j, inl f g (P a j) * x j = inl f g d)
    (hy : ∀ b, ∑ j, inr f g (Q b j) * x j = 0) : ∀ j, x j = 0 := by
  classical
  let l := (nonempty_leftBasis f).some
  let r := (nonempty_leftBasis g).some
  let u := single (baseWord l r) (1 : E)
  let ρ := representation l r
  let X := fun j => ρ (x j) u
  intro i
  by_contra hn
  have hne : X i ≠ 0 := by
    intro he
    have hh := congrArg (normalSum l r) he
    unfold X ρ u at hh
    rw [normalSum_representation, normalSum_base, mul_one] at hh
    exact hn (hh.trans (by simp [normalSum]))
  rcases exists_maximal_word X ⟨i, hne⟩ with ⟨s, hs, ⟨k, hk⟩, hz⟩ | ⟨s, ⟨k, hk⟩, hz⟩
  · apply hk
    refine hp (fun j => X j (s, none)) (fun a => ?_) k
    obtain ⟨d, hd⟩ := hx a
    have hh := congrArg (fun y => ρ y u) hd
    have he : (∑ j, l.actHom (Equiv.refl _) (P a j) (X j)) =
        l.actHom (Equiv.refl _) d u := by
      simpa only [X, ρ, representation, map_sum, LinearMap.sum_apply, map_mul, lift_inl,
        mul_apply_eq_comp] using hh
    have h₁ := l.coordEquiv_sum_act (Equiv.refl _) (P a) X s hz
    rw [he, LeftBasis.actHom_apply, LeftBasis.act_apply, AddEquiv.apply_symm_apply,
      mapRange_apply] at h₁
    exact h₁.symm.trans (by simp [u, LeftBasis.coordEquiv_single, baseWord, hs])
  · apply hk
    refine hq (fun j => X j (rightIndex.symm (s, none))) (fun b => ?_) k
    have hh := congrArg (fun y => ρ y u) (hy b)
    have he : (∑ j, r.actHom rightIndex (Q b j) (X j)) = 0 := by
      simpa only [X, ρ, representation, map_sum, LinearMap.sum_apply, map_mul, lift_inr,
        mul_apply_eq_comp, map_zero, LinearMap.zero_apply] using hh
    have h₂ := r.coordEquiv_sum_act rightIndex (Q b) X s hz
    rw [he, map_zero] at h₂
    exact h₂.symm

theorem satisfiesNullity_of_independent [Fintype ι] [Fintype μ] [DecidableEq (ι ⊕ μ)]
    (hp : ∀ c : κ → E, (∀ a, ∑ j, P a j * f (c j) = 0) → ∀ j, c j = 0)
    (hq : ∀ c : κ → E, (∀ b, ∑ j, Q b j * g (c j) = 0) → ∀ j, c j = 0) :
    SatisfiesNullity (fromRows (P.map (inl f g)) (Q.map (inr f g))) := by
  classical
  apply satisfiesNullity_of_injective
  · intro p X hx
    ext j k
    exact eq_zero_of_constant_left hp hq (fun t => X t k)
      (fun a => ⟨0, (congrArg (fun M => M (.inl a) k) hx).trans (map_zero _).symm⟩)
      (fun b => congrArg (fun M => M (.inr b) k) hx) j
  intro C hc
  cases isEmpty_or_nonempty ι with
  | inl he =>
    have hk : IsEmpty κ := ⟨fun j =>
      one_ne_zero (hp (fun _ => 1) (fun a => isEmptyElim a) j)⟩
    have h : IsEmpty (ι ⊕ μ) := ⟨fun i => by
      have hh := congrArg (fun M => M i i) hc
      simp [Matrix.mul_apply] at hh⟩
    simp
  | inr he =>
    obtain ⟨a⟩ := he
    let c := fun j => C j (.inl a)
    have h₁ (u : ι) : ∃ d : A, ∑ j, inl f g (P u j) * c j = inl f g d := by
      refine ⟨if u = a then 1 else 0, ?_⟩
      have hh := congrArg (fun M => M (.inl u) (.inl a)) hc
      simpa [Matrix.mul_apply, Matrix.one_apply, c, apply_ite] using hh
    have h₂ (v : μ) : ∑ j, inr f g (Q v j) * c j = 0 := by
      have hh := congrArg (fun M => M (.inr v) (.inl a)) hc
      simpa [Matrix.mul_apply, Matrix.one_apply, c] using hh
    have hz := eq_zero_of_constant_left hp hq c h₁ h₂
    have hh := congrArg (fun M => M (.inl a) (.inl a)) hc
    change (∑ j, inl f g (P a j) * c j) = _ at hh
    simp [hz] at hh

end B0192.AmalgamatedProduct
