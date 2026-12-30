module

public import B0192.Criteria.PermutationEquations
public import Mathlib.Data.Finset.Lattice.Fold

public section

namespace B0192.PermutationEquations

open Monoid.Coprod

universe u

variable {A B : Type u} [Group A] [Group B]

theorem lift_fixed {X : Type u} (σ : A →* Equiv.Perm X) (τ : B →* Equiv.Perm X)
    (z : X) (hs : ∀ a, σ a z = z) (ht : ∀ b, τ b z = z) (g : Monoid.Coprod A B) :
    lift σ τ g z = z := by
  induction g using Monoid.Coprod.induction_on with
  | inl a => exact hs a
  | inr b => exact ht b
  | mul r s hr hs' => rw [map_mul, Equiv.Perm.mul_apply, hs', hr]

theorem subdivide (g : Monoid.Coprod A B) (V : Finset ℕ) (E : Edges A) (F : Edges B)
    (he : Inside V E) (hf : Inside V F) (i j : ℕ) (hi : i ∈ V) (hj : j ∈ V) :
    ∃ (W : Finset ℕ) (E' : Edges A) (F' : Edges B), V ⊆ W ∧ Inside W E' ∧ Inside W F' ∧
      E'.card + F'.card + V.card ≤ E.card + F.card + W.card + 1 ∧
      ∀ (X : Type u) (σ : A →* Equiv.Perm X) (τ : B →* Equiv.Perm X) (x : ℕ → X),
        Solution E' σ x → Solution F' τ x →
          Solution E σ x ∧ Solution F τ x ∧ lift σ τ g (x i) = x j ∧
          ∀ z : X, (∀ a, σ a z = z) → (∀ b, τ b z = z) →
            (∀ n ∈ V, x n = z) → ∀ n ∈ W, x n = z := by
  classical
  revert V E F he hf i j hi hj
  induction g using Monoid.Coprod.induction_on with
  | inl a =>
    intro V E F he hf i j hi hj
    let e := (i, a, j)
    refine ⟨V, insert e E, F, le_rfl, ?_, hf, ?_, ?_⟩
    · intro t h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact ⟨hi, hj⟩
      exact he _ h
    · have h := Finset.card_insert_le e E
      omega
    intro X σ τ x h h'
    exact ⟨fun _ ht => h _ (Finset.mem_insert_of_mem ht), h', h e (Finset.mem_insert_self _ _),
      fun _ _ _ hz => hz⟩
  | inr b =>
    intro V E F he hf i j hi hj
    let e := (i, b, j)
    refine ⟨V, E, insert e F, le_rfl, he, ?_, ?_, ?_⟩
    · intro t h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact ⟨hi, hj⟩
      exact hf _ h
    · have h := Finset.card_insert_le e F
      omega
    intro X σ τ x h h'
    exact ⟨h, fun _ ht => h' _ (Finset.mem_insert_of_mem ht), h' e (Finset.mem_insert_self _ _),
      fun _ _ _ hz => hz⟩
  | mul a b ha hb =>
    intro V E F he hf i j hi hj
    let k := V.sup id + 1
    have hk : k ∉ V := fun h =>
      (Nat.not_succ_le_self (V.sup id)) (Finset.le_sup (f := id) h)
    let U := insert k V
    have hu : V ⊆ U := Finset.subset_insert _ _
    have hk' : k ∈ U := Finset.mem_insert_self _ _
    have hE : Inside U E := fun e h => ⟨hu (he e h).1, hu (he e h).2⟩
    have hF : Inside U F := fun e h => ⟨hu (hf e h).1, hu (hf e h).2⟩
    obtain ⟨W, D, C, hw, hd, hc, h₁, h₂⟩ := hb U E F hE hF i k (hu hi) hk'
    obtain ⟨Z, D', C', hz, hd', hc', h₃, h₄⟩ := ha W D C hd hc k j (hw hk') (hw (hu hj))
    refine ⟨Z, D', C', fun _ h => hz (hw (hu h)), hd', hc', ?_, ?_⟩
    · have hu' : U.card = V.card + 1 := Finset.card_insert_of_notMem hk
      omega
    intro X σ τ x h h'
    obtain ⟨hD, hC, h₅, h₆⟩ := h₄ X σ τ x h h'
    obtain ⟨hE', hF', h₇, h₈⟩ := h₂ X σ τ x hD hC
    refine ⟨hE', hF', by rw [map_mul, Equiv.Perm.mul_apply, h₇, h₅], ?_⟩
    intro z hs ht hv
    apply h₆ z hs ht
    apply h₈ z hs ht
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · rw [← h₇, hv i hi]
      exact lift_fixed σ τ z hs ht b
    exact hv n hn

theorem exists_equations (s : Finset (Monoid.Coprod A B)) :
    ∃ (V : Finset ℕ) (E : Edges A) (F : Edges B), 0 ∈ V ∧ Inside V E ∧ Inside V F ∧
      E.card + F.card + 1 ≤ s.card + V.card ∧
      ∀ (X : Type u) (σ : A →* Equiv.Perm X) (τ : B →* Equiv.Perm X) (x : ℕ → X),
        Solution E σ x → Solution F τ x →
          (∀ g ∈ s, lift σ τ g (x 0) = x 0) ∧
          ((∀ a, σ a (x 0) = x 0) → (∀ b, τ b (x 0) = x 0) → ∀ n ∈ V, x n = x 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{0}, ∅, ∅, by simp, by simp [Inside], by simp [Inside], by simp, ?_⟩
    intro X σ τ x _ _
    simp
  | @insert g s hg ih =>
    obtain ⟨V, E, F, hv, he, hf, hc, h⟩ := ih
    obtain ⟨W, D, C, hw, hd, ht, h₁, h₂⟩ := subdivide g V E F he hf 0 0 hv hv
    refine ⟨W, D, C, hw hv, hd, ht, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hg]
      omega
    intro X σ τ x hD hC
    obtain ⟨hE, hF, ha, hb⟩ := h₂ X σ τ x hD hC
    obtain ⟨hs, hz⟩ := h X σ τ x hE hF
    refine ⟨fun t ht' => ?_, fun hσ hτ => hb _ hσ hτ (hz hσ hτ)⟩
    rcases Finset.mem_insert.mp ht' with rfl | ht'
    · exact ha
    exact hs t ht'

theorem exists_rigid {s : Finset (Monoid.Coprod A B)}
    (hs : Subgroup.closure (s : Set (Monoid.Coprod A B)) = ⊤) :
    ∃ (V : Finset ℕ) (E : Edges A) (F : Edges B), V.Nonempty ∧ Inside V E ∧ Inside V F ∧
      E.card + F.card + 1 ≤ s.card + V.card ∧ Rigid V E F := by
  obtain ⟨V, E, F, hv, he, hf, hc, h⟩ := exists_equations s
  refine ⟨V, E, F, ⟨0, hv⟩, he, hf, hc, ?_⟩
  intro X σ τ x hE hF i hi
  obtain ⟨ht, hz⟩ := h X σ τ x hE hF
  have hp (g : Monoid.Coprod A B) : lift σ τ g (x 0) = x 0 := by
    have hm : g ∈ Subgroup.closure (s : Set (Monoid.Coprod A B)) := by
      rw [hs]
      exact Subgroup.mem_top _
    induction hm using Subgroup.closure_induction with
    | mem g hg => exact ht g hg
    | one => simp
    | mul a b _ _ ha hb => rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
    | inv a _ ha =>
      apply (lift σ τ a).injective
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, ha]
      simp
  have ha (a : A) : σ a (x 0) = x 0 := hp (inl a)
  have hb (b : B) : τ b (x 0) = x 0 := hp (inr b)
  have hh := hz ha hb
  rw [hh i hi]
  exact ⟨fun j hj => (hh j hj).symm, ha, hb⟩

end B0192.PermutationEquations
