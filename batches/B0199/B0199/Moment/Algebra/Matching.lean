module

public import B0199.Moment.Algebra.Conditions
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public section

namespace B0199.Moment.Algebra

variable {k I Γ M D : Type} [Field k] [Group Γ] [AddCommGroup M] [Module k M]
    {m : I → M} {ρ : Γ → M → M} {κ : Γ → k} {γ : I → k} {φ : I → D → M →ₗ[k] k}
    {far : I → I → Prop}

theorem matchingForm_symm (hκ : ∀ g h, κ (g * h) = κ g * κ h) (hκ1 : κ 1 = 1) (a : I → D)
    (i j : I) (g : Γ) :
    matchingForm m ρ κ γ φ a j i g = κ g * matchingForm m ρ κ γ φ a i j g⁻¹ := by
  have e : κ g * κ g⁻¹ = 1 := by rw [← hκ, mul_inv_cancel, hκ1]
  simp only [matchingForm, inv_inv]
  linear_combination (-(γ j * φ i (a i) (ρ g (m j)))) * e

theorem matching_ext_odd (hγ : ∀ i, γ i ≠ 0) (hi : ∀ i, Function.Injective (φ i))
    {a b : I → D} (ha : ∀ i j, far i j → ∀ g, matchingForm m ρ κ γ φ a i j g = 0)
    (hb : ∀ i j, far i j → ∀ g, matchingForm m ρ κ γ φ b i j g = 0)
    {S : Finset I} (hs : orbitSpan (k := k) m ρ S = ⊤) (he : ∀ i ∈ S, a i = b i)
    {j : I} (hj : ∀ i ∈ S, far i j) : a j = b j := by
  apply hi j
  apply LinearMap.ext
  intro v
  have hv : v ∈ orbitSpan (k := k) m ρ S := by rw [hs]; trivial
  unfold orbitSpan at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, his, g, rfl⟩ := hx
    have e1 := ha i j (hj i his) g
    have e2 := hb i j (hj i his) g
    simp only [matchingForm] at e1 e2
    rw [he i his] at e1
    have : γ i * (φ j (a j) (ρ g (m i)) - φ j (b j) (ρ g (m i))) = 0 := by
      linear_combination e1 - e2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (hγ i))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

theorem restriction_bound_odd [Fintype D] [DecidableEq I] (A : Finset (I → D)) (S T : Finset I)
    (h : ∀ a ∈ A, ∀ b ∈ A, (∀ i ∈ S, a i = b i) → (∀ i ∈ T, a i = b i) → a = b) :
    A.card ≤ Fintype.card D ^ (S.card + T.card) := by
  classical
  let f : A → (S → D) × (T → D) := fun a => (fun i => a.val i.val, fun i => a.val i.val)
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply h a.val a.property b.val b.property
    · exact fun i hi => congrFun (congrArg Prod.fst hab) ⟨i, hi⟩
    · exact fun i hi => congrFun (congrArg Prod.snd hab) ⟨i, hi⟩
  simpa [Fintype.card_prod, Fintype.card_fun, pow_add] using Fintype.card_le_of_injective f hf

theorem matchingOdd : MatchingOdd := by
  intro k I Γ M D _ _ _ _ _ _ m ρ κ γ φ far Λ hκ hκ1 hγ hi hm
  refine ⟨fun a i j g => matchingForm_symm hκ hκ1 a i j g, fun S hs => ⟨fun T ht hf => ?_,
    fun N hn => ?_⟩⟩
  · have inj : ∀ a ∈ Λ, ∀ b ∈ Λ, (∀ i ∈ S, a i = b i) → (∀ i ∈ T, a i = b i) → a = b := by
      intro a ha b hb es et
      funext j
      rcases hf j with h | h
      · exact matching_ext_odd hγ hi (hm a ha) (hm b hb) hs es h
      · exact matching_ext_odd hγ hi (hm a ha) (hm b hb) ht et h
    refine ⟨fun a ha b hb e => inj a ha b hb (fun i hi => e i (Finset.mem_union_left _ hi))
      (fun i hi => e i (Finset.mem_union_right _ hi)), restriction_bound_odd Λ S T inj⟩
  · apply restriction_bound_odd
    intro a ha b hb es en
    funext j
    by_cases hj : j ∈ N
    · exact en j hj
    · exact matching_ext_odd hγ hi (hm a ha) (hm b hb) hs es (hn j hj)

end B0199.Moment.Algebra
