module

public import B0021.Multisets.Pair
public import B0021.Tensor.PowerForm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Multiset.Filter
import Mathlib.Logic.Equiv.Sum

@[expose] public section

namespace B0021

open Statements Finset

noncomputable section

private theorem card_fiber {α γ : Type*} [Fintype α] [DecidableEq γ] (f : α → γ) (c : γ) :
    Fintype.card {a // f a = c} = Multiset.count c (univ.val.map f) := by
  rw [Fintype.card_subtype, Multiset.count_map, Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun a _ => eq_comm)

theorem exists_embedding_of_map_le {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    {f : α → γ} {g : β → γ} (h : univ.val.map f ≤ univ.val.map g) :
    ∃ e : α ↪ β, ∀ a, g (e a) = f a := by
  have hc : ∀ c, Fintype.card {a // f a = c} ≤ Fintype.card {b // g b = c} := by
    intro c
    rw [card_fiber f c, card_fiber g c]
    exact Multiset.le_iff_count.1 h c
  let e : ∀ c, {a // f a = c} ↪ {b // g b = c} :=
    fun c => (Function.Embedding.nonempty_of_card_le (hc c)).some
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.toEmbedding.trans
    ((Function.Embedding.sigmaMap (Function.Embedding.refl γ) e).trans
      (Equiv.sigmaFiberEquiv g).toEmbedding), fun a => ?_⟩
  exact (e (f a) ⟨a, rfl⟩).2

private theorem map_sum_two {N : ℕ} (p : Fin N → Graph) :
    univ.val.map (fun f : Fin 2 → Fin N => ∑ j, p (f j)) =
      combine (univ.val.map p) (univ.val.map p) :=
  (map_sum_succ (k := 1) p).trans (by rw [map_sum_one])

private theorem map_sum_three {N : ℕ} (p : Fin N → Graph) :
    univ.val.map (fun f : Fin 3 → Fin N => ∑ j, p (f j)) =
      combine (univ.val.map p) (combine (univ.val.map p) (univ.val.map p)) :=
  (map_sum_succ (k := 2) p).trans (by rw [map_sum_two])

private theorem restricts_block (s D : ℕ) [NeZero s] {N : ℕ} {p q : Fin N → Graph}
    (hp : ∀ k e, p k e ≤ D) (hq : ∀ k e, q k e ≤ D) (f : Fin 2 → Fin N) (f' : Fin 3 → Fin N)
    (hf : ∑ j, q (f' j) = ∑ j, p (f j)) :
    Restricts (rowTensor s (powerLayout D 1 q f')) (rowTensor s (powerLayout D 1 p f)) := by
  have hc : ∀ e, ∑ j, q (f' j) e = ∑ j, p (f j) e := fun e => by
    simpa only [Finset.sum_apply] using congrFun hf e
  obtain ⟨ρ, h₁, h₂⟩ := exists_layout_embedding (ℓ := powerLayout D 1 q f')
    (ℓ' := powerLayout D 1 p f) (fun e => by
      rw [count_powerLayout D 1 q hq, count_powerLayout D 1 p hp]
      simp only [mapGraph]
      exact hc _) (by
      have a := count_none_powerLayout D 1 p hp f
      have b := count_none_powerLayout D 1 q hq f'
      rw [Finset.sum_comm] at a b
      simp only [hc] at b
      omega)
  exact restricts_rowTensor_drop s ρ h₁ h₂

theorem restricts_graphFamilyTensor_three_two (K : Type*) [CommSemiring K] (s D : ℕ) [NeZero s]
    {N : ℕ} {p q : Fin N → Graph} (hp : ∀ k e, p k e ≤ D) (hq : ∀ k e, q k e ≤ D)
    (h : combine (univ.val.map p) (univ.val.map p) ≤
      combine (univ.val.map q) (combine (univ.val.map q) (univ.val.map q))) :
    Restricts (tensorPower (castTensor K (graphFamilyTensor s D q)) 3)
      (tensorPower (castTensor K (graphFamilyTensor s D p)) 2) := by
  obtain ⟨φ, hφ⟩ := exists_embedding_of_map_le
    (f := fun f : Fin 2 → Fin N => ∑ j, p (f j)) (g := fun f : Fin 3 → Fin N => ∑ j, q (f j))
    (by rw [map_sum_two, map_sum_three]; exact h)
  have h₁ := restricts_powerForm K s D 3 1 q
  have h₃ := restricts_of_powerForm K s D 2 1 p
  rw [relabel_one] at h₁ h₃
  refine restricts_trans h₁ (restricts_trans (restricts_cast K ?_) h₃)
  exact restricts_directSum_embed φ fun f => restricts_block s D hp hq f (φ f) (hφ f)

end

end B0021
