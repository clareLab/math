module

public import B0190.Pictures.Replication
public import B0190.Pictures.Tables

@[expose] public section

namespace B0190

noncomputable section

open Statements.Diagram

variable {ι X Y : Type*} (D : ℕ)

theorem copyMap_injective {w : X → ℕ} {v : Y → ℕ} (f : X → Y) (h : ∀ x, v (f x) = w x)
    (hf : Function.Injective f) : Function.Injective (copyMap D f h) := by
  intro p q he
  apply copies_ext D
  · exact hf (congrArg Sigma.fst he)
  · exact congrArg (fun z => z.2.val) he

theorem exists_equiv_copies [Fintype X] [Fintype Y] (w : X → ℕ) (v : Y → ℕ)
    (f : ι → X) (g : ι → Y) (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ i, v (g i) = w (f i))
    (hc : Fintype.card (Copies D w) = Fintype.card (Copies D v)) :
    ∃ e : Copies D w ≃ Copies D v, ∀ i p, p.1 = f i → (e p).1 = g i ∧ (e p).2.val = p.2.val := by
  let d := w ∘ f
  let a := copyMap D (w := d) (v := w) f (fun _ => rfl)
  let b := copyMap D (w := d) (v := v) g h
  obtain ⟨e, he⟩ := exists_equiv_of_injective (Fintype.equivOfCardEq hc) a b
    (copyMap_injective D f _ hf) (copyMap_injective D g _ hg)
  refine ⟨e, fun i p hp => ?_⟩
  let q : Copies D d := ⟨i, p.2.val, by simp only [d, Function.comp_apply, ← hp]; exact p.2.isLt⟩
  have hh : e p = b q := by
    rw [← he]
    exact congrArg e (copies_ext D _ _ hp rfl)
  rw [hh]
  exact ⟨rfl, rfl⟩

theorem inverse_copies {w : X → ℕ} {v : Y → ℕ}
    (f : ι → X) (g : ι → Y) (h : ∀ i, v (g i) = w (f i)) (e : Copies D w ≃ Copies D v)
    (he : ∀ i p, p.1 = f i → (e p).1 = g i ∧ (e p).2.val = p.2.val) :
    ∀ i q, q.1 = g i → (e.symm q).1 = f i ∧ (e.symm q).2.val = q.2.val := by
  intro i q hq
  let p : Copies D w := ⟨f i, q.2.val, by rw [← h, ← hq]; exact q.2.isLt⟩
  obtain ⟨hp, ht⟩ := he i p rfl
  have hh : e p = q := copies_ext D _ _ (hp.trans hq.symm) ht
  rw [← hh, Equiv.symm_apply_apply]
  exact ⟨rfl, ht.symm⟩

end

end B0190
