module

public import B0047.Quantum.CodeState

@[expose] public section

namespace B0047

theorem card_filter_curry {ι β F : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    [DecidableEq β] [Fintype F] [DecidableEq F] (R : ι → (β → F) → Prop)
    [∀ j, DecidablePred (R j)] :
    (Finset.univ.filter fun x : ι × β → F => ∀ j, R j fun b => x (j, b)).card =
      ∏ j, (Finset.univ.filter (R j)).card := by
  rw [← Fintype.card_subtype]
  let e : {x : ι × β → F // ∀ j, R j fun b => x (j, b)} ≃ ((j : ι) → {y : β → F // R j y}) :=
    { toFun := fun x j => ⟨fun b => x.1 (j, b), x.2 j⟩
      invFun := fun y => ⟨fun p => (y p.1).1 p.2, fun j => (y j).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  exact Finset.prod_congr rfl fun j _ => Fintype.card_subtype (R j)

theorem card_filter_sum {α β F : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype F] [DecidableEq F] (R₁ : (α → F) → Prop) (R₂ : (β → F) → Prop)
    [DecidablePred R₁] [DecidablePred R₂] :
    (Finset.univ.filter fun x : α ⊕ β → F =>
      R₁ (fun a => x (.inl a)) ∧ R₂ (fun b => x (.inr b))).card =
      (Finset.univ.filter R₁).card * (Finset.univ.filter R₂).card := by
  rw [← Fintype.card_subtype]
  let e : {x : α ⊕ β → F // R₁ (fun a => x (.inl a)) ∧ R₂ (fun b => x (.inr b))} ≃
      {y // R₁ y} × {z // R₂ z} :=
    { toFun := fun x => (⟨fun a => x.1 (.inl a), x.2.1⟩, ⟨fun b => x.1 (.inr b), x.2.2⟩)
      invFun := fun p => ⟨Sum.elim p.1.1 p.2.1, p.1.2, p.2.2⟩
      left_inv := fun x => Subtype.ext (funext fun s => by cases s <;> rfl)
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype]

theorem card_filter_iff {α : Type} {i₁ i₂ : Fintype α} {p p' : α → Prop}
    {dp : DecidablePred p} {dp' : DecidablePred p'} (h : ∀ x, p x ↔ p' x) :
    (@Finset.filter α p dp (@Finset.univ α i₁)).card =
      (@Finset.filter α p' dp' (@Finset.univ α i₂)).card := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  exact congrArg Finset.card (Finset.filter_congr fun x _ => h x)

theorem card_vanish_curry {ι : Type} [Fintype ι] [DecidableEq ι] {m q : ℕ} [NeZero q]
    (Q : ι → (Fin m → Fin q) → Prop) [∀ j, DecidablePred (Q j)] (Z : ι × Fin m → Prop)
    [DecidablePred Z] (p : (ι × Fin m → Fin q) → Prop) [DecidablePred p]
    (hp : ∀ x, p x ↔ (∀ j, Q j fun s => x (j, s)) ∧ ∀ i, Z i → x i = 0) :
    (Finset.univ.filter p).card =
      ∏ j, (Finset.univ.filter fun y : Fin m → Fin q => Q j y ∧ ∀ s, Z (j, s) → y s = 0).card := by
  rw [← card_filter_curry]
  refine card_filter_iff fun x => ?_
  rw [hp]
  constructor
  · rintro ⟨h1, h2⟩ j
    exact ⟨h1 j, fun s hs => h2 (j, s) hs⟩
  · intro h
    exact ⟨fun j => (h j).1, fun i hi => (h i.1).2 i.2 hi⟩

theorem filter_mem_filter {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β)
    (P : β → Prop) [DecidablePred P] :
    (Finset.univ.filter fun s => f s ∈ Finset.univ.filter P) =
      Finset.univ.filter fun s => P (f s) := by
  ext s
  simp

theorem filter_not_mem_filter {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : α → β) (P : β → Prop) [DecidablePred P] :
    (Finset.univ.filter fun s => f s ∉ Finset.univ.filter P) =
      (Finset.univ.filter fun s => P (f s))ᶜ := by
  ext s
  simp

theorem entropy_div_log {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} [NeZero q]
    {P : (κ → Fin q) → Prop} [DecidablePred P] (hz : P 0)
    (hs : ∀ x y, P x → P y → P (x - y)) (α : ℝ)
    (hα : α ^ 2 * (Finset.univ.filter P).card = 1) (K : Finset κ) (hq : 1 < q)
    {EN EIn EOut : ℕ} (hN : (Finset.univ.filter P).card = q ^ EN)
    (hIn : (Finset.univ.filter fun x : κ → Fin q => P x ∧ ∀ i, i ∉ K → x i = 0).card = q ^ EIn)
    (hOut : (Finset.univ.filter fun x : κ → Fin q => P x ∧ ∀ i ∈ K, x i = 0).card = q ^ EOut) :
    entropy K (codeState P α) / Real.log q = (EN : ℝ) - EIn - EOut := by
  have hlog : Real.log q ≠ 0 := by
    have : (1 : ℝ) < q := by exact_mod_cast hq
    exact (Real.log_pos this).ne'
  rw [entropy_codeState hz hs α hα K, cardIn_eq, cardOut_eq, hN, hIn, hOut]
  push_cast
  rw [Real.log_pow, Real.log_pow, Real.log_pow]
  rw [div_eq_iff hlog]
  ring

end B0047
