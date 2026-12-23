module

public import B0079.Network.Amplification

@[expose] public section

namespace B0079

open B0073 Finset Subdivision

theorem divergence_eq_sum_ite {V A M : Type*} [Fintype A] [DecidableEq V] [AddCommGroup M]
    (ends : A → V × V) (m : A → M) (v : V) :
    divergence ends m v =
      ∑ a, ((if (ends a).2 = v then m a else 0) - (if (ends a).1 = v then m a else 0)) := by
  rw [divergence, Finset.sum_filter, Finset.sum_filter, Finset.sum_sub_distrib]

theorem sum_divergence_filter {V A M : Type*} [Fintype A] [Fintype V] [DecidableEq V]
    [AddCommGroup M] (ends : A → V × V) (m : A → M) (p : V → Prop) [DecidablePred p] :
    ∑ v ∈ univ.filter p, divergence ends m v =
      ∑ a, ((if p (ends a).2 then m a else 0) - (if p (ends a).1 then m a else 0)) := by
  have key : ∀ f : A → V, ∑ v ∈ univ.filter p, ∑ a ∈ univ.filter (fun a => f a = v), m a =
      ∑ a, if p (f a) then m a else 0 := by
    intro f
    rw [Finset.sum_filter]
    have h : ∀ v, (if p v then ∑ a ∈ univ.filter (fun a => f a = v), m a else 0) =
        ∑ a, if p v then (if f a = v then m a else 0) else 0 := fun v => by
      rw [Finset.sum_filter]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun v _ => h v, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (f a) (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
    simp
  simp only [divergence, Finset.sum_sub_distrib, key]

theorem sum_prod_fst_eq {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [AddCommMonoid M] (F : α × β → M) (a : α) :
    ∑ x : α × β, (if x.1 = a then F x else 0) = ∑ b : β, F (a, b) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

namespace Amplification

variable {N₀ : Network} {L : ℕ} {Nin : Network} {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
  {g : Nin.S × Segment N₀ L → Q} {M : Type*} [AddCommGroup M]

def leftIndex : Vtx N₀ L Nin Q → Option (Left Nin Q) :=
  Sum.elim (fun q => some q.1) (fun _ => none)

def rightIndex : Vtx N₀ L Nin Q → Option (Right N₀ L Q) :=
  Sum.elim (fun _ => none) (fun q => some q.1)

theorem sum_augmented (f : (network g).E ⊕ (network g).S → M) :
    ∑ a, f a = ∑ p : Right N₀ L Q × Nin.E, f (.inl (.inl p)) +
      ∑ ω : Joint N₀ L Nin Q, (f (.inl (.inr (ω, true))) + f (.inl (.inr (ω, false)))) +
      ∑ s : Left Nin Q × N₀.S, f (.inr s) := by
  rw [Fintype.sum_sum_type]
  change ∑ e : Edge N₀ L Nin Q, f (.inl e) + _ = _
  rw [Fintype.sum_sum_type]
  congr 2
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]

theorem sum_divergence_leftCopy (m : (network g).E ⊕ (network g).S → M) (u : Left Nin Q) :
    ∑ v ∈ univ.filter (fun v : (network g).V => leftIndex v = some u),
      divergence (network g).augmentedEnds m v =
      ∑ σ : Segment N₀ L, (m (.inl (.inr ((u, σ), false))) - m (.inl (.inr ((u, σ), true)))) := by
  rw [sum_divergence_filter, sum_augmented]
  simp only [Network.augmentedEnds, edgeEnds, leftIndex, Sum.elim_inl, Sum.elim_inr,
    reduceCtorEq, Option.some.injEq, ite_false, sub_self, Finset.sum_const_zero, zero_add,
    add_zero, sub_zero, zero_sub]
  rw [← sum_prod_fst_eq (fun x : Joint N₀ L Nin Q =>
    m (.inl (.inr (x, false))) - m (.inl (.inr (x, true)))) u]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [neg_add_eq_sub]

theorem sum_divergence_rightCopy (m : (network g).E ⊕ (network g).S → M) (w : Right N₀ L Q) :
    ∑ v ∈ univ.filter (fun v : (network g).V => rightIndex v = some w),
      divergence (network g).augmentedEnds m v =
      ∑ ω : Joint N₀ L Nin Q, (if jointRight g ω = w then
        m (.inl (.inr (ω, true))) - m (.inl (.inr (ω, false))) else 0) := by
  rw [sum_divergence_filter, sum_augmented]
  simp only [Network.augmentedEnds, edgeEnds, rightIndex, Sum.elim_inl, Sum.elim_inr,
    reduceCtorEq, Option.some.injEq, ite_false, sub_self, Finset.sum_const_zero, zero_add,
    add_zero, sub_zero, zero_sub]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [sub_eq_add_neg]

theorem divergence_right (m : (network g).E ⊕ (network g).S → M) (w : Right N₀ L Q)
    (y : Nin.V) :
    divergence (network g).augmentedEnds m (.inr (w, y)) =
      ∑ f : Nin.E, ((if (Nin.ends f).2 = y then m (.inl (.inl (w, f))) else 0) -
        (if (Nin.ends f).1 = y then m (.inl (.inl (w, f))) else 0)) +
      ∑ ω : Joint N₀ L Nin Q, ((if jointRight g ω = w ∧ Nin.src ω.1.1 = y then
        m (.inl (.inr (ω, true))) else 0) - (if jointRight g ω = w ∧ Nin.snk ω.1.1 = y then
        m (.inl (.inr (ω, false))) else 0)) := by
  rw [divergence_eq_sum_ite, sum_augmented]
  simp only [Network.augmentedEnds, edgeEnds, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq,
    ite_false, sub_self, Finset.sum_const_zero, add_zero, sub_zero, zero_sub]
  rw [← sum_prod_fst_eq (fun x : Right N₀ L Q × Nin.E =>
    (if (Nin.ends x.2).2 = y then m (.inl (.inl x)) else 0) -
      (if (Nin.ends x.2).1 = y then m (.inl (.inl x)) else 0)) w]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_
  · by_cases hx : x.1 = w <;> simp [hx]
  · rw [sub_eq_add_neg]

theorem divergence_left (m : (network g).E ⊕ (network g).S → M) (u : Left Nin Q)
    (z : Vertex N₀ L) :
    divergence (network g).augmentedEnds m (.inl (u, z)) =
      ∑ σ : Segment N₀ L, ((if segHead N₀ L σ = z then m (.inl (.inr ((u, σ), false))) else 0) -
        (if segTail N₀ L σ = z then m (.inl (.inr ((u, σ), true))) else 0)) +
      ∑ i : N₀.S, ((if .inl (N₀.snk i) = z then m (.inr (u, i)) else 0) -
        (if .inr (.inr i) = z then m (.inr (u, i)) else 0)) := by
  rw [divergence_eq_sum_ite, sum_augmented]
  simp only [Network.augmentedEnds, edgeEnds, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq,
    ite_false, sub_self, Finset.sum_const_zero, zero_add, sub_zero, zero_sub]
  rw [← sum_prod_fst_eq (fun x : Joint N₀ L Nin Q =>
    (if segHead N₀ L x.2 = z then m (.inl (.inr (x, false))) else 0) -
      (if segTail N₀ L x.2 = z then m (.inl (.inr (x, true))) else 0)) u,
    ← sum_prod_fst_eq (fun x : Left Nin Q × N₀.S =>
    (if .inl (N₀.snk x.2) = z then m (.inr x) else 0) -
      (if .inr (.inr x.2) = z then m (.inr x) else 0)) u]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_ <;> by_cases hx : x.1 = u <;>
    simp [hx, neg_add_eq_sub]

end Amplification

end B0079
