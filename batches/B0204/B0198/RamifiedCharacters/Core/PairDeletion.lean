module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

noncomputable section

namespace B0198.Moment

theorem mem_insert_insert_of_mem {β : Type} [DecidableEq β] {U : Finset β} {p q x : β}
    (hx : x ∈ U) : x ∈ insert p (insert q U) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)

theorem mem_of_mem_insert_insert {β : Type} [DecidableEq β] {U : Finset β} {p q x : β}
    (hx : x ∈ insert p (insert q U)) (hp : x ≠ p) (hq : x ≠ q) : x ∈ U := by
  rcases Finset.mem_insert.1 hx with h | h
  · exact absurd h hp
  · rcases Finset.mem_insert.1 h with h' | h'
    · exact absurd h' hq
    · exact h'

def insertPairEquiv {β α : Type} [DecidableEq β] (U : Finset β) {p q : β} (hp : p ∉ U)
    (hq : q ∉ U) (hpq : p ≠ q) :
    (↥(insert p (insert q U)) → α) ≃ (↥U → α) × α × α where
  toFun m := (fun x => m ⟨x.1, mem_insert_insert_of_mem x.2⟩,
    m ⟨p, Finset.mem_insert_self p _⟩,
    m ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_self q U)⟩)
  invFun t x := if h : x.1 = p then t.2.1 else if h' : x.1 = q then t.2.2 else
    t.1 ⟨x.1, mem_of_mem_insert_insert x.2 h h'⟩
  left_inv m := by
    funext x
    show (if _h : x.1 = p then m ⟨p, _⟩ else if _h' : x.1 = q then m ⟨q, _⟩ else
      m ⟨x.1, _⟩) = m x
    by_cases h : x.1 = p
    · rw [dite_eq_left h]
      exact congrArg m (Subtype.ext h.symm)
    · by_cases h' : x.1 = q
      · rw [dite_eq_right h, dite_eq_left h']
        exact congrArg m (Subtype.ext h'.symm)
      · rw [dite_eq_right h, dite_eq_right h']
  right_inv t := by
    obtain ⟨u, y, z⟩ := t
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext x
      have h : x.1 ≠ p := fun e => hp (e ▸ x.2)
      have h' : x.1 ≠ q := fun e => hq (e ▸ x.2)
      show (if _h : x.1 = p then y else if _h' : x.1 = q then z else u ⟨x.1, _⟩) = u x
      rw [dite_eq_right h, dite_eq_right h']
    · exact dite_eq_left rfl
    · show (if _h : q = p then y else if _h' : q = q then z else _) = z
      rw [dite_eq_right (Ne.symm hpq), dite_eq_left rfl]

theorem insertPairEquiv_symm_apply_left {β α : Type} [DecidableEq β] (U : Finset β) {p q : β}
    (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q) (t : (↥U → α) × α × α) :
    (insertPairEquiv U hp hq hpq).symm t ⟨p, Finset.mem_insert_self p _⟩ = t.2.1 :=
  dite_eq_left rfl

theorem insertPairEquiv_symm_apply_right {β α : Type} [DecidableEq β] (U : Finset β) {p q : β}
    (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q) (t : (↥U → α) × α × α) :
    (insertPairEquiv U hp hq hpq).symm t
      ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_self q U)⟩ = t.2.2 := by
  change (if _h : q = p then t.2.1 else if _h' : q = q then t.2.2 else _) = t.2.2
  rw [dite_eq_right (Ne.symm hpq), dite_eq_left rfl]

theorem insertPairEquiv_symm_apply_of_mem {β α : Type} [DecidableEq β] (U : Finset β)
    {p q : β} (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q) (t : (↥U → α) × α × α) (x : ↥U) :
    (insertPairEquiv U hp hq hpq).symm t ⟨x.1, mem_insert_insert_of_mem x.2⟩ = t.1 x := by
  have h : x.1 ≠ p := fun e => hp (e ▸ x.2)
  have h' : x.1 ≠ q := fun e => hq (e ▸ x.2)
  change (if _h : x.1 = p then t.2.1 else if _h' : x.1 = q then t.2.2 else _) = t.1 x
  rw [dite_eq_right h, dite_eq_right h']

theorem erase_erase_insert_insert {β : Type} [DecidableEq β] {U : Finset β} {p q : β}
    (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q) :
    ((insert p (insert q U)).erase p).erase q = U := by
  rw [Finset.erase_insert (fun h => (Finset.mem_insert.1 h).elim hpq hp),
    Finset.erase_insert hq]

theorem insert_insert_erase_erase {β : Type} [DecidableEq β] {U : Finset β} {p q : β}
    (hp : p ∈ U) (hq : q ∈ U) (hpq : p ≠ q) : insert p (insert q ((U.erase p).erase q)) = U := by
  rw [Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm hpq, hq⟩), Finset.insert_erase hp]

theorem sum_pairs_eq_sum_pairDeletion {β M : Type} [DecidableEq β] [AddCommMonoid M]
    (𝒰 : Finset (Finset β)) (G : Finset β → β → β → M) :
    ∑ U ∈ 𝒰, ∑ p ∈ U, ∑ q ∈ U.erase p, G U p q =
      ∑ x ∈ (𝒰.sigma fun U => U ×ˢ U).filter (fun x => x.2.1 ≠ x.2.2) |>.image
          (fun x => ((x.1.erase x.2.1).erase x.2.2, x.2.1, x.2.2)),
        G (insert x.2.1 (insert x.2.2 x.1)) x.2.1 x.2.2 := by
  rw [Finset.sum_image]
  · rw [Finset.sum_filter, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p hp => ?_
    dsimp only
    rw [← Finset.sum_filter]
    have e : U.filter (fun q => p ≠ q) = U.erase p := by
      ext q
      rw [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨Ne.symm h.2, h.1⟩, fun h => ⟨h.2, Ne.symm h.1⟩⟩
    rw [e]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hqp, hqU⟩ := Finset.mem_erase.1 hq
    rw [insert_insert_erase_erase hp hqU (Ne.symm hqp)]
  · rintro ⟨U, p, q⟩ hx ⟨U', p', q'⟩ hy e
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    obtain ⟨hy1, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
    obtain ⟨-, hpq⟩ := Finset.mem_sigma.1 hx1
    obtain ⟨-, hpq'⟩ := Finset.mem_sigma.1 hy1
    obtain ⟨hp, hq⟩ := Finset.mem_product.1 hpq
    obtain ⟨hp', hq'⟩ := Finset.mem_product.1 hpq'
    have hp0 : p ∈ U := hp
    have hq0 : q ∈ U := hq
    have hp1 : p' ∈ U' := hp'
    have hq1 : q' ∈ U' := hq'
    have hne : p ≠ q := hx2
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
    have hU : U = U' := by
      rw [← insert_insert_erase_erase hp0 hq0 hne, ← insert_insert_erase_erase hp1 hq1 hne, e1]
    subst hU
    rfl

end B0198.Moment
