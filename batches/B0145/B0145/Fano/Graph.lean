module

public import B0145.Fano.DigitCondition

@[expose] public section

namespace B0145.Fano

open B0017.Statements B0017.Z4Cube Finset

noncomputable section

variable {E : Type} [AddCommGroup E]

def bump (k : Label) (w : V) (t : Digits E) (x : Label) (u : V) : Digits E :=
  if x = k ∧ u = w then t else 0

def cocycle (β : V → Digits E) (k : Label) (w : V) (t : Digits E) (x : Label) (u v : V) :
    Digits E :=
  β u + β v + β (u + v) + bump k w t x u + bump k w t x v + bump k w t x (u + v) +
    digitVec (carry u v) (phi x u * phi x v)

variable (exp : ∀ t : E, t + t = 0) {H : Label → AddSubgroup (Ambient E)} (dc : DigitCondition H)

include exp in
theorem cocycle_identity (a b c d e f g h k : Digits E) :
    a + c + e + (b + d + f) + k + (c + d + g + e + f + h + k) = a + b + g + h := by
  rw [show a + c + e + (b + d + f) + k + (c + d + g + e + f + h + k) =
      a + b + g + h + (c + c) + (d + d) + (e + e) + (f + f) + (k + k) by abel]
  simp only [digits_two exp, add_zero]

def graphGroup (β : V → Digits E) (β0 : β 0 = 0) (k : Label) (w : V) (w0 : w ≠ 0)
    (t : Digits E) (hc : ∀ x u v, ortho x u → ortho x v → cocycle β k w t x u v ∈ U exp H x)
    (x : Label) : AddSubgroup (V × Digits E) where
  carrier := {p | (digitsEquiv E).symm (p.1, p.2 + β p.1 + bump k w t x p.1) ∈ H x}
  zero_mem' := by
    change (digitsEquiv E).symm (0, 0 + β 0 + bump k w t x 0) ∈ H x
    rw [β0, bump, ite_eq_right (fun h => w0 h.2.symm), add_zero, add_zero, Prod.mk_zero_zero,
      symm_zero]
    exact (H x).zero_mem
  add_mem' := by
    intro p q hp hq
    have hp' : (digitsEquiv E).symm (p.1, p.2 + β p.1 + bump k w t x p.1) ∈ H x := hp
    have hq' : (digitsEquiv E).symm (q.1, q.2 + β q.1 + bump k w t x q.1) ∈ H x := hq
    have hs := digits_add_mem exp dc hp' hq'
    have op := ortho_of_mem dc hp'
    have oq := ortho_of_mem dc hq'
    have h2 := shift_mem exp dc hs (hc x p.1 q.1 op oq)
    rw [cocycle, cocycle_identity exp] at h2
    exact h2
  neg_mem' := by
    intro p hp
    rwa [neg_eq_of_add_eq_zero_right (pair_two exp p)]

theorem card_digits (s : Finset Label) :
    Nat.card ↥(s.inf H) =
      Nat.card {p : V × Digits E // ∀ x ∈ s, (digitsEquiv E).symm p ∈ H x} :=
  Nat.card_congr ((digitsEquiv E).subtypeEquiv fun g => by
    rw [mem_meet, Equiv.symm_apply_apply])

section Twist

variable {i j k : Label} {w : V} (w0 : w ≠ 0)
  (hw : ∀ x, ortho x w → x = i ∨ x = j ∨ x = k) (ik : i ≠ k) (jk : j ≠ k)
  (hnp : w ∉ projImage (H i ⊓ H j)) {t : Digits E}

include dc in
theorem card_toggle (y : Label) (a : Digits E) (ha : a ∈ U exp H y) (hat : a + t ∈ U exp H k)
    (s : Finset Label) (only : ∀ x ∈ s, ortho x w → x = y ∨ x = k) :
    Nat.card {p : V × Digits E // ∀ x ∈ s, (digitsEquiv E).symm p ∈ H x} =
      Nat.card {p : V × Digits E //
        ∀ x ∈ s, (digitsEquiv E).symm (p.1, p.2 + bump k w t x p.1) ∈ H x} := by
  classical
  let f : V × Digits E → V × Digits E := fun p => (p.1, p.2 + if p.1 = w then a else 0)
  have ff : ∀ p, f (f p) = p := fun p =>
    Prod.ext rfl (by change p.2 + _ + _ = p.2; rw [add_assoc, digits_two exp, add_zero])
  let τ : V × Digits E ≃ V × Digits E := ⟨f, f, ff, ff⟩
  apply Nat.card_congr (τ.subtypeEquiv fun p => ?_)
  obtain ⟨u, κ⟩ := p
  change (∀ x ∈ s, (digitsEquiv E).symm (u, κ) ∈ H x) ↔
    ∀ x ∈ s, (digitsEquiv E).symm (u, κ + (if u = w then a else 0) + bump k w t x u) ∈ H x
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  by_cases uw : u = w
  · rw [ite_eq_left uw]
    by_cases xk : x = k
    · rw [xk, bump, ite_eq_left ⟨rfl, uw⟩, add_assoc, shift_iff exp dc hat]
    · rw [bump, ite_eq_right (fun h => xk h.1), add_zero]
      by_cases xo : ortho x u
      · rcases only x hx (uw ▸ xo) with rfl | rfl
        · exact (shift_iff exp dc ha).symm
        · exact absurd rfl xk
      · exact ⟨fun h => absurd (ortho_of_mem dc h) xo, fun h => absurd (ortho_of_mem dc h) xo⟩
  · rw [ite_eq_right uw, add_zero, bump, ite_eq_right (fun h => uw h.2), add_zero]

include dc hw ik jk hnp in
theorem card_bump (s : Finset Label) (ti : ∃ a ∈ U exp H i, ∃ b ∈ U exp H k, a + b = t)
    (tj : ∃ a ∈ U exp H j, ∃ b ∈ U exp H k, a + b = t) :
    Nat.card {p : V × Digits E // ∀ x ∈ s, (digitsEquiv E).symm p ∈ H x} =
      Nat.card {p : V × Digits E //
        ∀ x ∈ s, (digitsEquiv E).symm (p.1, p.2 + bump k w t x p.1) ∈ H x} := by
  classical
  have cancel : ∀ a b : Digits E, a + (a + b) = b := fun a b => by
    rw [← add_assoc, digits_two exp, zero_add]
  by_cases ks : k ∈ s
  · by_cases both : i ∈ s ∧ j ∈ s
    · apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      rintro ⟨u, κ⟩
      by_cases uw : u = w
      · constructor
        · intro h
          exact absurd (AddSubgroup.mem_map.mpr ⟨_, AddSubgroup.mem_inf.mpr
            ⟨h i both.1, h j both.2⟩, (proj_symm (u, κ)).trans uw⟩) hnp
        · intro h
          have hi := h i both.1
          have hj := h j both.2
          change (digitsEquiv E).symm (u, κ + bump k w t i u) ∈ H i at hi
          change (digitsEquiv E).symm (u, κ + bump k w t j u) ∈ H j at hj
          rw [bump, ite_eq_right (fun h' => ik h'.1), add_zero] at hi
          rw [bump, ite_eq_right (fun h' => jk h'.1), add_zero] at hj
          exact absurd (AddSubgroup.mem_map.mpr ⟨_, AddSubgroup.mem_inf.mpr ⟨hi, hj⟩,
            (proj_symm (u, κ)).trans uw⟩) hnp
      · apply forall_congr'
        intro x
        apply forall_congr'
        intro _
        change _ ↔ (digitsEquiv E).symm (u, κ + bump k w t x u) ∈ H x
        rw [bump, ite_eq_right (fun h => uw h.2), add_zero]
    · by_cases js : j ∈ s
      · obtain ⟨a, ha, b, hb, hab⟩ := tj
        refine card_toggle exp dc j a ha (by rwa [← hab, cancel]) s fun x hx xo => ?_
        rcases hw x xo with rfl | rfl | rfl
        · exact absurd ⟨hx, js⟩ both
        · exact Or.inl rfl
        · exact Or.inr rfl
      · obtain ⟨a, ha, b, hb, hab⟩ := ti
        refine card_toggle exp dc i a ha (by rwa [← hab, cancel]) s fun x hx xo => ?_
        rcases hw x xo with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hx js
        · exact Or.inr rfl
  · apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    rintro ⟨u, κ⟩
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    have xk : x ≠ k := fun h => ks (h ▸ hx)
    change _ ↔ (digitsEquiv E).symm (u, κ + bump k w t x u) ∈ H x
    rw [bump, ite_eq_right (fun h => xk h.1), add_zero]

theorem card_graph (β : V → Digits E) (β0 : β 0 = 0)
    (hc : ∀ x u v, ortho x u → ortho x v → cocycle β k w t x u v ∈ U exp H x)
    (s : Finset Label) :
    Nat.card {p : V × Digits E //
        ∀ x ∈ s, (digitsEquiv E).symm (p.1, p.2 + bump k w t x p.1) ∈ H x} =
      Nat.card ↥(s.inf (graphGroup exp dc β β0 k w w0 t hc)) := by
  let f : V × Digits E → V × Digits E := fun p => (p.1, p.2 + β p.1)
  have ff : ∀ p, f (f p) = p := fun p =>
    Prod.ext rfl (by change p.2 + _ + _ = p.2; rw [add_assoc, digits_two exp, add_zero])
  let σ : V × Digits E ≃ V × Digits E := ⟨f, f, ff, ff⟩
  apply Nat.card_congr (σ.subtypeEquiv fun p => ?_)
  rw [mem_meet]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  change _ ↔ (digitsEquiv E).symm (p.1, p.2 + β p.1 + β p.1 + bump k w t x p.1) ∈ H x
  rw [add_assoc p.2, digits_two exp, add_zero]

include dc w0 ik jk hnp hw in
theorem representable_of_cocycle [Finite E] (β : V → Digits E) (β0 : β 0 = 0)
    (hc : ∀ x u v, ortho x u → ortho x v → cocycle β k w t x u v ∈ U exp H x)
    (ti : ∃ a ∈ U exp H i, ∃ b ∈ U exp H k, a + b = t)
    (tj : ∃ a ∈ U exp H j, ∃ b ∈ U exp H k, a + b = t) :
    IsRepresentable 2 (logIndex 2 H) := by
  let N := graphGroup exp dc β β0 k w w0 t hc
  have card : ∀ s : Finset Label, Nat.card ↥(s.inf H) = Nat.card ↥(s.inf N) := fun s => by
    rw [card_digits, card_bump exp dc hw ik jk hnp s ti tj, card_graph exp dc w0 β β0 hc]
  have eq : logIndex 2 H = logIndex 2 N := by
    have top := card ∅
    rw [inf_empty, inf_empty, AddSubgroup.card_top, AddSubgroup.card_top] at top
    funext s
    rw [logIndex, logIndex, card, top]
  rw [eq]
  apply of_exponent
  intro p
  rw [two_nsmul]
  exact pair_two exp p

end Twist

end

end B0145.Fano
