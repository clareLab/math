module

public import B0127.Groups.DoublingModel

@[expose] public section

namespace B0127.Groups

section Triples

variable {α : Type*} {M : Type*} [Group M]

abbrev ParityHolds (g : α → M) (x : α × α × α × Bool) : Prop :=
  Commute (g x.1) (g x.2.1) ∧ Commute (g x.1) (g x.2.2.1) ∧ Commute (g x.2.1) (g x.2.2.1) ∧
    g x.1 * g x.2.1 * g x.2.2.1 = 1

abbrev ConjugacyHolds (g : α → M) (x : α × α × α × Bool) : Prop :=
  g x.1 * g x.2.1 * g x.1 = g x.2.2.1

abbrev LettersInvolutive (g : α → M) (x : α × α × α × Bool) : Prop :=
  g x.1 * g x.1 = 1 ∧ g x.2.1 * g x.2.1 = 1 ∧ g x.2.2.1 * g x.2.2.1 = 1

theorem conj_mul_self_eq_one {a b : M} (ha : a * a = 1) (hb : b * b = 1) :
    a * b * a * (a * b * a) = 1 :=
  calc a * b * a * (a * b * a) = a * (b * (a * a) * b) * a := by simp only [mul_assoc]
    _ = 1 := by rw [ha, mul_one, hb, mul_one, ha]

theorem mul_mul_self_eq_one {a b : M} (ha : a * a = 1) (hb : b * b = 1) (hc : Commute a b) :
    a * b * (a * b) = 1 :=
  calc a * b * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
    _ = a * (a * b) * b := by rw [← hc.eq]
    _ = 1 := by rw [← mul_assoc, ha, one_mul, hb]

end Triples

inductive GroupTerm (B : Type) where
  | one : GroupTerm B
  | base : B → GroupTerm B
  | conj : GroupTerm B → GroupTerm B → GroupTerm B
  | mul : GroupTerm B → GroupTerm B → GroupTerm B

namespace GroupTerm

variable {B : Type}

def eval {M : Type*} [Group M] (v : B → M) : GroupTerm B → M
  | .one => 1
  | .base b => v b
  | .conj p t => eval v p * eval v t * eval v p
  | .mul s t => eval v s * eval v t

def parTriples : GroupTerm B → List (GroupTerm B × GroupTerm B × GroupTerm B × Bool)
  | .one => []
  | .base _ => []
  | .conj p t => parTriples p ++ parTriples t
  | .mul s t => parTriples s ++ parTriples t ++ [(s, t, .mul s t, false)]

def conjTriples : GroupTerm B → List (GroupTerm B × GroupTerm B × GroupTerm B × Bool)
  | .one => []
  | .base _ => []
  | .conj p t => conjTriples p ++ conjTriples t ++ [(p, t, .conj p t, false)]
  | .mul s t => conjTriples s ++ conjTriples t

def idTriples (e : GroupTerm B × GroupTerm B) :
    List (GroupTerm B × GroupTerm B × GroupTerm B × Bool) :=
  e.1.parTriples ++ e.2.parTriples ++ [(e.1, e.2, .one, false)]

def idConjTriples (e : GroupTerm B × GroupTerm B) :
    List (GroupTerm B × GroupTerm B × GroupTerm B × Bool) :=
  e.1.conjTriples ++ e.2.conjTriples

def idSystem (I : List (GroupTerm B × GroupTerm B)) : RelSystem (GroupTerm B) where
  par := (.one, .one, .one, false) :: I.flatMap idTriples
  conj := I.flatMap idConjTriples

theorem parTriples_unsigned : ∀ (t : GroupTerm B), ∀ x ∈ t.parTriples, x.2.2.2 = false
  | .one, _, h => absurd h List.not_mem_nil
  | .base _, _, h => absurd h List.not_mem_nil
  | .conj p t, x, h => by
    rcases List.mem_append.mp h with h | h
    · exact parTriples_unsigned p x h
    · exact parTriples_unsigned t x h
  | .mul s t, x, h => by
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact parTriples_unsigned s x h
      · exact parTriples_unsigned t x h
    · rw [List.mem_singleton] at h
      rw [h]

theorem conjTriples_unsigned : ∀ (t : GroupTerm B), ∀ x ∈ t.conjTriples, x.2.2.2 = false
  | .one, _, h => absurd h List.not_mem_nil
  | .base _, _, h => absurd h List.not_mem_nil
  | .conj p t, x, h => by
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact conjTriples_unsigned p x h
      · exact conjTriples_unsigned t x h
    · rw [List.mem_singleton] at h
      rw [h]
  | .mul s t, x, h => by
    rcases List.mem_append.mp h with h | h
    · exact conjTriples_unsigned s x h
    · exact conjTriples_unsigned t x h

theorem idSystem_unsigned (I : List (GroupTerm B × GroupTerm B)) : (idSystem I).Unsigned := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    obtain ⟨e, -, he⟩ := List.mem_flatMap.mp hx
    rcases List.mem_append.mp he with h | h
    · rcases List.mem_append.mp h with h | h
      · exact parTriples_unsigned _ x h
      · exact parTriples_unsigned _ x h
    · rw [List.mem_singleton] at h
      rw [h]
  · obtain ⟨e, -, he⟩ := List.mem_flatMap.mp hx
    rcases List.mem_append.mp he with h | h
    · exact conjTriples_unsigned _ x h
    · exact conjTriples_unsigned _ x h

section Presentation

variable {M : Type*} [Group M] {I : List (GroupTerm B × GroupTerm B)} {f : GroupTerm B → M}

theorem eq_one_of_groupHolds (h : (idSystem I).GroupHolds f) : f .one = 1 := by
  have k := (h.par (.one, .one, .one, false) List.mem_cons_self).2.2.2
  change f .one * f .one * f .one = 1 at k
  rwa [h.sq .one, one_mul] at k

theorem eq_eval_of_groupHolds (h : (idSystem I).GroupHolds f) : ∀ t : GroupTerm B,
    (∀ x ∈ t.parTriples, x ∈ (idSystem I).par) → (∀ x ∈ t.conjTriples, x ∈ (idSystem I).conj) →
    f t = eval (fun b => f (base b)) t
  | .one, _, _ => eq_one_of_groupHolds h
  | .base _, _, _ => rfl
  | .conj p t, hp, hc => by
    have e₁ := eq_eval_of_groupHolds h p (fun x hx => hp x (List.mem_append_left _ hx))
      (fun x hx => hc x (List.mem_append_left _ (List.mem_append_left _ hx)))
    have e₂ := eq_eval_of_groupHolds h t (fun x hx => hp x (List.mem_append_right _ hx))
      (fun x hx => hc x (List.mem_append_left _ (List.mem_append_right _ hx)))
    have k := h.conj (p, t, .conj p t, false) (hc _ (List.mem_append_right _ List.mem_cons_self))
    change f p * f t * f p = f (.conj p t) at k
    rw [← k, e₁, e₂]
    rfl
  | .mul s t, hp, hc => by
    have e₁ := eq_eval_of_groupHolds h s
      (fun x hx => hp x (List.mem_append_left _ (List.mem_append_left _ hx)))
      (fun x hx => hc x (List.mem_append_left _ hx))
    have e₂ := eq_eval_of_groupHolds h t
      (fun x hx => hp x (List.mem_append_left _ (List.mem_append_right _ hx)))
      (fun x hx => hc x (List.mem_append_right _ hx))
    obtain ⟨c₁, -, -, k⟩ := h.par (s, t, .mul s t, false)
      (hp _ (List.mem_append_right _ List.mem_cons_self))
    change f s * f t * f (.mul s t) = 1 at k
    change Commute (f s) (f t) at c₁
    have hz : f (.mul s t) = (f s * f t)⁻¹ := eq_inv_of_mul_eq_one_right k
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (h.sq t), inv_eq_of_mul_eq_one_right (h.sq s),
      ← c₁.eq] at hz
    rw [hz, e₁, e₂]
    rfl

theorem idTriples_mem {e : GroupTerm B × GroupTerm B} (he : e ∈ I) :
    ∀ x ∈ idTriples e, x ∈ (idSystem I).par := fun _ hx =>
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e, he, hx⟩)

theorem idConjTriples_mem {e : GroupTerm B × GroupTerm B} (he : e ∈ I) :
    ∀ x ∈ idConjTriples e, x ∈ (idSystem I).conj := fun _ hx =>
  List.mem_flatMap.mpr ⟨e, he, hx⟩

theorem eq_eval_fst (h : (idSystem I).GroupHolds f) {e : GroupTerm B × GroupTerm B} (he : e ∈ I) :
    f e.1 = eval (fun b => f (base b)) e.1 :=
  eq_eval_of_groupHolds h e.1
    (fun x hx => idTriples_mem he x (List.mem_append_left _ (List.mem_append_left _ hx)))
    (fun x hx => idConjTriples_mem he x (List.mem_append_left _ hx))

theorem eq_eval_snd (h : (idSystem I).GroupHolds f) {e : GroupTerm B × GroupTerm B} (he : e ∈ I) :
    f e.2 = eval (fun b => f (base b)) e.2 :=
  eq_eval_of_groupHolds h e.2
    (fun x hx => idTriples_mem he x (List.mem_append_left _ (List.mem_append_right _ hx)))
    (fun x hx => idConjTriples_mem he x (List.mem_append_right _ hx))

theorem eval_eq_of_groupHolds (h : (idSystem I).GroupHolds f) {e : GroupTerm B × GroupTerm B}
    (he : e ∈ I) : eval (fun b => f (base b)) e.1 = eval (fun b => f (base b)) e.2 := by
  have k := (h.par (e.1, e.2, .one, false)
    (idTriples_mem he _ (List.mem_append_right _ List.mem_cons_self))).2.2.2
  change f e.1 * f e.2 * f .one = 1 at k
  rw [eq_one_of_groupHolds h, mul_one] at k
  rw [← eq_eval_fst h he, ← eq_eval_snd h he, eq_inv_of_mul_eq_one_left k,
    inv_eq_of_mul_eq_one_right (h.sq e.2)]

end Presentation

section Model

variable {M : Type*} [Group M] (v : B → M)

def MulCommute : GroupTerm B → Prop
  | .one => True
  | .base _ => True
  | .conj p t => MulCommute p ∧ MulCommute t
  | .mul s t => MulCommute s ∧ MulCommute t ∧ Commute (eval v s) (eval v t)


theorem mulCommute_conj {p t : GroupTerm B} :
    MulCommute v (.conj p t) ↔ MulCommute v p ∧ MulCommute v t := Iff.rfl

theorem mulCommute_mul {s t : GroupTerm B} :
    MulCommute v (.mul s t) ↔ MulCommute v s ∧ MulCommute v t ∧ Commute (eval v s) (eval v t) :=
  Iff.rfl

variable {v} (hv : ∀ b, v b * v b = 1)

include hv

theorem eval_mul_self : ∀ {t : GroupTerm B}, MulCommute v t → eval v t * eval v t = 1
  | .one, _ => mul_one 1
  | .base b, _ => hv b
  | .conj _ _, h => conj_mul_self_eq_one (eval_mul_self ((mulCommute_conj v).mp h).1)
      (eval_mul_self ((mulCommute_conj v).mp h).2)
  | .mul _ _, h => mul_mul_self_eq_one (eval_mul_self ((mulCommute_mul v).mp h).1)
      (eval_mul_self ((mulCommute_mul v).mp h).2.1) ((mulCommute_mul v).mp h).2.2

theorem triples_of_mulCommute : ∀ {t : GroupTerm B}, MulCommute v t →
    (∀ x ∈ t.parTriples, ParityHolds (eval v) x ∧ LettersInvolutive (eval v) x) ∧
    (∀ x ∈ t.conjTriples, ConjugacyHolds (eval v) x ∧ LettersInvolutive (eval v) x)
  | .one, _ => ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | .base _, _ => ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | .conj p t, hpt => by
    obtain ⟨hp, ht⟩ := (mulCommute_conj v).mp hpt
    obtain ⟨p₁, p₂⟩ := triples_of_mulCommute hp
    obtain ⟨t₁, t₂⟩ := triples_of_mulCommute ht
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_append.mp hx with h | h
      · exact p₁ x h
      · exact t₁ x h
    · rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h | h
        · exact p₂ x h
        · exact t₂ x h
      · rw [List.mem_singleton] at h
        subst h
        exact ⟨rfl, eval_mul_self hv hp, eval_mul_self hv ht, eval_mul_self hv hpt⟩
  | .mul s t, hst => by
    obtain ⟨hs, ht, hc⟩ := (mulCommute_mul v).mp hst
    obtain ⟨s₁, s₂⟩ := triples_of_mulCommute hs
    obtain ⟨t₁, t₂⟩ := triples_of_mulCommute ht
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with h | h
        · exact s₁ x h
        · exact t₁ x h
      · rw [List.mem_singleton] at h
        subst h
        have hs' := eval_mul_self hv hs
        have ht' := eval_mul_self hv ht
        exact ⟨⟨hc, (Commute.refl _).mul_right hc, hc.symm.mul_right (Commute.refl _),
          mul_mul_self_eq_one hs' ht' hc⟩, hs', ht', mul_mul_self_eq_one hs' ht' hc⟩
    · rcases List.mem_append.mp hx with h | h
      · exact s₂ x h
      · exact t₂ x h

theorem idSystem_holds {I : List (GroupTerm B × GroupTerm B)}
    (hI : ∀ e ∈ I, MulCommute v e.1 ∧ MulCommute v e.2 ∧ eval v e.1 = eval v e.2) :
    (∀ x ∈ (idSystem I).par, ParityHolds (eval v) x ∧ LettersInvolutive (eval v) x) ∧
    (∀ x ∈ (idSystem I).conj, ConjugacyHolds (eval v) x ∧ LettersInvolutive (eval v) x) := by
  have h1 : eval v (.one : GroupTerm B) = 1 := rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨⟨Commute.refl _, Commute.refl _, Commute.refl _, ?_⟩, ?_, ?_, ?_⟩ <;>
        simp only [h1, mul_one]
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨h₁, h₂, h₃⟩ := hI e he
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h | h
      · exact (triples_of_mulCommute hv h₁).1 x h
      · exact (triples_of_mulCommute hv h₂).1 x h
    · rw [List.mem_singleton] at h
      subst h
      have k := eval_mul_self hv h₁
      have k' : eval v e.1 * eval v e.2 * eval v .one = 1 := by
        rw [← h₃, h1, mul_one]
        exact k
      have k'' : eval v e.2 * eval v e.2 = 1 := by
        rw [← h₃]
        exact k
      have c : Commute (eval v e.1) (eval v e.2) := by
        rw [← h₃]
      refine ⟨⟨c, ?_, ?_, k'⟩, k, k'', ?_⟩
      · show Commute (eval v e.1) (eval v .one)
        rw [h1]
        exact Commute.one_right _
      · show Commute (eval v e.2) (eval v .one)
        rw [h1]
        exact Commute.one_right _
      · show eval v .one * eval v .one = 1
        rw [h1, mul_one]
  · obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨h₁, h₂, -⟩ := hI e he
    rcases List.mem_append.mp hx with h | h
    · exact (triples_of_mulCommute hv h₁).2 x h
    · exact (triples_of_mulCommute hv h₂).2 x h

end Model

end GroupTerm

end B0127.Groups
