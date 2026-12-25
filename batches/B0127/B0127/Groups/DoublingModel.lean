module

public import B0127.Groups.Doubling

@[expose] public section

namespace B0127.Groups

open B0060 B0060.Statements DoubleLetter

namespace RelSystem

variable {V : Type} (𝓡 : RelSystem V)

structure GroupHolds {M : Type*} [Group M] (f : V → M) : Prop where
  sq : ∀ v, f v * f v = 1
  par : ∀ t ∈ 𝓡.par, Commute (f t.1) (f t.2.1) ∧ Commute (f t.1) (f t.2.2.1) ∧
    Commute (f t.2.1) (f t.2.2.1) ∧ f t.1 * f t.2.1 * f t.2.2.1 = 1
  conj : ∀ t ∈ 𝓡.conj, f t.1 * f t.2.1 * f t.1 = f t.2.2.1

variable {M : Type*} [Group M] {f : V → M}

theorem groupHolds_of_wordVal {L : List V} (hL : ∀ x, x ∈ L)
    (h : ∀ r ∈ 𝓡.relWords L, wordVal f r = 1) : 𝓡.GroupHolds f := by
  have hpar : ∀ t ∈ 𝓡.par, ∀ r ∈ [commutatorWord t.1 t.2.1, commutatorWord t.1 t.2.2.1,
      commutatorWord t.2.1 t.2.2.1, tripleWord t], wordVal f r = 1 := fun t ht r hr =>
    h r (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨t, ht, hr⟩)))
  refine ⟨fun x => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [← wordVal_squareWord]
    exact h _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (hL x))))
  · have h1 := hpar t ht
    refine ⟨commute_of_wordVal f (h1 _ (by simp)), commute_of_wordVal f (h1 _ (by simp)),
      commute_of_wordVal f (h1 _ (by simp)), ?_⟩
    rw [← wordVal_tripleWord]
    exact h1 _ (by simp)
  · exact eq_of_wordVal_conjugacyWord f (h _ (List.mem_append_right _ (List.mem_map_of_mem ht)))

theorem GroupHolds.wordVal_eq_one (h : 𝓡.GroupHolds f) {L : List V} {r : List (V × Bool)}
    (hr : r ∈ 𝓡.relWords L) : wordVal f r = 1 := by
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
      rw [wordVal_squareWord, h.sq]
    · obtain ⟨t, ht, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨h1, h2, h3, h4⟩ := h.par t ht
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [wordVal_commutatorWord, h1.eq, mul_inv_cancel_right, mul_inv_cancel]
      · rw [wordVal_commutatorWord, h2.eq, mul_inv_cancel_right, mul_inv_cancel]
      · rw [wordVal_commutatorWord, h3.eq, mul_inv_cancel_right, mul_inv_cancel]
      · rw [wordVal_tripleWord, h4]
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    rw [wordVal_conjugacyWord, mul_inv_eq_one]
    exact h.conj t ht

theorem Unsigned.double (hu : 𝓡.Unsigned) (L : List V) : (𝓡.double L).Unsigned := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · simp only [RelSystem.double, List.mem_append, List.mem_map, List.mem_flatMap] at ht
    rcases ht with (((⟨s, hs, rfl⟩ | ⟨g, -, rfl⟩) | ⟨g, -, rfl⟩) | ⟨g, -, k, -, rfl⟩)
    · exact hu.1 s hs
    · rfl
    · rfl
    · rfl
  · simp only [RelSystem.double, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨g, -, rfl⟩ | ⟨s, hs, rfl⟩
    · rfl
    · exact hu.2 s hs

end RelSystem

section Model

def swapElt : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

theorem swapElt_mul_self : swapElt * swapElt = 1 := by
  show Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
  rw [show (1 : ZMod 2) + 1 = 0 by decide]

variable {G : Type*} [Group G]

theorem swapHom_swapElt (x : G × G) : swapHom G swapElt x = x.swap := by
  have h : ¬ Multiplicative.toAdd swapElt = 0 := by decide
  show (if Multiplicative.toAdd swapElt = 0 then 1 else MulEquiv.prodComm : MulAut (G × G)) x =
    x.swap
  split
  · exact absurd ‹_› h
  · rfl

variable {V : Type} (φ : V → G)

def doubleModel : DoubleLetter V → Wreath G
  | .inl g => ⟨(φ g, 1), 1⟩
  | .inr (.inl g) => ⟨(1, φ g), 1⟩
  | .inr (.inr (.inl g)) => ⟨(φ g, φ g), 1⟩
  | .inr (.inr (.inr (.inl g))) => ⟨(φ g, φ g), swapElt⟩
  | .inr (.inr (.inr (.inr (.inl p)))) => ⟨(φ p.1, φ p.2), 1⟩
  | .inr (.inr (.inr (.inr (.inr _)))) => ⟨(1, 1), swapElt⟩

def firstHom : G →* Wreath G := SemidirectProduct.inl.comp (MonoidHom.inl G G)

theorem doubleModel_X (g : V) : doubleModel φ (X g) = firstHom (φ g) := rfl

theorem commute_of_mul_eq {a b : Wreath G} (h : a * b = b * a) : Commute a b := h

variable {φ}

theorem RelSystem.GroupHolds.double {𝓡 : RelSystem V} (h : 𝓡.GroupHolds φ) (L : List V) :
    (𝓡.double L).GroupHolds (doubleModel φ) := by
  have hsq := h.sq
  refine ⟨fun d => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rcases d with g | g | g | g | ⟨g, k⟩ | u <;> ext <;>
      simp [doubleModel, swapHom_swapElt, swapElt_mul_self, hsq]
  · simp only [RelSystem.double, List.mem_append, List.mem_map, List.mem_flatMap] at ht
    rcases ht with (((⟨s, hs, rfl⟩ | ⟨g, -, rfl⟩) | ⟨g, -, rfl⟩) | ⟨g, -, k, -, rfl⟩)
    · obtain ⟨c1, c2, c3, p⟩ := h.par s hs
      refine ⟨c1.map firstHom, c2.map firstHom, c3.map firstHom, ?_⟩
      show firstHom (φ s.1) * firstHom (φ s.2.1) * firstHom (φ s.2.2.1) = 1
      rw [← map_mul, ← map_mul, p, map_one]
    · refine ⟨commute_of_mul_eq ?_, commute_of_mul_eq ?_, commute_of_mul_eq ?_, ?_⟩ <;> ext <;>
        simp [X, Y, P, doubleModel, hsq]
    · refine ⟨commute_of_mul_eq ?_, commute_of_mul_eq ?_, commute_of_mul_eq ?_, ?_⟩ <;> ext <;>
        simp [P, S, H, doubleModel, swapHom_swapElt, swapElt_mul_self, hsq]
    · refine ⟨commute_of_mul_eq ?_, commute_of_mul_eq ?_, commute_of_mul_eq ?_, ?_⟩ <;> ext <;>
        simp [X, Y, Z, doubleModel, hsq]
  · simp only [RelSystem.double, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨g, -, rfl⟩ | ⟨s, hs, rfl⟩
    · ext <;> simp [X, Y, S, doubleModel, swapHom_swapElt, swapElt_mul_self]
    · have hc := h.conj s hs
      ext <;> simp [X, Y, H, doubleModel, swapHom_swapElt, swapElt_mul_self,
        hsq, hc]

theorem RelSystem.commute_double (𝓡 : RelSystem V) (L : List V) :
    ∀ t ∈ (𝓡.double L).conj, Commute (doubleModel φ t.2.1) (doubleModel φ t.2.2.1) := by
  intro t ht
  simp only [RelSystem.double, List.mem_append, List.mem_map] at ht
  rcases ht with ⟨g, -, rfl⟩ | ⟨s, -, rfl⟩ <;> refine commute_of_mul_eq ?_ <;> ext <;>
    simp [X, Y, doubleModel]

end Model

end B0127.Groups
