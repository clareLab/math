module

public import B0127.Groups.GroupTerm
public import B0127.Groups.SignCoding

@[expose] public section

namespace B0127.Groups

open B0060 B0060.Statements

section Presented

variable {V : Type} (𝓡 : RelSystem V)

theorem wordVal_freeGroup_of (r : List (V × Bool)) : wordVal FreeGroup.of r = FreeGroup.mk r := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    rw [wordVal_cons, ih]
    rcases x with ⟨y, _ | _⟩
    · show (FreeGroup.mk [(y, true)])⁻¹ * FreeGroup.mk r = FreeGroup.mk ((y, false) :: r)
      rw [FreeGroup.inv_mk, FreeGroup.mul_mk]
      rfl
    · show FreeGroup.mk [(y, true)] * FreeGroup.mk r = FreeGroup.mk ((y, true) :: r)
      rw [FreeGroup.mul_mk]
      rfl

theorem wordVal_of_eq_one {L : List V} {r : List (V × Bool)} (hr : r ∈ 𝓡.relWords L) :
    wordVal (fun v => (PresentedGroup.of v : 𝓡.Γ L)) r = 1 := by
  have e := map_wordVal (PresentedGroup.mk (𝓡.relSet L)) FreeGroup.of r
  rw [wordVal_freeGroup_of] at e
  refine e.symm.trans ?_
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨r, hr, rfl⟩)

theorem groupHolds_of {L : List V} (hL : ∀ x, x ∈ L) :
    𝓡.GroupHolds (fun v => (PresentedGroup.of v : 𝓡.Γ L)) :=
  𝓡.groupHolds_of_wordVal hL fun _ hr => wordVal_of_eq_one 𝓡 hr

end Presented

section Coded

variable {V : Type} (code : V → ℕ) (K : ℕ) (par conj : List (V × V × V × Bool))

abbrev codedSystem : RelSystem (Fin (K + 1)) :=
  relOfData K (par.map (tripleMap code)) (conj.map (tripleMap code))

theorem groupHolds_coded :
    (RelSystem.mk par conj).GroupHolds (fun v => (PresentedGroup.of (finLetter K (code v)) :
      (codedSystem code K par conj).Γ (List.finRange (K + 1)))) := by
  have h := groupHolds_of (codedSystem code K par conj) (L := List.finRange (K + 1))
    List.mem_finRange
  refine ⟨fun v => h.sq _, fun t ht => ?_, fun t ht => ?_⟩
  · exact h.par _ (List.mem_map_of_mem (List.mem_map_of_mem ht))
  · exact h.conj _ (List.mem_map_of_mem (List.mem_map_of_mem ht))

def Occurs (v : V) : Prop := ∃ t ∈ par ++ conj, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2.1

variable {code K par conj}

theorem le_of_occurs (hp : Bounded K (par.map (tripleMap code)))
    (hc : Bounded K (conj.map (tripleMap code))) {v : V} (hv : Occurs par conj v) :
    code v ≤ K := by
  obtain ⟨t, ht, h⟩ := hv
  have hb : code t.1 ≤ K ∧ code t.2.1 ≤ K ∧ code t.2.2.1 ≤ K := by
    rcases List.mem_append.mp ht with ht | ht
    · exact hp _ (List.mem_map_of_mem ht)
    · exact hc _ (List.mem_map_of_mem ht)
  rcases h with rfl | rfl | rfl
  · exact hb.1
  · exact hb.2.1
  · exact hb.2.2

theorem exists_coded_model {M : Type*} [Group M] (hcode : Function.Injective code) (ψ : V → M)
    (hp : Bounded K (par.map (tripleMap code))) (hc : Bounded K (conj.map (tripleMap code)))
    (hpar : ∀ t ∈ par, ParityHolds ψ t ∧ LettersInvolutive ψ t)
    (hconj : ∀ t ∈ conj, ConjugacyHolds ψ t ∧ LettersInvolutive ψ t) :
    ∃ φ : Fin (K + 1) → M,
      (∀ r ∈ (codedSystem code K par conj).relWords (List.finRange (K + 1)), wordVal φ r = 1) ∧
      ∀ v, Occurs par conj v → φ (finLetter K (code v)) = ψ v := by
  classical
  let φ : Fin (K + 1) → M := fun k =>
    if h : ∃ v, Occurs par conj v ∧ code v = k.val then ψ h.choose else 1
  have hφ : ∀ v, Occurs par conj v → φ (finLetter K (code v)) = ψ v := fun v hv => by
    have hk : (finLetter K (code v)).val = code v := finLetter_val (le_of_occurs hp hc hv)
    have h : ∃ w, Occurs par conj w ∧ code w = (finLetter K (code v)).val :=
      ⟨v, hv, hk.symm⟩
    simp only [φ, h, ↓reduceDIte]
    exact congrArg ψ (hcode (h.choose_spec.2.trans hk))
  have hsq : ∀ v, Occurs par conj v → ψ v * ψ v = 1 := fun v ⟨t, ht, h⟩ => by
    have hl : LettersInvolutive ψ t := by
      rcases List.mem_append.mp ht with ht | ht
      · exact (hpar t ht).2
      · exact (hconj t ht).2
    rcases h with rfl | rfl | rfl
    · exact hl.1
    · exact hl.2.1
    · exact hl.2.2
  have occ : ∀ t ∈ par ++ conj, Occurs par conj t.1 ∧ Occurs par conj t.2.1 ∧
      Occurs par conj t.2.2.1 := fun t ht =>
    ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩
  have hG : (codedSystem code K par conj).GroupHolds φ := by
    refine ⟨fun k => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · by_cases h : ∃ v, Occurs par conj v ∧ code v = k.val
      · simp only [φ, h, ↓reduceDIte]
        exact hsq _ h.choose_spec.1
      · simp only [φ, h, ↓reduceDIte, mul_one]
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
      obtain ⟨o₁, o₂, o₃⟩ := occ u (List.mem_append_left _ hu)
      show ParityHolds (fun w => φ (finLetter K (code w))) u
      have e : (fun w => φ (finLetter K (code w))) u.1 = ψ u.1 ∧
          (fun w => φ (finLetter K (code w))) u.2.1 = ψ u.2.1 ∧
          (fun w => φ (finLetter K (code w))) u.2.2.1 = ψ u.2.2.1 :=
        ⟨hφ _ o₁, hφ _ o₂, hφ _ o₃⟩
      unfold ParityHolds
      rw [e.1, e.2.1, e.2.2]
      exact (hpar u hu).1
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
      obtain ⟨o₁, o₂, o₃⟩ := occ u (List.mem_append_right _ hu)
      show φ (finLetter K (code u.1)) * φ (finLetter K (code u.2.1)) *
        φ (finLetter K (code u.1)) = φ (finLetter K (code u.2.2.1))
      rw [hφ _ o₁, hφ _ o₂, hφ _ o₃]
      exact (hconj u hu).1
  exact ⟨φ, fun r hr => hG.wordVal_eq_one _ hr, hφ⟩

end Coded

end B0127.Groups
