module

public import B0196.Pictures.Monoidal
public import B0190.Pictures.Identity

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram

noncomputable section

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d a' b' c' d' : List α}

theorem comp_identity (Δ : Diagram P G a b) : (Δ.comp (identity P G b)).Equivalent Δ := by
  obtain ⟨e, he⟩ : ∃ e : Fin (Δ.comp (identity P G b)).cells ≃ Fin Δ.cells,
      ∀ i, e (Fin.castAdd _ i) = i := ⟨finCongr (Nat.add_zero _), fun i => Fin.ext rfl⟩
  refine ⟨e, ?_, ?_⟩
  · intro k
    induction k using Fin.addCases with
    | left i => rw [he, comp_rule_castAdd]
    | right i => exact Fin.elim0 i
  · intro u v x y
    rw [incidence_comp]
    simp only [incidence_identity]
    constructor
    · intro h
      refine ⟨y, ?_, fun _ => rfl⟩
      convert h using 1 <;> funext i
      · exact congrArg u (he i)
      · exact congrArg v (he i)
    · rintro ⟨z, h, hz⟩
      refine (incidence_congr _ _ _ (fun _ _ => rfl) (fun i hi => hz ⟨i, hi⟩)).mp ?_
      convert h using 1 <;> funext i
      · exact (congrArg u (he i)).symm
      · exact (congrArg v (he i)).symm

theorem tensor_identity (a c : List α) :
    (tensor (identity P G a) (identity P G c)).Equivalent (identity P G (a ++ c)) := by
  refine ⟨finCongr rfl, fun k => Fin.elim0 k, ?_⟩
  intro u v x y
  rw [incidence_identity, incidence_tensor, incidence_identity, incidence_identity]
  constructor
  · intro h
    refine ⟨fun i => h ⟨i, by simp; omega⟩, fun i => h ⟨a.length + i, by simp⟩⟩
  · rintro ⟨h₁, h₂⟩ ⟨i, hi⟩
    simp only [List.length_append] at hi
    by_cases h : i < a.length
    · exact h₁ ⟨i, h⟩
    · have := h₂ ⟨i - a.length, by omega⟩
      simp only [shiftColours] at this
      rwa [Nat.add_sub_cancel' (by omega)] at this

def finSumCongr {m m' n n' : ℕ} (f : Fin m ≃ Fin m') (g : Fin n ≃ Fin n') :
    Fin (m + n) ≃ Fin (m' + n') :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr f g).trans finSumFinEquiv)

theorem finSumCongr_castAdd {m m' n n' : ℕ} (f : Fin m ≃ Fin m') (g : Fin n ≃ Fin n')
    (i : Fin m) : finSumCongr f g (Fin.castAdd n i) = Fin.castAdd n' (f i) := by
  simp [finSumCongr]

theorem finSumCongr_natAdd {m m' n n' : ℕ} (f : Fin m ≃ Fin m') (g : Fin n ≃ Fin n')
    (i : Fin n) : finSumCongr f g (Fin.natAdd m i) = Fin.natAdd m' (g i) := by
  simp [finSumCongr]

theorem natAdd_injective {m n : ℕ} {i j : Fin n} (h : Fin.natAdd m i = Fin.natAdd m j) :
    i = j :=
  Fin.ext (by have := congrArg Fin.val h; simpa using this)

theorem Equivalent.tensor {Δ Δ' : Diagram P G a b} {Γ Γ' : Diagram P G c d}
    (hΔ : Δ.Equivalent Δ') (hΓ : Γ.Equivalent Γ') :
    (tensor Δ Γ).Equivalent (tensor Δ' Γ') := by
  obtain ⟨f, hf, hfi⟩ := hΔ
  obtain ⟨g, hg, hgi⟩ := hΓ
  obtain ⟨e, h1, h2⟩ : ∃ e : Fin (B0196.tensor Δ Γ).cells ≃
      Fin (B0196.tensor Δ' Γ').cells,
      (∀ i, e (Fin.castAdd _ i) = Fin.castAdd _ (f i)) ∧
      (∀ i, e (Fin.natAdd _ i) = Fin.natAdd _ (g i)) :=
    ⟨finSumCongr f g, finSumCongr_castAdd f g, finSumCongr_natAdd f g⟩
  refine ⟨e, ?_, ?_⟩
  · intro k
    induction k using Fin.addCases with
    | left i => rw [h1, tensor_rule_castAdd, tensor_rule_castAdd, hf]
    | right i => rw [h2, tensor_rule_natAdd, tensor_rule_natAdd, hg]
  · intro u v x y
    rw [incidence_tensor, incidence_tensor, hfi, hgi]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨?_, ?_⟩
      · convert h₁ using 1 <;> funext i
        · exact congrArg u (h1 i)
        · exact congrArg v (h1 i)
      · convert h₂ using 1 <;> funext i
        · exact congrArg u (h2 i)
        · exact congrArg v (h2 i)
    · rintro ⟨h₁, h₂⟩
      refine ⟨?_, ?_⟩
      · convert h₁ using 1 <;> funext i
        · exact (congrArg u (h1 i)).symm
        · exact (congrArg v (h1 i)).symm
      · convert h₂ using 1 <;> funext i
        · exact (congrArg u (h2 i)).symm
        · exact (congrArg v (h2 i)).symm

theorem castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem Contracts.tensor_left {Δ Δ' : Diagram P G a b} (h : Δ.Contracts Δ')
    (Γ : Diagram P G c d) :
    (tensor Δ Γ).Contracts (tensor Δ' Γ) := by
  obtain ⟨i, j, e, hr, hinj, hrange, he, hw⟩ := h
  let E : Fin (tensor Δ' Γ).cells → Fin (tensor Δ Γ).cells :=
    Fin.append (fun k => Fin.castAdd Γ.cells (e k)) (fun k => Fin.natAdd Δ.cells k)
  have E1 (k : Fin Δ'.cells) : E (Fin.castAdd _ k) = Fin.castAdd _ (e k) :=
    Fin.append_left _ _ k
  have E2 (k : Fin Γ.cells) : E (Fin.natAdd _ k) = Fin.natAdd _ k :=
    Fin.append_right _ _ k
  refine ⟨Fin.castAdd _ i, Fin.castAdd _ j, E, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tensor_rule_castAdd, tensor_rule_castAdd, hr]
  · intro p q hpq
    induction p using Fin.addCases with
    | left p =>
      induction q using Fin.addCases with
      | left q =>
        rw [E1, E1] at hpq
        rw [hinj (Fin.castAdd_inj.mp hpq)]
      | right q =>
        rw [E1, E2] at hpq
        exact absurd hpq (castAdd_ne_natAdd _ _)
    | right p =>
      induction q using Fin.addCases with
      | left q =>
        rw [E2, E1] at hpq
        exact absurd hpq.symm (castAdd_ne_natAdd _ _)
      | right q =>
        rw [E2, E2] at hpq
        rw [natAdd_injective hpq]
  · intro k
    induction k using Fin.addCases with
    | left k =>
      have hk := hrange k
      constructor
      · rintro ⟨hki, hkj⟩
        obtain ⟨l, rfl⟩ := hk.mp ⟨fun h => hki (by rw [h]), fun h => hkj (by rw [h])⟩
        exact ⟨Fin.castAdd _ l, E1 l⟩
      · rintro ⟨l, hl⟩
        induction l using Fin.addCases with
        | left l =>
          rw [E1] at hl
          have hl' := Fin.castAdd_inj.mp hl
          obtain ⟨h₁, h₂⟩ := hk.mpr ⟨l, hl'⟩
          exact ⟨fun h => h₁ (Fin.castAdd_inj.mp h), fun h => h₂ (Fin.castAdd_inj.mp h)⟩
        | right l =>
          rw [E2] at hl
          exact absurd hl.symm (castAdd_ne_natAdd _ _)
    | right k =>
      exact iff_of_true ⟨fun h => castAdd_ne_natAdd _ _ h.symm,
        fun h => castAdd_ne_natAdd _ _ h.symm⟩ ⟨Fin.natAdd _ k, E2 k⟩
  · intro k
    induction k using Fin.addCases with
    | left k => rw [E1, tensor_rule_castAdd, tensor_rule_castAdd, he]
    | right k => rw [E2, tensor_rule_natAdd, tensor_rule_natAdd]
  · intro u v x y hu
    rw [incidence_tensor] at hu
    obtain ⟨h₁, h₂⟩ := hw _ _ _ _ hu.1
    rw [tensor_rule_castAdd]
    refine ⟨h₁, fun hj => ?_⟩
    rw [incidence_tensor]
    refine ⟨?_, ?_⟩
    · convert h₂ hj using 1 <;> funext k
      · exact congrArg u (E1 k)
      · exact congrArg v (E1 k)
    · convert hu.2 using 1 <;> funext k
      · exact congrArg u (E2 k)
      · exact congrArg v (E2 k)

theorem Contracts.tensor_right (Δ : Diagram P G a b) {Γ Γ' : Diagram P G c d}
    (h : Γ.Contracts Γ') :
    (tensor Δ Γ).Contracts (tensor Δ Γ') := by
  obtain ⟨i, j, e, hr, hinj, hrange, he, hw⟩ := h
  let E : Fin (tensor Δ Γ').cells → Fin (tensor Δ Γ).cells :=
    Fin.append (fun k => Fin.castAdd Γ.cells k) (fun k => Fin.natAdd Δ.cells (e k))
  have E1 (k : Fin Δ.cells) : E (Fin.castAdd _ k) = Fin.castAdd _ k :=
    Fin.append_left _ _ k
  have E2 (k : Fin Γ'.cells) : E (Fin.natAdd _ k) = Fin.natAdd _ (e k) :=
    Fin.append_right _ _ k
  refine ⟨Fin.natAdd _ i, Fin.natAdd _ j, E, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tensor_rule_natAdd, tensor_rule_natAdd, hr]
  · intro p q hpq
    induction p using Fin.addCases with
    | left p =>
      induction q using Fin.addCases with
      | left q =>
        rw [E1, E1] at hpq
        rw [Fin.castAdd_inj.mp hpq]
      | right q =>
        rw [E1, E2] at hpq
        exact absurd hpq (castAdd_ne_natAdd _ _)
    | right p =>
      induction q using Fin.addCases with
      | left q =>
        rw [E2, E1] at hpq
        exact absurd hpq.symm (castAdd_ne_natAdd _ _)
      | right q =>
        rw [E2, E2] at hpq
        rw [hinj (natAdd_injective hpq)]
  · intro k
    induction k using Fin.addCases with
    | left k =>
      exact iff_of_true ⟨castAdd_ne_natAdd _ _, castAdd_ne_natAdd _ _⟩ ⟨Fin.castAdd _ k, E1 k⟩
    | right k =>
      have hk := hrange k
      constructor
      · rintro ⟨hki, hkj⟩
        obtain ⟨l, rfl⟩ := hk.mp ⟨fun h => hki (by rw [h]), fun h => hkj (by rw [h])⟩
        exact ⟨Fin.natAdd _ l, E2 l⟩
      · rintro ⟨l, hl⟩
        induction l using Fin.addCases with
        | left l =>
          rw [E1] at hl
          exact absurd hl (castAdd_ne_natAdd _ _)
        | right l =>
          rw [E2] at hl
          have hl' := natAdd_injective hl
          obtain ⟨h₁, h₂⟩ := hk.mpr ⟨l, hl'⟩
          exact ⟨fun h => h₁ (natAdd_injective h), fun h => h₂ (natAdd_injective h)⟩
  · intro k
    induction k using Fin.addCases with
    | left k => rw [E1, tensor_rule_castAdd, tensor_rule_castAdd]
    | right k => rw [E2, tensor_rule_natAdd, tensor_rule_natAdd, he]
  · intro u v x y hu
    rw [incidence_tensor] at hu
    obtain ⟨h₁, h₂⟩ := hw _ _ _ _ hu.2
    rw [tensor_rule_natAdd]
    refine ⟨h₁, fun hj => ?_⟩
    rw [incidence_tensor]
    refine ⟨?_, ?_⟩
    · convert hu.1 using 1 <;> funext k
      · exact congrArg u (E1 k)
      · exact congrArg v (E1 k)
    · convert h₂ hj using 1 <;> funext k
      · exact congrArg u (E2 k)
      · exact congrArg v (E2 k)

theorem Reduces.tensor_left {Δ Δ' : Diagram P G a b} (h : Δ.Reduces Δ')
    (Γ : Diagram P G c d) : (tensor Δ Γ).Reduces (tensor Δ' Γ) := by
  induction h with
  | iso h => exact .iso (B0196.Equivalent.tensor h (.refl Γ))
  | delete h => exact .delete (B0196.Contracts.tensor_left h Γ)
  | trans _ _ h k => exact h.trans k

theorem Reduces.tensor_right (Δ : Diagram P G a b) {Γ Γ' : Diagram P G c d}
    (h : Γ.Reduces Γ') : (tensor Δ Γ).Reduces (tensor Δ Γ') := by
  induction h with
  | iso h => exact .iso (B0196.Equivalent.tensor (.refl Δ) h)
  | delete h => exact .delete (Contracts.tensor_right Δ h)
  | trans _ _ h k => exact h.trans k

theorem Reduces.tensor {Δ Δ' : Diagram P G a b} {Γ Γ' : Diagram P G c d}
    (hΔ : Δ.Reduces Δ') (hΓ : Γ.Reduces Γ') : (tensor Δ Γ).Reduces (tensor Δ' Γ') :=
  (Reduces.tensor_left hΔ Γ).trans (Reduces.tensor_right Δ' hΓ)

end

end B0196
