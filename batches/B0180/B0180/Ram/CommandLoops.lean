module

public import B0180.Ram.CommandLogic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements.WordRam

variable {Q base : ℕ}

def IsFlag (v : ℤ) (P : Prop) : Prop := (P → v = 1) ∧ (¬ P → v = 0)

theorem IsFlag.congr {v : ℤ} {P P' : Prop} (h : IsFlag v P) (e : P ↔ P') : IsFlag v P' :=
  ⟨fun hp => h.1 (e.2 hp), fun hp => h.2 fun h' => hp (e.1 h')⟩

theorem isFlag_zero : IsFlag 0 False := ⟨False.elim, fun _ => rfl⟩

theorem isFlag_one : IsFlag 1 True := ⟨fun _ => rfl, fun h => absurd trivial h⟩

theorem IsFlag.ne_zero_iff {v : ℤ} {P : Prop} (h : IsFlag v P) : v ≠ 0 ↔ P := by
  constructor
  · intro hv
    by_contra hp
    exact hv (h.2 hp)
  · intro hp
    rw [h.1 hp]
    exact one_ne_zero

theorem IsFlag.eq_zero_iff {v : ℤ} {P : Prop} (h : IsFlag v P) : v = 0 ↔ ¬ P := by
  rw [← h.ne_zero_iff, not_not]

theorem IsFlag.of_eq {v w : ℤ} {P : Prop} (h : IsFlag v P) (e : w = v) : IsFlag w P := e ▸ h

theorem isFlag_ite (P : Prop) [Decidable P] : IsFlag (if P then 1 else 0) P :=
  ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

theorem isFlag_set_or {P R : Prop} (hR : R) : IsFlag 1 (P ∨ R) :=
  ⟨fun _ => rfl, fun h' => absurd (Or.inr hR) h'⟩

theorem isFlag_keep_or {v : ℤ} {P R : Prop} (h : IsFlag v P) (hR : ¬ R) : IsFlag v (P ∨ R) :=
  h.congr ⟨Or.inl, fun h' => h'.elim id fun r => absurd r hR⟩

namespace Triple

variable {b : Command} {k f : ℕ} {e : Term} {N T : ℕ} {F : State → Prop}

theorem loop_flag (hkf : k ≠ f) {C : ℕ → Prop} {A : Prop}
    (he : ∀ σ, F σ → (e.val Q base σ).toNat = N)
    (hF : ∀ σ (i : ℕ), F σ → F (σ.write 1 k i))
    (hb : ∀ i < N, ∀ B : Prop, Triple Q base b
      (fun σ => F σ ∧ σ.arrays 1 k = i ∧ IsFlag (σ.arrays 1 f) B)
      (fun σ => F σ ∧ IsFlag (σ.arrays 1 f) (B ∨ C i)) T) :
    Triple Q base (.loop k e b) (fun σ => F σ ∧ IsFlag (σ.arrays 1 f) A)
      (fun σ => F σ ∧ IsFlag (σ.arrays 1 f) (A ∨ ∃ i < N, C i))
      (e.toExpression.length + 32 + N * (47 + T)) := by
  refine (Triple.loop (N := N)
    (I := fun i σ => F σ ∧ IsFlag (σ.arrays 1 f) (A ∨ ∃ i' < i, C i'))
    (fun σ h => he σ h.1) (fun σ ⟨hF', hf⟩ => ⟨hF', hf.congr ⟨fun h => Or.inl h, fun h =>
      h.elim id fun ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩⟩) fun i hi => ?_).mono
    (fun _ h => h) (fun _ h => h) le_rfl
  refine ((hb i hi (A ∨ ∃ i' < i, C i')).mono (fun σ ⟨τ, ⟨hτ, hfl⟩, hσ⟩ => ?_)
    (fun σ ⟨hF', hfl⟩ => ⟨hF', hfl.congr ?_⟩) le_rfl)
  · subst hσ
    refine ⟨hF τ i hτ, by rw [State.write_arrays, ite_eq_left ⟨rfl, rfl⟩], ?_⟩
    rw [State.write_arrays, ite_eq_right (fun h => hkf h.2.symm)]
    exact hfl
  · constructor
    · rintro ((h | ⟨i', hi', hc⟩) | hc)
      · exact Or.inl h
      · exact Or.inr ⟨i', by omega, hc⟩
      · exact Or.inr ⟨i, by omega, hc⟩
    · rintro (h | ⟨i', hi', hc⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h' | h'
        · exact Or.inl (Or.inr ⟨i', h', hc⟩)
        · subst h'
          exact Or.inr hc

theorem loop_sum (hkf : k ≠ f) {c : ℕ → ℕ} {a : ℕ}
    (he : ∀ σ, F σ → (e.val Q base σ).toNat = N)
    (hF : ∀ σ (i : ℕ), F σ → F (σ.write 1 k i))
    (hb : ∀ i < N, Triple Q base b
      (fun σ => F σ ∧ σ.arrays 1 k = i ∧ σ.arrays 1 f = (a + ∑ i' ∈ Finset.range i, c i' : ℕ))
      (fun σ => F σ ∧ σ.arrays 1 f = (a + ∑ i' ∈ Finset.range i, c i' + c i : ℕ)) T) :
    Triple Q base (.loop k e b) (fun σ => F σ ∧ σ.arrays 1 f = a)
      (fun σ => F σ ∧ σ.arrays 1 f = (a + ∑ i ∈ Finset.range N, c i : ℕ))
      (e.toExpression.length + 32 + N * (47 + T)) := by
  refine (Triple.loop (N := N)
    (I := fun i σ => F σ ∧ σ.arrays 1 f = (a + ∑ i' ∈ Finset.range i, c i' : ℕ))
    (fun σ h => he σ h.1) (fun σ ⟨hF', hf⟩ => ⟨hF', by simpa using hf⟩) fun i hi => ?_).mono
    (fun _ h => h) (fun _ h => h) le_rfl
  refine ((hb i hi).mono (fun σ ⟨τ, ⟨hτ, hfl⟩, hσ⟩ => ?_)
    (fun σ ⟨hF', hfl⟩ => ⟨hF', by rw [hfl, Finset.sum_range_succ, Nat.add_assoc]⟩) le_rfl)
  subst hσ
  refine ⟨hF τ i hτ, by rw [State.write_arrays, ite_eq_left ⟨rfl, rfl⟩], ?_⟩
  rw [State.write_arrays, ite_eq_right (fun h => hkf h.2.symm)]
  exact hfl

end Triple

end B0180.Ram
