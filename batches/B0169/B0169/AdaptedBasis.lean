module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace B0169

open Module

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M]

theorem sum_append_smul {m n : ℕ} (c : Fin m → F) (c' : Fin n → F) (v : Fin m → M)
    (v' : Fin n → M) :
    ∑ i, Fin.append c c' i • Fin.append v v' i = ∑ i, c i • v i + ∑ i, c' i • v' i := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem append_zero_of_le {m n : ℕ} (c : Fin m → F) (j : Fin (m + n)) (hj : m ≤ j.val) :
    Fin.append c (0 : Fin n → F) j = 0 := by
  refine Fin.addCases (motive := fun j => m ≤ j.val → Fin.append c (0 : Fin n → F) j = 0)
    (fun i hi => ?_) (fun i _ => ?_) j hj
  · exfalso
    have := i.2
    simp only [Fin.val_castAdd] at hi
    omega
  · rw [Fin.append_right]
    rfl

theorem exists_append_linearIndependent {n : ℕ} {e : Fin n → M} (he : LinearIndependent F e)
    (R : Submodule F M) [FiniteDimensional F R] :
    ∃ (n' : ℕ) (e' : Fin n' → M), (∀ i, e' i ∈ R) ∧ LinearIndependent F (Fin.append e e') ∧
      ∀ x ∈ R, ∃ c : Fin (n + n') → F, x = ∑ i, c i • Fin.append e e' i := by
  set P := Submodule.span F (Set.range e)
  set R' := R.map P.mkQ
  let f := Module.finBasis F R'
  have hlift : ∀ i, ∃ x ∈ R, P.mkQ x = f i := fun i => Submodule.mem_map.1 (f i).2
  choose r hrR hr using hlift
  refine ⟨finrank F R', r, hrR, ?_, fun x hx => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_add] at hg
    simp only [Fin.append_left, Fin.append_right] at hg
    have hP : ∑ i, g (Fin.castAdd (finrank F R') i) • e i ∈ P :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have h1 : ∑ i, g (Fin.natAdd n i) • f i = 0 := by
      apply Subtype.ext
      have e1 := congrArg P.mkQ hg
      have hP0 : P.mkQ (∑ i, g (Fin.castAdd (finrank F R') i) • e i) = 0 :=
        (Submodule.Quotient.mk_eq_zero P).2 hP
      rw [map_add, hP0, zero_add, map_sum, map_zero] at e1
      simp only [map_smul, hr] at e1
      simpa using e1
    have h2 : ∀ i, g (Fin.natAdd n i) = 0 :=
      Fintype.linearIndependent_iff.1 f.linearIndependent _ h1
    have h3 : ∑ i, g (Fin.castAdd (finrank F R') i) • e i = 0 := by
      simpa [h2] using hg
    have h4 : ∀ i, g (Fin.castAdd (finrank F R') i) = 0 :=
      Fintype.linearIndependent_iff.1 he _ h3
    intro i
    exact Fin.addCases h4 h2 i
  · have hxR' : P.mkQ x ∈ R' := Submodule.mem_map_of_mem hx
    have hsum := f.sum_repr ⟨P.mkQ x, hxR'⟩
    set d := f.repr ⟨P.mkQ x, hxR'⟩
    have hq : P.mkQ x = P.mkQ (∑ j, d j • r j) := by
      have e1 := congrArg (fun y : R' => (y : M ⧸ P)) hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul] at e1
      rw [map_sum]
      simp only [map_smul, hr]
      exact e1.symm
    have hmem : x - ∑ j, d j • r j ∈ P := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
      exact sub_eq_zero.2 hq
    obtain ⟨c₀, hc₀⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hmem
    refine ⟨Fin.append c₀ d, ?_⟩
    rw [sum_append_smul, hc₀]
    abel

theorem exists_adapted_family (P Q R : Submodule F M) [FiniteDimensional F R] (hPQ : P ≤ Q)
    (hQR : Q ≤ R) :
    ∃ (b s a : ℕ) (β : Fin b → M), (∀ i, β i ∈ R) ∧ LinearIndependent F β ∧
      (∀ x ∈ R, ∃ c : Fin b → F, x = ∑ i, c i • β i) ∧
      (∀ i : Fin b, i.val < s → β i ∈ Q) ∧
      (∀ x ∈ Q, ∃ c : Fin b → F, (∀ j : Fin b, s ≤ j.val → c j = 0) ∧ x = ∑ i, c i • β i) ∧
      (∀ i : Fin b, i.val < a → β i ∈ P) ∧
      (∀ x ∈ P, ∃ c : Fin b → F, (∀ j : Fin b, a ≤ j.val → c j = 0) ∧ x = ∑ i, c i • β i) ∧
      a ≤ s ∧ s ≤ b ∧ b ≤ finrank F R := by
  have : FiniteDimensional F Q := Submodule.finiteDimensional_of_le hQR
  have : FiniteDimensional F P := Submodule.finiteDimensional_of_le hPQ
  obtain ⟨n₁, e₁, he₁P, hi₁, hs₁⟩ := exists_append_linearIndependent
    (linearIndependent_empty_type (ι := Fin 0) (v := Fin.elim0)) P
  have hf₁P : ∀ i, Fin.append (Fin.elim0 : Fin 0 → M) e₁ i ∈ P := fun i => Fin.addCases
    (fun j => j.elim0) (fun j => by rw [Fin.append_right]; exact he₁P j) i
  obtain ⟨n₂, e₂, he₂Q, hi₂, hs₂⟩ :=
    exists_append_linearIndependent hi₁ Q
  have hf₂Q : ∀ i, Fin.append (Fin.append (Fin.elim0 : Fin 0 → M) e₁) e₂ i ∈ Q := fun i =>
    Fin.addCases (fun j => by rw [Fin.append_left]; exact hPQ (hf₁P j))
      (fun j => by rw [Fin.append_right]; exact he₂Q j) i
  obtain ⟨n₃, e₃, he₃R, hi₃, hs₃⟩ :=
    exists_append_linearIndependent hi₂ R
  have hβR : ∀ i, Fin.append (Fin.append (Fin.append (Fin.elim0 : Fin 0 → M) e₁) e₂) e₃ i ∈ R :=
    fun i => Fin.addCases (fun j => by rw [Fin.append_left]; exact hQR (hf₂Q j))
      (fun j => by rw [Fin.append_right]; exact he₃R j) i
  refine ⟨0 + n₁ + n₂ + n₃, 0 + n₁ + n₂, 0 + n₁, _, hβR, hi₃, hs₃,
    fun i hi => ?_, fun x hx => ?_, fun i hi => ?_, fun x hx => ?_, by omega, by omega, ?_⟩
  · have e : i = Fin.castAdd n₃ ⟨i.val, hi⟩ := Fin.ext rfl
    rw [e, Fin.append_left]
    exact hf₂Q _
  · obtain ⟨c, hc⟩ := hs₂ x hx
    refine ⟨Fin.append c 0, fun j hj => append_zero_of_le c j hj, ?_⟩
    rw [sum_append_smul, ← hc]
    simp
  · have hi' : i.val < 0 + n₁ + n₂ := by omega
    have e : i = Fin.castAdd n₃ (Fin.castAdd n₂ ⟨i.val, hi⟩) := Fin.ext rfl
    rw [e, Fin.append_left, Fin.append_left]
    exact hf₁P _
  · obtain ⟨c, hc⟩ := hs₁ x hx
    refine ⟨Fin.append (Fin.append c 0) 0, fun j hj => ?_, ?_⟩
    · refine Fin.addCases (motive := fun j => 0 + n₁ ≤ j.val →
        Fin.append (Fin.append c (0 : Fin n₂ → F)) (0 : Fin n₃ → F) j = 0)
        (fun j' hj' => ?_) (fun j' _ => ?_) j hj
      · rw [Fin.append_left]
        exact append_zero_of_le c j' (by simpa using hj')
      · rw [Fin.append_right]
        rfl
    · rw [sum_append_smul, sum_append_smul, ← hc]
      simp
  · have h1 := finrank_span_eq_card hi₃
    have h2 : Submodule.span F (Set.range
        (Fin.append (Fin.append (Fin.append (Fin.elim0 : Fin 0 → M) e₁) e₂) e₃)) ≤ R :=
      Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        exact hβR i)
    have h3 := Submodule.finrank_mono h2
    rw [h1, Fintype.card_fin] at h3
    exact h3

end B0169
