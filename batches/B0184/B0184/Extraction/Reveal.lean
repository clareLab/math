module

public import B0184.Extraction.Entropy

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Extraction

section Records

variable {Ω γ : Type} [Fintype Ω] [Fintype γ] {μ : Ω → ℝ} {n : ℕ}

def setRecord (R : Ω → ℕ) (f : Fin n → Ω → γ) (S : Finset (Fin n)) (i : Ω) : ℕ :=
  Nat.pair (R i) (code (fun j => if j ∈ S then some (f j i) else none))

omit [Fintype Ω] in
theorem setRecord_eq_iff (R : Ω → ℕ) (f : Fin n → Ω → γ) (S : Finset (Fin n)) (i k : Ω) :
    setRecord R f S i = setRecord R f S k ↔ R i = R k ∧ ∀ j ∈ S, f j i = f j k := by
  rw [setRecord, setRecord, Nat.pair_eq_pair, code_inj]
  refine and_congr_right fun _ => ⟨fun h j hj => ?_, fun h => funext fun j => ?_⟩
  · have := congrFun h j
    simpa [hj] using this
  · by_cases hj : j ∈ S
    · simp [hj, h j hj]
    · simp [hj]

omit [Fintype Ω] in
theorem setRecord_isFnOf (R : Ω → ℕ) (f : Fin n → Ω → γ) (S : Finset (Fin n)) :
    IsFnOf μ R (setRecord R f S) :=
  fun i k _ _ e => ((setRecord_eq_iff R f S i k).mp e).1

omit [Fintype Ω] in
theorem setRecord_isFnOf_mem (R : Ω → ℕ) (f : Fin n → Ω → γ) {S : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ S) : IsFnOf μ (f j) (setRecord R f S) :=
  fun i k _ _ e => ((setRecord_eq_iff R f S i k).mp e).2 j hj

omit [Fintype Ω] in
theorem setRecord_insert (R : Ω → ℕ) (f : Fin n → Ω → γ) (S : Finset (Fin n)) (j : Fin n)
    (i k : Ω) : setRecord R f (insert j S) i = setRecord R f (insert j S) k ↔
      f j i = f j k ∧ setRecord R f S i = setRecord R f S k := by
  rw [setRecord_eq_iff, setRecord_eq_iff, forall_mem_insert]
  tauto

omit [Fintype Ω] in
theorem setRecord_empty (R : Ω → ℕ) (f : Fin n → Ω → γ) (i k : Ω) :
    setRecord R f ∅ i = setRecord R f ∅ k ↔ R i = R k := by
  rw [setRecord_eq_iff]
  simp

theorem entropy_setRecord (hμ : IsLaw μ) (R : Ω → ℕ) (f : Fin n → Ω → γ)
    (S : Finset (Fin n)) :
    entropy μ (setRecord R f S) ≤ entropy μ R + S.card * log (Fintype.card γ) := by
  have h1 : entropy μ (setRecord R f S) = entropy μ (fun i =>
      (R i, fun j => if j ∈ S then some (f j i) else none)) :=
    entropy_congr hμ.1 fun i k _ _ => by
      rw [setRecord, setRecord, Nat.pair_eq_pair, code_inj, Prod.mk.injEq]
  have h2 := entropy_pair_le_add hμ R (fun i j => if j ∈ S then some (f j i) else none)
  have h3 := Extraction.tuple_entropy hμ (fun i j => if j ∈ S then some (f j i) else none)
  have h4 : ∀ j, entropy μ (fun i => if j ∈ S then some (f j i) else none) ≤
      if j ∈ S then log (Fintype.card γ) else 0 := by
    intro j
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]
      rw [entropy_comp_injective hμ.1 (f j) (Option.some_injective γ)]
      exact entropy_le_log_fintype hμ (f j)
    · simp only [hj, ↓reduceIte]
      exact (entropy_const hμ _).le
  have h5 := sum_le_sum (s := univ) fun j _ => h4 j
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at h5
  linarith

end Records

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B} {n : ℕ}
variable (r : Extension (power P n))

def blockInformation (F : r.Ω → ℕ) : ℝ :=
  condMutualInfo r.μ r.X r.Y (fun i => (r.C i, F i)) +
    condMutualInfo r.μ r.X r.Y (fun i => (r.D i, F i))

def coordinateInformation (F : r.Ω → ℕ) (j : Fin n) : ℝ :=
  condMutualInfo r.μ (fun i => r.X i j) (fun i => r.Y i j) (fun i => (r.C i, F i)) +
    condMutualInfo r.μ (fun i => r.X i j) (fun i => r.Y i j) (fun i => (r.D i, F i))

theorem side_reveal (G R : r.Ω → ℕ) (S : Finset (Fin n)) (j : Fin n) :
    condMutualInfo r.μ (fun i => r.X i j) (fun i => r.Y i j)
        (fun i => (G i, setRecord R (coord r) S i)) +
      condMutualInfo r.μ r.X r.Y (fun i => (G i, setRecord R (coord r) (insert j S) i)) ≤
      condMutualInfo r.μ r.X r.Y (fun i => (G i, setRecord R (coord r) S i)) := by
  have h := condMutualInfo_reveal r.isLaw (X := r.X) (Y := r.Y) (X' := fun i => r.X i j)
    (Y' := fun i => r.Y i j) (fun i k _ _ e => congrFun e j) (fun i k _ _ e => congrFun e j)
    (fun i => (G i, setRecord R (coord r) S i))
  rwa [condMutualInfo_congr r.isLaw r.X r.Y
    (F := fun i => ((r.X i j, r.Y i j), (G i, setRecord R (coord r) S i)))
    (G := fun i => (G i, setRecord R (coord r) (insert j S) i)) (fun i k _ _ => by
      simp only [Prod.mk.injEq, setRecord_insert, coord]
      tauto)] at h

omit [Fintype A] [Fintype B] in
theorem blockInformation_nonneg (F : r.Ω → ℕ) : 0 ≤ blockInformation r F :=
  add_nonneg (condMutualInfo_nonneg r.isLaw _ _ _) (condMutualInfo_nonneg r.isLaw _ _ _)

theorem reveal {η : ℝ} (hη : 0 < η) (R : r.Ω → ℕ) : ∃ S : Finset (Fin n),
    (∀ j, coordinateInformation r (setRecord R (coord r) S) j ≤ η) ∧
    (S.card : ℝ) * η ≤ blockInformation r (setRecord R (coord r) ∅) := by
  have hz : ∀ (S : Finset (Fin n)) j, j ∈ S →
      coordinateInformation r (setRecord R (coord r) S) j ≤ 0 := by
    intro S j hj
    have hx : ∀ G : r.Ω → ℕ, IsFnOf r.μ (fun i => r.X i j)
        (fun i => (G i, setRecord R (coord r) S i)) := fun G i k hi hk e =>
      congrArg Prod.fst (setRecord_isFnOf_mem R (coord r) hj i k hi hk (Prod.mk.inj e).2)
    unfold coordinateInformation
    linarith [condMutualInfo_nonpos_of_isFnOf r.isLaw (fun i => r.Y i j) (hx r.C),
      condMutualInfo_nonpos_of_isFnOf r.isLaw (fun i => r.Y i j) (hx r.D)]
  have hd : ∀ (S : Finset (Fin n)) j, j ∉ S →
      coordinateInformation r (setRecord R (coord r) S) j +
        blockInformation r (setRecord R (coord r) (insert j S)) ≤
        blockInformation r (setRecord R (coord r) S) := by
    intro S j _
    unfold coordinateInformation blockInformation
    linarith [side_reveal r r.C R S j, side_reveal r r.D R S j]
  obtain ⟨S, -, hg, hΦ⟩ := greedy hη (fun S => blockInformation r (setRecord R (coord r) S))
    (fun S j => coordinateInformation r (setRecord R (coord r) S) j) hz hd ∅
  refine ⟨S, hg, ?_⟩
  have := blockInformation_nonneg r (setRecord R (coord r) S)
  simp only [card_empty, Nat.cast_zero, sub_zero] at hΦ
  linarith

theorem blockInformation_start (R : r.Ω → ℕ) :
    blockInformation r (setRecord R (coord r) ∅) ≤ r.costT + 2 * entropy r.μ R := by
  have he : entropy r.μ (setRecord R (coord r) ∅) = entropy r.μ R :=
    entropy_congr r.isLaw.1 fun i k _ _ => setRecord_empty R (coord r) i k
  have h1 := condMutualInfo_pair_le r.isLaw r.X r.Y r.C (setRecord R (coord r) ∅)
  have h2 := condMutualInfo_pair_le r.isLaw r.X r.Y r.D (setRecord R (coord r) ∅)
  have h3 := mutualInfo_nonneg r.isLaw r.C r.D
  rw [Extension.costT]
  unfold blockInformation
  linarith

variable (τ : ℝ)

def binC (R₁ : r.Ω → ℕ) (j : Fin n) : r.Ω → A × B → Fin (levels (Fintype.card (A × B)) τ) :=
  quantized r.μ (coord r j) (fun i => (r.C i, R₁ i)) τ

def binD (R₁ : r.Ω → ℕ) (j : Fin n) : r.Ω → A × B → Fin (levels (Fintype.card (A × B)) τ) :=
  quantized r.μ (coord r j) (fun i => (r.D i, R₁ i)) τ

theorem bins {η : ℝ} (hη : 0 < η) (R₁ : r.Ω → ℕ) : ∃ T : Finset (Fin n),
    (∀ j, condMutualInfo r.μ (binC r τ R₁ j) (binD r τ R₁ j)
      (setRecord R₁ (binC r τ R₁) T) ≤ η) ∧
    (T.card : ℝ) * η ≤ condMutualInfo r.μ r.C r.D (setRecord R₁ (binC r τ R₁) ∅) := by
  have hz : ∀ (T : Finset (Fin n)) j, j ∈ T → condMutualInfo r.μ (binC r τ R₁ j)
      (binD r τ R₁ j) (setRecord R₁ (binC r τ R₁) T) ≤ 0 := fun T j hj =>
    condMutualInfo_nonpos_of_isFnOf r.isLaw _ (setRecord_isFnOf_mem R₁ (binC r τ R₁) hj)
  have hd : ∀ (T : Finset (Fin n)) j, j ∉ T →
      condMutualInfo r.μ (binC r τ R₁ j) (binD r τ R₁ j) (setRecord R₁ (binC r τ R₁) T) +
        condMutualInfo r.μ r.C r.D (setRecord R₁ (binC r τ R₁) (insert j T)) ≤
        condMutualInfo r.μ r.C r.D (setRecord R₁ (binC r τ R₁) T) := by
    intro T j _
    have hu : IsFnOf r.μ (binC r τ R₁ j) (fun i => (r.C i, setRecord R₁ (binC r τ R₁) T i)) :=
      fun i k hi hk e => quantized_isFnOf (μ := r.μ) (coord r j) (fun i => (r.C i, R₁ i)) τ
        i k hi hk (Prod.ext (Prod.mk.inj e).1
          (setRecord_isFnOf R₁ (binC r τ R₁) T i k hi hk (Prod.mk.inj e).2))
    have hv : IsFnOf r.μ (binD r τ R₁ j) (fun i => (r.D i, setRecord R₁ (binC r τ R₁) T i)) :=
      fun i k hi hk e => quantized_isFnOf (μ := r.μ) (coord r j) (fun i => (r.D i, R₁ i)) τ
        i k hi hk (Prod.ext (Prod.mk.inj e).1
          (setRecord_isFnOf R₁ (binC r τ R₁) T i k hi hk (Prod.mk.inj e).2))
    have h := condMutualInfo_bin r.isLaw hu hv
    rwa [condMutualInfo_congr r.isLaw r.C r.D
      (F := fun i => (binC r τ R₁ j i, setRecord R₁ (binC r τ R₁) T i))
      (G := setRecord R₁ (binC r τ R₁) (insert j T)) (fun i k _ _ => by
        rw [setRecord_insert, Prod.mk.injEq])] at h
  obtain ⟨T, -, hg, hΦ⟩ := greedy hη
    (fun T => condMutualInfo r.μ r.C r.D (setRecord R₁ (binC r τ R₁) T))
    (fun T j => condMutualInfo r.μ (binC r τ R₁ j) (binD r τ R₁ j)
      (setRecord R₁ (binC r τ R₁) T)) hz hd ∅
  refine ⟨T, hg, ?_⟩
  have := condMutualInfo_nonneg r.isLaw r.C r.D (setRecord R₁ (binC r τ R₁) T)
  simp only [card_empty, Nat.cast_zero, sub_zero] at hΦ
  linarith

theorem bins_start (R₁ : r.Ω → ℕ) :
    condMutualInfo r.μ r.C r.D (setRecord R₁ (binC r τ R₁) ∅) ≤
      r.costT + entropy r.μ R₁ := by
  have he : entropy r.μ (setRecord R₁ (binC r τ R₁) ∅) = entropy r.μ R₁ :=
    entropy_congr r.isLaw.1 fun i k _ _ => setRecord_empty R₁ (binC r τ R₁) i k
  have h1 := condMutualInfo_le_add r.isLaw r.C r.D (setRecord R₁ (binC r τ R₁) ∅)
  have h2 := condMutualInfo_nonneg r.isLaw r.X r.Y r.C
  have h3 := condMutualInfo_nonneg r.isLaw r.X r.Y r.D
  rw [Extension.costT]
  linarith

end Extraction

end B0184
