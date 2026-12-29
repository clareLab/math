module

public import B0184.Rigidity.Attach

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

section Identity

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] {ν : Ω → ℝ}

theorem markov_terms (hν : IsLaw ν) (X : Ω → α) (Y : Ω → β) (W : Ω → γ) (C D : Ω → ℕ)
    (hm : condMutualInfo ν W (fun ω => (C ω, D ω)) (fun ω => (X ω, Y ω)) = 0) :
    condMutualInfo ν X Y (fun ω => (W ω, C ω)) + condMutualInfo ν X Y (fun ω => (W ω, D ω)) +
      condMutualInfo ν C D W + condMutualInfo ν W (fun ω => (X ω, Y ω)) (fun ω => (C ω, D ω)) +
      condMutualInfo ν W C X + condMutualInfo ν W C Y + condMutualInfo ν W D X +
      condMutualInfo ν W D Y = costEOf ν X Y W + costTOf ν X Y C D - mutualInfo ν X Y := by
  have m2 : condMutualInfo ν W C (fun ω => (X ω, Y ω)) = 0 := le_antisymm
    ((condMutualInfo_le_of_isFnOf hν W (T := fun ω => (C ω, D ω)) (T' := C)
      (fun i k _ _ e => (Prod.mk.inj e).1) _).trans_eq hm) (condMutualInfo_nonneg hν _ _ _)
  have m3 : condMutualInfo ν W D (fun ω => (X ω, Y ω)) = 0 := le_antisymm
    ((condMutualInfo_le_of_isFnOf hν W (T := fun ω => (C ω, D ω)) (T' := D)
      (fun i k _ _ e => (Prod.mk.inj e).2) _).trans_eq hm) (condMutualInfo_nonneg hν _ _ _)
  let v : Fin 5 → Ω → ℕ :=
    ![fun ω => code (W ω), fun ω => code (X ω), fun ω => code (Y ω), C, D]
  have d0 : Determines v {0} W := determines_code fun _ => rfl
  have d1 : Determines v {1} X := determines_code fun _ => rfl
  have d2 : Determines v {2} Y := determines_code fun _ => rfl
  have d3 : Determines v {3} C := determines_eq fun _ => rfl
  have d4 : Determines v {4} D := determines_eq fun _ => rfl
  have d12 : Determines v {1, 2} (fun ω => (X ω, Y ω)) :=
    determines_congr (determines_pair d1 d2) (by decide)
  have d34 : Determines v {3, 4} (fun ω => (C ω, D ω)) :=
    determines_congr (determines_pair d3 d4) (by decide)
  have d03 : Determines v {0, 3} (fun ω => (W ω, C ω)) :=
    determines_congr (determines_pair d0 d3) (by decide)
  have d04 : Determines v {0, 4} (fun ω => (W ω, D ω)) :=
    determines_congr (determines_pair d0 d4) (by decide)
  rw [cmi_sets hν.1 d0 d34 d12 {0, 1, 2} {1, 2, 3, 4} {0, 1, 2, 3, 4}] at hm
  rw [cmi_sets hν.1 d0 d3 d12 {0, 1, 2} {1, 2, 3} {0, 1, 2, 3}] at m2
  rw [cmi_sets hν.1 d0 d4 d12 {0, 1, 2} {1, 2, 4} {0, 1, 2, 4}] at m3
  simp only [costEOf, costTOf]
  rw [cmi_sets hν.1 d1 d2 d0 {0, 1} {0, 2} {0, 1, 2},
    cmi_sets hν.1 d0 d1 d2 {0, 2} {1, 2} {0, 1, 2},
    cmi_sets hν.1 d0 d2 d1 {0, 1} {1, 2} {0, 1, 2},
    cmi_sets hν.1 d1 d2 d3 {1, 3} {2, 3} {1, 2, 3},
    cmi_sets hν.1 d1 d2 d4 {1, 4} {2, 4} {1, 2, 4},
    mi_sets hν.1 d3 d4 {3, 4}, mi_sets hν.1 d1 d2 {1, 2},
    cmi_sets hν.1 d1 d2 d03 {0, 1, 3} {0, 2, 3} {0, 1, 2, 3},
    cmi_sets hν.1 d1 d2 d04 {0, 1, 4} {0, 2, 4} {0, 1, 2, 4},
    cmi_sets hν.1 d3 d4 d0 {0, 3} {0, 4} {0, 3, 4},
    cmi_sets hν.1 d0 d12 d34 {0, 3, 4} {1, 2, 3, 4} {0, 1, 2, 3, 4},
    cmi_sets hν.1 d0 d3 d1 {0, 1} {1, 3} {0, 1, 3},
    cmi_sets hν.1 d0 d3 d2 {0, 2} {2, 3} {0, 2, 3},
    cmi_sets hν.1 d0 d4 d1 {0, 1} {1, 4} {0, 1, 4},
    cmi_sets hν.1 d0 d4 d2 {0, 2} {2, 4} {0, 2, 4}]
  linarith

end Identity

section Vectors

variable {Ω α β γ : Type} [Fintype Ω] {μ : Ω → ℝ} {n : ℕ}

theorem entropy_pair_fun (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → Fin n → α) (g : Ω → Fin n → β) :
    entropy μ (fun ω => (f ω, g ω)) = entropy μ (fun ω i => (f ω i, g ω i)) :=
  entropy_congr hμ fun ω ω' _ _ => by simp only [Prod.mk.injEq, funext_iff, forall_and]

theorem entropy_triple_fun (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → Fin n → α) (g : Ω → Fin n → β)
    (h : Ω → Fin n → γ) :
    entropy μ (fun ω => (f ω, g ω, h ω)) = entropy μ (fun ω i => (f ω i, g ω i, h ω i)) :=
  entropy_congr hμ fun ω ω' _ _ => by simp only [Prod.mk.injEq, funext_iff, forall_and]

end Vectors

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V] {P : Table A B} {n : ℕ}

def source (r : Extension (power P n)) (ω : r.Ω) : Fin n → A × B := fun i => (r.X ω i, r.Y ω i)

theorem law_source_power (r : Extension (power P n)) (g : Fin n → A × B) :
    law r.μ (source r) g = ∏ i, P (g i) := by
  have h := r.law_source (fun z i => (z.1 i, z.2 i)) g
  refine h.trans ?_
  rw [law_def, sum_filter, sum_eq_single (fun i => (g i).1, fun i => (g i).2)]
  · simp [power]
  · intro z _ hz
    split_ifs with h'
    · exact absurd (by rw [← h']) hz
    · rfl
  · simp

section Block

variable (r : Extension (power P n)) {K : A × B → V → ℝ}

def blockLaw (K : A × B → V → ℝ) : r.Ω × (Fin n → V) → ℝ := attach r.μ (source r) fun _ => K

omit [Fintype A] [Fintype B] in
theorem isLaw_blockLaw (hK : IsChannel K) : IsLaw (blockLaw r K) :=
  isLaw_attach r.isLaw fun _ a => hK a

omit [Fintype A] [Fintype B] in
theorem entropy_blockLaw_fst (hK : IsChannel K) {γ : Type} (F : r.Ω → γ) :
    entropy (blockLaw r K) (fun ω => F ω.1) = entropy r.μ F :=
  entropy_eq_of_law_eq (isLaw_blockLaw r hK).1 r.isLaw.1 _ _ fun x =>
    law_attach_fst (fun _ a => hK a) F x

omit [Fintype A] [Fintype B] in
theorem condMutualInfo_blockLaw_fst (hK : IsChannel K) {σ τ η : Type} (S : r.Ω → σ)
    (T : r.Ω → τ) (H : r.Ω → η) :
    condMutualInfo (blockLaw r K) (fun ω => S ω.1) (fun ω => T ω.1) (fun ω => H ω.1) =
      condMutualInfo r.μ S T H :=
  condMutualInfo_eq_of_law (isLaw_blockLaw r hK).1 r.isLaw.1 fun x =>
    law_attach_fst (fun _ a => hK a) (fun ω => (S ω, T ω, H ω)) x

omit [Fintype A] [Fintype B] in
theorem costTOf_blockLaw (hK : IsChannel K) (C D : r.Ω → ℕ) :
    costTOf (blockLaw r K) (fun ω => r.X ω.1) (fun ω => r.Y ω.1) (fun ω => C ω.1)
      (fun ω => D ω.1) = costTOf r.μ r.X r.Y C D := by
  simp only [costTOf, mutualInfo]
  rw [condMutualInfo_blockLaw_fst r hK, condMutualInfo_blockLaw_fst r hK,
    entropy_blockLaw_fst r hK C, entropy_blockLaw_fst r hK D,
    entropy_blockLaw_fst r hK (fun ω => (C ω, D ω))]

theorem mutualInfo_blockLaw (hP : IsLaw P) (hK : IsChannel K) :
    mutualInfo (blockLaw r K) (fun ω => r.X ω.1) (fun ω => r.Y ω.1) = n * M P := by
  simp only [mutualInfo]
  rw [entropy_blockLaw_fst r hK r.X, entropy_blockLaw_fst r hK r.Y,
    entropy_blockLaw_fst r hK (fun ω => (r.X ω, r.Y ω))]
  have h := r.mutualInfo_source (isLaw_power hP n)
  rw [M_power hP] at h
  exact h

theorem entropy_blockLaw_coord (hP : IsLaw P) (hK : IsChannel K) {γ : Type} [Fintype γ]
    (ψ : (A × B) × V → γ) :
    entropy (blockLaw r K) (fun ω i => ψ (zipped (source r) ω i)) =
      n * entropy (channelWeight P K) ψ :=
  (entropy_attach_zipped hP (law_source_power r) (fun _ a => hK a) r.isLaw.1
    (fun x i => ψ (x i))).trans (entropy_productLaw_map (isLaw_channelWeight hP hK) n ψ)

theorem costEOf_blockLaw (hP : IsLaw P) (hK : IsChannel K) :
    costEOf (blockLaw r K) (fun ω => r.X ω.1) (fun ω => r.Y ω.1) (fun ω => ω.2) =
      n * costEOf (channelWeight P K) (fun ω => ω.1.1) (fun ω => ω.1.2) (fun ω => ω.2) := by
  have hν := isLaw_blockLaw r hK
  rw [costEOf_eq_entropies hν, costEOf_eq_entropies (isLaw_channelWeight hP hK)]
  have e1 : entropy (blockLaw r K) (fun ω => (r.X ω.1, ω.2)) =
      n * entropy (channelWeight P K) (fun ω => (ω.1.1, ω.2)) :=
    (entropy_pair_fun hν.1 _ _).trans (entropy_blockLaw_coord r hP hK (fun z => (z.1.1, z.2)))
  have e2 : entropy (blockLaw r K) (fun ω => (r.Y ω.1, ω.2)) =
      n * entropy (channelWeight P K) (fun ω => (ω.1.2, ω.2)) :=
    (entropy_pair_fun hν.1 _ _).trans (entropy_blockLaw_coord r hP hK (fun z => (z.1.2, z.2)))
  have e3 : entropy (blockLaw r K) (fun ω => (r.X ω.1, r.Y ω.1, ω.2)) =
      n * entropy (channelWeight P K) (fun ω => (ω.1.1, ω.1.2, ω.2)) :=
    (entropy_triple_fun hν.1 _ _ _).trans
      (entropy_blockLaw_coord r hP hK (fun z => (z.1.1, z.1.2, z.2)))
  have e4 : entropy (blockLaw r K) (fun ω => ω.2) =
      n * entropy (channelWeight P K) (fun ω => ω.2) :=
    entropy_blockLaw_coord r hP hK (fun z => z.2)
  have e5 : entropy (blockLaw r K) (fun ω => (r.X ω.1, r.Y ω.1)) =
      n * entropy (channelWeight P K) (fun ω => (ω.1.1, ω.1.2)) :=
    (entropy_pair_fun hν.1 _ _).trans (entropy_blockLaw_coord r hP hK (fun z => (z.1.1, z.1.2)))
  have e6 : entropy (blockLaw r K) (fun ω => r.X ω.1) =
      n * entropy (channelWeight P K) (fun ω => ω.1.1) :=
    entropy_blockLaw_coord r hP hK (fun z => z.1.1)
  have e7 : entropy (blockLaw r K) (fun ω => r.Y ω.1) =
      n * entropy (channelWeight P K) (fun ω => ω.1.2) :=
    entropy_blockLaw_coord r hP hK (fun z => z.1.2)
  rw [e1, e2, e3, e4, e5, e6, e7]
  ring

omit [Fintype A] [Fintype B] in
theorem blockLaw_markov (hK : IsChannel K) {γ : Type} (F : r.Ω → γ) :
    condMutualInfo (blockLaw r K) (fun ω => ω.2) (fun ω => F ω.1)
      (fun ω => (r.X ω.1, r.Y ω.1)) = 0 := by
  have h := attach_block_markov (G := source r) (κ := fun _ => K) r.isLaw.1 (fun _ a => hK a) F
  rw [← h]
  refine condMutualInfo_congr (isLaw_blockLaw r hK) _ _ fun ω ω' _ _ => ?_
  simp only [source, Prod.mk.injEq, funext_iff, forall_and]

def blockGap (K : A × B → V → ℝ) (C D : r.Ω → ℕ) : ℝ :=
  n * costEOf (channelWeight P K) (fun ω => ω.1.1) (fun ω => ω.1.2) (fun ω => ω.2) +
    costTOf r.μ r.X r.Y C D - n * M P

theorem block_terms (hP : IsLaw P) (hK : IsChannel K) (C D : r.Ω → ℕ) :
    condMutualInfo (blockLaw r K) (fun ω => r.X ω.1) (fun ω => r.Y ω.1)
        (fun ω => (ω.2, C ω.1)) +
      condMutualInfo (blockLaw r K) (fun ω => r.X ω.1) (fun ω => r.Y ω.1)
        (fun ω => (ω.2, D ω.1)) +
      condMutualInfo (blockLaw r K) (fun ω => C ω.1) (fun ω => D ω.1) (fun ω => ω.2) +
      condMutualInfo (blockLaw r K) (fun ω => ω.2) (fun ω => (r.X ω.1, r.Y ω.1))
        (fun ω => (C ω.1, D ω.1)) +
      condMutualInfo (blockLaw r K) (fun ω => ω.2) (fun ω => C ω.1) (fun ω => r.X ω.1) +
      condMutualInfo (blockLaw r K) (fun ω => ω.2) (fun ω => C ω.1) (fun ω => r.Y ω.1) +
      condMutualInfo (blockLaw r K) (fun ω => ω.2) (fun ω => D ω.1) (fun ω => r.X ω.1) +
      condMutualInfo (blockLaw r K) (fun ω => ω.2) (fun ω => D ω.1) (fun ω => r.Y ω.1) =
      blockGap r K C D := by
  rw [markov_terms (isLaw_blockLaw r hK) (fun ω => r.X ω.1) (fun ω => r.Y ω.1) (fun ω => ω.2)
    (fun ω => C ω.1) (fun ω => D ω.1) (blockLaw_markov r hK (fun ω => (C ω, D ω))),
    costEOf_blockLaw r hP hK, costTOf_blockLaw r hK, mutualInfo_blockLaw r hP hK, blockGap]

end Block

end B0184
