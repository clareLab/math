module

public import B0117.Basic
public import B0117.PartitionRank
public import B0117.Statements.Main

@[expose] public section

namespace B0117

open B0055

open Finset Statements B0055.Statements

def TranspositionStep (d C : ℕ) : Prop :=
  ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (A : Finset (Fin d)) (a b : Fin d)
    (α : (Fin d → V) →ₘₗ[K] K) (r : ℕ), a ∈ A → b ∈ A → a ≠ b →
    (A.card < d ∨ Odd A.card ∨ A.card = 2 ∨ ringChar K ≠ 2) →
    IsSymmetricOn (A.erase a) ⇑α →
    PartitionRankLE (fun h => α h - α (h ∘ Equiv.swap a b)) r →
    ∃ α' : (Fin d → V) →ₘₗ[K] K, IsSymmetricOn A ⇑α' ∧
      PartitionRankLE (fun h => α h - α' h) (C * (1 + r) ^ C)

def symmetrisationBound (C : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => symmetrisationBound C m + (C * (1 + (1 + (symmetrisationBound C m +
      symmetrisationBound C m))) ^ C +
      (1 + (symmetrisationBound C m + symmetrisationBound C m)) * C)

theorem symmetrisationBound_monotone (C : ℕ) : Monotone (symmetrisationBound C) :=
  monotone_nat_of_le_succ fun m => by
    show symmetrisationBound C m ≤ symmetrisationBound C m + _
    omega

variable {d : ℕ}

noncomputable def initialSegment (A : Finset (Fin d)) (m : ℕ) : Finset (Fin d) :=
  (univ.filter fun j : Fin A.card => j.val < m).map (A.orderEmbOfFin rfl).toEmbedding

theorem mem_initialSegment {A : Finset (Fin d)} {m : ℕ} {x : Fin d} :
    x ∈ initialSegment A m ↔ ∃ j : Fin A.card, j.val < m ∧ A.orderEmbOfFin rfl j = x := by
  simp [initialSegment]

theorem initialSegment_subset (A : Finset (Fin d)) (m : ℕ) : initialSegment A m ⊆ A := by
  intro x hx
  obtain ⟨j, -, rfl⟩ := mem_initialSegment.1 hx
  exact orderEmbOfFin_mem A rfl j

theorem initialSegment_card (A : Finset (Fin d)) : initialSegment A A.card = A := by
  refine subset_antisymm (initialSegment_subset A _) fun x hx => ?_
  have : x ∈ Set.range (A.orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]; exact hx
  obtain ⟨j, rfl⟩ := this
  exact mem_initialSegment.2 ⟨j, j.2, rfl⟩

theorem initialSegment_succ (A : Finset (Fin d)) {m : ℕ} (hm : m < A.card) :
    initialSegment A (m + 1) = insert (A.orderEmbOfFin rfl ⟨m, hm⟩) (initialSegment A m) := by
  ext x
  rw [mem_insert, mem_initialSegment, mem_initialSegment]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact Or.inr ⟨j, h, rfl⟩
    · exact Or.inl (congrArg _ (Fin.ext h))
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, rfl⟩
    · exact ⟨j, by omega, rfl⟩

theorem notMem_initialSegment (A : Finset (Fin d)) {m : ℕ} (hm : m < A.card) :
    A.orderEmbOfFin rfl ⟨m, hm⟩ ∉ initialSegment A m := by
  intro h
  obtain ⟨j, hj, he⟩ := mem_initialSegment.1 h
  have h2 : j = ⟨m, hm⟩ := (A.orderEmbOfFin rfl).injective he
  subst h2
  simp at hj

theorem initialSegment_one (A : Finset (Fin d)) (hA : 0 < A.card) :
    initialSegment A 1 = {A.orderEmbOfFin rfl ⟨0, hA⟩} := by
  have h1 := initialSegment_succ A hA
  simp only [zero_add] at h1
  rw [h1]
  have : initialSegment A 0 = ∅ := by
    ext x
    simp [mem_initialSegment]
  rw [this, insert_empty]

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

omit [Field K] [AddCommGroup V] [Module K V] in
theorem isSymmetricOn_singleton (x : Fin d) (f : (Fin d → V) → K) : IsSymmetricOn {x} f := by
  intro σ hσ h
  have hx : σ x = x := by
    by_contra hne
    have h1 : σ (σ x) = σ x := hσ (σ x) (by simpa using hne)
    exact hne (σ.injective h1)
  have : σ = 1 := Equiv.ext fun i => by
    by_cases hi : i = x
    · rw [hi, hx]; rfl
    · exact hσ i (by simpa using hi)
  rw [this]
  rfl

theorem partitionRankLE_zero_sub (hd : 2 ≤ d) (α : (Fin d → V) →ₘₗ[K] K) (n : ℕ) :
    PartitionRankLE (fun h => α h - α h) n := by
  have h0 : DecompOn (Set.univ : Set V) (univ : Finset (Fin d)) (fun h => α h - α h) n :=
    (DecompOn.zero.mono (Nat.zero_le n)).congr fun h _ => (sub_self _).symm
  exact partitionRankLE_of_decompOn hd h0

theorem approximateSymmetrisation_of_step (hstep : ∀ d, ∃ C, TranspositionStep d C) :
    ∀ d : ℕ, ∃ C : ℕ, ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
      (A : Finset (Fin d)) (α : (Fin d → V) →ₘₗ[K] K) (r : ℕ),
      2 ≤ A.card → (A.card < d ∨ Odd A.card ∨ A.card = 2 ∨ ringChar K ≠ 2) →
      (∀ π : Equiv.Perm (Fin d), (∀ i ∉ A, π i = i) →
        PartitionRankLE (fun h => α h - α (h ∘ π)) r) →
      ∃ α' : (Fin d → V) →ₘₗ[K] K,
        (∀ π : Equiv.Perm (Fin d), (∀ i ∉ A, π i = i) → ∀ h, α' (h ∘ π) = α' h) ∧
          PartitionRankLE (fun h => α h - α' h) (C * (1 + r) ^ C) := by
  intro d
  obtain ⟨C, hC⟩ := hstep d
  refine ⟨symmetrisationBound C d, fun K V _ _ _ A α r hA2 hcond hα => ?_⟩
  have hAd : A.card ≤ d := by
    have := card_le_univ A
    rwa [Fintype.card_fin] at this
  have hd : 2 ≤ d := hA2.trans hAd
  have hA0 : 0 < A.card := by omega
  let e := A.orderEmbOfFin rfl
  have key : ∀ m, 1 ≤ m → m ≤ A.card → ∃ α' : (Fin d → V) →ₘₗ[K] K,
      IsSymmetricOn (initialSegment A m) ⇑α' ∧
        PartitionRankLE (fun h => α h - α' h) (polyBound (symmetrisationBound C m) r) := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro _
      refine ⟨α, ?_, partitionRankLE_zero_sub hd α _⟩
      rw [initialSegment_one A hA0]
      exact isSymmetricOn_singleton _ _
    | succ m hm ih =>
      intro hmA
      obtain ⟨αm, hαms, hαmr⟩ := ih (by omega)
      set E := symmetrisationBound C m with hE
      have hmA' : m < A.card := by omega
      set a := e ⟨m, hmA'⟩ with ha
      set b := e ⟨0, hA0⟩ with hb
      have hab : a ≠ b := fun h => by
        have := e.injective h
        simp only [Fin.mk.injEq] at this
        omega
      have hsucc := initialSegment_succ A hmA'
      have haS : a ∈ initialSegment A (m + 1) := by rw [hsucc]; exact mem_insert_self _ _
      have hbS : b ∈ initialSegment A (m + 1) :=
        mem_initialSegment.2 ⟨⟨0, hA0⟩, by simp, rfl⟩
      have herase : (initialSegment A (m + 1)).erase a = initialSegment A m := by
        rw [hsucc]; exact erase_insert (notMem_initialSegment A hmA')
      have hcond' : (initialSegment A (m + 1)).card < d ∨ Odd (initialSegment A (m + 1)).card ∨
          (initialSegment A (m + 1)).card = 2 ∨ ringChar K ≠ 2 := by
        by_cases hlast : m + 1 = A.card
        · rw [hlast, initialSegment_card]; exact hcond
        · left
          have hlt : m + 1 < A.card := by omega
          have hss : initialSegment A (m + 1) ⊂ A := by
            refine ssubset_of_subset_of_ne (initialSegment_subset A _) fun h => ?_
            have hmem : A.orderEmbOfFin rfl ⟨m + 1, hlt⟩ ∈ initialSegment A (m + 1) := by
              rw [h]; exact orderEmbOfFin_mem A rfl _
            exact notMem_initialSegment A hlt hmem
          exact (card_lt_card hss).trans_le hAd
      have hsw : ∀ i, i ∉ A → Equiv.swap a b i = i := fun i hi =>
        Equiv.swap_apply_of_ne_of_ne (fun h => hi (by rw [h]; exact orderEmbOfFin_mem A rfl _))
          (fun h => hi (by rw [h]; exact orderEmbOfFin_mem A rfl _))
      have D1 := decompOn_of_partitionRankLE hαmr Set.univ
      have D2 := decompOn_of_partitionRankLE (hα (Equiv.swap a b) hsw) Set.univ
      have D3 := D1.perm (Equiv.swap a b)
      rw [map_univ_perm] at D3
      have hR : PartitionRankLE (fun h => αm h - αm (h ∘ Equiv.swap a b))
          (r + (polyBound E r + polyBound E r)) := by
        refine partitionRankLE_of_decompOn hd (((((D1.const_mul (-1)).add D2).add D3).congr
          fun h _ => ?_).mono (by omega))
        ring
      obtain ⟨αn, hαns, hαnr⟩ := hC K V _ a b αm _ haS hbS hab hcond'
        (by rw [herase]; exact hαms) hR
      refine ⟨αn, hαns, partitionRankLE_of_decompOn hd
        ((((decompOn_of_partitionRankLE hαmr Set.univ).add
          (decompOn_of_partitionRankLE hαnr Set.univ)).congr fun h _ => by ring).mono ?_)⟩
      have hR1 : r + (polyBound E r + polyBound E r) ≤ polyBound (1 + (E + E)) r :=
        polyBound_add (le_polyBound_one r) (polyBound_add le_rfl le_rfl)
      exact polyBound_add (le_refl (polyBound E r)) (polyBound_comp (C₂ := C) hR1)
  obtain ⟨α', hα's, hα'r⟩ := key A.card (by omega) le_rfl
  rw [initialSegment_card] at hα's
  refine ⟨α', fun π hπ h => hα's π hπ h, ?_⟩
  exact partitionRankLE_of_decompOn hd ((decompOn_of_partitionRankLE hα'r Set.univ).mono
    (polyBound_mono (symmetrisationBound_monotone C hAd) (le_refl r)))

end B0117
