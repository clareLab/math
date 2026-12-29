module

public import B0180.Algorithm.CutBound
public import B0180.Algorithm.ImageData

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d : ℕ} [NeZero d]

noncomputable def stepSet (Λ : AddSubgroup (Fin d → ℤ)) (i K : ℕ) (S : Finset (Cut d)) :
    Finset (Cut d) :=
  (S.image (nrmA Λ (i + 1))).biUnion (expand Λ i K)

noncomputable def levelSets (Λ : AddSubgroup (Fin d → ℤ)) (b K T : ℕ) (S : Finset (Cut d)) :
    ℕ → Finset (Cut d)
  | 0 => S
  | u + 1 => stepSet Λ (b + T - 1 - u) K (levelSets Λ b K T S u)

theorem xexpNorm_levelSets (Λ : AddSubgroup (Fin d → ℤ)) (b K T : ℕ) (S : Finset (Cut d)) :
    ∀ u ≤ T, xexpNorm Λ b K T S = xexpNorm Λ b K (T - u) (levelSets Λ b K T S u)
  | 0, _ => rfl
  | u + 1, hu => by
    rw [xexpNorm_levelSets Λ b K T S u (by omega)]
    obtain ⟨t, ht⟩ : ∃ t, T - u = t + 1 := ⟨T - u - 1, by omega⟩
    rw [ht, show T - (u + 1) = t by omega, levelSets, stepSet,
      show b + T - 1 - u = b + t by omega]
    rfl

theorem levelSets_last (Λ : AddSubgroup (Fin d → ℤ)) (b K T : ℕ) (S : Finset (Cut d)) :
    levelSets Λ b K T S T = xexpNorm Λ b K T S := by
  rw [xexpNorm_levelSets Λ b K T S T le_rfl, Nat.sub_self]
  rfl

theorem cutsAt_succ (Λ : AddSubgroup (Fin d → ℤ)) (l : ℕ) (A : Finset (Cut d)) (u : ℕ) :
    cutsAt Λ l A (u + 1) =
      stepSet Λ (l - u - 1) (kD d) (cutsAt Λ l A u) ∪ baseA Λ (l - u - 1) :=
  rfl

variable {Λ : AddSubgroup (Fin d → ℤ)}

theorem mem_stepSet {i K : ℕ} {S : Finset (Cut d)} {e : Cut d} :
    e ∈ stepSet Λ i K S ↔ ∃ a ∈ S, e ∈ expand Λ i K (nrmA Λ (i + 1) a) := by
  simp only [stepSet, mem_biUnion, mem_image]
  constructor
  · rintro ⟨b, ⟨a, ha, rfl⟩, he⟩
    exact ⟨a, ha, he⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨_, ⟨a, ha, rfl⟩, he⟩

def ExpandPiece (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) (y : Fin d → ℤ) (q : Fin d) (c k : ℤ)
    (e : Cut d) : Prop :=
  e = (y + k • hv Λ i, q, c) ∨ e = (y + k • hv Λ i, pv (cv Λ) i, 0) ∨
    e = (y + k • hv Λ i, pv (cv Λ) i, ((tau d * cl Λ i : ℕ) : ℤ) + 1) ∨
    ∃ m < qB d, e = (y + k • hv Λ i + (-((m + 1 : ℕ) : ℤ)) • hv Λ i, pv (cv Λ) i, 0)

theorem mem_expand_iff {i K : ℕ} {a e : Cut d} :
    e ∈ expand Λ i K a ↔ ∃ k < 2 * K + 1, ExpandPiece Λ i a.1 a.2.1 a.2.2 ((k : ℤ) - K) e := by
  simp only [expand, mem_biUnion, mem_Icc, mem_union, mem_insert, mem_singleton, mem_image,
    ExpandPiece]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, h⟩
    refine ⟨(k + K).toNat, by omega, ?_⟩
    rw [show (((k + K).toNat : ℕ) : ℤ) - K = k by omega]
    rcases h with (h | h | h) | ⟨m, ⟨hm1, hm2⟩, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr ⟨m - 1, by omega, ?_⟩))
      rw [show m - 1 + 1 = m by omega]
      exact h.symm
  · rintro ⟨k, hk, h⟩
    refine ⟨(k : ℤ) - K, ⟨by omega, by omega⟩, ?_⟩
    rcases h with h | h | h | ⟨m, hm, h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr ⟨m + 1, ⟨by omega, by omega⟩, h.symm⟩

theorem mem_baseA_iff {i : ℕ} {e : Cut d} :
    e ∈ baseA Λ i ↔ ∃ m < qB d, e = ((-((m + 1 : ℕ) : ℤ)) • hv Λ i, pv (cv Λ) i, 0) := by
  simp only [baseA, mem_image, mem_Icc]
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, h⟩
    refine ⟨q - 1, by omega, ?_⟩
    rw [show q - 1 + 1 = q by omega]
    exact h.symm
  · rintro ⟨m, hm, h⟩
    exact ⟨m + 1, ⟨by omega, by omega⟩, h.symm⟩

theorem mem_boxA_iff {b R : ℕ} {β : Fin d → ℤ} {e : Cut d} :
    e ∈ boxA Λ b R β ↔
      e.1 = β ∧ e.2.1 ∉ Piv Λ b ∧ (e.2.2 = -(R : ℤ) ∨ e.2.2 = (R : ℤ) + 1) := by
  obtain ⟨v, q, c⟩ := e
  simp only [boxA, mem_biUnion, mem_compl, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨q', hq, (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)⟩
    · subst h2
      exact ⟨h1, hq, Or.inl h3⟩
    · subst h2
      exact ⟨h1, hq, Or.inr h3⟩
  · rintro ⟨h1, hq, h | h⟩
    · exact ⟨q, hq, Or.inl ⟨h1, rfl, h⟩⟩
    · exact ⟨q, hq, Or.inr ⟨h1, rfl, h⟩⟩

theorem mem_nbA_iff {b R W : ℕ} {c : Fin d → ℤ} {e : Cut d} :
    e ∈ nbA Λ b R c (latticePoints Λ W) ↔
      ∃ idx < (2 * W + 1) ^ d, boxVec W idx ∈ Λ ∧ e ∈ boxA Λ b R (-c - boxVec W idx) := by
  classical
  simp only [nbA, latticePoints, mem_biUnion, mem_filter]
  constructor
  · rintro ⟨v, ⟨hv, hl⟩, he⟩
    obtain ⟨idx, hi, rfl⟩ := exists_boxVec hv
    exact ⟨idx, hi, hl, he⟩
  · rintro ⟨idx, hi, hl, he⟩
    exact ⟨_, ⟨boxVec_mem _ _, hl⟩, he⟩

theorem mem_positiveBoxes_iff {X : Type*} {s : Fin d → Equiv.Perm X} {x : X} {r : ℕ}
    {e : Cut d} :
    e ∈ positiveBoxes s x r ↔ ∃ idx < (2 * (2 * c0B d * r) + 1) ^ d,
      boxVec (2 * c0B d * r) idx ∈ latC s x r ∧ 0 < piC s x r (boxVec (2 * c0B d * r) idx) ∧
      e ∈ boxA (latC s x r) (levC s x r) (c0B d * r) (boxVec (2 * c0B d * r) idx) := by
  classical
  simp only [positiveBoxes, latticePoints, mem_biUnion, mem_filter]
  constructor
  · rintro ⟨v, ⟨⟨hv, hl⟩, hp⟩, he⟩
    obtain ⟨idx, hi, rfl⟩ := exists_boxVec hv
    exact ⟨idx, hi, hl, hp, he⟩
  · rintro ⟨idx, hi, hl, hp, he⟩
    exact ⟨_, ⟨⟨boxVec_mem _ _, hl⟩, hp⟩, he⟩

theorem mem_latticeCuts_iff {X : Type*} [DecidableEq X] {s : Fin d → Equiv.Perm X} {x : X}
    {r : ℕ} {P : Finset X} {sc : X → ℕ} {cf : X → Fin d → ℤ} {e : Cut d} :
    e ∈ latticeCuts s x r P sc cf ↔
      e ∈ positiveBoxes s x r ∨ ∃ y ∈ P, e ∈ neighborBoxes s x r (sc y) (cf y) := by
  simp only [latticeCuts, mem_union, mem_biUnion]

def CutBounded (ρ θ : ℕ) (e : Cut d) : Prop := nrm e.1 ≤ ρ ∧ e.2.2.natAbs ≤ θ

omit [NeZero d] in
theorem CutBounded.mono {ρ ρ' θ : ℕ} {e : Cut d} (h : CutBounded ρ θ e) (hρ : ρ ≤ ρ') :
    CutBounded ρ' θ e := ⟨h.1.trans hρ, h.2⟩

theorem boxA_bounded {b R ρ θ : ℕ} {β : Fin d → ℤ} (hβ : nrm β ≤ ρ) (hR : R + 1 ≤ θ)
    {e : Cut d} (he : e ∈ boxA Λ b R β) : CutBounded ρ θ e := by
  obtain ⟨h1, -, h3⟩ := mem_boxA_iff.1 he
  refine ⟨h1 ▸ hβ, ?_⟩
  rcases h3 with h | h <;> rw [h] <;> omega

variable {r t : ℕ}

theorem expand_bounded {i K : ℕ} (hi : i < lev Λ (2 * r)) (hK : K ≤ kNorm d + kD d)
    {θ : ℕ} (hθ : tau d * (2 * r) + 1 ≤ θ) {a e : Cut d}
    (ha : nrm a.1 ≤ c0B d * cutRadius d r t) (hc : a.2.2.natAbs ≤ θ)
    (he : e ∈ expand Λ i K a) : CutBounded (cutRadius d r (t + 1)) θ e := by
  obtain ⟨k, hk, h⟩ := mem_expand_iff.1 he
  have hcl : tau d * cl Λ i + 1 ≤ θ :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (out_of_lt_lev Λ hi).2) 1) hθ
  have h1 : nrm (a.1 + ((k : ℤ) - K) • hv Λ i) ≤ cutRadius d r (t + 1) :=
    shifted_radius hi ha (by omega)
  rcases h with rfl | rfl | rfl | ⟨m, hm, rfl⟩
  · exact ⟨h1, hc⟩
  · exact ⟨h1, by simp⟩
  · exact ⟨h1, by simp only; omega⟩
  · refine ⟨?_, by simp⟩
    have e : a.1 + ((k : ℤ) - K) • hv Λ i + (-((m + 1 : ℕ) : ℤ)) • hv Λ i =
        a.1 + ((k : ℤ) - K - ((m + 1 : ℕ) : ℤ)) • hv Λ i := by
      rw [add_assoc, ← add_smul]
      ring_nf
    show nrm (a.1 + ((k : ℤ) - K) • hv Λ i + (-((m + 1 : ℕ) : ℤ)) • hv Λ i) ≤ _
    rw [e]
    exact shifted_radius hi ha (by omega)

theorem stepSet_bounded {i K : ℕ} (hi : i < lev Λ (2 * r)) (hK : K ≤ kNorm d + kD d)
    {θ : ℕ} (hθ : tau d * (2 * r) + 1 ≤ θ) {S : Finset (Cut d)}
    (hS : ∀ a ∈ S, CutBounded (cutRadius d r t) θ a) {e : Cut d}
    (he : e ∈ stepSet Λ i K S) : CutBounded (cutRadius d r (t + 1)) θ e := by
  obtain ⟨a, ha, he⟩ := mem_stepSet.1 he
  exact expand_bounded (a := nrmA Λ (i + 1) a) hi hK hθ
    (redS_radius (i := i + 1) (by omega) (hS a ha).1) (hS a ha).2 he

theorem baseA_bounded {i : ℕ} (hi : i < lev Λ (2 * r)) {θ : ℕ} {e : Cut d}
    (he : e ∈ baseA Λ i) : CutBounded (cutRadius d r (t + 1)) θ e := by
  obtain ⟨m, hm, rfl⟩ := mem_baseA_iff.1 he
  refine ⟨?_, by simp⟩
  have h := shifted_radius (Λ := Λ) (r := r) (t := t) hi (z := 0) (by simp)
    (k := -((m + 1 : ℕ) : ℤ)) (by omega)
  rwa [zero_add] at h

end B0180.Ram
