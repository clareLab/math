module

public import B0184.Finite.Law

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω α : Type} [Fintype Ω] {k : ℕ}

def code {α : Type} [Fintype α] (a : α) : ℕ := (Fintype.equivFin α a : ℕ)

theorem code_injective {α : Type} [Fintype α] : Function.Injective (code (α := α)) := by
  intro a b h
  exact (Fintype.equivFin α).injective (Fin.ext h)

theorem code_inj {α : Type} [Fintype α] {a b : α} : code a = code b ↔ a = b :=
  code_injective.eq_iff

def part (v : Fin k → Ω → ℕ) (s : Finset (Fin k)) (ω : Ω) : Fin k → ℕ :=
  fun j => if j ∈ s then v j ω else 0

def setEntropy (μ : Ω → ℝ) (v : Fin k → Ω → ℕ) (s : Finset (Fin k)) : ℝ :=
  entropy μ (part v s)

omit [Fintype Ω] in
theorem part_eq_iff (v : Fin k → Ω → ℕ) (s : Finset (Fin k)) (ω ω' : Ω) :
    part v s ω = part v s ω' ↔ ∀ j ∈ s, v j ω = v j ω' := by
  constructor
  · intro h j hj
    have := congrFun h j
    simpa [part, hj] using this
  · intro h
    funext j
    by_cases hj : j ∈ s
    · simp [part, hj, h j hj]
    · simp [part, hj]

theorem entropy_eq_setEntropy {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (v : Fin k → Ω → ℕ)
    (s : Finset (Fin k)) (f : Ω → α) (h : ∀ ω ω', f ω = f ω' ↔ ∀ j ∈ s, v j ω = v j ω') :
    entropy μ f = setEntropy μ v s :=
  entropy_congr hμ fun ω ω' _ _ => by rw [h, part_eq_iff]

theorem setEntropy_cmi_nonneg {μ : Ω → ℝ} (hμ : IsLaw μ) (v : Fin k → Ω → ℕ)
    (a b c s t u : Finset (Fin k)) (hs : a ∪ c = s) (ht : b ∪ c = t) (hu : a ∪ b ∪ c = u) :
    0 ≤ setEntropy μ v s + setEntropy μ v t - setEntropy μ v c - setEntropy μ v u := by
  have h := condMutualInfo_nonneg hμ (part v a) (part v b) (part v c)
  rw [condMutualInfo] at h
  have e1 : entropy μ (fun ω => (part v a ω, part v c ω)) = setEntropy μ v s := by
    refine entropy_eq_setEntropy hμ.1 v s _ fun ω ω' => ?_
    rw [Prod.mk.injEq, part_eq_iff, part_eq_iff, ← hs]
    simp only [mem_union]
    constructor
    · rintro ⟨h1, h2⟩ j (hj | hj)
      exacts [h1 j hj, h2 j hj]
    · intro h
      exact ⟨fun j hj => h j (Or.inl hj), fun j hj => h j (Or.inr hj)⟩
  have e2 : entropy μ (fun ω => (part v b ω, part v c ω)) = setEntropy μ v t := by
    refine entropy_eq_setEntropy hμ.1 v t _ fun ω ω' => ?_
    rw [Prod.mk.injEq, part_eq_iff, part_eq_iff, ← ht]
    simp only [mem_union]
    constructor
    · rintro ⟨h1, h2⟩ j (hj | hj)
      exacts [h1 j hj, h2 j hj]
    · intro h
      exact ⟨fun j hj => h j (Or.inl hj), fun j hj => h j (Or.inr hj)⟩
  have e3 : entropy μ (fun ω => (part v a ω, part v b ω, part v c ω)) = setEntropy μ v u := by
    refine entropy_eq_setEntropy hμ.1 v u _ fun ω ω' => ?_
    rw [Prod.mk.injEq, Prod.mk.injEq, part_eq_iff, part_eq_iff, part_eq_iff, ← hu]
    simp only [mem_union]
    constructor
    · rintro ⟨h1, h2, h3⟩ j ((hj | hj) | hj)
      exacts [h1 j hj, h2 j hj, h3 j hj]
    · intro h
      exact ⟨fun j hj => h j (Or.inl (Or.inl hj)), fun j hj => h j (Or.inl (Or.inr hj)),
        fun j hj => h j (Or.inr hj)⟩
  rw [e1, e2, e3] at h
  exact h

theorem setEntropy_mono {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (v : Fin k → Ω → ℕ)
    (s t : Finset (Fin k)) (h : s ⊆ t) : setEntropy μ v s ≤ setEntropy μ v t := by
  have e : setEntropy μ v t = entropy μ (fun ω => (part v t ω, part v s ω)) := by
    refine (entropy_eq_setEntropy hμ v t _ fun ω ω' => ?_).symm
    rw [Prod.mk.injEq, part_eq_iff, part_eq_iff]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', fun j hj => h' j (h hj)⟩⟩
  rw [e]
  exact entropy_le_pair hμ _ _

theorem setEntropy_nonneg {μ : Ω → ℝ} (hμ : IsLaw μ) (v : Fin k → Ω → ℕ)
    (s : Finset (Fin k)) : 0 ≤ setEntropy μ v s :=
  entropy_nonneg hμ _

def Determines (v : Fin k → Ω → ℕ) (s : Finset (Fin k)) (f : Ω → α) : Prop :=
  ∀ ω ω', f ω = f ω' ↔ ∀ j ∈ s, v j ω = v j ω'

omit [Fintype Ω] in
theorem determines_pair {β : Type} {v : Fin k → Ω → ℕ} {s t : Finset (Fin k)} {f : Ω → α}
    {g : Ω → β} (hf : Determines v s f) (hg : Determines v t g) :
    Determines v (s ∪ t) (fun ω => (f ω, g ω)) := by
  intro ω ω'
  rw [Prod.mk.injEq, hf, hg]
  simp only [mem_union]
  constructor
  · rintro ⟨h1, h2⟩ j (hj | hj)
    exacts [h1 j hj, h2 j hj]
  · intro h
    exact ⟨fun j hj => h j (Or.inl hj), fun j hj => h j (Or.inr hj)⟩

omit [Fintype Ω] in
theorem determines_coord (v : Fin k → Ω → ℕ) (j : Fin k) : Determines v {j} (v j) := by
  intro ω ω'
  simp

omit [Fintype Ω] in
theorem determines_code {α : Type} [Fintype α] {v : Fin k → Ω → ℕ} {j : Fin k} {f : Ω → α}
    (h : ∀ ω, v j ω = code (f ω)) : Determines v {j} f := by
  intro ω ω'
  simp [h, code_inj]

omit [Fintype Ω] in
theorem determines_eq {v : Fin k → Ω → ℕ} {j : Fin k} {f : Ω → ℕ} (h : ∀ ω, v j ω = f ω) :
    Determines v {j} f := by
  intro ω ω'
  simp [h]

omit [Fintype Ω] in
theorem determines_congr {v : Fin k → Ω → ℕ} {s t : Finset (Fin k)} {f : Ω → α}
    (hf : Determines v s f) (h : s = t) : Determines v t f := h ▸ hf

theorem entropy_sets {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {v : Fin k → Ω → ℕ} {s : Finset (Fin k)}
    {f : Ω → α} (hf : Determines v s f) : entropy μ f = setEntropy μ v s :=
  entropy_eq_setEntropy hμ v s f hf

theorem cmi_sets {β γ : Type} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {v : Fin k → Ω → ℕ}
    {a b c : Finset (Fin k)} {f : Ω → α} {g : Ω → β} {h : Ω → γ} (hf : Determines v a f)
    (hg : Determines v b g) (hh : Determines v c h) (s t u : Finset (Fin k))
    (hs : a ∪ c = s := by decide) (ht : b ∪ c = t := by decide)
    (hu : a ∪ b ∪ c = u := by decide) :
    condMutualInfo μ f g h =
      setEntropy μ v s + setEntropy μ v t - setEntropy μ v c - setEntropy μ v u := by
  unfold condMutualInfo
  rw [entropy_sets hμ (determines_congr (determines_pair hf hh) hs),
    entropy_sets hμ (determines_congr (determines_pair hg hh) ht), entropy_sets hμ hh,
    entropy_sets hμ (determines_congr (t := u) (determines_pair hf (determines_pair hg hh))
      (by rw [← hu, union_assoc]))]

theorem mi_sets {β : Type} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {v : Fin k → Ω → ℕ}
    {a b : Finset (Fin k)} {f : Ω → α} {g : Ω → β} (hf : Determines v a f)
    (hg : Determines v b g) (s : Finset (Fin k)) (hs : a ∪ b = s := by decide) :
    mutualInfo μ f g = setEntropy μ v a + setEntropy μ v b - setEntropy μ v s := by
  unfold mutualInfo
  rw [entropy_sets hμ hf, entropy_sets hμ hg,
    entropy_sets hμ (determines_congr (determines_pair hf hg) hs)]

theorem cmi_sets_nonneg {μ : Ω → ℝ} (hμ : IsLaw μ) (v : Fin k → Ω → ℕ)
    (a b c s t u : Finset (Fin k)) (hs : a ∪ c = s := by decide) (ht : b ∪ c = t := by decide)
    (hu : a ∪ b ∪ c = u := by decide) :
    0 ≤ setEntropy μ v s + setEntropy μ v t - setEntropy μ v c - setEntropy μ v u :=
  setEntropy_cmi_nonneg hμ v a b c s t u hs ht hu

end B0184
