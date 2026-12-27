module

public import B0167.Subset.Matching

@[expose] public section

namespace B0167

open Finset

noncomputable section

variable {Ω : Type} [Fintype Ω]

def matchState (Bk : NestedBlocks Ω) (s₀ c₀ : Ω → ℝ) : ℕ → (Ω → ℝ) × (Ω → ℝ)
  | 0 => (s₀, c₀)
  | h + 1 =>
    let s := (matchState Bk s₀ c₀ h).1
    let c := (matchState Bk s₀ c₀ h).2
    (fun ω => s ω * (1 - min (blockSum Bk h s ω) (blockSum Bk h c ω) / blockSum Bk h s ω),
      fun ω => c ω * (1 - min (blockSum Bk h s ω) (blockSum Bk h c ω) / blockSum Bk h c ω))

variable (Bk : NestedBlocks Ω) (s₀ c₀ : Ω → ℝ)

def sourceMass (h : ℕ) : Ω → ℝ := (matchState Bk s₀ c₀ h).1

def capacityMass (h : ℕ) : Ω → ℝ := (matchState Bk s₀ c₀ h).2

def matchedMass (h : ℕ) (ω : Ω) : ℝ :=
  min (blockSum Bk h (sourceMass Bk s₀ c₀ h) ω) (blockSum Bk h (capacityMass Bk s₀ c₀ h) ω)

def matchingPlan (h : ℕ) (ω ω' : Ω) : ℝ :=
  if Bk.rel h ω ω' then
    matchedMass Bk s₀ c₀ h ω * sourceMass Bk s₀ c₀ h ω * capacityMass Bk s₀ c₀ h ω' /
      (blockSum Bk h (sourceMass Bk s₀ c₀ h) ω * blockSum Bk h (capacityMass Bk s₀ c₀ h) ω)
  else 0

variable {Bk s₀ c₀}

theorem sourceMass_zero : sourceMass Bk s₀ c₀ 0 = s₀ := rfl

theorem capacityMass_zero : capacityMass Bk s₀ c₀ 0 = c₀ := rfl

theorem sourceMass_succ (h : ℕ) (ω : Ω) :
    sourceMass Bk s₀ c₀ (h + 1) ω = sourceMass Bk s₀ c₀ h ω *
      (1 - matchedMass Bk s₀ c₀ h ω / blockSum Bk h (sourceMass Bk s₀ c₀ h) ω) := rfl

theorem capacityMass_succ (h : ℕ) (ω : Ω) :
    capacityMass Bk s₀ c₀ (h + 1) ω = capacityMass Bk s₀ c₀ h ω *
      (1 - matchedMass Bk s₀ c₀ h ω / blockSum Bk h (capacityMass Bk s₀ c₀ h) ω) := rfl

theorem blockSum_nonneg {h : ℕ} {F : Ω → ℝ} (hF : ∀ ω, 0 ≤ F ω) (ω : Ω) :
    0 ≤ blockSum Bk h F ω :=
  Finset.sum_nonneg fun ω' _ => by
    split_ifs
    · exact hF ω'
    · exact le_rfl

theorem le_blockSum {h : ℕ} {F : Ω → ℝ} (hF : ∀ ω, 0 ≤ F ω) (ω : Ω) :
    F ω ≤ blockSum Bk h F ω := by
  unfold blockSum
  have := Finset.single_le_sum (f := fun ω' => if Bk.rel h ω' ω then F ω' else 0)
    (fun ω' _ => by split_ifs <;> simp [hF ω']) (mem_univ ω)
  simpa [Bk.refl h ω] using this

theorem div_blockSum_mem {a S : ℝ} (ha : 0 ≤ a) (haS : a ≤ S) : 0 ≤ a / S ∧ a / S ≤ 1 := by
  rcases (ha.trans haS).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg ha hpos.le, (div_le_one hpos).2 haS⟩

theorem masses_nonneg (hs₀ : ∀ ω, 0 ≤ s₀ ω) (hc₀ : ∀ ω, 0 ≤ c₀ ω) :
    ∀ h ω, 0 ≤ sourceMass Bk s₀ c₀ h ω ∧ 0 ≤ capacityMass Bk s₀ c₀ h ω := by
  intro h
  induction h with
  | zero => exact fun ω => ⟨hs₀ ω, hc₀ ω⟩
  | succ h ih =>
    intro ω
    have hS := blockSum_nonneg (Bk := Bk) (h := h) (fun x => (ih x).1) ω
    have hC := blockSum_nonneg (Bk := Bk) (h := h) (fun x => (ih x).2) ω
    have hμ : 0 ≤ matchedMass Bk s₀ c₀ h ω := le_min hS hC
    have h1 := div_blockSum_mem hμ (min_le_left _ _ : matchedMass Bk s₀ c₀ h ω ≤ _)
    have h2 := div_blockSum_mem hμ (min_le_right _ _ : matchedMass Bk s₀ c₀ h ω ≤ _)
    rw [sourceMass_succ, capacityMass_succ]
    exact ⟨mul_nonneg (ih ω).1 (by linarith [h1.2]), mul_nonneg (ih ω).2 (by linarith [h2.2])⟩

theorem matchedMass_congr {h : ℕ} {ω ω₁ : Ω} (hω : Bk.rel h ω ω₁) :
    matchedMass Bk s₀ c₀ h ω = matchedMass Bk s₀ c₀ h ω₁ := by
  unfold matchedMass
  rw [blockSum_congr _ hω, blockSum_congr (capacityMass Bk s₀ c₀ h) hω]

theorem blockSum_sourceMass_succ (hs₀ : ∀ ω, 0 ≤ s₀ ω) (hc₀ : ∀ ω, 0 ≤ c₀ ω) (h : ℕ)
    (ω : Ω) : blockSum Bk h (sourceMass Bk s₀ c₀ (h + 1)) ω =
      blockSum Bk h (sourceMass Bk s₀ c₀ h) ω - matchedMass Bk s₀ c₀ h ω := by
  set S := blockSum Bk h (sourceMass Bk s₀ c₀ h) with hS
  have hg : ∀ x y, Bk.rel h x y → (1 - matchedMass Bk s₀ c₀ h x / S x) =
      (1 - matchedMass Bk s₀ c₀ h y / S y) := fun x y hxy => by
    rw [matchedMass_congr hxy, hS, blockSum_congr _ hxy]
  have e : sourceMass Bk s₀ c₀ (h + 1) =
      fun x => (1 - matchedMass Bk s₀ c₀ h x / S x) * sourceMass Bk s₀ c₀ h x := by
    funext x
    rw [sourceMass_succ, mul_comm]
  rw [e, blockSum_mul_const _ _ hg]
  have hC := blockSum_nonneg (Bk := Bk) (h := h)
    (fun x => ((masses_nonneg (Bk := Bk) hs₀ hc₀) h x).2) ω
  rcases (blockSum_nonneg (Bk := Bk) (h := h)
    (fun x => ((masses_nonneg (Bk := Bk) hs₀ hc₀) h x).1) ω).eq_or_lt with h0 | hpos
  · have hμ : matchedMass Bk s₀ c₀ h ω = 0 := by
      unfold matchedMass
      rw [← h0]
      exact min_eq_left hC
    rw [hμ]
    simp [hS]
  · rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']

theorem blockSum_capacityMass_succ (hs₀ : ∀ ω, 0 ≤ s₀ ω) (hc₀ : ∀ ω, 0 ≤ c₀ ω) (h : ℕ)
    (ω : Ω) : blockSum Bk h (capacityMass Bk s₀ c₀ (h + 1)) ω =
      blockSum Bk h (capacityMass Bk s₀ c₀ h) ω - matchedMass Bk s₀ c₀ h ω := by
  set C := blockSum Bk h (capacityMass Bk s₀ c₀ h) with hC
  have hg : ∀ x y, Bk.rel h x y → (1 - matchedMass Bk s₀ c₀ h x / C x) =
      (1 - matchedMass Bk s₀ c₀ h y / C y) := fun x y hxy => by
    rw [matchedMass_congr hxy, hC, blockSum_congr _ hxy]
  have e : capacityMass Bk s₀ c₀ (h + 1) =
      fun x => (1 - matchedMass Bk s₀ c₀ h x / C x) * capacityMass Bk s₀ c₀ h x := by
    funext x
    rw [capacityMass_succ, mul_comm]
  rw [e, blockSum_mul_const _ _ hg]
  have hS := blockSum_nonneg (Bk := Bk) (h := h)
    (fun x => ((masses_nonneg (Bk := Bk) hs₀ hc₀) h x).1) ω
  rcases (blockSum_nonneg (Bk := Bk) (h := h)
    (fun x => ((masses_nonneg (Bk := Bk) hs₀ hc₀) h x).2) ω).eq_or_lt with h0 | hpos
  · have hμ : matchedMass Bk s₀ c₀ h ω = 0 := by
      unfold matchedMass
      rw [← h0]
      exact min_eq_right hS
    rw [hμ]
    simp [hC]
  · rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']

theorem blockSum_sub_invariant (hs₀ : ∀ ω, 0 ≤ s₀ ω) (hc₀ : ∀ ω, 0 ≤ c₀ ω) :
    ∀ h ω, blockSum Bk h (sourceMass Bk s₀ c₀ h) ω - blockSum Bk h (capacityMass Bk s₀ c₀ h) ω =
      blockSum Bk h (fun x => s₀ x - c₀ x) ω := by
  intro h
  induction h with
  | zero =>
    intro ω
    rw [blockSum_sub]
    rfl
  | succ h ih =>
    intro ω
    rw [← blockSum_sub]
    refine blockSum_succ_congr (fun ω' => ?_) ω
    rw [blockSum_sub (Bk := Bk) h (sourceMass Bk s₀ c₀ (h + 1)) (capacityMass Bk s₀ c₀ (h + 1)),
      blockSum_sourceMass_succ hs₀ hc₀, blockSum_capacityMass_succ hs₀ hc₀,
      ← ih ω']
    ring

end

end B0167
