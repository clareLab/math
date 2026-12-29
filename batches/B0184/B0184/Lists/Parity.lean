module

public import B0184.Lists.Kernel

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {m : ℕ} (g : PositionLists m)

theorem parityWeight_false :
    parityWeight g false = kernelWeight g.μ (uniformKernel m) (fun _ => ()) := by
  funext z
  simp only [parityWeight, kernelWeight, uniformKernel]
  simp only [Bool.false_eq_true, ite_false]
  ring

theorem parityWeight_true :
    parityWeight g true = kernelWeight g.μ (directedKernel m) g.S := by
  funext z
  simp only [parityWeight, kernelWeight, directedKernel, ite_true]
  split_ifs <;> ring

theorem isLaw_parityWeight (d : Bool) : IsLaw (parityWeight g d) := by
  cases d
  · rw [parityWeight_false]
    exact isLaw_kernelWeight g.isLaw isLaw_uniformKernel
  · rw [parityWeight_true]
    exact isLaw_kernelWeight g.isLaw isLaw_directedKernel

theorem pos_of_parityWeight {d : Bool} {z : g.Ω × Bits m} (h : 0 < parityWeight g d z) :
    0 < g.μ z.1 := by
  by_contra hc
  have h0 : g.μ z.1 = 0 := le_antisymm (not_lt.1 hc) (g.isLaw.1 _)
  unfold parityWeight at h
  split_ifs at h <;> simp [h0] at h

theorem mem_left_right {ω : g.Ω} (h : 0 < g.μ ω) :
    g.S ω ∈ g.left (g.A ω) ∧ g.S ω ∈ g.right (g.B ω) := by
  have := g.unique ω h
  have hs : g.S ω ∈ g.left (g.A ω) ∩ g.right (g.B ω) := by rw [this]; exact mem_singleton_self _
  exact mem_inter.1 hs

theorem S_eq_of_labels {ω ω' : g.Ω} (h : 0 < g.μ ω) (h' : 0 < g.μ ω') (ha : g.A ω = g.A ω')
    (hb : g.B ω = g.B ω') : g.S ω = g.S ω' := by
  have e1 := g.unique ω h
  have e2 := g.unique ω' h'
  rw [ha, hb, e2] at e1
  exact (singleton_inj.1 e1).symm

theorem parityDeficit_eq (d : Bool) : parityDeficit g d =
    entropy (parityWeight g d) (fun z => z.2) +
    entropy (parityWeight g d) (fun z => flipAt z.2 (g.S z.1)) -
    entropy (parityWeight g d) (fun z => (z.2, flipAt z.2 (g.S z.1))) -
    entropy (parityWeight g d) (fun z => (z.2, parityData z.2 (g.A z.1) (g.left (g.A z.1)))) -
    entropy (parityWeight g d)
      (fun z => (flipAt z.2 (g.S z.1), parityData z.2 (g.A z.1) (g.left (g.A z.1)))) +
    entropy (parityWeight g d)
      (fun z => (z.2, flipAt z.2 (g.S z.1), parityData z.2 (g.A z.1) (g.left (g.A z.1)))) -
    entropy (parityWeight g d) (fun z => (z.2, parityData z.2 (g.B z.1) (g.right (g.B z.1)))) -
    entropy (parityWeight g d)
      (fun z => (flipAt z.2 (g.S z.1), parityData z.2 (g.B z.1) (g.right (g.B z.1)))) +
    entropy (parityWeight g d)
      (fun z => (z.2, flipAt z.2 (g.S z.1), parityData z.2 (g.B z.1) (g.right (g.B z.1)))) +
    entropy (parityWeight g d) (fun z => (parityData z.2 (g.A z.1) (g.left (g.A z.1)),
      parityData z.2 (g.B z.1) (g.right (g.B z.1)))) := by
  simp only [parityDeficit, mutualInfo, condMutualInfo]
  ring

section Entropies

variable (d : Bool)

theorem entropy_parity_UV :
    entropy (parityWeight g d) (fun z => (z.2, flipAt z.2 (g.S z.1))) =
      entropy (parityWeight g d) (fun z => (g.S z.1, z.2)) :=
  entropy_congr (isLaw_parityWeight g d).1 fun z z' _ _ => by
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1] at h2
      exact ⟨eq_of_flipAt_eq h2, h1⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      exact ⟨rfl, rfl⟩

theorem entropy_parity_UC (L : g.Ω → ℕ) (lists : ℕ → Finset (Fin m)) :
    entropy (parityWeight g d) (fun z => (z.2, parityData z.2 (L z.1) (lists (L z.1)))) =
      entropy (parityWeight g d) (fun z => (L z.1, z.2)) :=
  entropy_congr (isLaw_parityWeight g d).1 fun z z' _ _ => by
    simp only [parityData_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      exact ⟨rfl, rfl, rfl, rfl⟩

theorem entropy_parity_UVC (L : g.Ω → ℕ) (lists : ℕ → Finset (Fin m)) :
    entropy (parityWeight g d)
      (fun z => (z.2, flipAt z.2 (g.S z.1), parityData z.2 (L z.1) (lists (L z.1)))) =
      entropy (parityWeight g d) (fun z => ((g.S z.1, L z.1), z.2)) :=
  entropy_congr (isLaw_parityWeight g d).1 fun z z' _ _ => by
    simp only [parityData_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3, -⟩
      rw [h1] at h2
      exact ⟨⟨eq_of_flipAt_eq h2, h3⟩, h1⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [h1, h2, h3]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem entropy_parity_VC (L : g.Ω → ℕ) (lists : ℕ → Finset (Fin m))
    (hmem : ∀ ω, 0 < g.μ ω → g.S ω ∈ lists (L ω)) :
    entropy (parityWeight g d)
      (fun z => (flipAt z.2 (g.S z.1), parityData z.2 (L z.1) (lists (L z.1)))) =
      entropy (parityWeight g d) (fun z => (flipAt z.2 (g.S z.1), L z.1)) := by
  have key : ∀ z : g.Ω × Bits m, 0 < parityWeight g d z →
      parityData z.2 (L z.1) (lists (L z.1)) =
        (L z.1, outside (flipAt z.2 (g.S z.1)) (lists (L z.1)),
          (trueCount (flipAt z.2 (g.S z.1)) (lists (L z.1)) + 1) % 2) := by
    intro z hz
    have hm := hmem z.1 (pos_of_parityWeight g hz)
    conv_lhs => rw [← flipAt_flipAt z.2 (g.S z.1)]
    exact parityData_flipAt _ _ hm
  refine entropy_congr (isLaw_parityWeight g d).1 fun z z' hz hz' => ?_
  rw [key z hz, key z' hz']
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem entropy_parity_CD :
    entropy (parityWeight g d) (fun z => (parityData z.2 (g.A z.1) (g.left (g.A z.1)),
      parityData z.2 (g.B z.1) (g.right (g.B z.1)))) =
      entropy (parityWeight g d) (fun z => ((g.A z.1, g.B z.1), z.2)) := by
  refine entropy_congr (isLaw_parityWeight g d).1 fun z z' hz hz' => ?_
  simp only [parityData_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, -⟩
    refine ⟨⟨h1, h4⟩, ?_⟩
    have hp := pos_of_parityWeight g hz
    rw [← h1] at h2 h3
    rw [← h4] at h5
    exact eq_of_parts (g.unique z.1 hp) h2 h5 h3
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [h1, h2, h3]
    exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem entropy_parity_fst {α : Type} (F : g.Ω → α) :
    entropy (parityWeight g d) (fun z => F z.1) = entropy g.μ F := by
  cases d
  · rw [parityWeight_false]
    exact entropy_kernelWeight_fst g.isLaw isLaw_uniformKernel F
  · rw [parityWeight_true]
    exact entropy_kernelWeight_fst g.isLaw isLaw_directedKernel F

theorem entropy_parity_pair_false {α : Type} (F : g.Ω → α) :
    entropy (parityWeight g false) (fun z => (F z.1, z.2)) = entropy g.μ F + m * log 2 := by
  rw [parityWeight_false, entropy_kernelWeight_pair g.isLaw isLaw_uniformKernel
    (by positivity) uniformKernel_val F fun _ _ _ _ _ => rfl]
  rw [sub_eq_add_neg, neg_log_uniform]

theorem entropy_parity_pair_true {α : Type} (F : g.Ω → α)
    (hF : ∀ ω ω', 0 < g.μ ω → 0 < g.μ ω' → F ω = F ω' → g.S ω = g.S ω') :
    entropy (parityWeight g true) (fun z => (F z.1, z.2)) =
      entropy g.μ F + (m - 1 : ℝ) * log 2 := by
  rw [parityWeight_true, entropy_kernelWeight_pair g.isLaw isLaw_directedKernel
    (by positivity) directedKernel_val F hF]
  rw [sub_eq_add_neg, neg_log_directed]

theorem entropy_le_bits {α : Type} (f : g.Ω × Bits m → α) (φ : α → Bits m)
    (hφ : Function.Injective φ) : entropy (parityWeight g d) f ≤ m * log 2 := by
  have hw := isLaw_parityWeight g d
  rw [← entropy_comp_injective hw.1 f hφ]
  refine (entropy_le_log_card hw _).trans ?_
  have hc : (supportImage (parityWeight g d) fun ω => φ (f ω)).card ≤ 2 ^ m := by
    calc _ ≤ (univ : Finset (Bits m)).card := card_le_card (subset_univ _)
      _ = 2 ^ m := by rw [card_univ, card_bits]
  have hpos : 0 < (supportImage (parityWeight g d) fun ω => φ (f ω)).card := by
    obtain ⟨z, hz⟩ : ∃ z, 0 < parityWeight g d z := by
      by_contra h
      simp only [not_exists, not_lt] at h
      have := hw.2
      have : ∑ z, parityWeight g d z ≤ 0 := sum_nonpos fun z _ => h z
      linarith
    exact card_pos.2 ⟨_, mem_supportImage.2 ⟨z, hz, rfl⟩⟩
  calc log ((supportImage (parityWeight g d) fun ω => φ (f ω)).card : ℝ)
      ≤ log ((2 : ℝ) ^ m) := Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hc)
    _ = m * log 2 := by rw [Real.log_pow]

theorem entropy_pair_le {Ω α β : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → α)
    (h : Ω → β) : entropy μ (fun ω => (f ω, h ω)) ≤ entropy μ f + entropy μ h := by
  have := mutualInfo_nonneg hμ f h
  unfold mutualInfo at this
  linarith

end Entropies

def flipEquiv : g.Ω × Bits m ≃ g.Ω × Bits m where
  toFun z := (z.1, flipAt z.2 (g.S z.1))
  invFun z := (z.1, flipAt z.2 (g.S z.1))
  left_inv z := by simp [flipAt_flipAt]
  right_inv z := by simp [flipAt_flipAt]

theorem entropy_parity_false_flip {α : Type} (f : g.Ω × Bits m → α) :
    entropy (parityWeight g false) f =
      entropy (parityWeight g false) (fun z => f (z.1, flipAt z.2 (g.S z.1))) := by
  have hinv : (fun z => parityWeight g false (flipEquiv g z)) = parityWeight g false := by
    funext z
    simp [parityWeight, flipEquiv]
  have h := entropy_equiv (isLaw_parityWeight g false).1 (flipEquiv g) f
  rw [hinv] at h
  exact h

theorem parityDeficit_uniform (hm : 0 < m) : parityDeficit g false = g.deficit := by
  have hS : entropy g.μ g.S = log m := entropy_uniform_fin hm g.uniform
  have hU : entropy (parityWeight g false) (fun z => z.2) = m * log 2 := by
    have := entropy_parity_pair_false g (fun _ => ())
    rw [entropy_const g.isLaw, zero_add] at this
    rw [← this]
    exact entropy_congr (isLaw_parityWeight g false).1 fun _ _ _ _ => by simp
  have hV : entropy (parityWeight g false) (fun z => flipAt z.2 (g.S z.1)) = m * log 2 := by
    rw [entropy_parity_false_flip g, ← hU]
    simp only [flipAt_flipAt]
  have hVL : ∀ L : g.Ω → ℕ, entropy (parityWeight g false) (fun z => (flipAt z.2 (g.S z.1), L z.1))
      = entropy g.μ L + m * log 2 := by
    intro L
    rw [entropy_parity_false_flip g, ← entropy_parity_pair_false g L]
    simp only [flipAt_flipAt]
    exact entropy_congr (isLaw_parityWeight g false).1 fun _ _ _ _ => by
      simp only [Prod.mk.injEq]
      tauto
  have hmemA := fun ω h => (mem_left_right g (ω := ω) h).1
  have hmemB := fun ω h => (mem_left_right g (ω := ω) h).2
  rw [parityDeficit_eq, entropy_parity_UV, entropy_parity_UC g _ g.A g.left,
    entropy_parity_UC g _ g.B g.right,
    entropy_parity_VC g false g.A g.left hmemA, entropy_parity_VC g false g.B g.right hmemB,
    entropy_parity_UVC g _ g.A g.left, entropy_parity_UVC g _ g.B g.right, entropy_parity_CD,
    hU, hV, hVL, hVL,
    entropy_parity_pair_false g g.S, entropy_parity_pair_false g g.A,
    entropy_parity_pair_false g g.B, entropy_parity_pair_false g (fun ω => (g.S ω, g.A ω)),
    entropy_parity_pair_false g (fun ω => (g.S ω, g.B ω)),
    entropy_parity_pair_false g (fun ω => (g.A ω, g.B ω))]
  simp only [PositionLists.deficit, mutualInfo, hS]
  ring

theorem parityDeficit_directed (hm : 0 < m) : g.deficit - 4 * log 2 ≤ parityDeficit g true := by
  have hw := isLaw_parityWeight g true
  have hS : entropy g.μ g.S = log m := entropy_uniform_fin hm g.uniform
  have hSU := entropy_parity_pair_true g g.S fun _ _ _ _ h => h
  have hSV : entropy (parityWeight g true) (fun z => (g.S z.1, flipAt z.2 (g.S z.1))) =
      entropy (parityWeight g true) (fun z => (g.S z.1, z.2)) :=
    entropy_congr hw.1 fun z z' _ _ => by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        rw [h1] at h2
        exact ⟨h1, flipAt_injective _ h2⟩
      · rintro ⟨h1, h2⟩
        rw [h1, h2]
        exact ⟨rfl, rfl⟩
  have hUge := entropy_pair_le hw (fun z => g.S z.1) (fun z => z.2)
  have hVge := entropy_pair_le hw (fun z => g.S z.1) (fun z => flipAt z.2 (g.S z.1))
  rw [entropy_parity_fst g true g.S] at hUge hVge
  have hUle := entropy_le_bits g true (fun z => z.2) id Function.injective_id
  have hVle := entropy_le_bits g true (fun z => flipAt z.2 (g.S z.1)) id Function.injective_id
  have hAU := entropy_pair_le hw (fun z => g.A z.1) (fun z => z.2)
  have hBU := entropy_pair_le hw (fun z => g.B z.1) (fun z => z.2)
  have hVA := entropy_pair_le hw (fun z => flipAt z.2 (g.S z.1)) (fun z => g.A z.1)
  have hVB := entropy_pair_le hw (fun z => flipAt z.2 (g.S z.1)) (fun z => g.B z.1)
  rw [entropy_parity_fst g true g.A] at hAU hVA
  rw [entropy_parity_fst g true g.B] at hBU hVB
  have hmemA := fun ω h => (mem_left_right g (ω := ω) h).1
  have hmemB := fun ω h => (mem_left_right g (ω := ω) h).2
  have hSA := entropy_parity_pair_true g (fun ω => (g.S ω, g.A ω)) fun _ _ _ _ h =>
    (Prod.mk.inj h).1
  have hSB := entropy_parity_pair_true g (fun ω => (g.S ω, g.B ω)) fun _ _ _ _ h =>
    (Prod.mk.inj h).1
  have hAB := entropy_parity_pair_true g (fun ω => (g.A ω, g.B ω)) fun _ _ h h' e =>
    S_eq_of_labels g h h' (Prod.mk.inj e).1 (Prod.mk.inj e).2
  rw [parityDeficit_eq, entropy_parity_UV, entropy_parity_UC g _ g.A g.left,
    entropy_parity_UC g _ g.B g.right,
    entropy_parity_VC g true g.A g.left hmemA, entropy_parity_VC g true g.B g.right hmemB,
    entropy_parity_UVC g _ g.A g.left, entropy_parity_UVC g _ g.B g.right, entropy_parity_CD,
    hSU, hSA, hSB, hAB]
  simp only [PositionLists.deficit, mutualInfo, hS] at hSU hSV ⊢
  rw [hSV, hSU] at hVge
  rw [hSU] at hUge
  linarith

end B0184
