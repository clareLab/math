module

public import B0184.Finite.Mixture
public import B0184.Cost.Uncertainty
public import B0184.Cost.Power

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω Ω₁ Ω₂ α β γ : Type} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]

def splitWeight (p : ℝ) (w : Ω → ℝ) : Ω ⊕ Ω → ℝ :=
  sumWeight (fun ω => p * w ω) (fun ω => (1 - p) * w ω)

omit [Fintype Ω] in
theorem splitWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (ω : Ω ⊕ Ω) : 0 ≤ splitWeight p w ω :=
  sumWeight_nonneg (fun a => mul_nonneg hp0 (hw a))
    (fun a => mul_nonneg (by linarith) (hw a)) ω

theorem isLaw_splitWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {w : Ω → ℝ} (hw : IsLaw w) :
    IsLaw (splitWeight p w) :=
  ⟨splitWeight_nonneg hp0 hp1 hw.1, by
    rw [splitWeight, sum_sumWeight, ← mul_sum, ← mul_sum, hw.2]
    ring⟩

theorem law_splitWeight (p : ℝ) (w : Ω → ℝ) {f : Ω ⊕ Ω → α}
    (hf : ∀ a, f (Sum.inr a) = f (Sum.inl a)) (x : α) :
    law (splitWeight p w) f x = law w (fun a => f (Sum.inl a)) x := by
  rw [splitWeight, law_sumWeight]
  simp only [hf, law_def, ← mul_sum]
  ring

theorem entropy_splitWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) {f : Ω ⊕ Ω → α} (hf : ∀ a, f (Sum.inr a) = f (Sum.inl a)) :
    entropy (splitWeight p w) f = entropy w (fun a => f (Sum.inl a)) :=
  entropy_eq_of_law_eq (splitWeight_nonneg hp0 hp1 hw) hw _ _ (law_splitWeight p w hf)

theorem mutualInfo_splitWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (f : Ω → α) (g : Ω → β) :
    mutualInfo (splitWeight p w) (Sum.elim f f) (Sum.elim g g) = mutualInfo w f g := by
  simp only [mutualInfo]
  rw [entropy_splitWeight hp0 hp1 hw (f := Sum.elim f f) (fun _ => rfl),
    entropy_splitWeight hp0 hp1 hw (f := Sum.elim g g) (fun _ => rfl),
    entropy_splitWeight hp0 hp1 hw (f := fun i => (Sum.elim f f i, Sum.elim g g i))
      (fun _ => rfl)]
  rfl

theorem condMutualInfo_splitWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    condMutualInfo (splitWeight p w) (Sum.elim f f) (Sum.elim g g) (Sum.elim h h) =
      condMutualInfo w f g h := by
  simp only [condMutualInfo]
  rw [entropy_splitWeight hp0 hp1 hw (f := fun i => (Sum.elim f f i, Sum.elim h h i))
      (fun _ => rfl),
    entropy_splitWeight hp0 hp1 hw (f := fun i => (Sum.elim g g i, Sum.elim h h i))
      (fun _ => rfl),
    entropy_splitWeight hp0 hp1 hw (f := Sum.elim h h) (fun _ => rfl),
    entropy_splitWeight hp0 hp1 hw
      (f := fun i => (Sum.elim f f i, Sum.elim g g i, Sum.elim h h i)) (fun _ => rfl)]
  rfl

theorem condMutualInfo_sumWeight {w₁ : Ω₁ → ℝ} {w₂ : Ω₂ → ℝ} (h₁ : ∀ a, 0 ≤ w₁ a)
    (h₂ : ∀ b, 0 ≤ w₂ b) (f : Ω₁ ⊕ Ω₂ → α) (g : Ω₁ ⊕ Ω₂ → β) (h : Ω₁ ⊕ Ω₂ → γ)
    (hd : ∀ a b, h (Sum.inl a) ≠ h (Sum.inr b)) :
    condMutualInfo (sumWeight w₁ w₂) f g h =
      condMutualInfo w₁ (fun a => f (Sum.inl a)) (fun a => g (Sum.inl a))
          (fun a => h (Sum.inl a)) +
        condMutualInfo w₂ (fun b => f (Sum.inr b)) (fun b => g (Sum.inr b))
          (fun b => h (Sum.inr b)) := by
  simp only [condMutualInfo]
  rw [entropy_sumWeight h₁ h₂ (fun i => (f i, h i)) (fun a b e => hd a b (Prod.mk.inj e).2),
    entropy_sumWeight h₁ h₂ (fun i => (g i, h i)) (fun a b e => hd a b (Prod.mk.inj e).2),
    entropy_sumWeight h₁ h₂ h hd,
    entropy_sumWeight h₁ h₂ (fun i => (f i, g i, h i))
      (fun a b e => hd a b (Prod.mk.inj (Prod.mk.inj e).2).2)]
  ring

theorem condMutualInfo_smul {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {c : ℝ} (hc : 0 ≤ c)
    (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    condMutualInfo (fun ω => c * μ ω) f g h = c * condMutualInfo μ f g h := by
  simp only [condMutualInfo]
  rw [entropy_smul hμ hc (fun i => (f i, h i)), entropy_smul hμ hc (fun i => (g i, h i)),
    entropy_smul hμ hc h, entropy_smul hμ hc (fun i => (f i, g i, h i))]
  ring

theorem condMutualInfo_eq_zero_of_left {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → α)
    (g : Ω → β) (h : Ω → γ) (hd : ∀ ω ω', h ω = h ω' → f ω = f ω') :
    condMutualInfo μ f g h = 0 := by
  simp only [condMutualInfo]
  rw [entropy_congr hμ (f := fun i => (f i, h i)) (g := h) fun ω ω' _ _ =>
      ⟨fun e => (Prod.mk.inj e).2, fun e => Prod.ext (hd ω ω' e) e⟩,
    entropy_congr hμ (f := fun i => (f i, g i, h i)) (g := fun i => (g i, h i)) fun ω ω' _ _ =>
      ⟨fun e => Prod.ext (Prod.mk.inj (Prod.mk.inj e).2).1 (Prod.mk.inj (Prod.mk.inj e).2).2,
        fun e => Prod.ext (hd ω ω' (Prod.mk.inj e).2) e⟩]
  ring

theorem condMutualInfo_eq_zero_of_right {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → α)
    (g : Ω → β) (h : Ω → γ) (hd : ∀ ω ω', h ω = h ω' → g ω = g ω') :
    condMutualInfo μ f g h = 0 := by
  simp only [condMutualInfo]
  rw [entropy_congr hμ (f := fun i => (g i, h i)) (g := h) fun ω ω' _ _ =>
      ⟨fun e => (Prod.mk.inj e).2, fun e => Prod.ext (hd ω ω' e) e⟩,
    entropy_congr hμ (f := fun i => (f i, g i, h i)) (g := fun i => (f i, h i)) fun ω ω' _ _ =>
      ⟨fun e => Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).2,
        fun e => Prod.ext (Prod.mk.inj e).1 (Prod.ext (hd ω ω' (Prod.mk.inj e).2)
          (Prod.mk.inj e).2)⟩]
  ring

theorem condMutualInfo_const {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → α) (g : Ω → β) (c : γ) :
    condMutualInfo μ f g (fun _ => c) = mutualInfo μ f g := by
  simp only [condMutualInfo, mutualInfo]
  rw [entropy_congr hμ.1 (f := fun i => (f i, c)) (g := f) fun _ _ _ _ => by simp,
    entropy_congr hμ.1 (f := fun i => (g i, c)) (g := g) fun _ _ _ _ => by simp,
    entropy_const hμ c,
    entropy_congr hμ.1 (f := fun i => (f i, g i, c)) (g := fun i => (f i, g i))
      fun _ _ _ _ => by simp]
  ring

theorem mutualInfo_const_left {μ : Ω → ℝ} (hμ : IsLaw μ) (c : α) (g : Ω → β) :
    mutualInfo μ (fun _ => c) g = 0 := by
  simp only [mutualInfo]
  rw [entropy_const hμ c,
    entropy_congr hμ.1 (f := fun i => (c, g i)) (g := g) fun _ _ _ _ => by simp]
  ring

theorem mutualInfo_const_right {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → α) (c : β) :
    mutualInfo μ f (fun _ => c) = 0 := by
  simp only [mutualInfo]
  rw [entropy_const hμ c,
    entropy_congr hμ.1 (f := fun i => (f i, c)) (g := f) fun _ _ _ _ => by simp]
  ring

theorem condMutualInfo_flag_left {w : Ω → ℝ} (hw : IsLaw w) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (f : Ω → α) (g : Ω → β) (k : Ω → ℕ)
    (hk : ∀ ω ω', k ω = k ω' → f ω = f ω') :
    condMutualInfo (splitWeight p w) (Sum.elim f f) (Sum.elim g g)
      (Sum.elim (fun ω => k ω + 1) (fun _ => 0)) = (1 - p) * mutualInfo w f g := by
  rw [splitWeight, condMutualInfo_sumWeight (fun a => mul_nonneg hp0 (hw.1 a))
    (fun a => mul_nonneg (by linarith) (hw.1 a)) _ _ _ (fun a b => Nat.succ_ne_zero _)]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [condMutualInfo_smul hw.1 hp0, condMutualInfo_smul hw.1 (by linarith : (0 : ℝ) ≤ 1 - p),
    condMutualInfo_eq_zero_of_left hw.1 f g _ (fun ω ω' e => hk ω ω' (Nat.succ_injective e)),
    condMutualInfo_const hw]
  ring

theorem condMutualInfo_flag_right {w : Ω → ℝ} (hw : IsLaw w) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (f : Ω → α) (g : Ω → β) (k : Ω → ℕ)
    (hk : ∀ ω ω', k ω = k ω' → g ω = g ω') :
    condMutualInfo (splitWeight p w) (Sum.elim f f) (Sum.elim g g)
      (Sum.elim (fun ω => k ω + 1) (fun _ => 0)) = (1 - p) * mutualInfo w f g := by
  rw [splitWeight, condMutualInfo_sumWeight (fun a => mul_nonneg hp0 (hw.1 a))
    (fun a => mul_nonneg (by linarith) (hw.1 a)) _ _ _ (fun a b => Nat.succ_ne_zero _)]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [condMutualInfo_smul hw.1 hp0, condMutualInfo_smul hw.1 (by linarith : (0 : ℝ) ≤ 1 - p),
    condMutualInfo_eq_zero_of_right hw.1 f g _ (fun ω ω' e => hk ω ω' (Nat.succ_injective e)),
    condMutualInfo_const hw]
  ring

variable {A B : Type} [Fintype A] [Fintype B]

def fiberExtension (P : Table A B) (hP : IsLaw P) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Extension P where
  Ω := ((A × B) ⊕ (A × B)) ⊕ ((A × B) ⊕ (A × B))
  μ := splitWeight p (splitWeight q P)
  isLaw := isLaw_splitWeight hp0 hp1 (isLaw_splitWeight hq0 hq1 hP)
  X := Sum.elim (Sum.elim Prod.fst Prod.fst) (Sum.elim Prod.fst Prod.fst)
  Y := Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd)
  C := Sum.elim (fun ω => code (Sum.elim Prod.fst Prod.fst ω : A) + 1) (fun _ => 0)
  D := Sum.elim (Sum.elim (fun z => code z.2 + 1) (fun _ => 0))
    (Sum.elim (fun z => code z.2 + 1) (fun _ => 0))
  marginal := by
    funext z
    have h1 := law_splitWeight p (splitWeight q P)
      (f := fun i => (Sum.elim (Sum.elim Prod.fst Prod.fst) (Sum.elim Prod.fst Prod.fst) i,
        Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd) i))
      (fun _ => rfl) z
    have h2 := law_splitWeight q P
      (f := fun a => (Sum.elim Prod.fst Prod.fst a, Sum.elim Prod.snd Prod.snd a))
      (fun _ => rfl) z
    exact h1.trans (h2.trans (congrFun (law_pair_self P) z))

theorem fiberExtension_values {P : Table A B} (hP : IsLaw P) {p q : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    condMutualInfo (fiberExtension P hP hp0 hp1 hq0 hq1).μ (fiberExtension P hP hp0 hp1 hq0 hq1).X
        (fiberExtension P hP hp0 hp1 hq0 hq1).Y (fiberExtension P hP hp0 hp1 hq0 hq1).C =
      (1 - p) * M P ∧
    condMutualInfo (fiberExtension P hP hp0 hp1 hq0 hq1).μ (fiberExtension P hP hp0 hp1 hq0 hq1).X
        (fiberExtension P hP hp0 hp1 hq0 hq1).Y (fiberExtension P hP hp0 hp1 hq0 hq1).D =
      (1 - q) * M P := by
  have hν := isLaw_splitWeight hq0 hq1 hP
  constructor
  · have h := condMutualInfo_flag_left hν hp0 hp1 (Sum.elim Prod.fst Prod.fst)
      (Sum.elim Prod.snd Prod.snd) (fun ω => code (Sum.elim Prod.fst Prod.fst ω : A))
      (fun ω ω' e => code_injective e)
    rw [mutualInfo_splitWeight hq0 hq1 hP.1] at h
    exact h
  · have h := condMutualInfo_splitWeight hp0 hp1 hν.1 (Sum.elim Prod.fst Prod.fst)
      (Sum.elim Prod.snd Prod.snd) (Sum.elim (fun z : A × B => code z.2 + 1) (fun _ => 0))
    have h' := condMutualInfo_flag_right hP hq0 hq1 Prod.fst Prod.snd
      (fun z : A × B => code z.2) (fun ω ω' e => code_injective e)
    exact h.trans h'

theorem exists_extension_fiber {P : Table A B} (hP : IsLaw P) {u v : ℝ} (hu0 : 0 ≤ u)
    (hu : u ≤ M P) (hv0 : 0 ≤ v) (hv : v ≤ M P) :
    ∃ r : Extension P, condMutualInfo r.μ r.X r.Y r.C = u ∧
      condMutualInfo r.μ r.X r.Y r.D = v := by
  have hM : 0 ≤ M P := mutualInfo_nonneg hP _ _
  rcases hM.eq_or_lt with h0 | h0
  · have hu' : u = 0 := by linarith
    have hv' : v = 0 := by linarith
    obtain ⟨h1, h2⟩ := fiberExtension_values hP (p := 1) (q := 1) zero_le_one le_rfl
      zero_le_one le_rfl
    refine ⟨_, h1.trans ?_, h2.trans ?_⟩ <;> simp [hu', hv']
  · have hp0 : 0 ≤ 1 - u / M P := by rw [sub_nonneg, div_le_one h0]; exact hu
    have hp1 : 1 - u / M P ≤ 1 := by have := div_nonneg hu0 h0.le; linarith
    have hq0 : 0 ≤ 1 - v / M P := by rw [sub_nonneg, div_le_one h0]; exact hv
    have hq1 : 1 - v / M P ≤ 1 := by have := div_nonneg hv0 h0.le; linarith
    obtain ⟨h1, h2⟩ := fiberExtension_values hP hp0 hp1 hq0 hq1
    refine ⟨_, h1.trans ?_, h2.trans ?_⟩ <;> rw [sub_sub_cancel, div_mul_cancel₀ _ h0.ne']

end B0184
