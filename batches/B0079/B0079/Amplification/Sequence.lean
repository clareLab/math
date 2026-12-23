module

public import B0079.Network.FlowRecursion
public import B0079.Group.ResidualFinite

@[expose] public section

namespace B0079

open B0073 Subdivision Amplification

noncomputable section

variable (N₀ : Network)

abbrev StepGroup (Nin : Network) (G : ℕ) : Type :=
  Equiv.Perm (WordBall (Nin.S × Segment N₀ 1) G)

def stepLabel (Nin : Network) (G : ℕ) (x : Nin.S × Segment N₀ 1) : StepGroup N₀ Nin G :=
  ballAction _ G (FreeGroup.of x)

def step (Nin : Network) (G : ℕ) : Network :=
  network (N₀ := N₀) (L := 1) (Nin := Nin) (Q := StepGroup N₀ Nin G) (stepLabel N₀ Nin G)

def chain (G : ℕ → ℕ) : ℕ → Network
  | 0 => N₀
  | j + 1 => step N₀ (chain G j) (G j)

theorem flowBound_step (h₀ : HasPotentialProperty (baseEnds N₀) 6)
    (hk₀ : 0 < Fintype.card N₀.S) {Nin : Network} {G : ℕ} (hG : 6 ≤ G) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hfb : FlowBound Nin ρ) :
    FlowBound (step N₀ Nin G) (Fintype.card (Segment N₀ 1) * ρ / (Fintype.card N₀.S * 11) +
      2 * Fintype.card (Segment N₀ 1) / (Fintype.card N₀.S * ((G : ℝ) - 1))) := by
  have hlift : FreeGroup.lift (stepLabel N₀ Nin G) = ballAction _ G :=
    FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of
  have h := flowBound_network (g := stepLabel N₀ Nin G) h₀ hG (fun ws hne hred hlen => by
    rw [hlift]
    exact ballAction_ne_one ws hne hred hlen.le) hρ hfb hk₀
  have e : (6 * (((1 : ℕ) : ℝ) + 1) - 1) = 11 := by norm_num
  rw [e] at h
  exact h

theorem exists_girth {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∃ G : ℕ, 6 ≤ G ∧ a / ((G : ℝ) - 1) ≤ c := by
  obtain ⟨M, hM⟩ := exists_nat_gt (a / c)
  refine ⟨max 6 (M + 1), le_max_left _ _, ?_⟩
  have h1 : (M : ℝ) + 1 ≤ (max 6 (M + 1) : ℕ) := by exact_mod_cast le_max_right 6 (M + 1)
  have h6 : (6 : ℝ) ≤ (max 6 (M + 1) : ℕ) := by exact_mod_cast le_max_left 6 (M + 1)
  have h3 : (M : ℝ) ≤ (max 6 (M + 1) : ℕ) - 1 := by linarith
  rw [div_le_iff₀ (by linarith)]
  rw [div_lt_iff₀ hc] at hM
  nlinarith

theorem flowBound_chain (h₀ : HasPotentialProperty (baseEnds N₀) 6)
    (hk₀ : 0 < Fintype.card N₀.S) {θ μ : ℝ}
    (hθ : θ = Fintype.card (Segment N₀ 1) / (Fintype.card N₀.S * 11)) (hμ : θ ≤ μ)
    {G : ℕ → ℕ} (hG : ∀ j, 6 ≤ G j)
    (hGb : ∀ j, 2 * Fintype.card (Segment N₀ 1) / (Fintype.card N₀.S * ((G j : ℝ) - 1)) ≤
      (μ - θ) * μ ^ j) :
    ∀ j, FlowBound (chain N₀ G j) (μ ^ j) := by
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hμ0 : 0 ≤ μ := hθ0.trans hμ
  intro j
  induction j with
  | zero =>
    rw [pow_zero]
    exact flowBound_one N₀
  | succ j ih =>
    refine (flowBound_step N₀ h₀ hk₀ (hG j) (pow_nonneg hμ0 j) ih).mono ?_
    have e : Fintype.card (Segment N₀ 1) * μ ^ j / (Fintype.card N₀.S * 11) = θ * μ ^ j := by
      rw [hθ]
      ring
    rw [e, pow_succ]
    nlinarith [hGb j, pow_nonneg hμ0 j]

theorem isSimple_chain (h₀ : N₀.IsSimple) (G : ℕ → ℕ) : ∀ j, (chain N₀ G j).IsSimple
  | 0 => h₀
  | j + 1 => isSimple (N₀ := N₀) (L := 1) le_rfl (isSimple_chain h₀ G j) _

theorem cap_chain (h₀ : ∀ e, N₀.cap e = 1) (G : ℕ → ℕ) : ∀ j, ∀ e, (chain N₀ G j).cap e = 1
  | 0 => h₀
  | _ + 1 => fun _ => rfl

theorem nonempty_chain (h₀ : Nonempty N₀.S) (G : ℕ → ℕ) : ∀ j, Nonempty (chain N₀ G j).S
  | 0 => h₀
  | j + 1 => by
    have := nonempty_chain h₀ G j
    exact ⟨((Classical.arbitrary (chain N₀ G j).S, 1), Classical.arbitrary N₀.S)⟩

end

end B0079
