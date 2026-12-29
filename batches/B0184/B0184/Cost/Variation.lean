module

public import B0184.Cost.Transfer

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Perturbation

open Alphabet

variable {Ω α : Type} [Fintype Ω] {μ : Ω → ℝ} {i : Ω} {s : ℝ}

def variation (μ : Ω → ℝ) (i : Ω) (s : ℝ) (f : Ω → α) (a : α) : ℝ :=
  entropy (split μ i s) (extend f a) - entropy μ f

theorem variation_bounds (hμ : IsLaw μ) (hs : 0 < s) (hi : 2 * s ≤ μ i)
    (f : Ω → α) {a : α} (ha : f i ≠ a) :
    let D := variation μ i s f a
    D ≤ s * (2 - log s) ∧
    (∀ j, 0 < μ j → f j = a → D ≤ s * (2 - log (μ j))) ∧
    s * (log (μ i / 2) - 2) ≤ D ∧
    (law μ f a = 0 → s * (log (μ i / 2) - log s) ≤ D) := by
  have h : ∀ j, μ j ≤ law μ f (f j) := fun j =>
    single_le_sum (f := μ) (fun _ _ => hμ.1 _) (by simp)
  have h1 := law_le_one hμ f (f i)
  have hx : μ i / 2 ≤ law μ f (f i) - s := by linarith [h i]
  have hx0 : 0 < μ i / 2 := by linarith
  have hl := Real.log_le_log hx0 hx
  have hu := loss_bounds hs (hx0.trans_le hx).le (by linarith)
  have hv := loss_bounds hs (law_nonneg hμ.1 f a) (by linarith [law_le_one hμ f a, h i])
  have hd := loss_ge hs (hx0.trans_le hx)
  have hh := mul_le_mul_of_nonneg_left hl hs.le
  dsimp only [variation]
  rw [entropy_transfer μ i s f ha]
  refine ⟨by linarith [hu.2, hv.1], ?_, by linarith [hv.2], ?_⟩
  · rintro j hj rfl
    have := mul_le_mul_of_nonneg_left (Real.log_le_log hj (h j)) hs.le
    linarith [hu.2, loss_ge hs (hj.trans_le (h j))]
  · intro hz
    rw [hz, show loss s 0 = 0 by simp [loss]]
    linarith

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem cost_identity (r : Extension P) (hP : IsLaw P) :
    r.costE = 2 * entropy P id - hX P - hY P +
      2 * entropy r.μ (fun i => (r.X i, r.C i)) +
      2 * entropy r.μ (fun i => (r.Y i, r.C i)) - entropy r.μ r.C -
      3 * entropy r.μ (fun i => (r.X i, r.Y i, r.C i)) := by
  have hx : entropy r.μ r.X = hX P := r.entropy_source hP Prod.fst
  have hy : entropy r.μ r.Y = hY P := r.entropy_source hP Prod.snd
  have hz : entropy r.μ (fun i => (r.X i, r.Y i)) = entropy P id := r.entropy_source hP id
  have h := r.isLaw.1
  unfold Extension.costE condMutualInfo
  rw [entropy_congr h (f := fun i => (r.C i, r.Y i)) (g := fun i => (r.Y i, r.C i))
      (fun _ _ _ _ => by simp [and_comm]),
    entropy_congr h (f := fun i => (r.C i, r.X i)) (g := fun i => (r.X i, r.C i))
      (fun _ _ _ _ => by simp [and_comm]),
    entropy_congr h (f := fun i => (r.Y i, r.X i)) (g := fun i => (r.X i, r.Y i))
      (fun _ _ _ _ => by simp [and_comm]),
    entropy_congr h (f := fun i => (r.C i, r.X i, r.Y i))
      (g := fun i => (r.X i, r.Y i, r.C i)) (fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto),
    entropy_congr h (f := fun i => (r.C i, r.Y i, r.X i))
      (g := fun i => (r.X i, r.Y i, r.C i)) (fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto),
    hx, hy, hz]
  ring

def transfer (r : Extension P) (i : r.Ω) (c : ℕ) (hs : 0 < s) (hi : 2 * s ≤ r.μ i) :
    Extension P where
  Ω := r.Ω ⊕ Unit
  μ := split r.μ i s
  isLaw := isLaw_split r.isLaw hs (by linarith)
  X := extend r.X (r.X i)
  Y := extend r.Y (r.Y i)
  C := extend r.C c
  D := fun _ => 0
  marginal := by
    have h : (fun j => (extend r.X (r.X i) j, extend r.Y (r.Y i) j)) =
        extend (fun j => (r.X j, r.Y j)) (r.X i, r.Y i) := by
      funext j; cases j <;> rfl
    rw [h, law_same, r.marginal]

end Perturbation

end B0184
