module

public import B0180.Algorithm.NeighborStep

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d n Q base K j : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n}
variable {G : State → Prop}

def neighborLoop : Command := .loop 196 (.var 195) neighborStep

theorem triple_neighborLoop {g : ℕ → Fin n} {m B θ Y H cP capN : ℕ} {capU : ℕ → ℕ}
    {f0 : ℕ → Cut d} {P0 : Cut d → Prop} (hf : StepFrame s K j x g m B Q base G)
    (h195 : ∀ σ, G σ → σ.arrays 1 195 = m) (h196 : VarStable G 196)
    (hb : Sizes d n Q base) (hq : LatticeBounds d (scl K j) Q) (hj : j ≤ K)
    (hx : x ∈ cent s K j) (hm : m ≤ n) (hg : ∀ u < m, g u ∈ earlierCenters s K j x)
    (hdR : d * (3 * c1B d * scl K j) ≤ Q)
    (hub : ∀ u < m, UpperBounds (latC s x (scl K j)) (levC s x (scl K j))
      (lev (latC s x (scl K j)) (scl K (jOf s K (g u)))) (2 * scl K j) B (kNorm d) θ Y H
      (neighborSet s x (scl K j) (scl K (jOf s K (g u))) (cfC s x (scl K j) (g u))) capU Q)
    (hN2 : 2 * d * boxCount d (scl K j) ≤ capU 0)
    (hNQ : (2 * d * boxCount d (scl K j) + 1) * (d + 2) ≤ Q)
    (hcapN : capU d ≤ capN) (hM : (cP + m * capN + 1) * (d + 2) ≤ Q) :
    Triple Q base neighborLoop (fun σ => G σ ∧ CutList 50 0 cP f0 P0 σ)
      (fun σ => G σ ∧ CutList 50 0 (cP + m * capN) f0 (fun e => P0 e ∨ ∃ u < m,
        e ∈ neighborBoxes s x (scl K j) (scl K (jOf s K (g u))) (cfC s x (scl K j) (g u))) σ)
      (50 + m * (47 + neighborStepCost d (scl K j) (capU d) capN)) := by
  let NB := fun u => neighborBoxes s x (scl K j) (scl K (jOf s K (g u))) (cfC s x (scl K j) (g u))
  let I := fun u σ => G σ ∧ CutList 50 0 (cP + u * capN) f0
    (fun e => P0 e ∨ ∃ u' < u, e ∈ NB u') σ
  have step : ∀ u < m, Triple Q base neighborStep (fun σ => I u σ ∧ σ.arrays 1 196 = u)
      (I (u + 1)) (neighborStepCost d (scl K j) (capU d) capN) := by
    intro u hu
    have hb' := hub u hu
    have hbd : lev (latC s x (scl K j)) (scl K (jOf s K (g u))) - levC s x (scl K j) ≤ d := by
      have := lev_le_d (latC s x (scl K j)) (scl K (jOf s K (g u)))
      omega
    have st := triple_neighborStep (cM := cP + u * capN) (capN := capN) (f0 := f0)
      (PM := fun e => P0 e ∨ ∃ u' < u, e ∈ NB u') hf hb hq hj hx hu hm (hg u hu) hdR hb' hN2 hNQ
      ((hb'.cap_mono hbd).trans hcapN)
      ((Nat.mul_le_mul_right _ (by
        have := Nat.mul_le_mul_right capN (show u + 1 ≤ m by omega)
        rw [add_one_mul] at this
        omega)).trans hM)
    refine st.mono (fun σ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩) (fun σ h => ⟨h.1, h.2.mono
      (by rw [add_one_mul]; omega) fun e => ?_⟩) le_rfl
    constructor
    · rintro ((h' | ⟨u', h1, h2⟩) | h')
      · exact Or.inl h'
      · exact Or.inr ⟨u', by omega, h2⟩
      · exact Or.inr ⟨u, by omega, h'⟩
    · rintro (h' | ⟨u', h1, h2⟩)
      · exact Or.inl (Or.inl h')
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | rfl
        · exact Or.inl (Or.inr ⟨u', h1, h2⟩)
        · exact Or.inr h2
  have lp := Triple.loop_var (Q := Q) (base := base) (k := 196) (e := .var 195) (N := m)
    (b := neighborStep) (T := neighborStepCost d (scl K j) (capU d) capN)
    (P := fun σ => G σ ∧ CutList 50 0 cP f0 P0 σ) (I := I)
    (fun σ h => by rw [Term.val_var, h195 σ h.1, Int.toNat_natCast])
    (fun σ h => ⟨h.1, h.2.mono (by simp) fun e => ⟨fun h' => Or.inl h', fun h' => h'.elim id
      fun ⟨u', h1, _⟩ => absurd h1 (Nat.not_lt_zero _)⟩⟩)
    (fun u _ => h196.and (varStable_cutList (by decide))) step
  refine lp.mono (fun _ h => h) (fun _ h => h) ?_
  simp only [Term.toExpression_var, Expression.length]
  omega

end B0180.Ram
