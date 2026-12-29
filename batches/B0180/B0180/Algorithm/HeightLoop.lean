module

public import B0180.Algorithm.HeightLevel
import Mathlib.Tactic.GCongr

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base r : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {Λ : AddSubgroup (Fin d → ℤ)} {x : Fin n} {i R L : ℕ} {F : State → Prop}

theorem heightSearchCost_mono (d : ℕ) {a b : ℕ} (h : a ≤ b) :
    heightSearchCost d a ≤ heightSearchCost d b := by
  unfold heightSearchCost selectCost heightTestCost
  gcongr

theorem elimBound_mono_radius {a b : ℕ} (h : a ≤ b) (m : ℕ) :
    elimBound a m ≤ elimBound b m := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [elimBound, elimBound]
    gcongr

structure HeightOuter (s : Fin d → Equiv.Perm (Fin n)) (x : Fin n) (F : State → Prop) :
    Prop where
  base : ∀ σ, F σ → BaseFrame s σ
  center : ∀ σ, F σ → σ.arrays 1 50 = (x.1 : ℤ)
  vars : ∀ k, 51 ≤ k → k ≤ 99 → k ≠ 87 → k ≠ 88 → VarStable F k
  arrays : ∀ a, 9 ≤ a → a ≤ 17 → (a ≤ 11 ∨ 15 ≤ a) → ArrayStable F a

def HeightState (F : State → Prop) (Λ : AddSubgroup (Fin d → ℤ)) (L i : ℕ) (σ : State) : Prop :=
  (F σ ∧ Tables Λ L σ) ∧ HeightTables Λ i σ

def HeightIndex (F : State → Prop) (Λ : AddSubgroup (Fin d → ℤ)) (L i : ℕ) (σ : State) : Prop :=
  (F σ ∧ Tables Λ L σ) ∧ σ.arrays 1 80 = i

theorem heightIndex_var (hf : HeightOuter s x F) {k : ℕ} (h1 : 51 ≤ k) (h2 : k ≤ 99)
    (h3 : k ≠ 80) (h4 : k ≠ 87) (h5 : k ≠ 88) :
    VarStable (HeightIndex F Λ L i) k :=
  ((hf.vars k h1 h2 h4 h5).and (varStable_tables _ _ _)).and (varStable_var h3 _)

theorem heightIndex_array (hf : HeightOuter s x F) {a : ℕ} (h1 : 9 ≤ a) (h2 : a ≤ 17)
    (h3 : a ≤ 11 ∨ 15 ≤ a) : ArrayStable (HeightIndex F Λ L i) a :=
  ((hf.arrays a h1 h2 h3).and (arrayStable_tables _ _ (by omega) (by omega)
    (by omega))).and (arrayStable_var _ _ _)

theorem heightInput_of_outer (hf : HeightOuter s x F) (hi : i < L) :
    HeightInput s Λ x i (fun σ => HeightIndex F Λ L i σ ∧ HeightTables Λ i σ) := by
  refine ⟨fun σ h => hf.base σ h.1.1.1, fun σ h => hf.center σ h.1.1.1, fun _ h => h.1.2,
    fun σ h => ?_, fun k h1 h2 h3 h4 h5 => ?_, fun a h1 h2 => ?_⟩
  · have t := h.1.1.2
    exact ⟨fun m hm => t.1 m (by omega), fun m hm => t.2.1 m (by omega),
      fun m hm => t.2.2 m (by omega)⟩
  · exact (heightIndex_var hf h1 h2 h3 h4 h5).and (varStable_heights _ _ _)
  · exact (heightIndex_array hf h1 (by omega) (Or.inl h2)).and
      (arrayStable_heights (by omega) _ _)

def heightStep : Command := .seq heightLevel saveHeight

def heightsCommand : Command := .loop 80 (.var 80) heightStep

def heightStepCost (d R : ℕ) := 660 + d * 1300 + heightSearchCost d R

def heightsCost (d R : ℕ) := 50 + d * (47 + heightStepCost d R)

theorem triple_heightStep (hf : HeightOuter s x F) (hb : Sizes d n Q base)
    (hi : i < L) (ho : Out Λ (Wc Λ i)) (hr : heightRadius Λ i ≤ R) (h4 : 4 ≤ Q)
    (hm : ∀ w ∈ box R, (w ∈ Λ ↔ orbitMap s x w = x))
    (hdQ : d * d + d < Q) (hR : 2 * R + 1 ≤ Q) (hN : (2 * R + 1) ^ d ≤ Q)
    (hB : 2 * (elimBound R d * elimBound R d) ≤ Q) :
    Triple Q base heightStep
      (fun σ => ∃ τ, HeightState F Λ L i τ ∧ σ = τ.write 1 80 i)
      (HeightState F Λ L (i + 1)) (heightStepCost d R) := by
  have hid := lt_d_of_out Λ ho
  have hb' : elimBound (heightRadius Λ i) i ≤ elimBound R d :=
    (elimBound_mono_radius hr i).trans (elimBound_mono R hid.le)
  have size : (2 * heightRadius Λ i + 1) ^ d ≤ Q :=
    (Nat.pow_le_pow_left (by omega : 2 * heightRadius Λ i + 1 ≤ 2 * R + 1) _).trans hN
  have level := triple_heightLevel (heightInput_of_outer hf hi) hb ho rfl h4
    (fun w hw => hm w (mem_box.2 ((mem_box.1 hw).trans hr))) hdQ (by omega) size
    (by have := Nat.mul_le_mul hb' hb'; omega)
  have save := triple_saveHeight (F := HeightIndex F Λ L i) (Λ := Λ)
    (by apply heightIndex_var hf <;> decide)
    (fun j h1 h2 => heightIndex_array hf (by omega) h2 (Or.inr h1))
    (fun σ h => val_inputDim (hf.base σ h.1.1).1 hb) (fun _ h => h.2) hid hdQ
  refine (level.seq save).mono (fun σ h => ?_) (fun σ h => ⟨h.1.1, h.2⟩) ?_
  · obtain ⟨τ, ⟨⟨h0, ht⟩, hh⟩, rfl⟩ := h
    exact ⟨⟨⟨hf.vars 80 (by decide) (by decide) (by decide) (by decide) τ _ h0,
      varStable_tables _ _ _ τ _ ht⟩, write_var_self _ _ _⟩, varStable_heights _ _ _ τ _ hh⟩
  · unfold heightStepCost
    have := heightSearchCost_mono d hr
    omega

theorem triple_heights (hf : HeightOuter s x F) (hb : Sizes d n Q base)
    (hx : DefectFree s x (aB d * r)) (h4 : 4 ≤ Q) (hdQ : d * d + d < Q)
    (hR : 2 * (kRho d * r) + 1 ≤ Q) (hN : (2 * (kRho d * r) + 1) ^ d ≤ Q)
    (hB : 2 * (elimBound (kRho d * r) d * elimBound (kRho d * r) d) ≤ Q) :
    let M := latC s x r
    let l := lev M (2 * r)
    Triple Q base heightsCommand (fun σ => (F σ ∧ Tables M l σ) ∧ σ.arrays 1 80 = l)
      (HeightState F M l l) (heightsCost d (kRho d * r)) := by
  intro M l
  have hl : l ≤ d := lev_le_d M _
  refine (Triple.loop (N := l) (I := HeightState F M l) (T := heightStepCost d (kRho d * r))
    (fun σ h => by rw [Term.val_var, h.2, Int.toNat_natCast])
    (fun σ h => ⟨h.1, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun m hm => triple_heightStep hf hb hm (out_of_lt_lev M hm).1
      (heightRadius_le (r := r) hm) h4 (mem_latC_box hx le_rfl) hdQ hR hN hB)).mono
    (fun _ h => h) (fun _ h => h) ?_
  simp only [heightsCost, Term.toExpression_var, Expression.length]
  exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ hl)

end B0180.Ram
