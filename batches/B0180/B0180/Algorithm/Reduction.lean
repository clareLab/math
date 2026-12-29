module

public import B0180.Algorithm.ReductionPoint

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d Q base B i offset : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)}
variable {z : Fin d → ℤ} {F : State → Prop}

def negativePivot : Term := .lt (.get 21 (.var 107)) 0

def reductionStep : Command :=
  .seq reductionLookup (.cond negativePivot .skip (copyCommand 21 22))

def reductionCommand : Command := .loop 105 (radix (.var 104)) reductionStep

def reductionCost (d B : ℕ) := 150 + (2 * (kX d 1 * B) + 1) * (550 + d * 1100)

theorem triple_reduction (hf : ReductionInput Λ i B offset z Q base F)
    (hb : ReductionBounds d B offset Q) (h : IsSection Λ i) (ho : Out Λ (Wc Λ i))
    (hc : cl Λ i ≤ B) (hz : nrm z ≤ B) :
    Triple Q base reductionCommand F (fun σ => F σ ∧ Slot d 22 (redS Λ (i + 1) z) σ)
      (reductionCost d B) := by
  obtain ⟨j, hj, he, hp, hn⟩ := h.reduction_scan ho hc hz
  let L := reductionLimit Λ i B
  let N := 2 * L + 1
  let y := redS Λ (i + 1) z
  let I := fun m σ => F σ ∧ (N ≤ j + m → Slot d 22 y σ)
  have hj' : j < N := hj
  have step : ∀ m < N, Triple Q base reductionStep
      (fun σ => ∃ τ, I m τ ∧ σ = τ.write 1 105 m) (I (m + 1)) (500 + d * 1100) := by
    intro m hm
    let a := 2 * L - m
    let w := redS Λ i (reductionPoint Λ i B z a)
    let p := pv (cv Λ) i
    have load : Triple Q base reductionLookup
        (fun σ => ∃ τ, I m τ ∧ σ = τ.write 1 105 m)
        (fun σ => I m σ ∧ Slot d 21 w σ) (300 + d * 1000) := by
      rintro _ ⟨τ, ⟨hf', hi⟩, rfl⟩
      obtain ⟨⟨hf'', hs⟩, hc'⟩ := triple_reductionLookup hf hb ho hz hm (τ.write 1 105 m)
        ⟨hf.v105 τ _ hf', write_var_self _ _ _⟩
      refine ⟨⟨⟨hf'', fun hle t => ?_⟩, hs⟩, hc'⟩
      rw [Command.exec_array_eq reductionLookup 22 (by decide)]
      exact varStable_slot 22 y 105 τ _ (hi hle) t
    have test : ∀ σ, I m σ ∧ Slot d 21 w σ →
        (negativePivot.val Q base σ ≠ 0 ↔ w p < 0) := by
      intro σ hs
      have ep : (Term.var 107).val Q base σ = (p.1 : ℤ) := hf.pivot σ hs.1.1
      unfold negativePivot
      rw [Term.val_lt, Term.val_get_nat 21 ep (p.2.trans hb.dim), hs.2 p, Term.val_ofNat,
        Nat.cast_zero]
      exact (isFlag_ite _).ne_zero_iff
    have hskip : Triple Q base .skip
        (fun σ => (I m σ ∧ Slot d 21 w σ) ∧ negativePivot.val Q base σ ≠ 0)
        (I (m + 1)) 0 := by
      intro σ hs
      have hneg := (test σ hs.1).1 hs.2
      refine ⟨⟨hs.1.1.1, fun hle => hs.1.1.2 ?_⟩, le_rfl⟩
      by_contra hf'
      have e : a = j := by unfold a; unfold N at *; omega
      exact (not_lt.2 hp) (by rwa [← e])
    have hcopy : Triple Q base (copyCommand 21 22)
        (fun σ => (I m σ ∧ Slot d 21 w σ) ∧ negativePivot.val Q base σ = 0)
        (I (m + 1)) (50 + d * 100) := by
      intro σ hs
      have hpos : ¬ w p < 0 := fun hh => (test σ hs.1).2 hh hs.2
      have hja : j ≤ a := le_of_not_gt fun hlt => hpos (hn a hlt)
      obtain ⟨⟨hf', hw⟩, hc'⟩ := triple_copy (a := 21) (b := 22) (w := w)
        (hf.v70.and (varStable_slot 21 w 70)) (hf.a22.and (arrayStable_slot (by decide) w))
        (fun τ hτ => hf.dim τ hτ.1) (fun _ hτ => hτ.2) hb.dim σ ⟨hs.1.1.1, hs.1.2⟩
      refine ⟨⟨hf'.1, fun hle => ?_⟩, hc'⟩
      have e : a = j := by unfold a at *; unfold N at *; omega
      have hwy : w = y := by unfold w; rw [e]; exact he
      rw [← hwy]
      exact hw
    exact (load.seq (Triple.cond hskip hcopy)).mono (fun _ h => h) (fun _ h => h) (by
      simp only [negativePivot, Term.toExpression_lt, Term.toExpression_get,
        Term.toExpression_var, Term.toExpression_ofNat, Expression.length, length_systemCell]
      omega)
  have bound : 2 * L + 1 ≤ Q :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (reductionLimit_le_radius Λ i B)) 1).trans
      hb.radius
  have loop := Triple.loop (N := N) (I := I) (P := F) (e := radix (.var 104)) (k := 105)
    (fun σ hσ => by rw [val_radix (Term.val_var_nat (hf.limit σ hσ)) bound, Int.toNat_natCast])
    (fun σ hσ => ⟨hσ, fun hle => absurd hle (by omega)⟩) step
  refine loop.mono (fun _ h => h) (fun _ h => ⟨h.1, h.2 (by omega)⟩) ?_
  unfold reductionCost
  refine Nat.add_le_add ?_ (Nat.mul_le_mul ?_ (by omega))
  · simp [radix, Expression.length]
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (reductionLimit_le Λ i B)) _

end B0180.Ram
