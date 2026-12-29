module

public import B0190.Pictures.BoundaryPermutations

@[expose] public section

namespace B0190.Statements.Diagram.CutPermutations

noncomputable section

open scoped Classical
open CutStep B0062

variable {α I : Type*} {P : Presentation α} {G : α → Type*} {a : List α}
  {M D N : ℕ} {Δ : Diagram P G a a} {l : List (Fin Δ.cells)}
  {V : Type} {d : I → Fin (M + 1) → ℕ} [Fintype I] [Fintype V] [Nonempty V]
  {A : ∀ i, Δ.CellTable V d N i} (C : CutPermutations A D)
  (p : Site (P.sourceWord a Δ.rule) → Equiv.Perm V)
  (e : Configurations d (Fin a.length → V) D ≃ Fin D)
  (U : Site (P.sourceWord a Δ.rule) → Set V)
  (hd : ∀ S, IsCommonMultiple (Assignments Δ V S) (LevelFibre d) D)
  (ha : ∀ i, (A i).Preserves U)

omit [Nonempty V] in
theorem fixCount_reading :
    fixCount (C.reading p e l) = fixCount (orderProduct C.perm ∅ l *
      ((C.finish p e)⁻¹ * C.start e)) := by
  let σ := orderProduct C.perm ∅ l * ((C.finish p e)⁻¹ * C.start e)
  refine Eq.trans ?_ (fixCount_permCongr (C.start e) σ)
  apply congrArg fixCount
  apply Equiv.ext
  intro x
  rw [Equiv.permCongr_apply]
  simp [reading, σ, Equiv.Perm.mul_apply]

omit [Nonempty V] in
theorem boundary_separation
    (hs : ∀ x : Fin a.length → V, (∀ j, x j ∈ U (Δ.endEquiv j).val) →
      ¬ ∀ j, p (Δ.endEquiv j).val (x j) ∈ U (Δ.startEquiv j).val)
    (q : Fin D) (hq : C.rectangleAt U Finset.univ q) :
    ¬ C.rectangleAt U ∅ (((C.finish p e)⁻¹ * C.start e)⁻¹ q) := by
  intro ht
  let y := ((C.index Finset.univ).symm q).1.1
  let r := ((C.finish p e)⁻¹ * C.start e)⁻¹ q
  have he : C.start e r = C.finish p e q := by
    unfold r
    rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
    exact Equiv.apply_symm_apply _ _
  have hw : Δ.initialTuple V (((C.index ∅).symm r).1.1) = Δ.terminalTuple p y := by
    exact congrArg (fun z => z.1.1) (e.injective he)
  refine hs (fun j => y (Δ.endEquiv j)) (fun j => hq (Δ.endEquiv j)) ?_
  intro j
  change Δ.terminalTuple p y j ∈ _
  rw [← hw]
  exact ht (Δ.startEquiv j)

private theorem fraction_bound {m n v f : ℕ} (hn : m * n = D) (hp : 0 < n)
    (h : (f + m) * (M + 1) ≤ D * (M + 1) + v * D) (hv : 2 * v * n ≤ M + 1) :
    (f : ℝ) ≤ (1 - 1 / (2 * n : ℝ)) * D := by
  have ht : 2 * (v * D) ≤ m * (M + 1) := by
    rw [← hn]
    convert Nat.mul_le_mul_right m hv using 1 <;> ring
  have hk : 2 * f + m ≤ 2 * D := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < M + 1 from Nat.succ_pos M)
    rw [add_mul] at h
    rw [add_mul, mul_assoc, mul_assoc]
    omega
  have hw : f * (2 * n) + D ≤ D * (2 * n) := by
    have hh := Nat.mul_le_mul_right n hk
    rwa [add_mul, hn, mul_comm 2 f, mul_assoc, mul_comm 2 D, mul_assoc] at hh
  have hh : (f : ℝ) * (2 * n) + D ≤ D * (2 * n : ℝ) := by exact_mod_cast hw
  field_simp
  nlinarith

include hd ha in
theorem separation (hl : Δ.CellOrder ∅ l) (n : ℕ) (hp : 0 < n)
    (hn : (Finset.univ.filter fun x : Fin a.length → V =>
      ∀ j, x j ∈ U (Δ.startEquiv j).val).card * n = Fintype.card (Fin a.length → V))
    (hs : ∀ x : Fin a.length → V, (∀ j, x j ∈ U (Δ.endEquiv j).val) →
      ¬ ∀ j, p (Δ.endEquiv j).val (x j) ∈ U (Δ.startEquiv j).val)
    (hv : 2 * Δ.cells * n ≤ M + 1) :
    (fixCount (C.reading p e l) : ℝ) ≤ (1 - 1 / (2 * n : ℝ)) * D := by
  rw [C.fixCount_reading]
  exact fraction_bound (C.card_initial hd U n hn) hp
    (C.fixCount_bound U hd ha hl _ (C.boundary_separation p e U hs)) hv

end

end B0190.Statements.Diagram.CutPermutations
