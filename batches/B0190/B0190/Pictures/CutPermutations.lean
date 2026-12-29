module

public import B0190.Pictures.CellTables
public import B0190.Pictures.FiniteTests
public import B0190.Pictures.OrderEstimate

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep B0062

variable {α I : Type*} {P : Presentation α} {G : α → Type*} {a b : List α}
  {M D N : ℕ} {Δ : Diagram P G a b} {i : Fin Δ.cells}
  {S T : Finset (Fin Δ.cells)} {V : Type} {d : I → Fin (M + 1) → ℕ}
  [Fintype I] [Fintype V] [Nonempty V]

structure CutPermutations (A : ∀ i, Δ.CellTable V d N i) (D : ℕ) where
  index : ∀ S, Configurations d (Assignments Δ V S) D ≃ Fin D
  perm : Finset (Fin Δ.cells) → Fin Δ.cells → Equiv.Perm (Fin D)
  action : ∀ {S i T} (h : Δ.CutStep S i T),
    ∃ F : Configurations d (Assignments Δ V S) D ≃ Configurations d (Assignments Δ V T) D,
      h.Realizes (A i).factor (A i).input (A i).output (A i).source (A i).target F ∧
        ∀ p, (perm S i)⁻¹ (index S p) = index T (F p)

namespace CutPermutations

variable (A : ∀ i, Δ.CellTable V d N i)
  (hd : ∀ S, IsCommonMultiple (Assignments Δ V S) (LevelFibre d) D)

include hd in
theorem exists_permutations :
    Nonempty (CutPermutations A D) := by
  let e (S) := Fintype.equivFinOfCardEq (card_configurations d (Assignments Δ V S) (hd S))
  have aux (S : Finset (Fin Δ.cells)) (i : Fin Δ.cells) :
      ∃ σ : Equiv.Perm (Fin D), ∀ T (h : Δ.CutStep S i T),
        ∃ F : Configurations d (Assignments Δ V S) D ≃ Configurations d (Assignments Δ V T) D,
          h.Realizes (A i).factor (A i).input (A i).output (A i).source (A i).target F ∧
            ∀ p, σ⁻¹ (e S p) = e T (F p) := by
    by_cases h : Δ.CutStep S i (insert i S)
    · obtain ⟨F, hf⟩ := (A i).exists_equiv h (hd _) (hd _)
      refine ⟨((e S).symm.trans (F.trans (e (insert i S)))).symm, ?_⟩
      intro T ht
      obtain rfl := ht.eq
      exact ⟨F, hf, fun p => by simp [Equiv.Perm.inv_def]⟩
    · exact ⟨1, fun T ht => (h ⟨ht.cut, ht.ready, rfl⟩).elim⟩
  choose σ hσ using aux
  exact ⟨e, σ, fun {S i T} h => hσ S i T h⟩

private theorem hammingDist_eq_card {X Y : Type*} [Fintype X] (e : X ≃ Fin D) (g : Y ≃ Fin D)
    (u v : X → Y) (σ τ : Equiv.Perm (Fin D))
    (hσ : ∀ x, σ⁻¹ (e x) = g (u x)) (hτ : ∀ x, τ⁻¹ (e x) = g (v x))
    [DecidablePred fun x => u x ≠ v x] :
    hammingDist (σ * τ⁻¹) 1 = (Finset.univ.filter fun x => u x ≠ v x).card := by
  rw [← hammingDist_mul_left σ⁻¹, inv_mul_cancel_left, mul_one]
  unfold hammingDist
  symm
  apply Finset.card_equiv e
  intro p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hσ, hτ]
  exact ⟨fun h he => h (g.injective he.symm), fun h he => h (congrArg g he.symm)⟩

variable {A} (B : CutPermutations A D) [NeZero N]
  (hne : ∀ i j t t', t ≠ t' → (A i).factor t ≠ (A j).factor t')

include hd hne in
theorem interchange (hs : Δ.IsCut S) {j : Fin Δ.cells} (hi : Δ.Ready S i) (hj : Δ.Ready S j)
    (hij : i ≠ j) :
    (hammingDist (B.perm S i * B.perm (insert i S) j *
      (B.perm S j * B.perm (insert j S) i)⁻¹) 1 : ℝ) ≤
      (1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D := by
  have a₁ : Δ.CutStep S i (insert i S) := ⟨hs, hi, rfl⟩
  have a₂ : Δ.CutStep S j (insert j S) := ⟨hs, hj, rfl⟩
  have b₁ : Δ.CutStep (insert j S) i (insert i (insert j S)) := a₂.independent hi hij
  have b₂ : Δ.CutStep (insert i S) j (insert i (insert j S)) :=
    ⟨a₁.next, hj.insert_of_ne hij.symm, Finset.insert_comm _ _ _⟩
  obtain ⟨F, hf, ef⟩ := B.action a₁
  obtain ⟨K, hk, ek⟩ := B.action a₂
  obtain ⟨J, hj', ej⟩ := B.action b₁
  obtain ⟨H, hh, eh⟩ := B.action b₂
  rw [hammingDist_eq_card (B.index S) (B.index (insert i (insert j S)))
    (fun p => H (F p)) (fun p => J (K p)) _ _
    (fun p => by rw [mul_inv_rev, Equiv.Perm.mul_apply, ef, eh])
    (fun p => by rw [mul_inv_rev, Equiv.Perm.mul_apply, ek, ej])]
  exact CutStep.interchange (hd S) hf hk hh hj' (hne i j) (A i).covers (A j).covers

include hd hne in
theorem order_estimate {l r : List (Fin Δ.cells)} (hs : Δ.IsCut S)
    (hl : Δ.CellOrder S l) (hr : Δ.CellOrder S r) :
    (hammingDist (orderProduct B.perm S l) (orderProduct B.perm S r) : ℝ) ≤
      ((r.length * (r.length - 1) / 2 : ℕ) : ℝ) *
        ((1 / (N : ℝ) + 2 / (M + 1 : ℝ)) * D) := by
  have hL : IsInvariantLength (fun σ : Equiv.Perm (Fin D) => (hammingDist σ 1 : ℝ)) :=
    isInvariantLength_hamming (MonoidHom.id _)
  rw [← hammingDist_mul_right (orderProduct B.perm S r)⁻¹, mul_inv_cancel]
  exact hl.estimate B.perm hr hs hL (by positivity)
    (fun _ ht _ _ hi hj hij => B.interchange hd hne ht hi hj hij)

end CutPermutations

end

end B0190.Statements.Diagram
