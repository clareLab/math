module

public import B0209.SquareTraceInequality
public import B0189.TracialRank.Basic

@[expose] public section

noncomputable section

namespace B0209

open B0189 B0189.Statements B0189.MagicSquare

def IsCloneGraph (G : Graph) (m : SquareOutcome → ℕ) : Prop :=
  ∃ e : Fin G.n ≃ (Σ s : SquareOutcome, Fin (m s)), ∀ i j,
    G.rel i j ↔ i = j ∨ ((e i).1 ≠ (e j).1 ∧ squareConfusable (e i).1 (e j).1)

theorem isCloneGraph_cloneGraph (m : SquareOutcome → ℕ) : IsCloneGraph (cloneGraph m) m := by
  refine ⟨(Fintype.equivFin (Σ s : SquareOutcome, Fin (m s))).symm, fun i j => ?_⟩
  let e := (Fintype.equivFin (Σ s : SquareOutcome, Fin (m s))).symm
  change (e i = e j ∨ ((e i).1 ≠ (e j).1 ∧ squareConfusable (e i).1 (e j).1)) ↔ _
  exact or_congr e.injective.eq_iff Iff.rfl

theorem context_ne_iff (s t : SquareOutcome) :
    (s.1 ≠ t.1 ∧ ¬ squareDisagreement s t ∧ ¬ squareDisagreement t s) ↔
      (s ≠ t ∧ squareConfusable s t) := by
  constructor
  · rintro ⟨h, u, v⟩
    exact ⟨fun e => h (congrArg Prod.fst e), Or.inr ⟨h, u, v⟩⟩
  · rintro ⟨h, e | k⟩
    · exact absurd e h
    · exact k

theorem isCloneGraph_of_isMagicSquareGraph {G : Graph} (h : IsMagicSquareGraph G) :
    IsCloneGraph G squareMultiplicity := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun i j => (he i j).trans (or_congr Iff.rfl (context_ne_iff _ _))⟩

theorem isStarProjection_finset_sum {A : Type} [CStarAlgebra A] {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → A) (hf : ∀ i ∈ s, IsStarProjection (f i))
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j = 0) : IsStarProjection (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact IsStarProjection.zero A
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => ho i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij)) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j hj => ho a (Finset.mem_insert_self a s) j
      (Finset.mem_insert_of_mem hj) (fun e => ha (e ▸ hj))

theorem tracial_lower_bound {G : Graph} {m : SquareOutcome → ℕ} (hG : IsCloneGraph G m)
    (g : SquareOutcome ≃ SquareOutcome)
    (hg : ∀ s t, squareConfusable (g s) (g t) ↔ squareConfusable s t) :
    ((∑ s with sixteenOutcome s, m (g s) : ℕ) : ℝ) / 4 ≤ complementTracialRank G := by
  obtain ⟨e, he⟩ := hG
  rw [complementTracialRank_eq]
  apply le_csInf (tracialValues_nonempty G)
  rintro c ⟨hc, B, inst, σ, P, hp, ho⟩
  let q : SquareOutcome → B := fun s => ∑ k : Fin (m s), P (e.symm ⟨s, k⟩)
  have hq : ∀ s, IsStarProjection (q s) := fun s =>
    isStarProjection_finset_sum _ _ (fun k _ => (hp _).1) (fun k _ l _ hkl => ho _ _ (by
      rw [he, e.apply_symm_apply, e.apply_symm_apply]
      rintro (h | ⟨h, -⟩)
      · exact hkl (by simpa using e.symm.injective h)
      · exact h rfl))
  have hqo : ∀ s t, ¬ squareConfusable s t → q s * q t = 0 := fun s t hst => by
    simp only [q, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ho _ _ ?_
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
    rintro (h | ⟨-, h⟩)
    · exact hst (Or.inl (congrArg Sigma.fst (e.symm.injective h)))
    · exact hst h
  have hpt : ∀ v, σ.toLinearMap (P v) = ((c⁻¹ : ℝ) : ℂ) := fun v => (hp v).2
  have htr : ∀ s, σ.toLinearMap (q s) = (((m s : ℝ) * c⁻¹ : ℝ) : ℂ) := fun s => by
    simp [q, map_sum, hpt]
  have h1 : ∀ s, q (g s) = star (q (g s)) * q (g s) ∧ ‖q (g s)‖ ≤ 1 := fun s =>
    ⟨by rw [(hq (g s)).isSelfAdjoint.star_eq, (hq (g s)).isIdempotentElem.eq],
      IsStarProjection.norm_le _ (hq (g s))⟩
  have key := squareTraceInequality B inst σ (fun s => q (g s))
    (fun s _ _ => ⟨q (g s), h1 s⟩) (fun s _ _ => hq (g s))
    (fun s t _ _ _ h => hqo (g s) (g t) (fun h' => h ((hg s t).mp h')))
  simp only [htr] at key
  rw [← Complex.ofReal_sum, Complex.ofReal_re, ← Finset.sum_mul, ← Nat.cast_sum,
    ← div_eq_mul_inv, div_le_iff₀ hc] at key
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  linarith

theorem cloneTraceBound (m : SquareOutcome → ℕ) (g : SquareOutcome ≃ SquareOutcome)
    (hg : ∀ s t, squareConfusable (g s) (g t) ↔ squareConfusable s t)
    (_ : 0 < ∑ s with sixteenOutcome s, m (g s)) :
    ((∑ s with sixteenOutcome s, m (g s) : ℕ) : ℝ) / 4 ≤ complementTracialRank (cloneGraph m) :=
  tracial_lower_bound (isCloneGraph_cloneGraph m) g hg

theorem sixteenOutcome_multiplicity :
    (∑ s with sixteenOutcome s, squareMultiplicity s) = 964 := by decide +kernel

theorem magic_tracial_lower {G : Graph} (h : IsMagicSquareGraph G) :
    241 ≤ complementTracialRank G := by
  have k := tracial_lower_bound (isCloneGraph_of_isMagicSquareGraph h) (Equiv.refl _)
    (fun _ _ => Iff.rfl)
  simp only [Equiv.refl_apply, sixteenOutcome_multiplicity] at k
  norm_num at k
  exact k

def seventeenMultiplicity (s : SquareOutcome) : ℕ :=
  if sixteenOutcome s then (if s = (3, false, false) then 2 else 1) else 0

theorem seventeenGraph_eq : seventeenGraph = cloneGraph seventeenMultiplicity := rfl

theorem seventeen_multiplicity_sum :
    (∑ s with sixteenOutcome s, seventeenMultiplicity s) = 17 := by decide +kernel

theorem seventeen_tracial_lower : 17 / 4 ≤ complementTracialRank seventeenGraph := by
  have k := tracial_lower_bound (isCloneGraph_cloneGraph seventeenMultiplicity) (Equiv.refl _)
    (fun _ _ => Iff.rfl)
  simp only [Equiv.refl_apply, seventeen_multiplicity_sum] at k
  rw [seventeenGraph_eq]
  exact_mod_cast k

theorem seventeenGraph_order : seventeenGraph.n = 17 := by
  change Fintype.card (Σ s : SquareOutcome, Fin (seventeenMultiplicity s)) = 17
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  decide +kernel

end B0209
