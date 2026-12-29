module

public import B0184.Rigidity.Erasure

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

theorem erasure_clauses {ε : ℝ} (he : 0 < ε) (h1 : ε < 1) :
    (E (erasure ε) + T (erasure ε) = M (erasure ε) ↔ 1 / 2 ≤ ε) ∧
    (E (erasure ε) + Tinf (erasure ε) = M (erasure ε) ↔ 1 / 2 ≤ ε) ∧
    (ε < 1 / 2 → 0 < Tinf (erasure ε) ∧ erasureDeficitLimit ε < E (erasure ε)) := by
  have hP := isLaw_erasure he.le h1.le
  have hzero : 1 / 2 ≤ ε → T (erasure ε) = 0 := fun h =>
    (four_cycle_free_zero hP (erasure_noFourCycle ε)).1.mpr ((erasure_star_iff he h1).mpr h)
  have hti := Tinf_le_T (erasure ε)
  have ht0 := Tinf_nonneg (erasure ε)
  have hEM := E_le_M hP
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · by_contra hc
    have := erasure_strict he (lt_of_not_ge hc)
    linarith
  · rw [hzero h, add_zero]
    exact E_eq_M_of_T_zero hP (hzero h)
  · by_contra hc
    have := erasure_strict he (lt_of_not_ge hc)
    linarith
  · have h0 := hzero h
    rw [le_antisymm (h0 ▸ hti) ht0, add_zero]
    exact E_eq_M_of_T_zero hP h0
  · have := erasure_strict he h
    unfold erasureDeficitLimit deficitLimit
    constructor <;> linarith

section Components

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem componentLaw_pos (hP : IsLaw P) {j : Finset (A × B)} {z : A × B}
    (h : 0 < componentLaw P j z) : 0 < P z := by
  unfold componentLaw condLaw at h
  split_ifs at h with hz
  · by_contra hc
    have h0 : P z = 0 := le_antisymm (not_lt.mp hc) (hP.1 z)
    rw [h0, zero_div] at h
    exact lt_irrefl _ h
  · exact absurd h (lt_irrefl 0)

theorem noFourCycle_component (hP : IsLaw P) (hc : NoFourCycle P) (j : Finset (A × B)) :
    NoFourCycle (componentLaw P j) := fun x x' y y' hx hy ⟨h1, h2, h3, h4⟩ =>
  hc x x' y y' hx hy ⟨componentLaw_pos hP h1, componentLaw_pos hP h2, componentLaw_pos hP h3,
    componentLaw_pos hP h4⟩

theorem components_star (hP : IsLaw P) (hc : NoFourCycle P)
    (h : EachComponent P StarCriterion) : E P + Tinf P = M P :=
  (equality_of_zero_components hP fun j hj =>
    (four_cycle_free_zero (component_isLaw hP hj) (noFourCycle_component hP hc j)).1.mpr
      (h j hj)).2.1

end Components

section Cycle

variable {n : ℕ}

def cycleNext (hn : 3 ≤ n) (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩

theorem cycleNext_val (hn : 3 ≤ n) (i : Fin n) :
    (cycleNext hn i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  unfold cycleNext
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = n := by omega
    simp only [this, Nat.mod_self]

theorem cycleNext_ne (hn : 3 ≤ n) (i : Fin n) : cycleNext hn i ≠ i := by
  intro h
  have e := cycleNext_val hn i
  rw [h] at e
  split_ifs at e <;> omega

theorem cycleNext_two (hn : 3 ≤ n) (i : Fin n) : cycleNext hn (cycleNext hn i) ≠ i := by
  intro h
  have e1 := cycleNext_val hn i
  have e2 := cycleNext_val hn (cycleNext hn i)
  rw [h] at e2
  split_ifs at e1 e2 <;> omega

theorem cycleNext_injective (hn : 3 ≤ n) : Function.Injective (cycleNext hn) := by
  intro i j h
  have e1 := cycleNext_val hn i
  have e2 := cycleNext_val hn j
  rw [h] at e1
  apply Fin.ext
  split_ifs at e1 e2 <;> omega

theorem cycleNext_iterate (hn : 3 ≤ n) (k : ℕ) (hk : k < n) :
    (cycleNext hn)^[k] ⟨0, by omega⟩ = ⟨k, hk⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    apply Fin.ext
    rw [cycleNext_val]
    simp [hk]

variable {P : Table (Fin n) (Fin n)}

theorem cycle_facts (hn : 3 ≤ n)
    (hs : ∀ i j : Fin n, 0 < P (i, j) ↔ j = i ∨ j.val = (i.val + 1) % n) :
    ConnectedSupport P ∧ NoFourCycle P ∧ ¬ StarCriterion P := by
  have hs' : ∀ i j : Fin n, 0 < P (i, j) ↔ j = i ∨ j = cycleNext hn i := fun i j => by
    simp only [hs, cycleNext, Fin.ext_iff]
  have hdiag : ∀ i, 0 < P (i, i) := fun i => (hs' i i).mpr (Or.inl rfl)
  have hnext : ∀ i, 0 < P (i, cycleNext hn i) := fun i => (hs' i _).mpr (Or.inr rfl)
  have hstep : ∀ i, component P (i, i) = component P (cycleNext hn i, cycleNext hn i) := by
    intro i
    have a1 : Adjacent P (i, i) (i, cycleNext hn i) := ⟨hdiag i, hnext i, Or.inl rfl⟩
    have a2 : Adjacent P (i, cycleNext hn i) (cycleNext hn i, cycleNext hn i) :=
      ⟨hnext i, hdiag _, Or.inr rfl⟩
    exact component_eq ((Relation.ReflTransGen.single a1).tail a2)
  let i₀ : Fin n := ⟨0, by omega⟩
  have key : ∀ k, component P ((cycleNext hn)^[k] i₀, (cycleNext hn)^[k] i₀) =
      component P (i₀, i₀) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← hstep, ih]
  have hall : ∀ i : Fin n, component P (i, i) = component P (i₀, i₀) := by
    intro i
    have h := key i.val
    rwa [cycleNext_iterate hn i.val i.isLt] at h
  refine ⟨?_, ?_, ?_⟩
  · unfold ConnectedSupport components
    rw [card_eq_one]
    refine ⟨component P (i₀, i₀), ?_⟩
    ext j
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨a, b⟩, hz, rfl⟩
      rcases (hs' a b).mp hz with h | h
      · rw [h]
        exact hall a
      · rw [h, ← hall a]
        exact (component_eq (Relation.ReflTransGen.single
          ⟨hdiag a, hnext a, Or.inl rfl⟩)).symm
    · rintro rfl
      exact ⟨_, hdiag _, rfl⟩
  · intro x x' y y' hx hy ⟨h1, h2, h3, h4⟩
    have hc := cycleNext_two hn
    have hi := cycleNext_injective hn
    rcases (hs' x y).mp h1 with a1 | a1 <;> rcases (hs' x y').mp h2 with a2 | a2 <;>
      rcases (hs' x' y).mp h3 with a3 | a3 <;> rcases (hs' x' y').mp h4 with a4 | a4
    all_goals first
      | exact hy (a1.trans a2.symm)
      | exact hx (a1.symm.trans a3)
      | exact hx (a2.symm.trans a4)
      | exact hx (hi (a1.symm.trans a3))
      | exact hx (hi (a2.symm.trans a4))
      | exact hc x (by rw [show cycleNext hn x = x' from a2.symm.trans a4]
                       exact (a1.symm.trans a3).symm)
      | exact hc x (by rw [show cycleNext hn x = x' from a1.symm.trans a3]
                       exact (a2.symm.trans a4).symm)
  · rintro ⟨x₀, y₀, -, hcov, -⟩
    have h1 := hcov (cycleNext hn x₀, cycleNext hn x₀) (hdiag _)
    have h2 := hcov (cycleNext hn x₀, cycleNext hn (cycleNext hn x₀)) (hnext _)
    have hb := cycleNext_ne hn
    simp only at h1 h2
    rcases h1 with h1 | h1
    · exact hb _ h1
    rcases h2 with h2 | h2
    · exact hb _ h2
    · exact hb _ (h2.trans h1.symm)

theorem cycle_gap (hn : 3 ≤ n) (hP : IsLaw P)
    (hs : ∀ i j : Fin n, 0 < P (i, j) ↔ j = i ∨ j.val = (i.val + 1) % n) :
    UniformUncertaintyGap P := by
  obtain ⟨hc, hf, hstar⟩ := cycle_facts hn hs
  refine (uniform_gap_iff hP).mpr (connected_strict hP hc fun hT => hstar ?_)
  exact (four_cycle_free_zero hP hf).1.mp hT

end Cycle

end B0184
