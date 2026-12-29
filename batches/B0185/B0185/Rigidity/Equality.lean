module

public import B0185.Rigidity.Disjoint

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real Classical

namespace Statements

def ZeroCost : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    (T P = 0 ↔ CompactIndependentCovering P) ∧ (T P = 0 ↔ LinearTests P) ∧
    (T P = 0 ↔ ArrayTests P) ∧ (T P = 0 ↔ SharpArrayTests P) ∧
    (T P = 0 ↔ ∀ δ : ℝ, 0 < δ → ∃ r : Extension P,
      mutualInfo r.μ r.C r.D = 0 ∧ r.costT < δ) ∧
    (∀ k : ℕ, 0 < k → ∀ u : ℝ, 0 ≤ u → ArrayPasses P k u →
      ∃ r : Extension P, mutualInfo r.μ r.C r.D = 0 ∧ r.cardC ≤ k ∧ r.cardD ≤ k ∧
        r.costT ≤ 2 * entropyModulus (cellCount P) (2 * √((cellCount P : ℝ) * u))) ∧
    ∀ τ : ℝ, 0 < τ → ∃ r : Extension P,
      r.cardC ≤ (1 + ⌈(cellCount P : ℝ) / τ⌉₊) ^ cellCount P ∧
      r.cardD ≤ (1 + ⌈(cellCount P : ℝ) / τ⌉₊) ^ cellCount P ∧
      r.costT ≤ T P + 6 * entropyModulus (cellCount P) τ

def EqualityCharacterization : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    (Tinf P = 0 ↔ T P = 0) ∧
    (E P + T P = M P ↔ E P + Tinf P = M P) ∧
    (E P + T P = M P ↔ EachComponent P (fun Q => T Q = 0)) ∧
    (E P + T P = M P ↔ EachComponent P CompactIndependentCovering) ∧
    (E P + T P = M P ↔ EachComponent P LinearTests) ∧
    (E P + T P = M P ↔ EachComponent P ArrayTests) ∧
    (E P + T P = M P ↔ EachComponent P SharpArrayTests) ∧
    (E P + T P = M P →
      T P = componentEntropy P ∧ Tinf P = componentEntropy P ∧ E P = M P - componentEntropy P) ∧
    (UniformUncertaintyGap P ↔ M P < E P + T P) ∧
    (ConnectedSupport P → (0 < E P ∧ E P < M P) ∨ DisjointRows P ∨ DisjointRows (transpose P) →
      UniformUncertaintyGap P)

end Statements

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem equality_iff_stabilized (hP : IsLaw P) :
    E P + T P = M P ↔ E P + Tinf P = M P :=
  ⟨fun h => (equality_stabilizes hP h).1,
    fun h => (equality_of_zero_components hP fun _ hj => component_rigidity hP h hj).1⟩

theorem equality_iff_components (hP : IsLaw P) :
    E P + T P = M P ↔ EachComponent P (fun Q => T Q = 0) :=
  ⟨fun h _ hj => component_rigidity hP ((equality_iff_stabilized hP).mp h) hj,
    fun h => (equality_of_zero_components hP h).1⟩

theorem equality_iff_each (hP : IsLaw P) {p : Table A B → Prop}
    (h : ∀ Q : Table A B, IsLaw Q → (T Q = 0 ↔ p Q)) :
    E P + T P = M P ↔ EachComponent P p :=
  (equality_iff_components hP).trans
    ⟨fun e j hj => (h _ (component_isLaw hP hj)).mp (e j hj),
      fun e j hj => (h _ (component_isLaw hP hj)).mpr (e j hj)⟩

theorem uniform_gap_iff_strict (hP : IsLaw P) :
    UniformUncertaintyGap P ↔ M P < E P + T P := by
  rw [uniform_gap_iff hP]
  constructor
  · intro h
    linarith [Tinf_le_T P]
  · intro h
    rcases (M_le_E_add_Tinf hP).lt_or_eq with h1 | h1
    · exact h1
    · exact absurd ((equality_iff_stabilized hP).mpr h1.symm) (ne_of_gt h)

theorem connected_uniform_gap (hP : IsLaw P) (hc : ConnectedSupport P)
    (h : (0 < E P ∧ E P < M P) ∨ DisjointRows P ∨ DisjointRows (transpose P)) :
    UniformUncertaintyGap P := by
  refine (uniform_gap_iff hP).mpr (connected_strict hP hc fun hT => ?_)
  rcases h with ⟨-, h⟩ | h | h
  · exact absurd (E_eq_M_of_T_zero hP hT) (ne_of_lt h)
  · exact disjointRows_T_ne_zero hP h hT
  · exact disjointRows_T_ne_zero (isLaw_transpose hP) h (by rw [T_transpose P hP]; exact hT)

theorem equality_characterization_of (hd : B0185.Statements.ZeroCost) :
    B0185.Statements.EqualityCharacterization := by
  intro A B _ _ P hP
  refine ⟨Tinf_eq_zero_iff hP, equality_iff_stabilized hP, equality_iff_components hP,
    equality_iff_each hP fun Q hQ => (hd Q hQ).1,
    equality_iff_each hP fun Q hQ => (hd Q hQ).2.1,
    equality_iff_each hP fun Q hQ => (hd Q hQ).2.2.1,
    equality_iff_each hP fun Q hQ => (hd Q hQ).2.2.2.1, fun h => ?_,
    uniform_gap_iff_strict hP, connected_uniform_gap hP⟩
  obtain ⟨-, -, h1, h2, h3⟩ := equality_of_zero_components hP ((equality_iff_components hP).mp h)
  exact ⟨h1, h2, h3⟩

end B0185
