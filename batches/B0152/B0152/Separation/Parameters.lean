module

public import B0152.Gluing.Greedy
public import B0152.Layer.Properties

@[expose] public section

namespace B0152

open B0073 B0073.Construction Finset

namespace Separation

noncomputable section

variable {P : Finset ℕ} (hprime : ∀ p ∈ P, p.Prime) (k : ℕ)

variable (P) in
def fieldSum : ℕ := ∑ p ∈ P, fieldOrder p k

variable (P) in
def maxDegree : ℕ := 3 * fieldSum P k + 2

variable (P) in
def slack : ℕ := 3 * maxDegree P k * (maxDegree P k * (2 * P.card + 3) + 1) ^ (k + 2)

variable (P) in
def sessionCount : ℕ := k * slack P k

def layerOf (i : {p // p ∈ P}) : Network :=
  @Layer.network i.1 k ⟨hprime _ i.2⟩

def copiesOf (i : {p // p ∈ P}) : ℕ :=
  (sessionCount P k + slack P k) / Fintype.card (layerOf hprime k i).S + 1

variable {k}

theorem card_layer_pos (hk : 2 ≤ k) (i : {p // p ∈ P}) :
    0 < Fintype.card (layerOf hprime k i).S := by
  have : Fact i.1.Prime := ⟨hprime _ i.2⟩
  exact card_demand_pos hk

theorem le_copies_mul (hk : 2 ≤ k) (i : {p // p ∈ P}) :
    sessionCount P k + slack P k ≤ copiesOf hprime k i * Fintype.card (layerOf hprime k i).S := by
  have hD := card_layer_pos hprime hk i
  have h1 := Nat.div_add_mod (sessionCount P k + slack P k) (Fintype.card (layerOf hprime k i).S)
  have h2 := Nat.mod_lt (sessionCount P k + slack P k) hD
  unfold copiesOf
  rw [add_mul, one_mul, mul_comm]
  linarith

theorem copies_mul_le (i : {p // p ∈ P}) :
    copiesOf hprime k i * Fintype.card (layerOf hprime k i).S ≤
      sessionCount P k + slack P k + Fintype.card (layerOf hprime k i).S := by
  unfold copiesOf
  rw [add_mul, one_mul]
  have := Nat.div_mul_le_self (sessionCount P k + slack P k) (Fintype.card (layerOf hprime k i).S)
  linarith

theorem copies_le (i : {p // p ∈ P}) : copiesOf hprime k i ≤ sessionCount P k + slack P k + 1 := by
  unfold copiesOf
  have := Nat.div_le_self (sessionCount P k + slack P k) (Fintype.card (layerOf hprime k i).S)
  omega

def baseDemandOf (hP : P.Nonempty) (hk : 2 ≤ k) (m : Fin (sessionCount P k)) :
    Fin (copiesOf hprime k ⟨P.min' hP, P.min'_mem hP⟩) ×
      (layerOf hprime k ⟨P.min' hP, P.min'_mem hP⟩).S :=
  (Fintype.equivFin _).symm (Fin.castLE (by
    rw [Fintype.card_prod, Fintype.card_fin]
    have := le_copies_mul hprime hk ⟨P.min' hP, P.min'_mem hP⟩
    linarith) m)

theorem baseDemandOf_injective (hP : P.Nonempty) (hk : 2 ≤ k) :
    Function.Injective (baseDemandOf hprime hP hk) := by
  intro m m' h
  unfold baseDemandOf at h
  exact Fin.castLE_injective _ ((Fintype.equivFin _).symm.injective h)

abbrev data (hP : P.Nonempty) (hk : 2 ≤ k) : GluingData where
  I := {p // p ∈ P}
  layer := layerOf hprime k
  hub i := haveI : Fact i.1.Prime := ⟨hprime _ i.2⟩
    Layer.hub i.1 k
  copies := copiesOf hprime k
  sessions := sessionCount P k
  base := ⟨P.min' hP, P.min'_mem hP⟩
  baseDemand := baseDemandOf hprime hP hk

def heightOf (hP : P.Nonempty) (hk : 2 ≤ k) (i : (data hprime hP hk).I) :
    ((data hprime hP hk).layer i).V → ℕ :=
  haveI : Fact i.1.Prime := ⟨hprime _ i.2⟩
  Layer.height i.1 k

theorem fieldOrder_le_fieldSum (p : ℕ) (hp : p ∈ P) : fieldOrder p k ≤ fieldSum P k :=
  single_le_sum (f := fun p => fieldOrder p k) (fun _ _ => Nat.zero_le _) hp

theorem admissible (hP : P.Nonempty) (hk : 2 ≤ k) :
    (data hprime hP hk).Admissible (heightOf hprime hP hk) (pathLength k) (k + 4)
      (maxDegree P k) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i a => ?_, fun i d => ?_, fun i d => ?_, fun i d => ?_,
    fun i v hv => ?_, le_two_mul_pathLength, by omega, baseDemandOf_injective hprime hP hk⟩
  all_goals have : Fact i.1.Prime := ⟨hprime _ i.2⟩
  · exact Layer.girth hk
  · exact Layer.height_hub
  · exact Layer.height_le a
  · exact Layer.height_src d
  · exact Layer.height_snk d
  · exact Layer.src_ne_snk d
  · refine (Layer.degree hk v hv).trans ?_
    have := fieldOrder_le_fieldSum (k := k) i.1 i.2
    unfold maxDegree
    omega

theorem card_I (hP : P.Nonempty) (hk : 2 ≤ k) : Fintype.card (data hprime hP hk).I = P.card := by
  show Fintype.card {p // p ∈ P} = P.card
  simp

theorem room (hP : P.Nonempty) (hk : 2 ≤ k) (i : (data hprime hP hk).I) :
    3 * maxDegree P k * (maxDegree P k * (2 * Fintype.card (data hprime hP hk).I + 3) + 1) ^
      (k + 4 - 2) + (data hprime hP hk).sessions ≤
      (data hprime hP hk).copies i * Fintype.card ((data hprime hP hk).layer i).S := by
  rw [card_I, show k + 4 - 2 = k + 2 by omega]
  have := le_copies_mul hprime hk i
  unfold slack at this
  show _ + sessionCount P k ≤ copiesOf hprime k i * Fintype.card (layerOf hprime k i).S
  linarith

theorem exists_assignment (hP : P.Nonempty) (hk : 2 ≤ k) :
    ∃ σ : (data hprime hP hk).Assignment,
      CycleBound GluingData.edgeEnds (GluingData.present (GluingData.finalStage σ)) (k + 4) ∧
        ∀ i, Function.Injective (σ i) :=
  (admissible hprime hP hk).exists_assignment fun i _ => room hprime hP hk i

end

end Separation

end B0152
