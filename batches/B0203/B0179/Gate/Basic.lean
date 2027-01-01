module

public import B0179.Statements.Main

@[expose] public noncomputable section

namespace B0179

open B0177

namespace RankProfile

open B0177.RankProfile

variable {N : ℕ}

def indicator (S : Finset (Fin N)) : Form N := fun T => if T = S then 1 else 0

theorem evaluate_indicator (S : Finset (Fin N)) (h : Profile N) :
    evaluate (indicator S) h = h S := by
  simp [evaluate, indicator, ite_mul]

theorem evaluate_add (a b : Form N) (h : Profile N) :
    evaluate (a + b) h = evaluate a h + evaluate b h := by
  simp only [evaluate, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem evaluate_sub (a b : Form N) (h : Profile N) :
    evaluate (a - b) h = evaluate a h - evaluate b h := by
  simp only [evaluate, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem evaluate_sum {ι : Type*} (s : Finset ι) (a : ι → Form N) (h : Profile N) :
    evaluate (∑ i ∈ s, a i) h = ∑ i ∈ s, evaluate (a i) h := by
  simp only [evaluate, Finset.sum_apply, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

def conditional (S T : Finset (Fin N)) : Form N := indicator (S ∪ T) - indicator T

def mutualInfo (S T : Finset (Fin N)) : Form N := indicator S + indicator T - indicator (S ∪ T)

def complement (X Z E : Finset (Fin N)) : Form N :=
  conditional X Z + mutualInfo X E + conditional Z (X ∪ E)

theorem evaluate_conditional (S T : Finset (Fin N)) (h : Profile N) :
    evaluate (conditional S T) h = h (S ∪ T) - h T := by
  rw [conditional, evaluate_sub, evaluate_indicator, evaluate_indicator]

theorem evaluate_mutualInfo (S T : Finset (Fin N)) (h : Profile N) :
    evaluate (mutualInfo S T) h = h S + h T - h (S ∪ T) := by
  rw [mutualInfo, evaluate_sub, evaluate_add, evaluate_indicator, evaluate_indicator,
    evaluate_indicator]

theorem evaluate_complement (X Z E : Finset (Fin N)) (h : Profile N) :
    evaluate (complement X Z E) h =
      (h (X ∪ Z) - h Z) + (h X + h E - h (X ∪ E)) + (h (Z ∪ (X ∪ E)) - h (X ∪ E)) := by
  rw [complement, evaluate_add, evaluate_add, evaluate_conditional, evaluate_mutualInfo,
    evaluate_conditional]

variable {h : Profile N}

theorem IsPolymatroid.nonneg (hp : IsPolymatroid h) (S : Finset (Fin N)) : 0 ≤ h S := by
  have := hp.2.1 ∅ S (Finset.empty_subset S)
  rwa [hp.1] at this

theorem IsPolymatroid.conditional_nonneg (hp : IsPolymatroid h) (S T : Finset (Fin N)) :
    0 ≤ evaluate (conditional S T) h := by
  rw [evaluate_conditional, sub_nonneg]
  exact hp.2.1 _ _ Finset.subset_union_right

theorem IsPolymatroid.mutualInfo_nonneg (hp : IsPolymatroid h) (S T : Finset (Fin N)) :
    0 ≤ evaluate (mutualInfo S T) h := by
  rw [evaluate_mutualInfo]
  linarith [hp.2.2 S T, IsPolymatroid.nonneg hp (S ∩ T)]

theorem IsPolymatroid.complement_nonneg (hp : IsPolymatroid h) (X Z E : Finset (Fin N)) :
    0 ≤ evaluate (complement X Z E) h := by
  rw [complement, evaluate_add, evaluate_add]
  linarith [IsPolymatroid.conditional_nonneg hp X Z, IsPolymatroid.mutualInfo_nonneg hp X E,
    IsPolymatroid.conditional_nonneg hp Z (X ∪ E)]

theorem evaluate_sum_nonneg {ι : Type*} (s : Finset ι)
    (a : ι → Form N) (ha : ∀ i ∈ s, 0 ≤ evaluate (a i) h) : 0 ≤ evaluate (∑ i ∈ s, a i) h := by
  rw [evaluate_sum]
  exact Finset.sum_nonneg ha

end RankProfile

structure Circuit where
  names : ℕ
  one : Fin names
  mulGates : ℕ
  mulGate : Fin mulGates → Fin names × Fin names × Fin names
  addGates : ℕ
  addGate : Fin addGates → Fin names × Fin names × Fin names

namespace Circuit

open RankProfile

variable (C : Circuit)

abbrev Label := Fin 3 ⊕ (Fin 3 × Fin C.names) ⊕ Fin C.addGates

def size : ℕ := Fintype.card C.Label

def index : C.Label ≃ Fin C.size := Fintype.equivFin _

def labels (T : Finset C.Label) : Finset (Fin C.size) := T.map C.index.toEmbedding

def axis (i : Fin 3) : C.Label := Sum.inl i

def graph (p : Fin 3) (a : Fin C.names) : C.Label := Sum.inr (Sum.inl (p, a))

def adder (g : Fin C.addGates) : C.Label := Sum.inr (Sum.inr g)

def source (p : Fin 3) : Fin 3 := ![0, 1, 0] p

def target (p : Fin 3) : Fin 3 := ![1, 2, 2] p

def condForm (S T : Finset C.Label) : Form C.size := conditional (C.labels S) (C.labels T)

def mutualForm (S T : Finset C.Label) : Form C.size := mutualInfo (C.labels S) (C.labels T)

def complementForm (X Z E : Finset C.Label) : Form C.size :=
  complement (C.labels X) (C.labels Z) (C.labels E)

def axisDefect : Form C.size :=
  C.mutualForm {C.axis 0} {C.axis 1} + C.mutualForm {C.axis 0, C.axis 1} {C.axis 2} +
    C.condForm Finset.univ {C.axis 0, C.axis 1, C.axis 2}

def graphDefect (p : Fin 3) (a : Fin C.names) : Form C.size :=
  C.complementForm {C.graph p a} {C.axis (source p), C.axis (target p)} {C.axis (target p)}

def identityDefect (p : Fin 3) : Form C.size :=
  C.complementForm {C.graph p C.one} {C.axis (source p), C.axis (target p)}
    {C.axis (source p)}

def productDefect (a b c : Fin C.names) : Form C.size :=
  C.condForm {C.graph 2 c} {C.graph 0 a, C.graph 1 b}

def adderDefect (g : Fin C.addGates) : Form C.size :=
  C.complementForm {C.adder g} Finset.univ {C.axis 1, C.axis 2} +
    C.condForm {C.adder g} {C.graph 0 (C.addGate g).1, C.axis 2} +
    C.condForm {C.adder g} {C.graph 2 (C.addGate g).2.1, C.axis 1} +
    C.condForm {C.adder g} {C.graph 2 (C.addGate g).2.2, C.graph 1 C.one}

def defect : Form C.size :=
  C.axisDefect + ∑ a, ∑ p, C.graphDefect p a + ∑ p, C.identityDefect p +
    ∑ g, C.productDefect (C.mulGate g).1 (C.mulGate g).2.1 (C.mulGate g).2.2 +
    ∑ a, (C.productDefect a C.one a + C.productDefect C.one a a) + ∑ g, C.adderDefect g

def rankForm (a : Fin C.names) : Form C.size := C.condForm {C.graph 0 a} {C.axis 0}

variable {C} {h : Profile C.size}

theorem defect_nonneg (hp : IsPolymatroid h) : 0 ≤ evaluate C.defect h := by
  have hc : ∀ S T, 0 ≤ evaluate (C.condForm S T) h :=
    fun S T => IsPolymatroid.conditional_nonneg hp _ _
  have hm : ∀ S T, 0 ≤ evaluate (C.mutualForm S T) h :=
    fun S T => IsPolymatroid.mutualInfo_nonneg hp _ _
  have hk : ∀ X Z E, 0 ≤ evaluate (C.complementForm X Z E) h :=
    fun X Z E => IsPolymatroid.complement_nonneg hp _ _ _
  have hp' : ∀ a b c, 0 ≤ evaluate (C.productDefect a b c) h := fun _ _ _ => hc _ _
  simp only [defect, axisDefect, adderDefect, graphDefect, identityDefect, evaluate_add]
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_
  · exact add_nonneg (add_nonneg (hm _ _) (hm _ _)) (hc _ _)
  · exact evaluate_sum_nonneg _ _ fun a _ => evaluate_sum_nonneg _ _ fun p _ => hk _ _ _
  · exact evaluate_sum_nonneg _ _ fun p _ => hk _ _ _
  · exact evaluate_sum_nonneg _ _ fun g _ => hp' _ _ _
  · refine evaluate_sum_nonneg _ _ fun a _ => ?_
    rw [evaluate_add]
    exact add_nonneg (hp' _ _ _) (hp' _ _ _)
  · refine evaluate_sum_nonneg _ _ fun g _ => ?_
    simp only [evaluate_add]
    exact add_nonneg (add_nonneg (add_nonneg (hk _ _ _) (hc _ _)) (hc _ _)) (hc _ _)

theorem rankForm_nonneg (hp : IsPolymatroid h) (a : Fin C.names) :
    0 ≤ evaluate (C.rankForm a) h :=
  IsPolymatroid.conditional_nonneg hp _ _

end Circuit

end B0179
