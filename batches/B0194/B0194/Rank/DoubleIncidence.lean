module

public import B0194.Rank.FormulaImage
public import B0194.Rank.ParallelIncidence

@[expose] public noncomputable section

namespace B0194.triangularSubring

open Matrix

universe u

variable {S T : Type u} [Ring S] [Ring T] (f : S →+* T) 
  (p : SylvesterRank S) (q : SylvesterRank T)

open PP

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  (A : Matrix ι κ T) (B : Matrix ι μ T)

def doubleIncidence := incidence f Bool (Sum.elim (fun _ => false) (fun _ => true))
  (fromRows A A) (fromBlocks B 0 0 B)

omit [Fintype ι] [Fintype κ] [Fintype μ] in
theorem double_vertex :
    (doubleIncidence f A B).map (second f Bool) =
      fromCols (0 : Matrix (ι ⊕ ι) κ T) (fromBlocks B 0 0 B) := by
  ext (i | i) (j | j) <;> simp [doubleIncidence, incidence]

omit [Fintype ι] [Fintype κ] [Fintype μ] in
theorem double_left :
    (doubleIncidence f A B).map (entry f Bool false) =
      fromCols (fromRows A 0) (0 : Matrix (ι ⊕ ι) (μ ⊕ μ) T) := by
  ext (i | i) (j | j) <;> simp [doubleIncidence, incidence, entry_mul]

omit [Fintype ι] [Fintype κ] [Fintype μ] in
theorem double_right :
    (doubleIncidence f A B).map (entry f Bool true) =
      fromCols (fromRows 0 A) (0 : Matrix (ι ⊕ ι) (μ ⊕ μ) T) := by
  ext (i | i) (j | j) <;> simp [doubleIncidence, incidence, entry_mul]

variable (b : (system f Bool p q).Bound (doubleIncidence f A B))

def sharedInput : Formula S κ := proj (b.input ())

def vertexOutput : Formula T (ι ⊕ ι) := b.output ()

theorem double_range (M : TestModule T) (x y : Tuple M μ) :
    vertexOutput f p q A B b M (Sum.elim (act B x) (act B y)) := by
  have h : vertexOutput f p q A B b M (act ((doubleIncidence f A B).map (second f Bool))
      (Sum.elim (0 : Tuple M κ) (Sum.elim x y))) := b.range () M _
  rw [double_vertex, cols_act, zero_act, zero_add] at h
  convert h using 1
  funext i
  cases i <;> simp [act, Fintype.sum_sum_type]

theorem double_maps (M : TestModule T) (x : Tuple M κ)
    (hx : sharedInput f p q A B b (scalars f M) x) :
    vertexOutput f p q A B b M (Sum.elim (act A x) 0) ∧
      vertexOutput f p q A B b M (Sum.elim 0 (act A x)) := by
  obtain ⟨y, hy⟩ := hx
  have h (i : Bool) : vertexOutput f p q A B b M
      (act ((doubleIncidence f A B).map (entry f Bool i)) (Sum.elim x y)) :=
    b.maps i M _ hy
  constructor
  · have hl := h false
    rw [double_left, cols_act, zero_act, add_zero] at hl
    convert hl using 1
    funext j
    cases j <;> simp [act]
    rfl
  · have hr := h true
    rw [double_right, cols_act, zero_act, add_zero] at hr
    convert hr using 1
    funext j
    cases j <;> simp [act]
    rfl

theorem double_output {P : Formula T κ} (hp : Definable P)
    (he : P = fun M x => sharedInput f p q A B b (scalars f M) x) :
    2 * (length q P + q.rankOf B - length q (P ⊓ PP.system A B)) ≤
      length q (vertexOutput f p q A B b) := by
  subst P
  have hq : Definable (vertexOutput f p q A B b) := b.output_pp ()
  obtain ⟨hl, hr, h⟩ := split_right q hq
  rw [h, two_mul]
  apply add_le_add
  · apply length_output_le q A B hp hl
    · exact fun M x hx => (double_maps f p q A B b M x hx).1
    · intro M x
      have hh := double_range f p q A B b M x 0
      rw [act_zero] at hh
      exact hh
  · apply length_output_le q A B hp hr
    · exact fun M x hx => ⟨0, (double_maps f p q A B b M x hx).2⟩
    · intro M x
      exact ⟨_, double_range f p q A B b M 0 x⟩

theorem double_cost :
    b.cost = Fintype.card (κ ⊕ μ ⊕ μ) - length p (b.input ()) +
      length q (vertexOutput f p q A B b) := by
  unfold TriangularSystem.Bound.cost
  change (∑ _ : Unit, ((Fintype.card (κ ⊕ μ ⊕ μ) : ℝ) - length p (b.input ()))) +
    (∑ _ : Unit, length q (vertexOutput f p q A B b)) = _
  simp

end B0194.triangularSubring
