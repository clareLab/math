module

public import B0194.Rank.ParallelIncidence
public import B0194.Rank.GeneratedRank

@[expose] public noncomputable section

namespace B0194.triangularSubring

open Matrix

universe u

variable {S T : Type u} [Ring S] [Ring T] (f : S →+* T) 
  (p : SylvesterRank S) (q : SylvesterRank T)

open PP

variable (hc : ∀ m n (A : Mat S m n), q.rank (A.map f) = p.rank A)
  {ι κ : Type} [Fintype ι] [Fintype κ] (A C : Matrix ι κ T)

def parallelRows : Matrix (ι ⊕ ι) κ (triangularSubring f Bool) :=
  fromRows (A.map fun x => vertex f Bool x * arrow f Bool false)
    (C.map fun x => vertex f Bool x * arrow f Bool true)

theorem rank_parallelRows :
    let a := copyHom f Bool p q hc false
    let b := copyHom f Bool p q hc true
    (cornerRank f Bool p q).rankOf (fromRows (A.map a) (C.map b)) =
      (system f Bool p q).value (parallelRows f A C) := by
  intro a b
  let r : ι ⊕ ι → Bool := Sum.elim (fun _ => false) (fun _ => true)
  rw [cornerRank_eq, ← realization_rank f Bool p q (parallelRows f A C)]
  congr 1
  apply le_antisymm
  · apply rankOf_le_diagonal _ _ _ (fun i => backward f Bool p q hc (r i)) (fun _ => 1)
    rintro (i | i) j <;>
      simp only [parallelRows, fromRows_apply_inl, fromRows_apply_inr, Matrix.map_apply,
        mul_one, map_mul, ← mul_assoc] <;> rfl
  · apply rankOf_le_diagonal _ _ _ (fun i => forward f Bool p q (r i)) (fun _ => 1)
    rintro (i | i) j <;>
      simp only [parallelRows, fromRows_apply_inl, fromRows_apply_inr, Matrix.map_apply,
        mul_one, map_mul, r, a, b, Sum.elim_inl, Sum.elim_inr, forward_copy] <;> rfl

variable (d : (system f Bool p q).Bound (parallelRows f A C))

def inputFormula : Formula S κ := d.input ()

def outputFormula : Formula T (ι ⊕ ι) := d.output ()

theorem output_left (M : TestModule T) (x : Tuple M κ)
    (hx : inputFormula f p q A C d (scalars f M) x) :
    sectionLeft (outputFormula f p q A C d) M (act A x) := by
  have hh : outputFormula f p q A C d M
      (act ((parallelRows f A C).map (entry f Bool false)) x) := d.maps false M x hx
  unfold sectionLeft
  convert hh using 1
  funext j
  cases j <;> simp [parallelRows, act, entry_mul]

theorem output_right (M : TestModule T) (x : Tuple M κ)
    (hx : inputFormula f p q A C d (scalars f M) x) :
    projectRight (outputFormula f p q A C d) M (act C x) := by
  have hh : outputFormula f p q A C d M
      (act ((parallelRows f A C).map (entry f Bool true)) x) := d.maps true M x hx
  refine ⟨0, ?_⟩
  convert hh using 1
  funext j
  cases j <;> simp [parallelRows, act, entry_mul]

variable {U : Type u} [Ring U] (s : SylvesterRank U) (a b : T →+* U)
  (ha : ∀ m n (X : Mat T m n), s.rank (X.map a) = q.rank X)
  (hb : ∀ m n (X : Mat T m n), s.rank (X.map b) = q.rank X)
  (he : a.comp f = b.comp f)

include hc ha hb he in
theorem compatible_le_parallel :
    s.rankOf (fromRows (A.map a) (C.map b)) ≤ (system f Bool p q).value (parallelRows f A C) := by
  apply TriangularSystem.le_value
  intro d
  let P := inputFormula f p q A C d
  let Q := outputFormula f p q A C d
  have hp : Definable P := d.input_pp ()
  have hq : Definable Q := d.output_pp ()
  obtain ⟨hl, hr, hq'⟩ := split_right q hq
  have hs : ∀ m n (X : Mat S m n), s.rank (X.map (a.comp f)) = p.rank X :=
    fun m n X => (ha m n (X.map f)).trans (hc m n X)
  obtain ⟨hp', h1⟩ := length_scalars _ p s hs hp
  obtain ⟨hl', h2⟩ := length_scalars a q s ha hl
  obtain ⟨hr', h3⟩ := length_scalars b q s hb hr
  have hcost : d.cost = Fintype.card κ - length p P + length q Q := by
    change (∑ _ : Unit, ((Fintype.card κ : ℝ) - length p P)) + (∑ _ : Unit, length q Q) = _
    simp
  rw [hcost, hq', ← h1, ← h2, ← h3, ← length_product s hl' hr']
  apply rankOf_le_of_maps _ _ hp' (hl'.product hr')
  intro M x hx
  constructor
  · exact output_left f p q A C d (scalars a M) x hx
  · change P (scalars (a.comp f) M) x at hx
    rw [he] at hx
    exact output_right f p q A C d (scalars b M) x hx

end B0194.triangularSubring
