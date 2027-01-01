module

public import B0198.Moment.Means.PrefixCondition
public import B0198.Moment.Means.RowHomomorphism

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums Finset
open scoped ComplexConjugate

theorem prod_fin_succ_pi {M : Type} [CommMonoid M] {n : ℕ} (g : (Fin (n + 1) → Bool) → M) :
    ∏ ε, g ε = ∏ ε : Fin n → Bool, (g (Fin.cons true ε) * g (Fin.cons false ε)) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).prod_comp, Fintype.prod_prod_type,
    Fintype.prod_bool, Finset.prod_mul_distrib]
  rfl

theorem difference_eq_prod (l : List Axis) (f : Points l → ℂ) (hf : ∀ z, conj (f z) = f z)
    (x y : Points l) : difference l f x y = ∏ ε, f (vertex l ε x y) := by
  induction l with
  | nil =>
    change f x = ∏ ε : Fin 0 → Bool, f (vertex [] ε x y)
    rw [Fintype.prod_unique]
    rfl
  | cons i l ih =>
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    change difference l (fun z => f (join a z) * conj (f (join b z))) x y =
      ∏ ε : Fin (l.length + 1) → Bool, f (vertex (i :: l) ε (a, x) (b, y))
    rw [ih _ (fun z => by simp only [map_mul, hf]) x y, prod_fin_succ_pi]
    refine Finset.prod_congr rfl fun ε _ => ?_
    rw [vertex_cons, vertex_cons, hf]
    simp only [↓reduceIte, Bool.false_eq_true]
    exact mul_comm _ _

variable {D : Datum}

theorem conj_endpointSign (fr : CubeFrame D) (spec : Specification fr)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (x y : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier) :
    conj (endpointSign fr spec Zf x y a b) = endpointSign fr spec Zf x y a b := by
  unfold endpointSign
  split <;> simp

theorem conj_restrictedSign (fr : CubeFrame D) (spec : Specification fr)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (G : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → fr.axisB.carrier →
      Prop)
    (x y : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier) :
    conj (restrictedSign fr spec Zf G x y a b) = restrictedSign fr spec Zf G x y a b := by
  unfold restrictedSign
  split_ifs
  · exact conj_endpointSign fr spec Zf x y a b
  · simp

theorem derivative_restrictedSign (fr : CubeFrame D) (spec : Specification fr)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (G : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → fr.axisB.carrier →
      Prop)
    (y x z : Points fr.prefixAxes) (a : fr.axisA.carrier) (b : fr.axisB.carrier) :
    derivative fr.prefixAxes (fun x' a b => restrictedSign fr spec Zf G x' y a b) x z a b =
      ∏ ε, restrictedSign fr spec Zf G (vertex fr.prefixAxes ε x z) y a b :=
  difference_eq_prod _ _ (fun w => conj_restrictedSign fr spec Zf G w y a b) x z

theorem prod_restrictedSign_of_not (fr : CubeFrame D) (spec : Specification fr)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    {G : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → fr.axisB.carrier →
      Prop}
    {y x z : Points fr.prefixAxes} {a : fr.axisA.carrier} {b : fr.axisB.carrier}
    (h : ¬ ∀ ε, G (vertex fr.prefixAxes ε x z) y a b) :
    ∏ ε, restrictedSign fr spec Zf G (vertex fr.prefixAxes ε x z) y a b = 0 := by
  obtain ⟨ε, hε⟩ := not_forall.mp h
  refine Finset.prod_eq_zero (Finset.mem_univ ε) ?_
  unfold restrictedSign
  rw [ite_eq_right hε]

theorem prod_restrictedSign_of_all (fr : CubeFrame D) (spec : Specification fr)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    {G : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → fr.axisB.carrier →
      Prop}
    {y x z : Points fr.prefixAxes} {a : fr.axisA.carrier} {b : fr.axisB.carrier}
    (h : ∀ ε, G (vertex fr.prefixAxes ε x z) y a b) {B : PrimeIdeal D.F}
    (hb : padding D fr.k fr.X fr.recordB b = some B) :
    ∏ ε, restrictedSign fr spec Zf G (vertex fr.prefixAxes ε x z) y a b =
      (((rowSign fr (fun ε => Zf (vertex fr.prefixAxes ε x z) y a)
        (fr.halfResidue spec.column.2.2.2.2) (selPhi D.L B) : ℤˣ) : ℤ) : ℂ) := by
  rw [rowSign_eq_prod, Units.coe_prod, Int.cast_prod]
  refine Finset.prod_congr rfl fun ε _ => ?_
  rw [restrictedSign_of_mem fr spec Zf (h ε)]
  unfold endpointSign
  rw [hb]
  simp

end B0198.Moment.Means
