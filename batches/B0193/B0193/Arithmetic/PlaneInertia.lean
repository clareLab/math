module

public import B0193.Arithmetic.SubgroupProjections
public import B0193.Arithmetic.RectangularValuations
public import B0193.Arithmetic.LatticeRamification
public import B0193.Arithmetic.FiniteRamification
public import B0193.Arithmetic.ContractionConjugacy

public section

open NumberField
open scoped Pointwise

namespace B0193

private theorem conjugate_map {G D : Type} [Group G] [CommGroup D] (f : G →* D)
    (g x : G) : f (MulAut.conj g x) = f x := by
  change f (g * x * g⁻¹) = f x
  rw [map_mul, map_mul, map_inv, mul_comm (f g), mul_inv_cancel_right]

theorem plane_inertia : Statements.PlaneInertia := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ G
  let : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let A := integralClosure ℤ Ω
  let V := {v : Ideal (𝓞 K) | ∃ P : Ideal A, P.IsMaximal ∧ (p : A) ∈ P ∧
    P.comap (integerEmbedding K Ω) = v ∧ (P.inertia G).map π ≠ ⊥}
  have hv : V.Finite := by
    refine (finite_contractions K (p : A) (Nat.cast_ne_zero.mpr hp.out.ne_zero)).subset ?_
    rintro v ⟨P, _, h, e, _⟩
    exact ⟨P, e, h⟩
  let : Fintype V := hv.fintype
  choose P hm _ he hn using fun i : V => i.property
  let I := fun i => (P i).inertia G
  have hi (i : V) : ∃ x ∈ I i, π x ≠ 1 := by
    by_contra! h
    apply hn i
    apply bot_unique
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  obtain ⟨S, hs, hd, hb⟩ := subgroup_projections p d G V π I hi
  refine ⟨S, hs, hd, ?_⟩
  intro b v U W hu hw
  let q := planeCoordinates π b
  obtain ⟨cq, sq, _⟩ := plane_coordinates p d G π cπ sπ b
  choose x hx ha hxy using hb b hu hw
  have hx' (i : V) : q (x i) ∈ (I i).map q := ⟨x i, hx i, rfl⟩
  have local_bound (i : V) : ∃ l : ℕ, ∀ m > l,
      (∀ g ∈ I i, (q g).1.toAdd = 0 → π g = 1) ∨
      (1, Multiplicative.ofAdd ((p : ZMod (p ^ m)) ^ (m - 1))) ∈
        (I i).map ((planeReduction p m).comp q) := by
    rcases hxy i with h | ⟨y, hy, hdet⟩
    · exact ⟨0, fun _ _ => Or.inl h⟩
    let : (P i).IsMaximal := hm i
    let C := Multiplicative (PadicInt p)
    let : T2Space C := inferInstanceAs (T2Space (PadicInt p))
    have hc : IsClosed ((I i).map q : Set (PadicPlane p)) :=
      ((absolute_inertia K Ω (P i)).1.isCompact.image cq).isClosed
    have h := (plane_valuations p _ hc _ (hx' i) (ha i)).2 (q y) ⟨y, hy, rfl⟩ hdet
    refine ⟨(planeDet (q (x i)) (q y)).valuation, fun m hl => Or.inr ?_⟩
    rw [← Subgroup.map_map]
    exact ((reduction_index p ((I i).map q) m).2 _ h).2 hl
  choose l hl using local_bound
  let a := fun i => (q (x i)).1.toAdd.valuation
  refine ⟨Finset.univ.sup a, Finset.univ.sup l, ?_⟩
  intro m n hmn D f Q hQ hne
  let : Q.IsMaximal := hQ
  have hpQ : (p : A) ∈ Q := by
    by_contra h
    exact hne (lattice_ramification p (d + 2) K Ω π cπ Q h)
  let i : V := ⟨_, Q, hQ, hpQ, rfl, hne⟩
  let : (P i).IsMaximal := hm i
  obtain ⟨g, _, hg⟩ := (contraction_conjugacy K Ω (P i) Q).mp (he i)
  have incl : (I i).map f ≤ (Q.inertia G).map f := by
    rw [hg]
    rintro _ ⟨u, h, rfl⟩
    exact ⟨_, ⟨u, h, rfl⟩, conjugate_map f g u⟩
  constructor
  · have h : m + a i ≤ n :=
      (Nat.add_le_add_left (Finset.le_sup (f := a) (Finset.mem_univ i)) m).trans hmn
    exact (rectangular_valuations p K Ω q cq sq (P i) (q (x i)) (hx' i)
      (ha i) m n h).1.trans incl
  · intro hm'
    rcases hl i m ((Finset.le_sup (f := l) (Finset.mem_univ i)).trans_lt hm') with h | h
    · left
      apply bot_unique
      rw [hg]
      rintro _ ⟨w, ⟨⟨u, hu', rfl⟩, hk⟩, rfl⟩
      have hf : f (MulAut.conj g u) = 1 := hk
      rw [conjugate_map] at hf
      change π (MulAut.conj g u) = 1
      rw [conjugate_map]
      exact h u hu' (congrArg (fun z : Multiplicative (PadicInt p) × D => z.1.toAdd) hf)
    · exact Or.inr (incl h)

end B0193
