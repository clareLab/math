module

public import B0193.Arithmetic.RectangularValuations
public import B0193.Arithmetic.PlaneCoordinates
public import B0193.Algebra.InertiaIntersectionRank

public section

open scoped Pointwise

namespace B0193

theorem lattice_image_zero {p d : ℕ} [Fact p.Prime] {G : Type} [Group G]
    {π : G →* Multiplicative (Fin d → PadicInt p)} {I : Subgroup G}
    (h : I.map π = ⊥) : Module.finrank (PadicInt p) (latticeImage π I) = 0 := by
  have he : latticeImage π I = ⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨g, hg, rfl⟩
    have hz : π g = 1 := h.le (show π g ∈ I.map π from ⟨g, hg, rfl⟩)
    exact congrArg Multiplicative.toAdd hz
  rw [he]
  simp

theorem plane_decomposition_index : Statements.PlaneDecompositionIndex := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ b P _ m n G I D q f H hr hi hd
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  obtain ⟨cq, sq, _⟩ := plane_coordinates p d G π cπ sπ b
  have cf : Continuous f := (plane_reduction p (m + 1)).1.comp cq
  let a := axisHom p D n (.ofAdd 1)
  obtain ⟨g, hg, eg⟩ := hi (show a ∈ (axisHom p D n).range from ⟨_, rfl⟩)
  have hg' : (q g).1.toAdd ≠ 0 := by
    change (f g).1.toAdd ≠ 0
    rw [eg]
    change (p : PadicInt p) ^ n * 1 ≠ 0
    rw [mul_one]
    exact pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hlast : (1, Multiplicative.ofAdd ((p : ZMod (p ^ (m + 1))) ^ m)) ∈ I.map f := by
    apply hd.resolve_left
    intro hz
    let δ := (MonoidHom.snd (Multiplicative (PadicInt p)) D).comp f
    have hδ : Continuous δ := continuous_snd.comp cf
    have hker (x : G) : x ∈ f.ker ↔ b.coord 0 (π x).toAdd = 0 ∧ δ x = 1 := by
      change f x = 1 ↔ (f x).1 = 1 ∧ (f x).2 = 1
      exact Prod.ext_iff
    have he := inertia_intersection_rank p (d + 2) G D π cπ (b.coord 0) δ hδ I f.ker
      (absolute_inertia K Ω P).1 hker ⟨g, hg, hg'⟩
    rw [lattice_image_zero hz] at he
    omega
  obtain ⟨t, ht, et⟩ := hlast
  have hz : (q t).1.toAdd = 0 := congrArg (fun z => z.1.toAdd) et
  have ht' : (q t).2.toAdd ≠ 0 := by
    intro h
    have he : PadicInt.toZModPow (m + 1) (q t).2.toAdd = (p : ZMod (p ^ (m + 1))) ^ m :=
      congrArg (fun z => z.2.toAdd) et
    rw [h, map_zero, ← Nat.cast_pow] at he
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp he.symm
    exact (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self m)).not_ge
      (Nat.le_of_dvd (pow_pos hp.out.pos m) hdvd)
  have det : planeDet (q g) (q t) ≠ 0 := by
    rw [planeDet, hz, zero_mul, sub_zero]
    exact mul_ne_zero hg' ht'
  let l := (planeDet (q g) (q t)).valuation
  obtain ⟨_, hpos, _, hdet⟩ := rectangular_valuations p K Ω q cq sq P
    (q g) ⟨g, hg, rfl⟩ hg' l (l + (q g).1.toAdd.valuation) le_rfl
  have h := (hdet (q t) ⟨t, P.inertia_le_stabilizer ht, rfl⟩ det).1 le_rfl
  refine ⟨h ▸ hpos, fun k => ?_⟩
  rw [← Subgroup.map_map]
  exact (reduction_index p (H.map q) k).1

end B0193
