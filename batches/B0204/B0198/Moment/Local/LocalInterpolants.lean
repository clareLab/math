module

public import B0198.Moment.Local.AffineInterpolant
public import B0198.Moment.Local.ResidueReduction
public import B0198.Moment.Conditions

public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment

variable {D : Datum}

theorem localAllowed_congr (d : LowDatum D) (k : ℕ) {a b : SquareClass D.F} (v : Place D.F)
    (h : ∀ g : decomposition D.L v, quadraticCharacter D.L a g.1 = quadraticCharacter D.L b g.1) :
    localAllowed d k a v = localAllowed d k b v := by
  have e : (quadraticCharacter D.L a).comp (decomposition D.L v).subtype =
      (quadraticCharacter D.L b).comp (decomposition D.L v).subtype := MonoidHom.ext h
  unfold localAllowed
  rw [e]

theorem allowed_unique (hcol : Main.LocalColumnLaws) (d : LowDatum D) {j : ℕ} (hj : 1 ≤ j)
    {a : SquareClass D.F} {p : PrimeIdeal D.F} (odd : (2 : 𝓞 D.F) ∉ p.asIdeal) (hS : p ∉ D.S)
    (hev : Even (ord p (Quotient.out a))) {x y : decomposition D.L (.inl p) → Residue D d.lattice j}
    (hx : x ∈ localAllowed d j a (.inl p)) (hy : y ∈ localAllowed d j a (.inl p))
    (φ : decomposition D.L (.inl p)) (hφ : φ.1 = selPhi D.L p) (e : x φ = y φ) : x = y := by
  have col := (hcol D d j hj a).2.2.2.1 p odd hS hev
  obtain ⟨u, cu, ccu, iu, hu, eu⟩ := col.1 x hx
  obtain ⟨w, cw, ccw, iw, hw, ew⟩ := col.1 y hy
  have hφmem : selPhi D.L p ∈ decomposition D.L (.inl p) := hφ ▸ φ.2
  have eφ : φ = ⟨selPhi D.L p, hφmem⟩ := Subtype.ext hφ
  have e1 : toResidue D d.lattice j ⟨w φ, hw φ⟩ = toResidue D d.lattice j ⟨u φ, hu φ⟩ := by
    rw [← eu φ, ← ew φ, e]
  have key := col.2 u w cu cw ccu ccw hu hw (fun g hg => ⟨iu g hg, iw g hg⟩) hφmem
    (by rw [← eφ]; exact (toResidue_eq_iff _ _).mp e1)
  funext g
  rw [eu g, ew g]
  apply (toResidue_eq_iff _ _).mpr
  have := neg_mem (key g)
  rwa [neg_sub] at this

theorem unramified_local_interpolant (hcol : Main.LocalColumnLaws) :
    UnramifiedLocalInterpolant := by
  intro D d j hj p odd hS N ι _ _ A hA hI a s hev heq c hc φ hφ T hT
  have hT' := lowDatum_stable d
  obtain ⟨C, lC, cC, Cφ, CI⟩ := exists_affine_interpolant p A hA hI φ hφ T
  refine ⟨C, lC, cC, Cφ, CI, fun ε => ⟨?_, ?_⟩⟩
  · apply ((hcol D d (j + 3) (by omega) (a ε)).1 p odd hS (hev ε) _).mpr
    refine ⟨lC.comp (s ε), fun g h => ?_, fun g hg => ?_⟩
    · rw [cC, map_add, heq]
    · rw [CI g hg, map_zero]
  · have hx : (fun g => residueMap D d.lattice (j + 3) j (s ε (C g))) ∈
        localAllowed d j (a ε) (.inl p) := by
      apply ((hcol D d j hj (a ε)).1 p odd hS (hev ε) _).mpr
      refine ⟨(lC.comp (s ε)).comp (residueMap D d.lattice (j + 3) j), fun g h => ?_,
        fun g hg => ?_⟩
      · rw [cC, map_add, heq, residueMap_add (by omega), residueMap_twisted hT' (by omega)]
      · rw [CI g hg, map_zero, residueMap_zero (by omega)]
    have := allowed_unique hcol d hj odd hS (hev ε) hx (hc ε) φ hφ
      (by rw [Cφ, hT ε])
    exact fun g => congrFun this g

theorem constant_local_interpolant (hcol : Main.LocalColumnLaws) :
    ConstantLocalInterpolant := by
  intro D d j hj v a₀ N ι _ A a s e hχ hse hAe c hc
  have col : ∀ k, 1 ≤ k → ∀ x ∈ localAllowed d k a₀ v, ∃ y ∈ localAllowed d (k + 1) a₀ v,
      ∀ g, residueMap D d.lattice (k + 1) k (y g) = x g :=
    fun k hk => ((hcol D d k hk a₀).2.1 v).2
  obtain ⟨y1, hy1, ey1⟩ := col j hj c hc
  obtain ⟨y2, hy2, ey2⟩ := col (j + 1) (by omega) y1 hy1
  obtain ⟨y3, hy3, ey3⟩ := col (j + 2) (by omega) y2 hy2
  have hy3' : y3 ∈ localAllowed d (j + 3) a₀ v := hy3
  have red : ∀ g, residueMap D d.lattice (j + 3) j (y3 g) = c g := by
    intro g
    rw [← residueMap_comp (show j ≤ j + 2 by omega) (show j + 2 ≤ j + 3 by omega)]
    rw [show residueMap D d.lattice (j + 3) (j + 2) (y3 g) = y2 g from ey3 g]
    rw [← residueMap_comp (show j ≤ j + 1 by omega) (show j + 1 ≤ j + 2 by omega)]
    rw [show residueMap D d.lattice (j + 2) (j + 1) (y2 g) = y1 g from ey2 g, ey1 g]
  obtain ⟨ly, cy⟩ := localAllowed_crossed d (j + 3) a₀ v hy3'
  refine ⟨y3, hy3', red, ly.comp e, fun g h => ?_, fun ε => ⟨?_, fun g => ?_⟩⟩
  · rw [cy, map_add, hAe]
  · simp only [hse]
    rw [localAllowed_congr d (j + 3) v (hχ ε)]
    exact hy3'
  · rw [hse, red]

end B0198.Moment.Local
