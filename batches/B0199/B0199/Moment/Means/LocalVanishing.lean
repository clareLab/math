module

public import B0199.Moment.Means.XiInertia
public import B0198.Moment.Means.FrobeniusDetermination

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ} {fr : Shape D d m}
  {P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F}

theorem selPhi_eq_base (q : PrimeIdeal D.F) :
    selPhi D q = B0198.Moment.selPhi (L := D.L) q := rfl

def prefixXiHom (hc : IsControlConfiguration fr P₀ P₁) (g : Gal(D.L/D.F)) :
    Xi D d.lattice (m - 2) →+ Xi D d.lattice (m - 2) where
  toFun := prefixXiAct fr P₀ P₁ g
  map_zero' := act_zero hc.distrib g
  map_add' := hc.distrib.2.2 g

theorem cocycle_decomposition_zero (hc : IsControlConfiguration fr P₀ P₁)
    {Z : Gal(D.L/D.F) → Xi D d.lattice (m - 2)} (hZl : IsLocallyConstant Z)
    (hZ : IsCocycle (prefixXiAct fr P₀ P₁) Z) (q : PrimeIdeal D.F)
    (hin : ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), Z g = 0) (hφ : Z (selPhi D q) = 0) :
    ∀ g ∈ decomposition D.L (.inl q), Z g = 0 :=
  B0198.Moment.Means.cocycle_eq_zero_on_decomposition (prefixXiHom hc) hc.distrib.1 q Z hZl hZ
    hin hφ

theorem cocycle_inertia_zero (htame : Local.TameGeneratorP) (hζ : Main.ZetaSpec)
    (hbig : Arith.EnlargedSetSpec) (hlat : Main.LowLatticesSpec) (hfs : Main.FormScaleSpec)
    (hls : Main.LevelSignSpec) (hc : IsControlConfiguration fr P₀ P₁)
    {Z : Gal(D.L/D.F) → Xi D d.lattice (m - 2)} (hZl : IsLocallyConstant Z)
    (hZ : IsCocycle (prefixXiAct fr P₀ P₁) Z) {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D)
    (hpq : (D.p : 𝓞 D.F) ∉ q.asIdeal) (hτ : Z (selTau D q) = 0) :
    ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), Z g = 0 := by
  let inst : DistribMulAction Gal(D.L/D.F) (Xi D d.lattice (m - 2)) :=
    { smul := prefixXiAct fr P₀ P₁
      one_smul := hc.distrib.1
      mul_smul := hc.distrib.2.1
      smul_zero := act_zero hc.distrib
      smul_add := hc.distrib.2.2 }
  have : Finite (Residue D d.lattice 1) := residue_finite D d.lattice ((hlat D).1 _ d.1.1.2)
  refine ((htame D q hpq).2.2.2 (Xi D d.lattice (m - 2)) (fun X => ⟨1, ?_⟩) (fun X => ?_)
    (fun g hg => ⟨m - 2 + 3, fun X => ?_⟩) Z hZl hZ hτ).1
  · rw [pow_one]
    exact xi_torsion X
  · refine Subgroup.isOpen_mono (fun h hh => ?_) hc.isOpen
    exact hc.trivial h hh X
  · have hK := inertia_le_residualField hζ hbig d.lattice hq hg
    exact xiAct_pow_eq hfs hlat hls d.1.1.2 hc.distrib
      (cyclotomicModP_residual D (hζ D) d.lattice g hK)
      (residueAct_of_mem_fixing hlat d.lattice d.1.1.2 g hK) X

end B0199.Moment.Means
