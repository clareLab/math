module

public import B0199.Moment.Means.XiModule
public import B0199.Moment.Means.Corestriction

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube Finset

variable {D : Datum} {T : Set (SpaceP D.p D.n)} {t : ℕ}

theorem prefixAction_trivial {η : Fin t → Gal(D.L/D.F) → ZMod D.p} {h : Gal(D.L/D.F)}
    (hη : ∀ i, η i h = 0) (hres : ∀ x : Residue D T 1, residueAct D T 1 h x = x)
    (y : PrefixRingP D T t) : prefixActionP D T η h y = y := by
  classical
  have : Fact (1 < D.p) := ⟨D.prime.out.one_lt⟩
  funext J
  unfold prefixActionP
  rw [sum_eq_single (∅ : Finset (Fin t))]
  · rw [prod_empty, ZMod.val_one, one_nsmul, sdiff_empty, hres]
  · intro I _ hI
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hI
    rw [prod_eq_zero hi (hη i), ZMod.val_zero, zero_nsmul]
  · intro h0
    exact absurd (empty_mem_powerset J) h0

theorem xi_torsion (X : Xi D T t) : D.p • X = 0 := by
  obtain ⟨a, y, c⟩ := X
  simp only [Prod.smul_mk, nsmul_eq_mul, ZMod.natCast_self, zero_mul, prefixRing_torsion,
    Prod.mk_zero_zero]

theorem xiAct_trivial (hfs : Main.FormScaleSpec) (hll : Main.LowLatticesSpec)
    (hls : Main.LevelSignSpec) (hT : T ∈ lowLattices D)
    {η : Fin t → Gal(D.L/D.F) → ZMod D.p} {F : Gal(D.L/D.F) → PrefixRingP D T t}
    {h : Gal(D.L/D.F)} (hκ : cyclotomicModP D h = 1) (hη : ∀ i, η i h = 0)
    (hres : ∀ x : Residue D T 1, residueAct D T 1 h x = x) (hF : F h = 0) (X : Xi D T t) :
    xiAct η F h X = X := by
  obtain ⟨a, y, c⟩ := X
  simp only [xiAct, hκ, one_mul, prefixAction_trivial hη hres, hF, nsmul_zero, add_zero,
    prefixForm_zero_left hfs hll hls hT, mul_zero, sub_zero]

theorem corestriction_xiCocycle (hfs : Main.FormScaleSpec) (hll : Main.LowLatticesSpec)
    (hls : Main.LevelSignSpec) (hT : T ∈ lowLattices D)
    {η : Fin t → Gal(D.L/D.F) → ZMod D.p} {F : Gal(D.L/D.F) → PrefixRingP D T t}
    (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (hF : ∀ g h, F (g * h) = F g + prefixActionP D T η g (F h))
    (hcomm : ∀ X Y : PrefixRingP D T t, prefixForm D T t Y X = prefixForm D T t X Y)
    (N : Subgroup Gal(D.L/D.F)) [Fintype (Gal(D.L/D.F) ⧸ N)] {r : Gal(D.L/D.F) ⧸ N → Gal(D.L/D.F)}
    (hr : IsTransversal N r) (htriv : ∀ h ∈ N, ∀ X, xiAct η F h X = X)
    (ψ : Gal(D.L/D.F) → ZMod D.p) (hψ : ∀ h ∈ N, ∀ h' ∈ N, ψ (h * h') = ψ h + ψ h')
    (z : Xi D T t) :
    IsCocycle (xiAct η F) (corestriction N r (xiAct η F) fun h => (ψ h).val • z) := by
  have : NeZero D.p := ⟨D.prime.out.ne_zero⟩
  refine corestriction_cocycle (xiAct_distrib hfs hll hls hT hη hF hcomm) hr fun h hh h' hh' => ?_
  rw [htriv h hh, hψ h hh h' hh', val_add_nsmul' xi_torsion]

theorem isCocycle_sub {G M : Type} [Group G] [AddCommGroup M] {act : G → M → M}
    (hact : IsDistribAction act) {Z Z' : G → M} (hZ : IsCocycle act Z) (hZ' : IsCocycle act Z') :
    IsCocycle act (Z - Z') := by
  intro g h
  have hsub : act g (Z h - Z' h) = act g (Z h) - act g (Z' h) := by
    have e := hact.2.2 g (Z h - Z' h) (Z' h)
    rw [sub_add_cancel] at e
    rw [e, add_sub_cancel_right]
  simp only [Pi.sub_apply, hZ g h, hZ' g h, hsub]
  abel

end B0199.Moment.Means
