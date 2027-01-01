module

public import B0199.Moment.Means.ExtendedModule
public import B0199.Moment.Means.PairedCup
public import B0199.Moment.Means.Conditions

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField

variable {D : Datum}

open scoped Classical in
theorem section_selTau (hgen : Local.TameGeneratorP) (d : LowDatum D) {U X : Type}
    [AddCommGroup U] [AddCommGroup X] {act : Gal(D.L/D.F) → U → U}
    {R : PrimeIdeal D.F → U →+ (Gal(D.L/D.F) → U)} (hR : IsSectionFamilyP d act R)
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p])
    {t : U} (ht : act (selPhi D q) t = t) (r : PrimeIdeal D.F) (hr : r ∉ enlargedSet D)
    (hrp : (D.p : 𝓞 D.F) ∉ r.asIdeal) (f : U →+ X) :
    f (R q t (selTau D r)) = if r = q then f t else 0 := by
  split_ifs with h
  · subst h
    rw [(hR r hq hN t ht).2.2.1]
  · rw [(hR q hq hN t ht).2.2.2.1 r hr h _ (hgen D r hrp).1.1, map_zero]

open scoped Classical in
theorem section_selTau_apply (hgen : Local.TameGeneratorP) (d : LowDatum D) {U X : Type}
    [AddCommGroup U] [AddCommGroup X] {act : Gal(D.L/D.F) → (U →+ X) → (U →+ X)}
    {R : PrimeIdeal D.F → (U →+ X) →+ (Gal(D.L/D.F) → (U →+ X))} (hR : IsSectionFamilyP d act R)
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p])
    {t : U →+ X} (ht : act (selPhi D q) t = t) (r : PrimeIdeal D.F) (hr : r ∉ enlargedSet D)
    (hrp : (D.p : 𝓞 D.F) ∉ r.asIdeal) (x : U) :
    R q t (selTau D r) x = if r = q then t x else 0 := by
  split_ifs with h
  · subst h
    rw [(hR r hq hN t ht).2.2.1]
  · rw [(hR q hq hN t ht).2.2.2.1 r hr h _ (hgen D r hrp).1.1, AddMonoidHom.zero_apply]

theorem section_frobLifts (hgen : Local.TameGeneratorP) (d : LowDatum D) {U : Type}
    [AddCommGroup U] {act : Gal(D.L/D.F) → U → U} (h0 : ∀ g, act g 0 = 0)
    {R : PrimeIdeal D.F → U →+ (Gal(D.L/D.F) → U)} (hR : IsSectionFamilyP d act R)
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p])
    {t : U} (ht : act (selPhi D q) t = t) (r : PrimeIdeal D.F) (hr : r ∉ enlargedSet D)
    (hrp : (D.p : 𝓞 D.F) ∉ r.asIdeal) (hrq : r ≠ q) (φ : Gal(D.L/D.F))
    (hφ : φ ∈ frobLifts D r) : R q t φ = R q t (selPhi D r) := by
  obtain ⟨a, rfl⟩ := hφ
  rw [(hR q hq hN t ht).2.1, (hR q hq hN t ht).2.2.2.1 r hr hrq _
    (Subgroup.pow_mem _ (hgen D r hrp).1.1 a), h0, add_zero]

theorem extendedDualAction_zero (d : LowDatum D) (g : Gal(D.L/D.F)) :
    extendedDualAction d g 0 = 0 := by
  ext m
  rw [extendedDualAction_apply, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, mul_zero]

theorem reversal (hrec : Local.CupReciprocityOdd) (htame : Local.TameCupErrorOdd)
    (hgen : Local.TameGeneratorP) (hun : UnramifiedCupCoboundary)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hbig : Arith.EnlargedSetSpec) (hζ : Main.ZetaSpec) (hlat : Main.LowLatticesSpec)
    (hcol : Main.LowColumnsSpec) (d : LowDatum D) (q q' q₁ q₁' : PrimeIdeal D.F)
    (l l₁ : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p)
    (m m₁ : Residue D d.lattice 1 × ZMod D.p)
    (hq : q ∉ enlargedSet D ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p])
    (hq' : q' ∉ enlargedSet D ∧ Ideal.absNorm q'.asIdeal ≡ 1 [MOD D.p])
    (hq₁ : q₁ ∉ enlargedSet D ∧ Ideal.absNorm q₁.asIdeal ≡ 1 [MOD D.p])
    (hq₁' : q₁' ∉ enlargedSet D ∧ Ideal.absNorm q₁'.asIdeal ≡ 1 [MOD D.p])
    (h1 : q ≠ q') (h2 : q ≠ q₁') (h3 : q₁ ≠ q') (h4 : q₁ ≠ q₁')
    (hl : extendedDualAction d (selPhi D q) l = l)
    (hl₁ : extendedDualAction d (selPhi D q₁) l₁ = l₁)
    (hm : extendedAction d (selPhi D q') m = m) (hm₁ : extendedAction d (selPhi D q₁') m₁ = m₁)
    (hD : ∀ v : Place D.F, IsOld (enlargedSet D) v →
      ∃ x : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p, ∀ g ∈ decomposition D.L v,
        sectionExtendedDual d q l g - sectionExtendedDual d q₁ l₁ g =
          extendedDualAction d g x - x)
    (hM : ∀ v : Place D.F, IsOld (enlargedSet D) v → ∃ x : Residue D d.lattice 1 × ZMod D.p,
      ∀ g ∈ decomposition D.L v, sectionExtended d q' m g - sectionExtended d q₁' m₁ g =
        extendedAction d g x - x)
    (φ : Gal(D.L/D.F)) (hφ : φ ∈ frobLifts D q) (φ' : Gal(D.L/D.F)) (hφ' : φ' ∈ frobLifts D q')
    (φ₁ : Gal(D.L/D.F)) (hφ₁ : φ₁ ∈ frobLifts D q₁) (φ₁' : Gal(D.L/D.F))
    (hφ₁' : φ₁' ∈ frobLifts D q₁') :
    l (sectionExtended d q' m φ) - sectionExtendedDual d q l φ' m =
      l₁ (sectionExtended d q₁' m₁ φ₁) - sectionExtendedDual d q₁ l₁ φ₁' m₁ := by
  classical
  have hS := hbig D
  have hpr : ∀ r : PrimeIdeal D.F, r ∉ enlargedSet D → (D.p : 𝓞 D.F) ∉ r.asIdeal :=
    fun r hr h => hr (hS.2.1 r h)
  have hSr : ∀ r : PrimeIdeal D.F, r ∉ enlargedSet D → r ∉ D.S := fun r hr h => hr (hS.1 h)
  let _ : Module (ZMod D.p) (Residue D d.lattice 1) := residueModule d
  have : Finite (Residue D d.lattice 1) := residue_finite_low hlat d
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  have hact := extendedAction_distrib d
  let _ : DistribMulAction Gal(D.L/D.F)
      ((Residue D d.lattice 1 × ZMod D.p) × (Residue D d.lattice 1 × ZMod D.p)) :=
    distribMulActionOf (isDistribAction_prod hact)
  have sM : IsSectionFamilyP d (extendedAction d) (sectionExtended d) := (hsec D d).2.2.1
  have sD : IsSectionFamilyP d (extendedDualAction d) (sectionExtendedDual d) :=
    (hsec D d).2.2.2.1
  obtain ⟨uL, uC, -, uV, -⟩ := sM q' hq'.1 hq'.2 m hm
  obtain ⟨u₁L, u₁C, -, u₁V, -⟩ := sM q₁' hq₁'.1 hq₁'.2 m₁ hm₁
  obtain ⟨wL, wC, -, wV, -⟩ := sD q hq.1 hq.2 l hl
  obtain ⟨w₁L, w₁C, -, w₁V, -⟩ := sD q₁ hq₁.1 hq₁.2 l₁ hl₁
  have hwD := isDualCocycle_of_extendedDualAction d _ wC
  have hw₁D := isDualCocycle_of_extendedDualAction d _ w₁C
  let u : Gal(D.L/D.F) → (Residue D d.lattice 1 × ZMod D.p) × (Residue D d.lattice 1 × ZMod D.p) :=
    fun g => (sectionExtended d q' m g, sectionExtended d q₁' m₁ g)
  let w := pairDual (sectionExtendedDual d q l) (sectionExtendedDual d q₁ l₁)
  have hopen : ∀ x : (Residue D d.lattice 1 × ZMod D.p) × (Residue D d.lattice 1 × ZMod D.p),
      IsOpen (MulAction.stabilizer Gal(D.L/D.F) x : Set Gal(D.L/D.F)) := fun x =>
    ((extendedAction_locallyConstant hlat d x.1).comp₂
      (extendedAction_locallyConstant hlat d x.2) Prod.mk).isOpen_fiber x
  have hu : IsLocallyConstant u := uL.comp₂ u₁L Prod.mk
  have hw : IsLocallyConstant w := wL.comp₂ w₁L fun a b =>
    a.comp (AddMonoidHom.fst _ _) - b.comp (AddMonoidHom.snd _ _)
  have hcoc : ∀ g h, u (g * h) = u g + g • u h := isCocycle_prod uC u₁C
  have hdual : ∀ g h x, w (g * h) x = w g x + cyclotomicModP D g * w h (g⁻¹ • x) :=
    isDualCocycle_pairDual hwD hw₁D
  have hinert : ∀ r : PrimeIdeal D.F, r ∉ enlargedSet D →
      ∀ g ∈ (primeAbove D.L r).inertia Gal(D.L/D.F),
        ∀ x : (Residue D d.lattice 1 × ZMod D.p) × (Residue D d.lattice 1 × ZMod D.p),
          g • x = x := by
    intro r hr g hg x
    obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) r
    exact Prod.ext
      (extendedAction_inertia hζ hcol d r (hSr r hr) (hpr r hr) _ hP hl g hg x.1)
      (extendedAction_inertia hζ hcol d r (hSr r hr) (hpr r hr) _ hP hl g hg x.2)
  let Zs : Finset (PrimeIdeal D.F) := {q, q', q₁, q₁'}
  have hZ : ∀ r ∈ Zs, r ∉ enlargedSet D ∧ Ideal.absNorm r.asIdeal ≡ 1 [MOD D.p] := by
    intro r hr
    simp only [Zs, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    exacts [hq, hq', hq₁, hq₁']
  have hold : ∀ v : Place D.F, IsOld (enlargedSet D) v →
      ∃ b : decomposition D.L v → ZMod D.p, IsLocallyConstant b ∧
        ∀ g h : decomposition D.L v,
          w g (g • u h) = b g + cyclotomicModP D g * b h - b (g * h) := by
    intro v hv
    obtain ⟨x, hx⟩ := hD v hv
    obtain ⟨y, hy⟩ := hM v hv
    have hx' : ∀ g ∈ decomposition D.L v, ∀ z, sectionExtendedDual d q l g z -
        sectionExtendedDual d q₁ l₁ g z =
          cyclotomicModP D g * x (extendedAction d g⁻¹ z) - x z := by
      intro g hg z
      have e := congrArg (fun f : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p => f z) (hx g hg)
      simp only [AddMonoidHom.sub_apply] at e
      rw [e, extendedDualAction_apply]
    have hb : IsLocallyConstant fun g : Gal(D.L/D.F) =>
        -sectionExtendedDual d q l g (extendedAction d g y) + x (sectionExtended d q₁' m₁ g) :=
      (wL.comp₂ (extendedAction_locallyConstant hlat d y) fun f z => f z).comp₂ (u₁L.comp x)
        fun a b => -a + b
    refine ⟨fun g => -sectionExtendedDual d q l g (extendedAction d g y) +
      x (sectionExtended d q₁' m₁ g), hb.comp_continuous continuous_subtype_val, fun g h => ?_⟩
    exact cup_coboundary_of_coboundaries hact u₁C hwD (decomposition D.L v) x y hx' hy g g.2 h h.2
  have hcob : ∀ v : Place D.F, (∀ r ∈ Zs, v ≠ .inl r) →
      ∃ b : decomposition D.L v → ZMod D.p, IsLocallyConstant b ∧
        ∀ g h : decomposition D.L v,
          w g (g • u h) = b g + cyclotomicModP D g * b h - b (g * h) := by
    intro v hv
    rcases v with r | v
    · by_cases hr : r ∈ enlargedSet D
      · exact hold (.inl r) hr
      have hne : ∀ r' ∈ Zs, r ≠ r' := fun r' h' e => hv r' h' (by rw [e])
      have hrq : r ≠ q := hne q (by simp [Zs])
      have hrq' : r ≠ q' := hne q' (by simp [Zs])
      have hrq₁ : r ≠ q₁ := hne q₁ (by simp [Zs])
      have hrq₁' : r ≠ q₁' := hne q₁' (by simp [Zs])
      refine hun D _ hopen u w hu hw hcoc hdual r (hpr r hr) (hinert r hr) fun g hg => ⟨?_, ?_⟩
      · exact Prod.ext (uV r hr hrq' g hg) (u₁V r hr hrq₁' g hg)
      · ext z
        rw [pairDual_apply, wV r hr hrq g hg, w₁V r hr hrq₁ g hg]
        simp
    · exact hold (.inr v) trivial
  have hZs : ∀ r ∈ Zs, (D.p : 𝓞 D.F) ∉ r.asIdeal ∧ Ideal.absNorm r.asIdeal ≡ 1 [MOD D.p] ∧
      ∀ g ∈ (primeAbove D.L r).inertia Gal(D.L/D.F),
        ∀ x : (Residue D d.lattice 1 × ZMod D.p) × (Residue D d.lattice 1 × ZMod D.p),
          g • x = x := fun r hr =>
    ⟨hpr r (hZ r hr).1, (hZ r hr).2, hinert r (hZ r hr).1⟩
  have key := hrec D _ hopen u w hu hw hcoc hdual Zs hZs hcob (selPhi D)
    (fun r _ => ⟨0, by rw [pow_zero, mul_one]⟩)
  have hterm : ∀ r ∈ Zs, B0198.Cohomology.relationError (selPhi D r) (selTau D r)
      (Ideal.absNorm r.asIdeal) (fun g h => w g (g • u h)) =
      (if r = q' then sectionExtendedDual d q l (selPhi D r) m else 0) -
        (if r = q₁' then sectionExtendedDual d q₁ l₁ (selPhi D r) m₁ else 0) -
        ((if r = q then l (sectionExtended d q' m (selPhi D r)) else 0) -
          (if r = q₁ then l₁ (sectionExtended d q₁' m₁ (selPhi D r)) else 0)) := by
    intro r hr
    have hrS := (hZ r hr).1
    rw [htame D _ hopen u w hu hw hcoc hdual r (hpr r hrS) (hZ r hr).2 (hinert r hrS)
      (selPhi D r) ⟨0, by rw [pow_zero, mul_one]⟩]
    simp only [w, u, pairDual_apply]
    rw [section_selTau hgen d sM hq'.1 hq'.2 hm r hrS (hpr r hrS)
        (sectionExtendedDual d q l (selPhi D r)),
      section_selTau hgen d sM hq₁'.1 hq₁'.2 hm₁ r hrS (hpr r hrS)
        (sectionExtendedDual d q₁ l₁ (selPhi D r)),
      section_selTau_apply hgen d sD hq.1 hq.2 hl r hrS (hpr r hrS)
        (sectionExtended d q' m (selPhi D r)),
      section_selTau_apply hgen d sD hq₁.1 hq₁.2 hl₁ r hrS (hpr r hrS)
        (sectionExtended d q₁' m₁ (selPhi D r))]
  rw [Finset.sum_congr rfl hterm] at key
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Zs, Finset.mem_insert,
    Finset.mem_singleton, true_or, or_true, ↓reduceIte] at key
  have hfM : ∀ {q₀ r : PrimeIdeal D.F} {t' : Residue D d.lattice 1 × ZMod D.p}
      (hq₀ : q₀ ∉ enlargedSet D ∧ Ideal.absNorm q₀.asIdeal ≡ 1 [MOD D.p])
      (ht : extendedAction d (selPhi D q₀) t' = t'), r ∉ enlargedSet D → r ≠ q₀ →
      ∀ ψ ∈ frobLifts D r, sectionExtended d q₀ t' ψ = sectionExtended d q₀ t' (selPhi D r) :=
    fun hq₀ ht hr hrq ψ hψ =>
      section_frobLifts hgen d (act_zero hact) sM hq₀.1 hq₀.2 ht _ hr (hpr _ hr) hrq ψ hψ
  have hfD : ∀ {q₀ r : PrimeIdeal D.F} {t' : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p}
      (hq₀ : q₀ ∉ enlargedSet D ∧ Ideal.absNorm q₀.asIdeal ≡ 1 [MOD D.p])
      (ht : extendedDualAction d (selPhi D q₀) t' = t'), r ∉ enlargedSet D → r ≠ q₀ →
      ∀ ψ ∈ frobLifts D r,
        sectionExtendedDual d q₀ t' ψ = sectionExtendedDual d q₀ t' (selPhi D r) :=
    fun hq₀ ht hr hrq ψ hψ =>
      section_frobLifts hgen d (extendedDualAction_zero d) sD hq₀.1 hq₀.2 ht _ hr (hpr _ hr)
        hrq ψ hψ
  rw [hfM hq' hm hq.1 h1 φ hφ, hfD hq hl hq'.1 (Ne.symm h1) φ' hφ',
    hfM hq₁' hm₁ hq₁.1 h4 φ₁ hφ₁, hfD hq₁ hl₁ hq₁'.1 (Ne.symm h4) φ₁' hφ₁']
  linear_combination -key

end B0199.Moment.Means
