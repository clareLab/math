module

public import B0199.Moment.Cube.SectionActions

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Topology Filter

variable {D : Datum}

def LocalCocycles {U : Type} [AddCommGroup U] (act : Gal(D.L/D.F) → U → U) (v : Place D.F) :
    Set (decomposition D.L v → U) :=
  {z | IsLocallyConstant z ∧ ∀ g g', z (g * g') = z g + act g (z g')}

def rowBound (U : Type) [AddCommGroup U] (act : Gal(D.L/D.F) → U → U) (C₀ : ℕ) : ℕ :=
  (Nat.card ((v : ↥(oldPlaces D)) → U → ↥(LocalCocycles act v.1)) + 1) *
    Nat.card U ^ Nat.card U * Nat.card U ^ (C₀ * Nat.card U)

theorem rowBound_pos (U : Type) [AddCommGroup U] [Finite U] (act : Gal(D.L/D.F) → U → U)
    (C₀ : ℕ) : 0 < rowBound U act C₀ := by
  have : Nonempty U := ⟨0⟩
  have hU : 0 < Nat.card U := Nat.card_pos
  unfold rowBound
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hU)) (Nat.pow_pos hU)

variable {d : LowDatum D} {m : ℕ}

abbrev RowCode (fr : Shape D d m) (U : Type) [AddCommGroup U] (act : Gal(D.L/D.F) → U → U) :=
  ((v : ↥(oldPlaces D)) → U → ↥(LocalCocycles act v.1)) × (↥fr.inactive → U → U) ×
    (U → ↥fr.separators → U)

open scoped Classical in
def rowCode (fr : Shape D d m) {U : Type} [AddCommGroup U] {act : Gal(D.L/D.F) → U → U}
    (E : SectionEntry D U fr.separators)
    (h : ∀ v : ↥(oldPlaces D), ∀ u, (fun g => E.localValue v.1 u g) ∈ LocalCocycles act v.1) :
    RowCode fr U act :=
  (fun v u => ⟨fun g => E.localValue v.1 u g, h v u⟩,
    fun w u => if hφ : selPhi D w.1 ∈ decomposition D.L (.inl w.1) then
      E.localValue (.inl w.1) u ⟨_, hφ⟩ else 0,
    E.separating)

theorem sectionEntry_ext {U : Type} {E : Finset Gal(D.L/D.F)} {a b : SectionEntry D U E}
    (h1 : a.evaluation = b.evaluation) (h2 : a.localValue = b.localValue)
    (h3 : a.separating = b.separating) : a = b := by
  cases a
  cases b
  simp only [SectionEntry.mk.injEq]
  exact ⟨h1, h2, h3⟩

theorem tableEntry_ext (fr : Shape D d m) {a b : fr.TableEntry} (h1 : a.vector = b.vector)
    (h2 : a.dual = b.dual) (h3 : a.extended = b.extended) (h4 : a.extendedDual = b.extendedDual)
    (h5 : a.scalar = b.scalar) (h6 : a.base = b.base) (h7 : a.reference = b.reference)
    (h8 : a.referenceCocycle = b.referenceCocycle) (h9 : a.action = b.action) : a = b := by
  cases a
  cases b
  simp only [Shape.TableEntry.mk.injEq]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

section Entry

variable {U : Type} [AddCommGroup U] {act : Gal(D.L/D.F) → U → U}
  {R : PrimeIdeal D.F → U →+ (Gal(D.L/D.F) → U)}

open scoped Classical in
def sectionValue (act : Gal(D.L/D.F) → U → U) (R : PrimeIdeal D.F → U →+ (Gal(D.L/D.F) → U))
    (q : PrimeIdeal D.F) (u : U) : Gal(D.L/D.F) → U :=
  if act (selPhi D q) u = u then R q u else 0

open scoped Classical in
theorem sectionEntry_localValue (Z : Finset (PrimeIdeal D.F)) (E : Finset Gal(D.L/D.F))
    (q r : PrimeIdeal D.F) (v : Place D.F) (u : U) (g : decomposition D.L v) :
    (sectionEntry act (fun q u => R q u) Z E q r).localValue v u g =
      if IsOld (enlargedSet D) v ∨ ∃ w ∈ Z, v = .inl w then sectionValue act R q u g.1
      else 0 := by
  simp only [sectionEntry, sectionValue]
  by_cases h1 : act (selPhi D q) u = u <;>
    by_cases h2 : IsOld (enlargedSet D) v ∨ ∃ w ∈ Z, v = .inl w <;> simp [h1, h2]

theorem sectionValue_cocycle (h : IsGaloisAction act) (hR : IsSectionFamilyP d act R)
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p])
    (u : U) : IsLocallyConstant (sectionValue act R q u) ∧
      (∀ g g', sectionValue act R q u (g * g') =
        sectionValue act R q u g + act g (sectionValue act R q u g')) ∧
      ∀ r : PrimeIdeal D.F, r ∉ enlargedSet D → r ≠ q →
        ∀ g ∈ (primeAbove D.L r).inertia Gal(D.L/D.F), sectionValue act R q u g = 0 := by
  by_cases hu : act (selPhi D q) u = u
  · obtain ⟨h1, h2, -, h4, -⟩ := hR q hq hN u hu
    have e : sectionValue act R q u = R q u := by simp [sectionValue, hu]
    rw [e]
    exact ⟨h1, h2, h4⟩
  · have e : sectionValue act R q u = 0 := by simp [sectionValue, hu]
    rw [e]
    exact ⟨IsLocallyConstant.const 0, fun g g' => by simp [h.zero], fun _ _ _ _ _ => rfl⟩

theorem localValue_mem (h : IsGaloisAction act) (hR : IsSectionFamilyP d act R)
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p])
    (Z : Finset (PrimeIdeal D.F)) (E : Finset Gal(D.L/D.F)) (r : PrimeIdeal D.F)
    (v : ↥(oldPlaces D)) (u : U) :
    (fun g => (sectionEntry act (fun q u => R q u) Z E q r).localValue v.1 u g) ∈
      LocalCocycles act v.1 := by
  have e : (fun g => (sectionEntry act (fun q u => R q u) Z E q r).localValue v.1 u g) =
      fun g => sectionValue act R q u g.1 := funext fun g => by
    rw [sectionEntry_localValue,
      ite_eq_left_of_eq_true _ _ (eq_true (Or.inl (isOld_of_mem_oldPlaces v.2)))]
  rw [e]
  obtain ⟨h1, h2, -⟩ := sectionValue_cocycle h hR hq hN u
  exact ⟨h1.comp_continuous continuous_subtype_val, fun g g' => h2 g g'⟩

theorem sectionEntry_eq (h : IsGaloisAction act) (hR : IsSectionFamilyP d act R)
    (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec) (fr : Shape D d m)
    (hZ : ∀ w ∈ fr.inactive, w ∉ enlargedSet D) {q q' r r' : PrimeIdeal D.F}
    (hq : q ∉ enlargedSet D) (hN : Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p])
    (hq' : q' ∉ enlargedSet D) (hN' : Ideal.absNorm q'.asIdeal ≡ 1 [MOD D.p])
    (hqZ : q ∉ fr.inactive) (hq'Z : q' ∉ fr.inactive)
    (hcode : rowCode fr (sectionEntry act (fun q u => R q u) fr.inactive fr.separators q q)
        (localValue_mem h hR hq hN _ _ q) =
      rowCode fr (sectionEntry act (fun q u => R q u) fr.inactive fr.separators q' q')
        (localValue_mem h hR hq' hN' _ _ q'))
    (hread : (sectionEntry act (fun q u => R q u) fr.inactive fr.separators q r).evaluation =
      (sectionEntry act (fun q u => R q u) fr.inactive fr.separators q' r').evaluation) :
    sectionEntry act (fun q u => R q u) fr.inactive fr.separators q r =
      sectionEntry act (fun q u => R q u) fr.inactive fr.separators q' r' := by
  refine sectionEntry_ext hread ?_ (congrArg (fun c : RowCode fr U act => c.2.2) hcode)
  funext v u g
  by_cases hv : IsOld (enlargedSet D) v
  · exact congrFun (congrArg Subtype.val (congrFun (congrFun
      (congrArg (fun c : RowCode fr U act => c.1) hcode) ⟨v, mem_oldPlaces hv⟩) u)) g
  rw [sectionEntry_localValue, sectionEntry_localValue]
  by_cases hw : ∃ w ∈ fr.inactive, v = .inl w
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hw)),
      ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hw))]
    obtain ⟨w, hw, rfl⟩ := hw
    have hwS := hZ w hw
    have hpw : (D.p : 𝓞 D.F) ∉ w.asIdeal := fun h' => hwS ((hS D).2.1 w h')
    obtain ⟨-, hφ, -, -⟩ := hT D w hpw
    obtain ⟨c1, c2, c3⟩ := sectionValue_cocycle h hR hq hN u
    obtain ⟨c1', c2', c3'⟩ := sectionValue_cocycle h hR hq' hN' u
    have hne : w ≠ q := fun e => hqZ (e ▸ hw)
    have hne' : w ≠ q' := fun e => hq'Z (e ▸ hw)
    have hval := congrFun (congrFun (congrArg (fun c : RowCode fr U act => c.2.1) hcode)
      ⟨w, hw⟩) u
    simp only [rowCode] at hval
    rw [dite_eq_left_of_eq_true (eq_true hφ), dite_eq_left_of_eq_true (eq_true hφ),
      sectionEntry_localValue, sectionEntry_localValue,
      ite_eq_left_of_eq_true _ _ (eq_true (Or.inr ⟨w, hw, rfl⟩)),
      ite_eq_left_of_eq_true _ _ (eq_true (Or.inr ⟨w, hw, rfl⟩))] at hval
    exact h.eq_on_decomposition hT hpw _ _ c1 c1' c2 c2'
      (fun g hg => by rw [c3 w hwS hne g hg, c3' w hwS hne' g hg]) hval g.1 g.2
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_or.mpr ⟨hv, hw⟩)),
      ite_eq_right_of_eq_false _ _ (eq_false (not_or.mpr ⟨hv, hw⟩))]

end Entry

abbrev RowData (fr : Shape D d m) :=
  RowCode fr (Residue D d.lattice 1) (fun g x => residueAct D d.lattice 1 g x) ×
  RowCode fr (Residue D d.lattice 1 →+ ZMod D.p) (dualAction D d.lattice) ×
  RowCode fr (Residue D d.lattice 1 × ZMod D.p) (extendedAction d) ×
  RowCode fr (Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) (extendedDualAction d) ×
  RowCode fr (ZMod D.p) (fun _ t => t)

abbrev PairData (d : LowDatum D) :=
  (Residue D d.lattice 1 → Residue D d.lattice 1) ×
  ((Residue D d.lattice 1 →+ ZMod D.p) → (Residue D d.lattice 1 →+ ZMod D.p)) ×
  (Residue D d.lattice 1 × ZMod D.p → Residue D d.lattice 1 × ZMod D.p) ×
  ((Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) →
    (Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p)) ×
  (ZMod D.p → ZMod D.p) × ZMod D.p × ZMod D.p × Residue D d.lattice 2 ×
  (Residue D d.lattice 2 → Residue D d.lattice 2)

def pairCode (fr : Shape D d m) (e : fr.TableEntry) : PairData d :=
  (e.vector.evaluation, e.dual.evaluation, e.extended.evaluation, e.extendedDual.evaluation,
    e.scalar.evaluation, e.base, e.reference, e.referenceCocycle, e.action)

theorem finite_rowCode (fr : Shape D d m) {U : Type} [AddCommGroup U] [Finite U]
    {act : Gal(D.L/D.F) → U → U} (h : ∀ v, Finite ↥(LocalCocycles act v)) :
    Finite (RowCode fr U act) := by
  have : ∀ v : ↥(oldPlaces D), Finite (U → ↥(LocalCocycles act v.1)) := fun v => by
    have := h v.1
    infer_instance
  infer_instance

theorem card_rowCode_le (fr : Shape D d m) {U : Type} [AddCommGroup U] [Finite U]
    {act : Gal(D.L/D.F) → U → U} [∀ v, Finite ↥(LocalCocycles act v)] (C₀ : ℕ)
    (hsepc : fr.separators.card ≤ C₀ * (1 + fr.inactive.card)) :
    Nat.card (RowCode fr U act) ≤ rowBound U act C₀ ^ (1 + fr.inactive.card) := by
  have : Nonempty U := ⟨0⟩
  have hU : 0 < Nat.card U := Nat.card_pos
  set K := Nat.card ((v : ↥(oldPlaces D)) → U → ↥(LocalCocycles act v.1))
  set r := fr.inactive.card
  have e : Nat.card (RowCode fr U act) =
      K * ((Nat.card U ^ Nat.card U) ^ r * (Nat.card U ^ fr.separators.card) ^ Nat.card U) := by
    simp only [RowCode, Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_coe,
      K, r]
  rw [rowBound, e, mul_pow, mul_pow, mul_assoc]
  refine Nat.mul_le_mul ((Nat.le_succ K).trans (le_self_pow (Nat.le_add_left 1 K) (by omega)))
    (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.pow_pos hU) (by omega)) ?_)
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right hU (by nlinarith [hsepc])

theorem tableCount_of (hT : Local.TameGeneratorP) (hsec : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hloc : Arith.LocalCocycleFiniteness) (hsep : SeparatingSetSpec) : TableCount := by
  intro D d m
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  have := residue_finite hstab 1
  have := residue_finite hstab 2
  obtain ⟨C₀, hC₀⟩ := hsep D d
  have hV := vector_isGaloisAction hstab
  have hDu := dual_isGaloisAction hstab hζ
  have hE := extended_isGaloisAction d hstab
  have hED := extendedDual_isGaloisAction d hstab hζ
  have hSc := scalar_isGaloisAction (D := D)
  have hsd := hsec D d
  have : Finite (Residue D d.lattice 1 →+ ZMod D.p) :=
    Finite.of_injective _ DFunLike.coe_injective
  have : Finite (Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) :=
    Finite.of_injective _ DFunLike.coe_injective
  have p1 : ∀ x : Residue D d.lattice 1, D.p • x = 0 := residue_one_nsmul_eq_zero D d.lattice
  have pZ : ∀ x : ZMod D.p, D.p • x = 0 := fun x => by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have p2 : ∀ x : Residue D d.lattice 1 →+ ZMod D.p, D.p • x = 0 := fun x =>
    AddMonoidHom.ext fun y => by rw [AddMonoidHom.nsmul_apply, pZ]; rfl
  have p3 : ∀ x : Residue D d.lattice 1 × ZMod D.p, D.p • x = 0 := fun x =>
    Prod.ext (p1 x.1) (pZ x.2)
  have p4 : ∀ x : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p, D.p • x = 0 := fun x =>
    AddMonoidHom.ext fun y => by rw [AddMonoidHom.nsmul_apply, pZ]; rfl
  have fV : ∀ v, Finite ↥(LocalCocycles (fun g x => residueAct D d.lattice 1 g x) v) := fun v =>
    (hV.localCocycles_finite hloc (card_eq_pow_of_nsmul p1) v).to_subtype
  have fDu : ∀ v, Finite ↥(LocalCocycles (dualAction D d.lattice) v) := fun v =>
    (hDu.localCocycles_finite hloc (card_eq_pow_of_nsmul p2) v).to_subtype
  have fE : ∀ v, Finite ↥(LocalCocycles (extendedAction d) v) := fun v =>
    (hE.localCocycles_finite hloc (card_eq_pow_of_nsmul p3) v).to_subtype
  have fED : ∀ v, Finite ↥(LocalCocycles (extendedDualAction d) v) := fun v =>
    (hED.localCocycles_finite hloc (card_eq_pow_of_nsmul p4) v).to_subtype
  have fSc : ∀ v, Finite ↥(LocalCocycles (D := D) (fun _ (t : ZMod D.p) => t) v) := fun v =>
    (hSc.localCocycles_finite hloc (card_eq_pow_of_nsmul pZ) v).to_subtype
  set A := Nat.card (PairData d) with hA
  have hA1 : 0 < A := Nat.card_pos
  set M := rowBound (Residue D d.lattice 1) (fun g x => residueAct D d.lattice 1 g x) C₀ *
    (rowBound (Residue D d.lattice 1 →+ ZMod D.p) (dualAction D d.lattice) C₀ *
    (rowBound (Residue D d.lattice 1 × ZMod D.p) (extendedAction d) C₀ *
    (rowBound (Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) (extendedDualAction d) C₀ *
    rowBound (ZMod D.p) (fun _ (t : ZMod D.p) => t) C₀))) with hM
  have hM1 : 0 < M := by
    have h1 := rowBound_pos (Residue D d.lattice 1) (fun g x => residueAct D d.lattice 1 g x) C₀
    have h2 := rowBound_pos (Residue D d.lattice 1 →+ ZMod D.p) (dualAction D d.lattice) C₀
    have h3 := rowBound_pos (Residue D d.lattice 1 × ZMod D.p) (extendedAction d) C₀
    have h4 := rowBound_pos (Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p)
      (extendedDualAction d) C₀
    have h5 := rowBound_pos (D := D) (ZMod D.p) (fun _ t => t) C₀
    rw [hM]
    exact Nat.mul_pos h1 (Nat.mul_pos h2 (Nat.mul_pos h3 (Nat.mul_pos h4 h5)))

  refine ⟨A ^ ((1 + Fintype.card (Position m)) ^ 2) * M ^ Fintype.card (Position m),
    fun fr => ?_⟩
  intro T
  have hsepc : fr.separators.card ≤ C₀ * (1 + fr.inactive.card) := (hC₀ fr.inactive).2
  let rowOf : ↥T → Position m → RowData fr := fun t s =>
    (rowCode fr (t.1 (.inr s) (.inr s)).vector (by
        obtain ⟨x, hx, e⟩ := t.2
        rw [← e]
        obtain ⟨h1, h2, -⟩ := hx.1 s
        exact fun v u => localValue_mem hV hsd.1 h1 h2 _ _ _ v u),
      rowCode fr (t.1 (.inr s) (.inr s)).dual (by
        obtain ⟨x, hx, e⟩ := t.2
        rw [← e]
        obtain ⟨h1, h2, -⟩ := hx.1 s
        exact fun v u => localValue_mem hDu hsd.2.1 h1 h2 _ _ _ v u),
      rowCode fr (t.1 (.inr s) (.inr s)).extended (by
        obtain ⟨x, hx, e⟩ := t.2
        rw [← e]
        obtain ⟨h1, h2, -⟩ := hx.1 s
        exact fun v u => localValue_mem hE hsd.2.2.1 h1 h2 _ _ _ v u),
      rowCode fr (t.1 (.inr s) (.inr s)).extendedDual (by
        obtain ⟨x, hx, e⟩ := t.2
        rw [← e]
        obtain ⟨h1, h2, -⟩ := hx.1 s
        exact fun v u => localValue_mem hED hsd.2.2.2.1 h1 h2 _ _ _ v u),
      rowCode fr (t.1 (.inr s) (.inr s)).scalar (by
        obtain ⟨x, hx, e⟩ := t.2
        rw [← e]
        obtain ⟨h1, h2, -⟩ := hx.1 s
        exact fun v u => localValue_mem hSc hsd.2.2.2.2.1 h1 h2 _ _ _ v u))
  let Tgt := (fr.TablePosition → fr.TablePosition → PairData d) × (Position m → RowData fr)
  let enc : ↥T → Tgt := fun t => (fun P Q => pairCode fr (t.1 P Q), rowOf t)
  have henc : Function.Injective enc := by
    rintro ⟨_, x, hx, rfl⟩ ⟨_, x', hx', rfl⟩ he
    apply Subtype.ext
    have hZ : ∀ w ∈ fr.inactive, w ∉ enlargedSet D := fun w hw => by
      have hmem : w ∈ supportSet D.p D.L (enlargedSet D) fr.base := by
        rw [hx.2.2.2]
        exact hw
      exact hmem.1
    funext P Q
    have hp : pairCode fr (fr.table x P Q) = pairCode fr (fr.table x' P Q) :=
      congrFun (congrFun (congrArg (fun c : Tgt => c.1) he) P) Q
    simp only [pairCode, Prod.mk.injEq] at hp
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hp
    rcases P with w | s
    · exact tableEntry_ext fr (sectionEntry_ext r1 rfl rfl) (sectionEntry_ext r2 rfl rfl)
        (sectionEntry_ext r3 rfl rfl) (sectionEntry_ext r4 rfl rfl) (sectionEntry_ext r5 rfl rfl)
        r6 r7 r8 r9
    · obtain ⟨hq1, hq2, -⟩ := hx.1 s
      obtain ⟨hq1', hq2', -⟩ := hx'.1 s
      have hqZ : x s ∉ fr.inactive := fun hm =>
        Sum.inr_ne_inl (hx.2.2.1 (a₁ := .inr s) (a₂ := .inl ⟨x s, hm⟩) rfl)
      have hq'Z : x' s ∉ fr.inactive := fun hm =>
        Sum.inr_ne_inl (hx'.2.2.1 (a₁ := .inr s) (a₂ := .inl ⟨x' s, hm⟩) rfl)
      have hr := congrFun (congrArg (fun c : Tgt => c.2) he) s
      simp only [enc, rowOf, Prod.mk.injEq] at hr
      obtain ⟨c1, c2, c3, c4, c5⟩ := hr
      exact tableEntry_ext fr
        (sectionEntry_eq hV hsd.1 hT hS fr hZ hq1 hq2 hq1' hq2' hqZ hq'Z c1 r1)
        (sectionEntry_eq hDu hsd.2.1 hT hS fr hZ hq1 hq2 hq1' hq2' hqZ hq'Z c2 r2)
        (sectionEntry_eq hE hsd.2.2.1 hT hS fr hZ hq1 hq2 hq1' hq2' hqZ hq'Z c3 r3)
        (sectionEntry_eq hED hsd.2.2.2.1 hT hS fr hZ hq1 hq2 hq1' hq2' hqZ hq'Z c4 r4)
        (sectionEntry_eq hSc hsd.2.2.2.2.1 hT hS fr hZ hq1 hq2 hq1' hq2' hqZ hq'Z c5 r5)
        r6 r7 r8 r9
  have : Finite (RowData fr) := by
    have := finite_rowCode fr fV
    have := finite_rowCode fr fDu
    have := finite_rowCode fr fE
    have := finite_rowCode fr fED
    have := finite_rowCode fr fSc
    infer_instance
  have : Finite Tgt := by
    have : Finite (PairData d) := by
      have : Finite (Residue D d.lattice 1 → Residue D d.lattice 1) := by infer_instance
      have : Finite ((Residue D d.lattice 1 →+ ZMod D.p) → (Residue D d.lattice 1 →+ ZMod D.p)) :=
        by infer_instance
      have : Finite (Residue D d.lattice 1 × ZMod D.p → Residue D d.lattice 1 × ZMod D.p) := by
        infer_instance
      have : Finite ((Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) →
          (Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p)) := by infer_instance
      have : Finite (Residue D d.lattice 2 → Residue D d.lattice 2) := by infer_instance
      infer_instance
    have : Finite fr.TablePosition := by infer_instance
    have : Finite (fr.TablePosition → fr.TablePosition → PairData d) := by infer_instance
    have : Finite (Position m → RowData fr) := by infer_instance
    show Finite ((fr.TablePosition → fr.TablePosition → PairData d) × (Position m → RowData fr))
    infer_instance
  have hTfin : Finite ↥T := Finite.of_injective enc henc
  refine ⟨Set.finite_coe_iff.mp hTfin, ?_⟩
  set r := fr.inactive.card with hr
  set n := Fintype.card (Position m) with hn
  have hTP : Nat.card fr.TablePosition = r + n := by
    simp only [Shape.TablePosition, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe,
      hr,
      hn]
  have hrowc : Nat.card (RowData fr) ≤ M ^ (1 + r) := by
    rw [hM, mul_pow, mul_pow, mul_pow, mul_pow]
    refine (Nat.card_prod _ _).le.trans (Nat.mul_le_mul (card_rowCode_le fr C₀ hsepc) ?_)
    refine (Nat.card_prod _ _).le.trans (Nat.mul_le_mul (card_rowCode_le fr C₀ hsepc) ?_)
    refine (Nat.card_prod _ _).le.trans (Nat.mul_le_mul (card_rowCode_le fr C₀ hsepc) ?_)
    exact (Nat.card_prod _ _).le.trans
      (Nat.mul_le_mul (card_rowCode_le fr C₀ hsepc) (card_rowCode_le fr C₀ hsepc))
  have hle : r + n ≤ (1 + n) * (1 + r) := by nlinarith
  calc T.ncard = Nat.card ↥T := (Nat.card_coe_set_eq T).symm
    _ ≤ Nat.card Tgt := Nat.card_le_card_of_injective enc henc
    _ = (A ^ (r + n)) ^ (r + n) * Nat.card (RowData fr) ^ n := by
      rw [show Nat.card Tgt = _ * _ from Nat.card_prod _ _, Nat.card_fun, Nat.card_fun,
        Nat.card_fun,
        hTP, Nat.card_eq_fintype_card (α := Position m)]
    _ ≤ (A ^ (r + n)) ^ (r + n) * (M ^ (1 + r)) ^ n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrowc n)
    _ ≤ A ^ ((1 + n) ^ 2 * (1 + r) ^ 2) * M ^ (n * (1 + r) ^ 2) := by
      rw [← pow_mul, ← pow_mul]
      refine Nat.mul_le_mul (Nat.pow_le_pow_right hA1 ?_) (Nat.pow_le_pow_right hM1 ?_)
      · calc (r + n) * (r + n) ≤ ((1 + n) * (1 + r)) * ((1 + n) * (1 + r)) :=
              Nat.mul_le_mul hle hle
          _ = (1 + n) ^ 2 * (1 + r) ^ 2 := by ring
      · calc (1 + r) * n = n * (1 + r) * 1 := by ring
          _ ≤ n * (1 + r) * (1 + r) := Nat.mul_le_mul_left _ (by omega)
          _ = n * (1 + r) ^ 2 := by ring
    _ = (A ^ ((1 + n) ^ 2) * M ^ n) ^ ((1 + r) ^ 2) := by
      rw [mul_pow (A ^ ((1 + n) ^ 2)) (M ^ n), ← pow_mul, ← pow_mul]

end B0199.Moment.Cube
