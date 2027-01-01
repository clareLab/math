module

public import B0198.Moment.Local.LevelCocycle
public import B0198.Moment.Local.LocalInterpolants
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters

variable {D : Datum} {k : ℕ}

theorem eq_zero_of_self_add {M : Type} [AddCommGroup M] {x : M} (h : x = x + x) : x = 0 := by
  have := congrArg (· - x) h
  simpa using this.symm

noncomputable def ringActionHom {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) {v : Place D.F}
    {n : ℕ} (a₀ : SquareClass D.F) (w : Gal(D.L/D.F) → CubeGroup k)
    (hw : ∀ g h : decomposition D.L v, w (g * h).1 = w g.1 + w h.1) :
    decomposition D.L v →* AddMonoid.End (GroupRing D T k n) where
  toFun g := groupRingHom hT a₀ (w g.1) g.1
  map_one' := by
    have h1 : w (1 : decomposition D.L v).1 = 0 := eq_zero_of_self_add (by
      have := hw 1 1
      rwa [mul_one] at this)
    refine DFunLike.ext _ _ fun x => ?_
    change groupRingAction a₀ (w (1 : decomposition D.L v).1) 1 x = x
    rw [h1]
    exact groupRingAction_zero hT a₀ x
  map_mul' g h := by
    refine DFunLike.ext _ _ fun x => ?_
    change groupRingAction a₀ (w (g * h).1) (g * h).1 x =
      groupRingAction a₀ (w g.1) g.1 (groupRingAction a₀ (w h.1) h.1 x)
    rw [hw]
    exact groupRingAction_mul hT a₀ _ _ g.1 h.1 x

theorem specialization_single {T : Set (Space D.n)} {n : ℕ} (ε : Corner k)
    (x : Residue D T n) : specialization ε (Pi.single 0 x : GroupRing D T k n) = x := by
  unfold specialization
  rw [Finset.sum_eq_single 0]
  · rw [Pi.single_eq_same, cornerSign_zero, one_smul]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ 0) h

theorem groupRingAction_single {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) {n : ℕ}
    (a₀ : SquareClass D.F) (g : Gal(D.L/D.F)) (x : Residue D T n) :
    groupRingAction a₀ (0 : CubeGroup k) g (Pi.single 0 x : GroupRing D T k n) =
      Pi.single 0 (twistedAction D T n a₀ g x) := by
  funext e
  unfold groupRingAction
  rw [add_zero]
  by_cases he : e = 0
  · subst he
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne he]
    exact (actionLaws hT.2 n a₀).2.2.1 g

theorem components_single {T : Set (Space D.n)} {n : ℕ} (hn : 2 ≤ n) (x : Residue D T n) :
    components (Pi.single 0 x : GroupRing D T k n) =
      ((components (Pi.single 0 x : GroupRing D T k n)).1, 0, 0, 0) := by
  have ne : ∀ (e : Fin k → ZMod 2) (b : ZMod 2), ((e, 1, b) : CubeGroup k) ≠ 0 := by
    intro e b h
    have := congrArg (fun w : CubeGroup k => w.2.1) h
    exact one_ne_zero this
  have ne' : ∀ e : Fin k → ZMod 2, ((e, 0, 1) : CubeGroup k) ≠ 0 := by
    intro e h
    have := congrArg (fun w : CubeGroup k => w.2.2) h
    exact one_ne_zero this
  refine Prod.ext rfl (Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_)
    (funext fun e => ?_)))
  · change residueMap D T n 2 ((Pi.single (0 : CubeGroup k) x : GroupRing D T k n) (e, 1, 0) +
      (Pi.single (0 : CubeGroup k) x : GroupRing D T k n) (e, 1, 1)) = 0
    rw [Pi.single_eq_of_ne (ne e 0), Pi.single_eq_of_ne (ne e 1), add_zero,
      residueMap_zero hn]
  · change residueMap D T n 2 ((Pi.single (0 : CubeGroup k) x : GroupRing D T k n) (e, 0, 1) +
      (Pi.single (0 : CubeGroup k) x : GroupRing D T k n) (e, 1, 1)) = 0
    rw [Pi.single_eq_of_ne (ne' e), Pi.single_eq_of_ne (ne e 1), add_zero, residueMap_zero hn]
  · change residueMap D T n 2 ((Pi.single (0 : CubeGroup k) x : GroupRing D T k n) (e, 1, 1)) = 0
    rw [Pi.single_eq_of_ne (ne e 1), residueMap_zero hn]

theorem defect_zero {V : Type} [AddCommGroup V] (L : AddSubgroup V) : Defect L 0 :=
  ⟨zero_mem L, zero_mem L, zero_mem L, zero_mem L, add_zero 0, add_zero 0, add_zero 0⟩

theorem constant_local_entry_at_level (hcol : Main.LocalColumnLaws) :
    ConstantLocalEntryAtLevel := by
  intro D d k hk v a₀ η f Z₁ Z₂ a c C hL hvan hsame
  have hT := lowDatum_stable d
  have hL' := hL
  obtain ⟨-, -, -, -, hηadd, -, -, -, hcal, hchar, hClc, hCc, -, hY1, hY2⟩ := hL'
  have hw0 : ∀ g : decomposition D.L v, localVector η Z₁ Z₂ g.1 = 0 := fun g => by
    obtain ⟨h1, h2, h3⟩ := hvan g
    refine Prod.ext (funext fun i => h1 i) (Prod.ext ?_ ?_)
    · change (Z₁ g.1).2.2 = 0
      rw [h2]
      rfl
    · change (Z₂ g.1).2.2 = 0
      rw [h3]
      rfl
  have hχ : ∀ ε (g : decomposition D.L v),
      quadraticCharacter D.L (a ε) g.1 = quadraticCharacter D.L a₀ g.1 := fun ε g => by
    apply Units.ext
    have := hchar ε g
    rw [show differenceVector η (fun g => (Z₁ g).2.2) (fun g => (Z₂ g).2.2) g.1 = 0 from hw0 g,
      cornerSign_zero, mul_one] at this
    exact this
  let ε₀ : Corner k := (fun _ => false, false, false)
  have hc0 : c ε₀ ∈ localAllowed d (k + 1) a₀ v := by
    rw [← localAllowed_congr d (k + 1) v (hχ ε₀)]
    exact hcal ε₀
  let A := ringActionHom (n := k + 4) hT a₀ (localVector η Z₁ Z₂) (localVector_mul hL)
  let e : Residue D d.lattice (k + 4) →+ GroupRing D d.lattice k (k + 4) :=
    AddMonoidHom.single (fun _ : CubeGroup k => Residue D d.lattice (k + 4)) 0
  obtain ⟨y, -, -, hlc, hcr, hcor⟩ := constant_local_interpolant hcol D d (k + 1) (by omega) v a₀
    A a (fun ε => specializationHom ε) e (fun ε g => hχ ε g)
    (fun ε x => specialization_single ε x)
    (fun g x => by
      change groupRingAction a₀ (localVector η Z₁ Z₂ g.1) g.1 (Pi.single 0 x) = Pi.single 0 _
      rw [hw0 g]
      exact groupRingAction_single hT a₀ g.1 x)
    (c ε₀) hc0
  let Cl : decomposition D.L v → GroupRing D d.lattice k (k + 4) := fun g => e (y g)
  have hCl : IsLocalInterpolant d k v a₀ (localVector η Z₁ Z₂) a c Cl :=
    ⟨hlc, hcr, fun ε => ⟨(hcor ε).1, fun g => ((hcor ε).2 g).trans (hsame ε₀ ε g)⟩⟩
  refine ⟨Cl, hCl, fun q Tm hq => ⟨level_cocycle hk hL hCl hq, ?_⟩⟩
  obtain ⟨iso, hTm, hQ, hΛ⟩ := level_laws (by omega) hηadd hq
  let i : decomposition D.L v → Bits := fun g => cubeBits (localVector η Z₁ Z₂ g.1)
  let X : decomposition D.L v → Coefficients (LevelModule D d.lattice k) :=
    fun g => components (C g)
  let c' : decomposition D.L v → Coefficients (LevelModule D d.lattice k) :=
    fun g => components (Cl g)
  let α : decomposition D.L v → R := fun g => ((Z₁ g.1).1.val : R)
  have hi : ∀ g, i g = ⟨false, false⟩ := fun g => by
    change cubeBits (localVector η Z₁ Z₂ g.1) = _
    rw [hw0 g]
    rfl
  have hcr' := interpolant_components hCl hq
  have hc'1 : ∀ g, c' g = ((c' g).1, 0, 0, 0) := fun g => components_single (by omega) (y g)
  have hE : ∀ g, Defect (highSubgroup D d.lattice k) (X g - c' g) := by
    intro g
    rw [show X g - c' g = components (C g - Cl g) from (components_sub (by omega) _ _).symm]
    refine defect_of_corners (by omega) (by omega) _ (fun ε => ?_) ?_ ?_
    · rw [specialization_sub, residueMap_sub (by omega), hCc, (hCl.2.2 ε).2, sub_self]
    · rw [components_sub (by omega)]
      change residueMap D d.lattice 2 1 ((components (C g)).2.1 0 - (c' g).2.1 0) = 0
      rw [hc'1, residueMap_sub (by omega), hY1, (hvan g).2.1]
      change (0 : Residue D d.lattice 1) + (0 : ZMod 2) • f g.1 0 -
        residueMap D d.lattice 2 1 0 = 0
      rw [show (0 : ZMod 2) • f g.1 0 = 0 from zero_nsmul _, add_zero, residueMap_zero (by omega),
        sub_zero]
    · rw [components_sub (by omega)]
      change residueMap D d.lattice 2 1 ((components (C g)).2.2.1 0 - (c' g).2.2.1 0) = 0
      rw [hc'1, residueMap_sub (by omega), hY2, (hvan g).2.2]
      change (0 : Residue D d.lattice 1) + (0 : ZMod 2) • f g.1 0 -
        residueMap D d.lattice 2 1 0 = 0
      rw [show (0 : ZMod 2) • f g.1 0 = 0 from zero_nsmul _, add_zero, residueMap_zero (by omega),
        sub_zero]
  have rep := twisted_local_replacement q (highSubgroup D d.lattice k) iso i Tm
    (fun g => cyclotomicFour g.1) (fun g => two_mul_cyclotomicFour g.1) hQ hΛ X c'
    (fun g => X g - c' g) α (difference_high (by omega) hL hCl) (defect_high (by omega) hL hq) hE
  have hXE : (X - fun g => X g - c' g) = c' := funext fun g => sub_sub_cancel _ _
  obtain ⟨b, hb, hbJ⟩ := twisted_constant_local_entry q (highSubgroup D d.lattice k) iso i Tm
    (fun g => cyclotomicFour g.1) hi (fun g => two_mul_cyclotomicFour g.1) hQ hΛ c' c' α
    (hlc.comp components) (hlc.comp components) hcr' hc'1
    (fun g => by rw [sub_self]; exact defect_zero _)
    (fun g h => by
      rw [show c' (g * h) = c' g + translate (i g) (diagonalAction (Tm g) (c' h)) from hcr' g h,
        sub_self]
      exact defect_zero _)
  refine unit_boundary v _ (fun g => b g - pair q (X g) (X g - c' g))
    (hb.sub ((hClc.prodMk hlc).comp fun p => pair q (components p.1)
      (components p.1 - components p.2))) fun g h => ?_
  have e1 := rep g h
  rw [hXE] at e1
  have hJ : levelCochain q Tm (fun g => (Z₁ g.1).2.2) (fun g => (Z₂ g.1).2.2)
      (fun g => (Z₁ g.1).1) C Cl g h = transportedCochain q Tm i X c' α g h :=
    levelCochain_eq g h
  rw [hJ]
  linear_combination e1 + hbJ g h

end B0198.Moment.Local
