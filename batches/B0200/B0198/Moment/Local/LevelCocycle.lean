module

public import B0198.Moment.Local.LevelActions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters
open Topology Filter

variable {D : Datum} {k : ℕ} {d : LowDatum D} {v : Place D.F} {a₀ : SquareClass D.F}
  {η : Fin k → Gal(D.L/D.F) → ZMod 2} {f : Gal(D.L/D.F) → PrefixRing D d.lattice k}
  {Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D d.lattice k)} {a : Corner k → SquareClass D.F}
  {c : Corner k → decomposition D.L v → Residue D d.lattice (k + 1)}
  {C Cl : decomposition D.L v → GroupRing D d.lattice k (k + 4)}
  {q : Refinement (LevelModule D d.lattice k)}
  {Tm : decomposition D.L v → LevelModule D d.lattice k →+ LevelModule D d.lattice k}

theorem translate_fst {V : Type} [AddCommGroup V] (i : Bits) (x : Coefficients V) :
    (translate i x).1 = x.1 := by
  obtain ⟨f, y, z, e⟩ := x
  rfl

theorem translate_snd_fst {V : Type} [AddCommGroup V] (i : Bits) (x : Coefficients V) :
    (translate i x).2.1 = if i.u then x.1 - x.2.1 else x.2.1 := by
  obtain ⟨f, y, z, e⟩ := x
  rfl

theorem translate_snd_snd_fst {V : Type} [AddCommGroup V] (i : Bits) (x : Coefficients V) :
    (translate i x).2.2.1 = if i.a then x.1 - x.2.2.1 else x.2.2.1 := by
  obtain ⟨f, y, z, e⟩ := x
  rfl

theorem prefixAction_smul' {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T)
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (g : Gal(D.L/D.F)) (u : ZMod 2) (s : PrefixRing D T k) :
    prefixAction D T η g (u • s) = u • prefixAction D T η g s := by
  rcases zmod_two_cases u with rfl | rfl
  · rw [prefix_zero_smul, prefix_zero_smul, prefixAction_zero hT]
  · rw [prefix_one_smul, prefix_one_smul]

theorem bit_decide (u : ZMod 2) : bit (decide (u = 1)) = (u.val : R) := by
  revert u; decide

theorem interpolant_components
    (hCl : IsLocalInterpolant d k v a₀ (localVector η Z₁ Z₂) a c Cl)
    (hq : IsLevelStructure d.lattice v a₀ η q Tm) (g h : decomposition D.L v) :
    components (Cl (g * h)) = components (Cl g) + translate (cubeBits (localVector η Z₁ Z₂ g.1))
      (diagonalAction (Tm g) (components (Cl h))) := by
  have hT := lowDatum_stable d
  rw [hCl.2.1 g h, components_add (by omega), components_action hT (by omega),
    levelStructure_eq hT hq g]
  rfl

theorem difference_high (hk : 1 ≤ k) (hL : IsLocalData d k v a₀ η f Z₁ Z₂ a c C)
    (hCl : IsLocalInterpolant d k v a₀ (localVector η Z₁ Z₂) a c Cl) (g : decomposition D.L v) :
    coefficientsIn (highSubgroup D d.lattice k) (components (C g) - components (Cl g)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hCc, -⟩ := hL
  rw [← components_sub (by omega)]
  refine (corners_high hk (by omega) _ fun ε => ?_).1
  rw [specialization_sub, residueMap_sub (by omega), hCc, (hCl.2.2 ε).2, sub_self]

theorem defect_high (hk : 1 ≤ k) (hL : IsLocalData d k v a₀ η f Z₁ Z₂ a c C)
    (hq : IsLevelStructure d.lattice v a₀ η q Tm) (g h : decomposition D.L v) :
    Defect (highSubgroup D d.lattice k) (components (C g) +
      translate (cubeBits (localVector η Z₁ Z₂ g.1)) (diagonalAction (Tm g) (components (C h))) -
        components (C (g * h))) := by
  have hT := lowDatum_stable d
  obtain ⟨-, -, -, -, -, hfcr, hZ1, hZ2, hcal, hchar, -, hCc, hY0, hY1, hY2⟩ := hL
  have e : components (C g) + translate (cubeBits (localVector η Z₁ Z₂ g.1))
      (diagonalAction (Tm g) (components (C h))) - components (C (g * h)) =
      components (C g + groupRingAction a₀ (localVector η Z₁ Z₂ g.1) g.1 (C h) - C (g * h)) := by
    rw [components_sub (by omega), components_add (by omega), components_action hT (by omega),
      levelStructure_eq hT hq g]
    rfl
  have r0 : ∀ x, residueLevel (components (C x)).1 = f x.1 := fun x => funext (hY0 x)
  have r1 : ∀ x, residueLevel (components (C x)).2.1 = (Z₁ x.1).2.1 + (Z₁ x.1).2.2 • f x.1 :=
    fun x => funext (hY1 x)
  have r2 : ∀ x, residueLevel (components (C x)).2.2.1 = (Z₂ x.1).2.1 + (Z₂ x.1).2.2 • f x.1 :=
    fun x => funext (hY2 x)
  have rT : ∀ s, residueLevel (Tm g s) = prefixAction D d.lattice η g.1 (residueLevel s) := by
    intro s
    rw [levelStructure_eq hT hq g, residue_levelMap]
  have bu : (cubeBits (localVector η Z₁ Z₂ g.1)).u = decide ((Z₁ g.1).2.2 = 1) := rfl
  have ba : (cubeBits (localVector η Z₁ Z₂ g.1)).a = decide ((Z₂ g.1).2.2 = 1) := rfl
  have parity1 : residueLevel (components (C g) + translate (cubeBits (localVector η Z₁ Z₂ g.1))
      (diagonalAction (Tm g) (components (C h))) - components (C (g * h))).2.1 = 0 := by
    simp only [Prod.snd_sub, Prod.snd_add, Prod.fst_sub, Prod.fst_add]
    rw [residueLevel_sub, residueLevel_add, translate_snd_fst, bu]
    have key := coefficient_defect hT d rfl η f Z₁ g.1 h.1 (hfcr g h) (hZ1 g h)
    by_cases hu : (Z₁ g.1).2.2 = 1
    · simp only [decide_eq_true hu, ↓reduceIte]
      rw [residueLevel_sub]
      change residueLevel (components (C g)).2.1 + (residueLevel (Tm g (components (C h)).1) -
          residueLevel (Tm g (components (C h)).2.1)) -
            residueLevel (components (C (g * h))).2.1 = 0
      simp only [rT, r0, r1]
      simpa [hu] using key
    · simp only [decide_eq_false hu, Bool.false_eq_true, ↓reduceIte]
      change residueLevel (components (C g)).2.1 + residueLevel (Tm g (components (C h)).2.1) -
          residueLevel (components (C (g * h))).2.1 = 0
      simp only [rT, r1]
      simpa [hu] using key
  have parity2 : residueLevel (components (C g) + translate (cubeBits (localVector η Z₁ Z₂ g.1))
      (diagonalAction (Tm g) (components (C h))) - components (C (g * h))).2.2.1 = 0 := by
    simp only [Prod.snd_sub, Prod.snd_add, Prod.fst_sub, Prod.fst_add]
    rw [residueLevel_sub, residueLevel_add, translate_snd_snd_fst, ba]
    have key := coefficient_defect hT d rfl η f Z₂ g.1 h.1 (hfcr g h) (hZ2 g h)
    by_cases hu : (Z₂ g.1).2.2 = 1
    · simp only [decide_eq_true hu, ↓reduceIte]
      rw [residueLevel_sub]
      change residueLevel (components (C g)).2.2.1 + (residueLevel (Tm g (components (C h)).1) -
          residueLevel (Tm g (components (C h)).2.2.1)) -
            residueLevel (components (C (g * h))).2.2.1 = 0
      simp only [rT, r0, r2]
      simpa [hu] using key
    · simp only [decide_eq_false hu, Bool.false_eq_true, ↓reduceIte]
      change residueLevel (components (C g)).2.2.1 + residueLevel (Tm g (components (C h)).2.2.1) -
          residueLevel (components (C (g * h))).2.2.1 = 0
      simp only [rT, r2]
      simpa [hu] using key
  rw [e]
  refine defect_of_corners hk (by omega) _ (fun ε => ?_) ?_ ?_
  · rw [specialization_sub, specialization_add,
      specialization_corner hT ε a₀ (a ε) (localVector η Z₁ Z₂ g.1) g.1 (hchar ε g),
      residueMap_sub (by omega), residueMap_add (by omega), residueMap_twisted hT (by omega),
      hCc, hCc, hCc, ← (localAllowed_crossed d (k + 1) (a ε) v (hcal ε)).2 g h, sub_self]
  · rw [← e]
    exact congrFun parity1 0
  · rw [← e]
    exact congrFun parity2 0

theorem centre_law (hk : 1 ≤ k) (hL : IsLocalData d k v a₀ η f Z₁ Z₂ a c C)
    (hq : IsLevelStructure d.lattice v a₀ η q Tm) (g h : decomposition D.L v) :
    2 * ((Z₁ (g * h).1).1.val : R) = 2 * centre q (cubeBits (localVector η Z₁ Z₂ h.1))
      (components (C g)) (diagonalAction (Tm g) (components (C h))) ((Z₁ g.1).1.val : R)
        ((Z₁ h.1).1.val : R) := by
  have hT := lowDatum_stable d
  obtain ⟨-, -, -, -, -, -, hZ1, -, -, -, -, -, hY0, hY1, -⟩ := hL
  have r0 : ∀ x, residueLevel (components (C x)).1 = f x.1 := fun x => funext (hY0 x)
  have r1 : ∀ x, residueLevel (components (C x)).2.1 = (Z₁ x.1).2.1 + (Z₁ x.1).2.2 • f x.1 :=
    fun x => funext (hY1 x)
  have rT : ∀ s, residueLevel (Tm g s) = prefixAction D d.lattice η g.1 (residueLevel s) := by
    intro s
    rw [levelStructure_eq hT hq g, residue_levelMap]
  unfold centre
  rw [hq.1, hq.1, hq.2.1]
  have expand : ∀ A B P b P2 Q : R,
      2 * (A + B - P - b * (P2 + Q)) = 2 * A + 2 * B - 2 * P - b * (2 * P2 + 2 * Q) := by
    intros
    ring
  rw [expand, two_levelPairing hT, two_levelPairing hT, two_levelQuadratic hT (by omega)]
  change twice (Z₁ (g * h).1).1 = twice (Z₁ g.1).1 + twice (Z₁ h.1).1 -
    twice (prefixPairing D d.lattice (residueLevel (components (C g)).1)
      (residueLevel (Tm g (components (C h)).2.1))) -
    bit (decide ((Z₁ h.1).2.2 = 1)) *
      (twice (prefixPairing D d.lattice (residueLevel (components (C g)).1)
        (residueLevel (Tm g (components (C h)).1))) +
      twice (prefixQuadratic D d.lattice (residueLevel (components (C g)).1)))
  rw [rT, rT, r0, r0, r1, prefixAction_add hT, prefixAction_smul' hT, coefficient_pairing hT,
    bit_decide]
  have rc := coefficient_centre d η f Z₁ g.1 h.1 (hZ1 g h)
  rw [show (Z₁ (g * h).1).1 = _ from rc]
  generalize (Z₁ g.1).1 = A
  generalize (Z₁ h.1).1 = B
  generalize prefixPairing D d.lattice (f g.1) (prefixAction D d.lattice η g.1 (Z₁ h.1).2.1) = P
  generalize prefixPairing D d.lattice (f g.1) (prefixAction D d.lattice η g.1 (f h.1)) = P2
  generalize prefixQuadratic D d.lattice (f g.1) = Q
  generalize (Z₁ h.1).2.2 = u
  revert A B P P2 Q u
  decide

theorem level_eventually (hq : IsLevelStructure d.lattice v a₀ η q Tm)
    (hη : ∀ i, IsLocallyConstant fun g : decomposition D.L v => η i g.1)
    (g₀ : decomposition D.L v) (t : LevelModule D d.lattice k) :
    ∀ᶠ g in 𝓝 g₀, Tm g t = Tm g₀ t := by
  have hT := lowDatum_stable d
  have hw : ∀ᶠ g in 𝓝 g₀, ∀ i, η i g.1 = η i g₀.1 :=
    Filter.eventually_all.mpr fun i => (IsLocallyConstant.iff_eventually_eq _).mp (hη i) g₀
  have ht : ∀ᶠ g in 𝓝 g₀, ∀ e : Fin k → ZMod 2,
      twistedAction D d.lattice 2 a₀ g.1 (t (e + fun i => η i g₀.1)) =
        twistedAction D d.lattice 2 a₀ g₀.1 (t (e + fun i => η i g₀.1)) :=
    Filter.eventually_all.mpr fun e => (IsLocallyConstant.iff_eventually_eq _).mp
      ((twistedAction_orbit d a₀ 2 _).comp_continuous continuous_subtype_val) g₀
  filter_upwards [hw, ht] with g h1 h2
  rw [levelStructure_eq hT hq g, levelStructure_eq hT hq g₀]
  funext e
  rw [levelMap_apply, levelMap_apply]
  have : (fun i => η i g.1) = fun i => η i g₀.1 := funext h1
  rw [this]
  exact h2 e

theorem levelCochain_locallyConstant (hL : IsLocalData d k v a₀ η f Z₁ Z₂ a c C)
    (hCl : IsLocallyConstant Cl) (hq : IsLevelStructure d.lattice v a₀ η q Tm) :
    IsLocallyConstant (Function.uncurry (levelCochain q Tm (fun g => (Z₁ g.1).2.2)
      (fun g => (Z₂ g.1).2.2) (fun g => (Z₁ g.1).1) C Cl)) := by
  obtain ⟨hηlc, -, hZ1lc, hZ2lc, -, -, -, -, -, -, hClc, -⟩ := hL
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨g₀, h₀⟩
  have ev : ∀ {Y : Type} (F : decomposition D.L v → Y), IsLocallyConstant F →
      (∀ᶠ p in 𝓝 (g₀, h₀), F p.1 = F g₀) ∧ (∀ᶠ p in 𝓝 (g₀, h₀), F p.2 = F h₀) ∧
        ∀ᶠ p in 𝓝 (g₀, h₀), F (p.1 * p.2) = F (g₀ * h₀) := by
    intro Y F hF
    refine ⟨(continuous_fst.tendsto (g₀, h₀)).eventually
        ((IsLocallyConstant.iff_eventually_eq _).mp hF g₀),
      (continuous_snd.tendsto (g₀, h₀)).eventually
        ((IsLocallyConstant.iff_eventually_eq _).mp hF h₀),
      (continuous_mul.tendsto (g₀, h₀)).eventually
        ((IsLocallyConstant.iff_eventually_eq _).mp hF (g₀ * h₀))⟩
  obtain ⟨c1, c2, c3⟩ := ev C hClc
  obtain ⟨l1, -, -⟩ := ev Cl hCl
  obtain ⟨z1, z1', -⟩ := ev _ hZ1lc
  obtain ⟨z2, z2', -⟩ := ev _ hZ2lc
  have tm : ∀ t, ∀ᶠ p in 𝓝 (g₀, h₀), Tm p.1 t = Tm g₀ t := fun t =>
    (continuous_fst.tendsto (g₀, h₀)).eventually (level_eventually hq hηlc g₀ t)
  filter_upwards [c1, c2, c3, l1, z1, z1', z2, z2', tm (components (C h₀)).1,
    tm (components (C h₀)).2.1, tm (components (C h₀)).2.2.1, tm (components (C h₀)).2.2.2]
    with p e1 e2 e3 e4 e5 e6 e7 e8 t1 t2 t3 t4
  change levelCochain q Tm _ _ _ C Cl p.1 p.2 = levelCochain q Tm _ _ _ C Cl g₀ h₀
  unfold levelCochain transportedCochain
  beta_reduce at e5 e6 e7 e8 ⊢
  have hd : diagonalAction (Tm p.1) (components (C h₀)) =
      diagonalAction (Tm g₀) (components (C h₀)) := Prod.ext t1 (Prod.ext t2 (Prod.ext t3 t4))
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, hd]

theorem levelCochain_eq (g h : decomposition D.L v) :
    levelCochain q Tm (fun g => (Z₁ g.1).2.2) (fun g => (Z₂ g.1).2.2) (fun g => (Z₁ g.1).1) C Cl
      g h = transportedCochain q Tm (fun g => cubeBits (localVector η Z₁ Z₂ g.1))
        (fun g => components (C g)) (fun g => components (Cl g)) (fun g => ((Z₁ g.1).1.val : R))
          g h :=
  rfl

theorem level_laws (hk : 5 ≤ k)
    (hη : ∀ (g h : decomposition D.L v) i, η i (g * h).1 = η i g.1 + η i h.1)
    (hq : IsLevelStructure d.lattice v a₀ η q Tm) :
    Isotropic q (highSubgroup D d.lattice k) ∧ (∀ g h t, Tm (g * h) t = Tm g (Tm h t)) ∧
      (∀ g t, q.Q (Tm g t) = cyclotomicFour (D := D) g.1 * q.Q t) ∧
        ∀ g t, t ∈ highSubgroup D d.lattice k → Tm g t ∈ highSubgroup D d.lattice k := by
  have hT := lowDatum_stable d
  refine ⟨fun s hs => ?_, fun g h t => ?_, fun g t => ?_, fun g t ht => ?_⟩
  · rw [hq.2.1]
    exact highSubgroup_isotropic hT hk s hs
  · rw [levelStructure_eq hT hq, levelStructure_eq hT hq, levelStructure_eq hT hq]
    have e : (fun i => η i (g * h).1) = (fun i => η i g.1) + fun i => η i h.1 :=
      funext fun i => hη g h i
    rw [e]
    exact levelMap_mul hT a₀ _ _ g.1 h.1 t
  · rw [hq.2.1, hq.2.1, levelStructure_eq hT hq]
    exact levelQuadratic_levelMap hT (by omega) a₀ _ g.1 t
  · rw [levelStructure_eq hT hq]
    exact levelMap_high hT a₀ _ g.1 ht

set_option maxHeartbeats 1600000 in
theorem level_cocycle_identity (hk : 7 ≤ k) (hL : IsLocalData d k v a₀ η f Z₁ Z₂ a c C)
    (hCl : IsLocalInterpolant d k v a₀ (localVector η Z₁ Z₂) a c Cl)
    (hq : IsLevelStructure d.lattice v a₀ η q Tm) (g h l : decomposition D.L v) :
    cyclotomicFour (D := D) g.1 *
      transportedCochain q Tm (fun g => cubeBits (localVector η Z₁ Z₂ g.1))
      (fun g => components (C g)) (fun g => components (Cl g)) (fun g => ((Z₁ g.1).1.val : R)) h l -
    transportedCochain q Tm (fun g => cubeBits (localVector η Z₁ Z₂ g.1))
      (fun g => components (C g)) (fun g => components (Cl g)) (fun g => ((Z₁ g.1).1.val : R))
        (g * h) l +
    transportedCochain q Tm (fun g => cubeBits (localVector η Z₁ Z₂ g.1))
      (fun g => components (C g)) (fun g => components (Cl g)) (fun g => ((Z₁ g.1).1.val : R))
        g (h * l) -
    transportedCochain q Tm (fun g => cubeBits (localVector η Z₁ Z₂ g.1))
      (fun g => components (C g)) (fun g => components (Cl g)) (fun g => ((Z₁ g.1).1.val : R))
        g h = 0 := by
  obtain ⟨iso, hTm, hQ, hΛ⟩ := level_laws (by omega) hL.2.2.2.2.1 hq
  let i : decomposition D.L v → Bits := fun g => cubeBits (localVector η Z₁ Z₂ g.1)
  let X : decomposition D.L v → Coefficients (LevelModule D d.lattice k) :=
    fun g => components (C g)
  let c' : decomposition D.L v → Coefficients (LevelModule D d.lattice k) :=
    fun g => components (Cl g)
  let α : decomposition D.L v → R := fun g => ((Z₁ g.1).1.val : R)
  let u : decomposition D.L v → R := fun g => cyclotomicFour g.1
  have hbits : ∀ g h, i (g * h) = compose (i g) (i h) := by
    intro g h
    exact (congrArg cubeBits (localVector_mul hL g h)).trans (cubeBits_add _ _)
  have hu : ∀ g, 2 * u g = 2 := fun g => two_mul_cyclotomicFour g.1
  have hcr : ∀ g h, c' (g * h) = c' g + translate (i g) (diagonalAction (Tm g) (c' h)) :=
    interpolant_components hCl hq
  have hXc : ∀ g, coefficientsIn (highSubgroup D d.lattice k) (X g - c' g) :=
    difference_high (by omega) hL hCl
  have hdef : ∀ g h, Defect (highSubgroup D d.lattice k)
      (X g + translate (i g) (diagonalAction (Tm g) (X h)) - X (g * h)) :=
    defect_high (by omega) hL hq
  have hcen : ∀ g h, 2 * α (g * h) =
      2 * centre q (i h) (X g) (diagonalAction (Tm g) (X h)) (α g) (α h) :=
    centre_law (by omega) hL hq
  have key := twisted_local_cocycle q (highSubgroup D d.lattice k) iso i Tm u hbits hTm hu hQ hΛ
    X c' α hcr hXc hdef hcen
  exact key g h l

theorem level_cocycle (hk : 7 ≤ k) (hL : IsLocalData d k v a₀ η f Z₁ Z₂ a c C)
    (hCl : IsLocalInterpolant d k v a₀ (localVector η Z₁ Z₂) a c Cl)
    (hq : IsLevelStructure d.lattice v a₀ η q Tm) :
    B0198.Cohomology.IsTwoCocycle (unitCochain D v (levelCochain q Tm
      (fun g => (Z₁ g.1).2.2) (fun g => (Z₂ g.1).2.2) (fun g => (Z₁ g.1).1) C Cl)) :=
  unit_cocycle v _ (levelCochain_locallyConstant hL hCl.1 hq) fun g h l =>
    level_cocycle_identity hk hL hCl hq g h l

end B0198.Moment.Local
