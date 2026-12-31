module

public import B0198.Moment.Local.LevelCocycle
public import B0198.Moment.Cube.CornerPairing

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField B0198.RamifiedCharacters
open Topology Filter

variable {D : Datum} {k : ℕ}

def IsCubeData (d : LowDatum D) (k : ℕ) (a₀ : SquareClass D.F)
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D d.lattice k))
    (a : Local.Corner k → SquareClass D.F)
    (c : Local.Corner k → Gal(D.L/D.F) → Residue D d.lattice (k + 1))
    (C : Gal(D.L/D.F) → Local.GroupRing D d.lattice k (k + 4)) : Prop :=
  (∀ i, IsLocallyConstant (η i)) ∧ IsLocallyConstant f ∧ IsLocallyConstant Z₁ ∧
  IsLocallyConstant Z₂ ∧ (∀ g h i, η i (g * h) = η i g + η i h) ∧
  (∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h)) ∧
  (∀ g h, Z₁ (g * h) = Z₁ g + extensionAction d η f g (Z₁ h)) ∧
  (∀ g h, Z₂ (g * h) = Z₂ g + extensionAction d η f g (Z₂ h)) ∧
  (∀ ε, c ε ∈ representatives d (k + 1) (a ε)) ∧
  (∀ ε g, ((quadraticCharacter D.L (a ε) g : ℤˣ) : ℤ) =
    ((quadraticCharacter D.L a₀ g : ℤˣ) : ℤ) *
      Local.cornerSign ε (Local.localVector η Z₁ Z₂ g)) ∧
  IsLocallyConstant C ∧
  (∀ ε g, residueMap D d.lattice (k + 4) (k + 1) (Local.specialization ε (C g)) = c ε g) ∧
  (∀ g e, residueMap D d.lattice 2 1 ((Local.components (C g)).1 e) = f g e) ∧
  (∀ g e, residueMap D d.lattice 2 1 ((Local.components (C g)).2.1 e) =
    (Z₁ g).2.1 e + (Z₁ g).2.2 • f g e) ∧
  ∀ g e, residueMap D d.lattice 2 1 ((Local.components (C g)).2.2.1 e) =
    (Z₂ g).2.1 e + (Z₂ g).2.2 • f g e

def levelHom (d : LowDatum D) (a₀ : SquareClass D.F) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (g : Gal(D.L/D.F)) : Local.LevelModule D d.lattice k →+ Local.LevelModule D d.lattice k :=
  Local.levelMap (Local.lowDatum_stable d) a₀ (fun i => η i g) g

def cubeDefect (d : LowDatum D) (a₀ : SquareClass D.F) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D d.lattice k))
    (C : Gal(D.L/D.F) → Local.GroupRing D d.lattice k (k + 4)) (g h : Gal(D.L/D.F)) :
    Coefficients (Local.LevelModule D d.lattice k) :=
  Local.components (C g) + translate (Local.cubeBits (Local.localVector η Z₁ Z₂ g))
    (diagonalAction (levelHom d a₀ η g) (Local.components (C h))) - Local.components (C (g * h))

def cubeCochain (d : LowDatum D) (q : Refinement (Local.LevelModule D d.lattice k))
    (a₀ : SquareClass D.F) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D d.lattice k))
    (C : Gal(D.L/D.F) → Local.GroupRing D d.lattice k (k + 4)) (g h : Gal(D.L/D.F)) : R :=
  cochain q (Local.cubeBits (Local.localVector η Z₁ Z₂ g))
    (Local.cubeBits (Local.localVector η Z₁ Z₂ h)) (Local.components (C g))
    (diagonalAction (levelHom d a₀ η g) (Local.components (C h)))
    (cubeDefect d a₀ η Z₁ Z₂ C g h) ((Z₁ g).1.val : R)

variable {d : LowDatum D} {a₀ : SquareClass D.F} {η : Fin k → Gal(D.L/D.F) → ZMod 2}
  {f : Gal(D.L/D.F) → PrefixRing D d.lattice k}
  {Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D d.lattice k)}
  {a : Local.Corner k → SquareClass D.F}
  {c : Local.Corner k → Gal(D.L/D.F) → Residue D d.lattice (k + 1)}
  {C : Gal(D.L/D.F) → Local.GroupRing D d.lattice k (k + 4)}

theorem components_cubeDefect (g h : Gal(D.L/D.F)) :
    cubeDefect d a₀ η Z₁ Z₂ C g h = Local.components (C g +
      Local.groupRingAction a₀ (Local.localVector η Z₁ Z₂ g) g (C h) - C (g * h)) := by
  have hT := Local.lowDatum_stable d
  rw [Local.components_sub (by omega), Local.components_add (by omega),
    Local.components_action hT (by omega)]
  rfl

theorem IsCubeData.localVector_mul (hG : IsCubeData d k a₀ η f Z₁ Z₂ a c C)
    (g h : Gal(D.L/D.F)) :
    Local.localVector η Z₁ Z₂ (g * h) = Local.localVector η Z₁ Z₂ g + Local.localVector η Z₁ Z₂ h :=
  Prod.ext (funext fun i => hG.2.2.2.2.1 g h i)
    (Prod.ext (Local.extension_third η f Z₁ (hG.2.2.2.2.2.2.1 g h))
      (Local.extension_third η f Z₂ (hG.2.2.2.2.2.2.2.1 g h)))

theorem IsCubeData.defect (hk : 1 ≤ k) (hG : IsCubeData d k a₀ η f Z₁ Z₂ a c C)
    (g h : Gal(D.L/D.F)) :
    Defect (Local.highSubgroup D d.lattice k) (cubeDefect d a₀ η Z₁ Z₂ C g h) := by
  have hT := Local.lowDatum_stable d
  obtain ⟨-, -, -, -, -, hfcr, hZ1, hZ2, hc, hchar, -, hCc, hY0, hY1, hY2⟩ := hG
  have r0 : ∀ x, Local.residueLevel (Local.components (C x)).1 = f x := fun x => funext (hY0 x)
  have r1 : ∀ x, Local.residueLevel (Local.components (C x)).2.1 =
      (Z₁ x).2.1 + (Z₁ x).2.2 • f x := fun x => funext (hY1 x)
  have r2 : ∀ x, Local.residueLevel (Local.components (C x)).2.2.1 =
      (Z₂ x).2.1 + (Z₂ x).2.2 • f x := fun x => funext (hY2 x)
  have rT : ∀ s, Local.residueLevel (levelHom d a₀ η g s) =
      prefixAction D d.lattice η g (Local.residueLevel s) := fun s =>
    Local.residue_levelMap hT a₀ η g s
  have bu : (Local.cubeBits (Local.localVector η Z₁ Z₂ g)).u = decide ((Z₁ g).2.2 = 1) := rfl
  have ba : (Local.cubeBits (Local.localVector η Z₁ Z₂ g)).a = decide ((Z₂ g).2.2 = 1) := rfl
  have parity1 : Local.residueLevel (cubeDefect d a₀ η Z₁ Z₂ C g h).2.1 = 0 := by
    unfold cubeDefect
    simp only [Prod.snd_sub, Prod.snd_add, Prod.fst_sub, Prod.fst_add]
    rw [Local.residueLevel_sub, Local.residueLevel_add, Local.translate_snd_fst, bu]
    have key := Local.coefficient_defect hT d rfl η f Z₁ g h (hfcr g h) (hZ1 g h)
    by_cases hu : (Z₁ g).2.2 = 1
    · simp only [decide_eq_true hu, ↓reduceIte]
      rw [Local.residueLevel_sub]
      change Local.residueLevel (Local.components (C g)).2.1 +
          (Local.residueLevel (levelHom d a₀ η g (Local.components (C h)).1) -
          Local.residueLevel (levelHom d a₀ η g (Local.components (C h)).2.1)) -
            Local.residueLevel (Local.components (C (g * h))).2.1 = 0
      simp only [rT, r0, r1]
      simpa [hu] using key
    · simp only [decide_eq_false hu, Bool.false_eq_true, ↓reduceIte]
      change Local.residueLevel (Local.components (C g)).2.1 +
          Local.residueLevel (levelHom d a₀ η g (Local.components (C h)).2.1) -
          Local.residueLevel (Local.components (C (g * h))).2.1 = 0
      simp only [rT, r1]
      simpa [hu] using key
  have parity2 : Local.residueLevel (cubeDefect d a₀ η Z₁ Z₂ C g h).2.2.1 = 0 := by
    unfold cubeDefect
    simp only [Prod.snd_sub, Prod.snd_add, Prod.fst_sub, Prod.fst_add]
    rw [Local.residueLevel_sub, Local.residueLevel_add, Local.translate_snd_snd_fst, ba]
    have key := Local.coefficient_defect hT d rfl η f Z₂ g h (hfcr g h) (hZ2 g h)
    by_cases hu : (Z₂ g).2.2 = 1
    · simp only [decide_eq_true hu, ↓reduceIte]
      rw [Local.residueLevel_sub]
      change Local.residueLevel (Local.components (C g)).2.2.1 +
          (Local.residueLevel (levelHom d a₀ η g (Local.components (C h)).1) -
          Local.residueLevel (levelHom d a₀ η g (Local.components (C h)).2.2.1)) -
            Local.residueLevel (Local.components (C (g * h))).2.2.1 = 0
      simp only [rT, r0, r2]
      simpa [hu] using key
    · simp only [decide_eq_false hu, Bool.false_eq_true, ↓reduceIte]
      change Local.residueLevel (Local.components (C g)).2.2.1 +
          Local.residueLevel (levelHom d a₀ η g (Local.components (C h)).2.2.1) -
          Local.residueLevel (Local.components (C (g * h))).2.2.1 = 0
      simp only [rT, r2]
      simpa [hu] using key
  rw [components_cubeDefect]
  refine Local.defect_of_corners hk (by omega) _ (fun ε => ?_) ?_ ?_
  · rw [Local.specialization_sub, Local.specialization_add,
      Local.specialization_corner hT ε a₀ (a ε) (Local.localVector η Z₁ Z₂ g) g (hchar ε g),
      residueMap_sub (by omega), residueMap_add (by omega), Local.residueMap_twisted hT (by omega),
      hCc, hCc, hCc, ← (hc ε).2.1 g h, sub_self]
  · rw [← components_cubeDefect]
    exact congrFun parity1 0
  · rw [← components_cubeDefect]
    exact congrFun parity2 0

theorem IsCubeData.centre_law (hk : 1 ≤ k) (hG : IsCubeData d k a₀ η f Z₁ Z₂ a c C)
    (q : Refinement (Local.LevelModule D d.lattice k))
    (hqB : ∀ s t, q.B s t = Local.levelPairing D d.lattice s t)
    (hqQ : ∀ s, q.Q s = Local.levelQuadratic D d.lattice s) (g h : Gal(D.L/D.F)) :
    2 * ((Z₁ (g * h)).1.val : R) = 2 * centre q (Local.cubeBits (Local.localVector η Z₁ Z₂ h))
      (Local.components (C g)) (diagonalAction (levelHom d a₀ η g) (Local.components (C h)))
        ((Z₁ g).1.val : R) ((Z₁ h).1.val : R) := by
  have hT := Local.lowDatum_stable d
  obtain ⟨-, -, -, -, -, -, hZ1, -, -, -, -, -, hY0, hY1, -⟩ := hG
  have r0 : ∀ x, Local.residueLevel (Local.components (C x)).1 = f x := fun x => funext (hY0 x)
  have r1 : ∀ x, Local.residueLevel (Local.components (C x)).2.1 =
      (Z₁ x).2.1 + (Z₁ x).2.2 • f x := fun x => funext (hY1 x)
  have rT : ∀ s, Local.residueLevel (levelHom d a₀ η g s) =
      prefixAction D d.lattice η g (Local.residueLevel s) := fun s =>
    Local.residue_levelMap hT a₀ η g s
  unfold B0198.RamifiedCharacters.centre
  rw [hqB, hqB, hqQ]
  have expand : ∀ A B P b P2 Q : R,
      2 * (A + B - P - b * (P2 + Q)) = 2 * A + 2 * B - 2 * P - b * (2 * P2 + 2 * Q) := by
    intros
    ring
  rw [expand, Local.two_levelPairing hT, Local.two_levelPairing hT,
    Local.two_levelQuadratic hT (by omega)]
  change Local.twice (Z₁ (g * h)).1 = Local.twice (Z₁ g).1 + Local.twice (Z₁ h).1 -
    Local.twice (prefixPairing D d.lattice (Local.residueLevel (Local.components (C g)).1)
      (Local.residueLevel (levelHom d a₀ η g (Local.components (C h)).2.1))) -
    bit (decide ((Z₁ h).2.2 = 1)) *
      (Local.twice (prefixPairing D d.lattice (Local.residueLevel (Local.components (C g)).1)
        (Local.residueLevel (levelHom d a₀ η g (Local.components (C h)).1))) +
      Local.twice (prefixQuadratic D d.lattice (Local.residueLevel (Local.components (C g)).1)))
  rw [rT, rT, r0, r0, r1, Local.prefixAction_add hT, Local.prefixAction_smul' hT,
    Local.coefficient_pairing hT, Local.bit_decide]
  have rc := Local.coefficient_centre d η f Z₁ g h (hZ1 g h)
  rw [show (Z₁ (g * h)).1 = _ from rc]
  generalize (Z₁ g).1 = A
  generalize (Z₁ h).1 = B
  generalize prefixPairing D d.lattice (f g) (prefixAction D d.lattice η g (Z₁ h).2.1) = P
  generalize prefixPairing D d.lattice (f g) (prefixAction D d.lattice η g (f h)) = P2
  generalize prefixQuadratic D d.lattice (f g) = Q
  generalize (Z₁ h).2.2 = u
  revert A B P P2 Q u
  decide

theorem levelHom_eventually (d : LowDatum D) (a₀ : SquareClass D.F)
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (hη : ∀ i, IsLocallyConstant (η i))
    (g₀ : Gal(D.L/D.F)) (t : Local.LevelModule D d.lattice k) :
    ∀ᶠ g in 𝓝 g₀, levelHom d a₀ η g t = levelHom d a₀ η g₀ t := by
  have hw : ∀ᶠ g in 𝓝 g₀, ∀ i, η i g = η i g₀ :=
    Filter.eventually_all.mpr fun i => (IsLocallyConstant.iff_eventually_eq _).mp (hη i) g₀
  have ht : ∀ᶠ g in 𝓝 g₀, ∀ e : Fin k → ZMod 2,
      twistedAction D d.lattice 2 a₀ g (t (e + fun i => η i g₀)) =
        twistedAction D d.lattice 2 a₀ g₀ (t (e + fun i => η i g₀)) :=
    Filter.eventually_all.mpr fun e => (IsLocallyConstant.iff_eventually_eq _).mp
      (Local.twistedAction_orbit d a₀ 2 _) g₀
  filter_upwards [hw, ht] with g h1 h2
  funext e
  change Local.levelMap _ a₀ (fun i => η i g) g t e = Local.levelMap _ a₀ (fun i => η i g₀) g₀ t e
  rw [Local.levelMap_apply, Local.levelMap_apply]
  have : (fun i => η i g) = fun i => η i g₀ := funext h1
  rw [this]
  exact h2 e

theorem IsCubeData.cochain_locallyConstant (hG : IsCubeData d k a₀ η f Z₁ Z₂ a c C)
    (q : Refinement (Local.LevelModule D d.lattice k)) :
    IsLocallyConstant (Function.uncurry (cubeCochain d q a₀ η Z₁ Z₂ C)) := by
  obtain ⟨hηlc, -, hZ1lc, hZ2lc, -, -, -, -, -, -, hClc, -⟩ := hG
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨g₀, h₀⟩
  have ev : ∀ {Y : Type} (F : Gal(D.L/D.F) → Y), IsLocallyConstant F →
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
  obtain ⟨z1, z1', -⟩ := ev _ hZ1lc
  obtain ⟨z2, z2', -⟩ := ev _ hZ2lc
  have hw : ∀ᶠ p in 𝓝 (g₀, h₀), ∀ i, η i p.1 = η i g₀ :=
    Filter.eventually_all.mpr fun i => (ev _ (hηlc i)).1
  have hw' : ∀ᶠ p in 𝓝 (g₀, h₀), ∀ i, η i p.2 = η i h₀ :=
    Filter.eventually_all.mpr fun i => (ev _ (hηlc i)).2.1
  have tm : ∀ t, ∀ᶠ p in 𝓝 (g₀, h₀), levelHom d a₀ η p.1 t = levelHom d a₀ η g₀ t := fun t =>
    (continuous_fst.tendsto (g₀, h₀)).eventually (levelHom_eventually d a₀ η hηlc g₀ t)
  filter_upwards [c1, c2, c3, z1, z1', z2, z2', hw, hw', tm (Local.components (C h₀)).1,
    tm (Local.components (C h₀)).2.1, tm (Local.components (C h₀)).2.2.1,
    tm (Local.components (C h₀)).2.2.2] with p e1 e2 e3 e5 e6 e7 e8 e9 e10 t1 t2 t3 t4
  change cubeCochain d q a₀ η Z₁ Z₂ C p.1 p.2 = cubeCochain d q a₀ η Z₁ Z₂ C g₀ h₀
  have v1 : Local.localVector η Z₁ Z₂ p.1 = Local.localVector η Z₁ Z₂ g₀ :=
    Prod.ext (funext e9) (Prod.ext (congrArg (fun z => z.2.2) e5) (congrArg (fun z => z.2.2) e7))
  have v2 : Local.localVector η Z₁ Z₂ p.2 = Local.localVector η Z₁ Z₂ h₀ :=
    Prod.ext (funext e10) (Prod.ext (congrArg (fun z => z.2.2) e6) (congrArg (fun z => z.2.2) e8))
  have hd : diagonalAction (levelHom d a₀ η p.1) (Local.components (C h₀)) =
      diagonalAction (levelHom d a₀ η g₀) (Local.components (C h₀)) :=
    Prod.ext t1 (Prod.ext t2 (Prod.ext t3 t4))
  unfold cubeCochain cubeDefect
  rw [e1, e2, e3, e5, v1, v2, hd]

theorem IsCubeData.cochain_identity (hk : 7 ≤ k) (hG : IsCubeData d k a₀ η f Z₁ Z₂ a c C)
    (q : Refinement (Local.LevelModule D d.lattice k))
    (hqB : ∀ s t, q.B s t = Local.levelPairing D d.lattice s t)
    (hqQ : ∀ s, q.Q s = Local.levelQuadratic D d.lattice s) (g h l : Gal(D.L/D.F)) :
    Local.cyclotomicFour g * cubeCochain d q a₀ η Z₁ Z₂ C h l -
        cubeCochain d q a₀ η Z₁ Z₂ C (g * h) l + cubeCochain d q a₀ η Z₁ Z₂ C g (h * l) -
        cubeCochain d q a₀ η Z₁ Z₂ C g h =
      top q (cubeDefect d a₀ η Z₁ Z₂ C g h)
        (translate (Local.cubeBits (Local.localVector η Z₁ Z₂ (g * h)))
          (diagonalAction (levelHom d a₀ η (g * h)) (Local.components (C l)))) := by
  have hT := Local.lowDatum_stable d
  have iso : Isotropic q (Local.highSubgroup D d.lattice k) := fun s hs => by
    rw [hqQ]
    exact Local.highSubgroup_isotropic hT (by omega) s hs
  have hbits : ∀ g h : Gal(D.L/D.F), Local.cubeBits (Local.localVector η Z₁ Z₂ (g * h)) =
      compose (Local.cubeBits (Local.localVector η Z₁ Z₂ g))
        (Local.cubeBits (Local.localVector η Z₁ Z₂ h)) := fun g h =>
    (congrArg Local.cubeBits (hG.localVector_mul g h)).trans (Local.cubeBits_add _ _)
  have hTm : ∀ (g h : Gal(D.L/D.F)) t,
      levelHom d a₀ η (g * h) t = levelHom d a₀ η g (levelHom d a₀ η h t) := by
    intro g h t
    have e : (fun i => η i (g * h)) = (fun i => η i g) + fun i => η i h :=
      funext fun i => hG.2.2.2.2.1 g h i
    change Local.levelMap hT a₀ (fun i => η i (g * h)) (g * h) t = _
    rw [e]
    exact Local.levelMap_mul hT a₀ _ _ g h t
  have hQ : ∀ g t, q.Q (levelHom d a₀ η g t) = Local.cyclotomicFour g * q.Q t := fun g t => by
    rw [hqQ, hqQ]
    exact Local.levelQuadratic_levelMap hT (by omega) a₀ _ g t
  have hdef : ∀ g h, Defect (Local.highSubgroup D d.lattice k) (cubeDefect d a₀ η Z₁ Z₂ C g h) :=
    hG.defect (by omega)
  have hdef' : ∀ g h l, Defect (Local.highSubgroup D d.lattice k)
      (diagonalAction (levelHom d a₀ η g) (cubeDefect d a₀ η Z₁ Z₂ C h l)) := by
    intro g h l
    obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := hdef h l
    have hi : ∀ s, s ∈ Local.highSubgroup D d.lattice k →
        levelHom d a₀ η g s ∈ Local.highSubgroup D d.lattice k := fun s hs =>
      Local.levelMap_high hT a₀ _ g hs
    have ht : ∀ s : Local.LevelModule D d.lattice k, s + s = 0 →
        levelHom d a₀ η g s + levelHom d a₀ η g s = 0 := fun s hs => by
      rw [← map_add, hs, map_zero]
    exact ⟨hi _ d1, hi _ d2, hi _ d3, hi _ d4, ht _ d5, ht _ d6, ht _ d7⟩
  have hcen : ∀ g h, 2 * ((Z₁ (g * h)).1.val : R) = 2 * centre q
      (Local.cubeBits (Local.localVector η Z₁ Z₂ h)) (Local.components (C g))
      (diagonalAction (levelHom d a₀ η g) (Local.components (C h))) ((Z₁ g).1.val : R)
        ((Z₁ h).1.val : R) :=
    hG.centre_law (by omega) q hqB hqQ
  exact similitude_coboundary q _ iso _ (levelHom d a₀ η) (fun g => Local.cyclotomicFour g)
    hbits hTm (fun g => Local.two_mul_cyclotomicFour g) hQ (fun g => Local.components (C g))
    (fun g => ((Z₁ g).1.val : R)) hdef hdef' hcen g h l

theorem quarterRoot_smul (g : Gal(D.L/D.F)) (m : R) :
    Additive.ofMul (g • (quarterRoot D m).toMul) = quarterRoot D (Local.cyclotomicFour g * m) := by
  change Additive.ofMul (g • rootSystem D.L 2 ^ m.val) =
    Additive.ofMul (rootSystem D.L 2 ^ (Local.cyclotomicFour g * m).val)
  rw [smul_pow', Local.cyclotomicFour_root, ← pow_mul, Local.root_pow_mul]

end B0198.Moment.Cube
