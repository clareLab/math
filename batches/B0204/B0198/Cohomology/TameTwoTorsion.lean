module

public import B0198.Cohomology.ParityCup
public import B0198.Cohomology.BinaryKummer
public import B0198.Cohomology.CentralInflation
public import B0198.Cohomology.Localization
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.Cohomology

variable {G Q A : Type} [Group G] [TopologicalSpace G] [AddCommGroup A]
  [Group Q] [TopologicalSpace Q] {π : G →* Q}

theorem CentralBoundary.trans_inflation (hp : Continuous π)
    {c : G → G → A} {d e : Q → Q → A}
    (h : CentralBoundary (fun g l => c g l - d (π g) (π l)))
    (f : CentralBoundary (fun g l => d g l - e g l)) :
    CentralBoundary (fun g l => c g l - e (π g) (π l)) := by
  obtain ⟨a, ha, da⟩ := h
  obtain ⟨b, hb, db⟩ := f
  refine ⟨fun g => a g + b (π g), ha.add (hb.comp_continuous hp), fun g l => ?_⟩
  dsimp only
  rw [map_mul, add_add_add_comm, add_sub_add_comm, da, db]
  exact sub_add_sub_cancel _ _ _

theorem unique_of_generator (X : DiscreteModule) (d : X.Two) (hd : d + d = 0)
    (h : ∀ c : X.Two, IsTwoCocycle c → IsBoundary (c + c) →
      IsBoundary c ∨ IsBoundary (c - d)) : UniqueTwoTorsion X := by
  intro a b ca cb ea eb ta tb na nb
  have ha := (h a ((DiscreteModule.closed_iff (X := X)).mpr ⟨ca, ea⟩) ta).resolve_left na
  have hb := (h b ((DiscreteModule.closed_iff (X := X)).mpr ⟨cb, eb⟩) tb).resolve_left nb
  simpa only [sub_add_sub_comm, hd, sub_zero] using ha.add hb

theorem tameTwoTorsion : Statements.TameTwoTorsion := by
  intro K Q _ _ _ _ _ _ _ _ π hp hs odd φ τ q hq eq coords u v uv X d
  let z := negativeUnit K
  let f (g l : Q) := u g • v l • z
  let a (g l : X.G) := f (π g) (π l)
  have he : d = rootCochain a := rfl
  have hf : CentralCocycle f ∧ relationError φ τ q f = z :=
    parity_cup hq eq coords uv binaryRoots_double z
  have : CompactSpace (absoluteUnits K).G := inferInstanceAs (CompactSpace
    Gal(AlgebraicClosure K/K))
  have : T2Space (absoluteUnits K).G := krullTopology_t2 (K := K) (L := AlgebraicClosure K)
  have : TotallyDisconnectedSpace (absoluteUnits K).G :=
    inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure K/K))
  have hi := central_inflation hp hs odd (binaryRoots_double (K := K))
  have hd : IsTwoCocycle d := he.symm ▸ rootCochain_closed (central_pull hp hf.1)
  have h2 : d + d = 0 := by
    rw [he]
    funext g l
    exact (a g l).property
  have hn : ¬ IsBoundary d := by
    rw [he, rootCochain_boundary]
    intro h
    have err := central_error_zero hq eq binaryRoots_double (hi.2 f hf.1 h)
    exact negativeUnit_ne_zero (K := K) (hf.2.symm.trans err)
  have classify (c : X.Two) (hc : IsTwoCocycle c) (ht : IsBoundary (c + c)) :
      IsBoundary c ∨ IsBoundary (c - d) := by
    obtain ⟨b, hb, eb⟩ := binary_representative (K := K) hc ht
    obtain ⟨r, hr, er⟩ := hi.1 b hb
    let x := relationError φ τ q r
    let w (g l : Q) := u g • v l • x
    have hw : CentralBoundary (fun g l => r g l - w g l) :=
      parity_representative hq eq coords uv binaryRoots_double hr
    have h := CentralBoundary.trans_inflation (e := w) hp er hw
    have h' := (rootCochain_boundary _).mpr h
    have h'' : IsBoundary (c - rootCochain (fun g l => w (π g) (π l))) := by
      change IsBoundary (rootCochain b - rootCochain (fun g l => w (π g) (π l))) at h'
      simpa only [sub_add_sub_cancel] using eb.add h'
    rcases binaryRoots_cases x with hx | hx
    · left
      have ez : rootCochain (fun g l => w (π g) (π l)) = 0 := by
        funext g l
        simp [rootCochain, w, hx]
      rwa [ez, sub_zero] at h''
    · right
      rw [he]
      unfold w at h''
      rw [hx] at h''
      exact h''
  refine ⟨unique_of_generator X d h2 classify, hd, h2, hn, fun c hc ht =>
    ⟨classify c hc ht, fun H hH => ?_⟩⟩
  rcases classify c hc ht with ⟨b, hb, db⟩ | ⟨b, hb, db⟩
  · exact ⟨fun g => b g, hb.comp_continuous continuous_subtype_val, fun g l => db g l⟩
  · refine ⟨fun g => b g, hb.comp_continuous continuous_subtype_val, fun g l => ?_⟩
    have e : d g l = 0 := by
      rw [he]
      change (u (π g) • v (π l) • z : binaryRoots K).val = 0
      rw [hH g g.property, zero_smul]
      rfl
    exact (db g l).trans (by rw [Pi.sub_apply, Pi.sub_apply, e, sub_zero])

end B0198.Cohomology
