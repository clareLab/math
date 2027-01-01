module

public import B0199.Moment.Main.SectionDecomposition

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter

variable {D : Datum}

def inertiaCoordinate (χ : PChar D.p D.F D.L) (q : PrimeIdeal D.F) : ZMod D.p :=
  Multiplicative.toAdd (χ.1 (selTau D q))

def IsLargePrime {F : Type} [Field F] [NumberField F] (H : ℝ) (q : PrimeIdeal F) : Prop :=
  Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q

def labelVector (d : LowDatum D) (c : ZMod D.p) (s : Residue D d.lattice 1) :
    Residue D d.lattice 1 × ZMod D.p :=
  (c.val • s, c)

def labelSet (d : LowDatum D) (H : ℝ) (P : Finset (PrimeIdeal D.F))
    (γ : PrimeIdeal D.F → ZMod D.p) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) :
    Set (P → Residue D d.lattice 1) :=
  {s | (∀ q, d.column (selPhi D q.1) = residueAct D d.lattice 1 (selPhi D q.1) (s q) - s q) ∧
    (∀ q, FrobeniusCondition d q.1 (s q) (zS (selPhi D q.1) +
      ∑ q', sectionExtended d q'.1 (labelVector d (γ q'.1) (s q')) (selPhi D q.1))) ∧
    AddSubgroup.closure {m | ∃ q : P, IsLargePrime H q.1 ∧
      ∃ g : Gal(D.L/D.F), m = extendedAction d g (s q, 1)} = ⊤}

theorem mem_largePrimes_iff (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    {H : ℝ} {χ : PChar D.p D.F D.L} {q : PrimeIdeal D.F} (hq : q ∈ supportFinset D χ) :
    q ∈ largePrimes D H χ ↔ IsLargePrime H q :=
  ⟨fun h => h.2, fun h => ⟨(mem_supportFinset hfib hbig).1 hq, h⟩⟩

section Counts

variable {d : LowDatum D} {χ : PChar D.p D.F D.L} {θ : Gal(D.L/D.F) → Residue D d.lattice 2}

theorem extendedCocycle_selTau_label (hfib : Arith.CharacterFibres)
    (hbig : Arith.EnlargedSetSpec) (hθ : θ ∈ representatives D d.lattice 2 χ)
    (hcol : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    {q : PrimeIdeal D.F} (hq : q ∈ supportSet D.p D.L (enlargedSet D) χ) :
    extendedCocycle d χ θ (selTau D q) =
      labelVector d (inertiaCoordinate χ q) (inertiaLabel D d.lattice 2 θ χ q) :=
  extendedCocycle_selTau hfib hbig hθ hcol hq

theorem sectionSum_eq (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (hθ : θ ∈ representatives D d.lattice 2 χ)
    (hcol : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    (g : Gal(D.L/D.F)) :
    sectionSum d χ θ g = ∑ q : supportFinset D χ, sectionExtended d q.1
      (labelVector d (inertiaCoordinate χ q.1) (inertiaLabel D d.lattice 2 θ χ q.1)) g := by
  unfold sectionSum
  rw [← Finset.sum_coe_sort (supportFinset D χ)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [extendedCocycle_selTau_label hfib hbig hθ hcol ((mem_supportFinset hfib hbig).1 q.2)]

theorem mem_labelSet (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    {H : ℝ} (hθ : θ ∈ representatives D d.lattice 2 χ)
    (hcol : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g)
    (hfull : IsFull d 2 H χ θ) :
    (fun q : supportFinset D χ => inertiaLabel D d.lattice 2 θ χ q.1) ∈
      labelSet d H (supportFinset D χ) (inertiaCoordinate χ) (unramifiedComponent d χ θ) := by
  have hP : ∀ q : supportFinset D χ, q.1 ∈ supportSet D.p D.L (enlargedSet D) χ :=
    fun q => (mem_supportFinset hfib hbig).1 q.2
  refine ⟨fun q => column_selPhi hfib hbig hθ hcol (hP q), fun q => ?_, ?_⟩
  · have h := frobeniusCondition_selPhi hfib hbig hθ hcol (hP q)
    rw [extendedCocycle_eq_add d χ θ (selPhi D q.1), sectionSum_eq hfib hbig hθ hcol] at h
    exact h
  · rw [← hfull]
    congr 1
    ext m
    constructor
    · rintro ⟨q, hq, g, rfl⟩
      exact ⟨q.1, ⟨hP q, hq⟩, g, rfl⟩
    · rintro ⟨q, hq, g, rfl⟩
      exact ⟨⟨q, (mem_supportFinset hfib hbig).2 hq.1⟩, hq.2, g, rfl⟩

theorem fullCount_le_sum_labelSet (hfib : Arith.CharacterFibres) (hbig : Arith.EnlargedSetSpec)
    (hsec : Local.SectionFamiliesP) (htg : Local.TameGeneratorP) (hcount : Arith.CocycleCountP)
    (d : LowDatum D) (H : ℝ) (χ : PChar D.p D.F D.L) :
    fullCount d H χ ≤ ∑ zS ∈ (extendedCocycles_finite d hcount hbig).toFinset,
      (labelSet d H (supportFinset D χ) (inertiaCoordinate χ) zS).ncard := by
  classical
  have hT := lattice_stable d
  have : Finite (Residue D d.lattice 1) := residue_finite hT 1
  set Zf := (extendedCocycles_finite d hcount hbig).toFinset
  let f : (Gal(D.L/D.F) → Residue D d.lattice 2) →
      (Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) ×
        (supportFinset D χ → Residue D d.lattice 1) :=
    fun θ => (unramifiedComponent d χ θ, fun q => inertiaLabel D d.lattice 2 θ χ q.1)
  let C : (Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) →
      Finset (supportFinset D χ → Residue D d.lattice 1) :=
    fun zS => (Set.toFinite (labelSet d H (supportFinset D χ) (inertiaCoordinate χ) zS)).toFinset
  let t := Zf.biUnion fun zS => (C zS).image (Prod.mk zS)
  calc fullCount d H χ ≤ t.card := by
        rw [← Set.ncard_coe_finset]
        unfold fullCount
        refine Set.ncard_le_ncard_of_injOn f ?_ ?_
        · rintro θ ⟨hθ, hcol, hfull⟩
          rw [Finset.mem_coe, Finset.mem_biUnion]
          have hU := isUnramifiedCocycle_unramifiedComponent hfib hbig hsec htg hθ hcol
          refine ⟨unramifiedComponent d χ θ,
            (extendedCocycles_finite d hcount hbig).mem_toFinset.2 hU,
            Finset.mem_image.2 ⟨_, (Set.toFinite _).mem_toFinset.2
              (mem_labelSet hfib hbig hθ hcol hfull), rfl⟩⟩
        · rintro θ ⟨hθ, hcol, -⟩ θ' ⟨hθ', hcol', -⟩ e
          apply extendedCocycle_eq_iff hcol hcol'
          have e₁ : unramifiedComponent d χ θ = unramifiedComponent d χ θ' :=
            congrArg Prod.fst e
          have e₂ : (fun q : supportFinset D χ => inertiaLabel D d.lattice 2 θ χ q.1) =
              fun q => inertiaLabel D d.lattice 2 θ' χ q.1 := congrArg Prod.snd e
          funext g
          rw [extendedCocycle_eq_add d χ θ g, extendedCocycle_eq_add d χ θ' g, e₁,
            sectionSum_eq hfib hbig hθ hcol, sectionSum_eq hfib hbig hθ' hcol']
          congr 1
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [congrFun e₂ q]
    _ ≤ ∑ zS ∈ Zf, (C zS).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun zS _ => Finset.card_image_le)
    _ = ∑ zS ∈ Zf, (labelSet d H (supportFinset D χ) (inertiaCoordinate χ) zS).ncard :=
        Finset.sum_congr rfl fun zS _ => (Set.ncard_eq_toFinset_card _ _).symm

end Counts

end B0199.Moment
