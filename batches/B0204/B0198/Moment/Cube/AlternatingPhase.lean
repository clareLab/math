module

public import B0198.Moment.Cube.GlobalCochain
public import B0198.Moment.Cube.PhaseSum
public import B0198.Moment.Cube.CornerLifts

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField B0198.RamifiedCharacters
open B0198.Cohomology hiding Place

variable {D : Datum} {k : ℕ}

def localUnitCochain (d : LowDatum D) (hk : 0 < k) (a₀ : SquareClass D.F)
    (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D d.lattice k))
    (C : Gal(D.L/D.F) → Local.GroupRing D d.lattice k (k + 4)) (v : Place D.F)
    (Cl : decomposition D.L v → Local.GroupRing D d.lattice k (k + 4)) :
    ((unitsModule D.F D.L).restrict (decomposition D.L v)).Two :=
  Local.unitCochain D v (Local.levelCochain (Local.levelRefinement (Local.lowDatum_stable d) hk)
    (fun g => levelHom d a₀ η g.1) (fun g => (Z₁ g.1).2.2) (fun g => (Z₂ g.1).2.2)
    (fun g => (Z₁ g.1).1) (fun g => C g.1) Cl)

theorem d₁_zero (X : DiscreteModule) (g h : X.G) : X.d₁ 0 g h = 0 := by
  simp [DiscreteModule.d₁]

def localCycle (J : ∀ v : Place D.F, ((unitsModule D.F D.L).restrict (decomposition D.L v)).Two)
    (hJ : ∀ v, IsTwoCocycle (J v)) : relativeCycles (localL D.F D.L) := by
  refine ⟨(0, J), show _ ∧ _ ∧ _ from ⟨IsLocallyConstant.of_constant _ fun _ _ => rfl, ?_,
    fun v => ⟨(hJ v).1, fun g h k => ?_⟩⟩⟩
  · funext g h k l
    simp [DiscreteModule.d₃]
  · have e := (hJ v).2 g h k
    show g • J v h k - J v (g * h) k + J v g (h * k) - J v g h = 0
    have e' : g • J v h k = J v g h + J v (g * h) k - J v g (h * k) := by
      rw [e]
      abel
    rw [e']
    abel

variable {d : LowDatum D} {a₀ : SquareClass D.F} {η : Fin k → Gal(D.L/D.F) → ZMod 2}
  {f : Gal(D.L/D.F) → PrefixRing D d.lattice k}
  {Z₁ Z₂ : Gal(D.L/D.F) → Extension (PrefixRing D d.lattice k)}
  {a : Local.Corner k → SquareClass D.F}
  {c : Local.Corner k → Gal(D.L/D.F) → Residue D d.lattice (k + 1)}
  {C : Gal(D.L/D.F) → Local.GroupRing D d.lattice k (k + 4)}

theorem alternating_phase (hAP : Local.AdmissiblePhase) (hRP : Statements.RelativePhase)
    (hk : 7 ≤ k) (hG : IsCubeData d k a₀ η f Z₁ Z₂ a c C)
    (c₃ : Local.Corner k → Gal(D.L/D.F) → Residue D d.lattice 3)
    (hc₃ : ∀ ε g, residueMap D d.lattice (k + 1) 3 (c ε g) = c₃ ε g)
    (F₀ : RelativeGroup (localL D.F D.L) →+ Circle) (hF₀ : IsHalfCountCharacter D.F D.L F₀)
    (Cl : ∀ v : Place D.F, decomposition D.L v → Local.GroupRing D d.lattice k (k + 4))
    (hCl : ∀ v, Local.IsLocalInterpolant d k v a₀ (Local.localVector η Z₁ Z₂) a
      (fun ε g => c ε g.1) (Cl v))
    (p : Bool → PrimeIdeal D.F) (hne : p false ≠ p true)
    (hodd : ∀ l, (2 : 𝓞 D.F) ∉ (p l).asIdeal) (e : Bool → ZMod 2)
    (hJ : ∀ v, IsTwoCocycle (localUnitCochain d (by omega) a₀ η Z₁ Z₂ C v (Cl v)))
    (h2 : ∀ v, IsBoundary (2 • localUnitCochain d (by omega) a₀ η Z₁ Z₂ C v (Cl v)))
    (hb : ∀ v : Place D.F, (∀ l, v ≠ .inl (p l)) →
      IsBoundary (localUnitCochain d (by omega) a₀ η Z₁ Z₂ C v (Cl v)))
    (he : ∀ l, IsBoundary (localUnitCochain d (by omega) a₀ η Z₁ Z₂ C (.inl (p l))
      (Cl (.inl (p l)))) ↔ e l = 0) :
    ∑ ε, cornerSign ε • phaseValue d (a ε) (k + 1) F₀ (c₃ ε) =
      ∑ l : Bool, ((((e l).val : ℚ) / 2 : ℚ) : Circle) := by
  classical
  have hT := Local.lowDatum_stable d
  have hk0 : 0 < k := by omega
  have hj : 8 ≤ k + 1 := by omega
  let q := Local.levelRefinement hT hk0
  choose hP hC hE _ using fun ε => hAP D d (a ε) (k + 1) hj
  have hG0 := hG
  obtain ⟨-, -, -, -, -, -, -, -, hc, hchar, hClc, hCc, -⟩ := hG0
  have hlift : ∀ ε, ∃ l : Lift (conditionsL d (a ε) (k + 1) (hP ε) (hC ε)) (k + 1)
      (fun g => embed D d.lattice (k + 1) (c₃ ε g)),
      l.u = (fun g => Local.specialization ε (C g)) ∧
        l.y = fun v g => Local.specialization ε (Cl v g) := fun ε =>
    exists_corner_lift d (a ε) (by omega) (hP ε) (hC ε) (c₃ ε) (c ε) (hc ε) (hc₃ ε)
      (fun g => Local.specialization ε (C g)) (hClc.comp (Local.specialization ε)) (hCc ε)
      (fun v g => Local.specialization ε (Cl v g)) (fun v => ((hCl v).2.2 ε).1)
      (fun v g => ((hCl v).2.2 ε).2 g)
  choose l hlu hly using hlift
  have hz : ∀ ε, ∃ z : relativeCycles (localL D.F D.L), z.val = (l ε).pair := fun ε => by
    obtain ⟨z, hz, -⟩ := hRP _ _ _ (localL D.F D.L) _ (conditionsL d (a ε) (k + 1) (hP ε) (hC ε))
      F₀ (k + 1) hj (hE ε) _ (l ε)
    exact ⟨z, hz⟩
  choose z hz using hz
  let w := localCycle (fun v => localUnitCochain d hk0 a₀ η Z₁ Z₂ C v (Cl v)) hJ
  have hval : ((∑ ε, cornerSign ε • z ε - w : relativeCycles (localL D.F D.L)) :
      RelativeCochain (unitsModule D.F D.L) _) = ∑ ε, cornerSign ε • (l ε).pair - w.val := by
    simp only [AddSubgroup.coe_sub, AddSubmonoidClass.coe_finsetSum, AddSubgroupClass.coe_zsmul,
      hz]
  have hglob : ∀ ε (g h m : Gal(D.L/D.F)), (l ε).pair.1 g h m =
      levelForm d (k + 1) (Local.specialization ε (C g +
        Local.groupRingAction a₀ (Local.localVector η Z₁ Z₂ g) g (C h) - C (g * h)))
        (Local.specialization ε (Local.groupRingAction a₀ (Local.localVector η Z₁ Z₂ (g * h))
          (g * h) (C m))) := by
    intro ε g h m
    rw [Local.specialization_sub, Local.specialization_add,
      Local.specialization_corner hT ε a₀ (a ε) _ g (hchar ε g),
      Local.specialization_corner hT ε a₀ (a ε) _ (g * h) (hchar ε (g * h))]
    change levelForm d (k + 1) (@id (Residue D d.lattice (k + 1 + 3)) ((l ε).u g) +
      twistedAction D d.lattice (k + 1 + 3) (a ε) g ((l ε).u h) -
        @id (Residue D d.lattice (k + 1 + 3)) ((l ε).u (g * h)))
        (twistedAction D d.lattice (k + 1 + 3) (a ε) (g * h) ((l ε).u m)) = _
    rw [hlu ε]
    rfl
  have hloc : ∀ ε (v : Place D.F) (g h : decomposition D.L v), (l ε).pair.2 v g h =
      levelForm d (k + 1) (Local.specialization ε (C g.1 - Cl v g))
        (Local.specialization ε (Local.groupRingAction a₀ (Local.localVector η Z₁ Z₂ g.1) g.1
          (C h.1))) := by
    intro ε v g h
    rw [Local.specialization_sub, Local.specialization_corner hT ε a₀ (a ε) _ g.1 (hchar ε g.1)]
    change levelForm d (k + 1) (@id (Residue D d.lattice (k + 1 + 3)) ((l ε).u g.1) -
      @id (Residue D d.lattice (k + 1 + 3)) ((l ε).y v g))
        (twistedAction D d.lattice (k + 1 + 3) (a ε) g.1 ((l ε).u h.1)) = _
    rw [hlu ε, hly ε]
    rfl
  have key : ∀ g h m : Gal(D.L/D.F),
      Additive.ofMul (g • (quarterRoot D (cubeCochain d q a₀ η Z₁ Z₂ C h m)).toMul) -
          quarterRoot D (cubeCochain d q a₀ η Z₁ Z₂ C (g * h) m) +
          quarterRoot D (cubeCochain d q a₀ η Z₁ Z₂ C g (h * m)) -
          quarterRoot D (cubeCochain d q a₀ η Z₁ Z₂ C g h) =
        ∑ ε, cornerSign ε • @id (Additive D.Lˣ) ((l ε).pair.1 g h m) := by
    intro g h m
    simp only [hglob, id]
    rw [sum_levelForm_specialization d hT q (fun _ _ => rfl), ← components_cubeDefect,
      Local.components_action hT (by omega), quarterRoot_smul, ← map_sub, ← map_add, ← map_sub]
    exact congrArg (quarterRoot D)
      (hG.cochain_identity hk q (fun _ _ => rfl) (fun _ => rfl) g h m)
  have key₂ : ∀ (v : Place D.F) (g h : decomposition D.L v),
      quarterRoot D (cubeCochain d q a₀ η Z₁ Z₂ C g.1 h.1) =
        ∑ ε, cornerSign ε • @id (Additive D.Lˣ) ((l ε).pair.2 v g h) - quarterRoot D
          (Local.levelCochain q (fun g => levelHom d a₀ η g.1) (fun g => (Z₁ g.1).2.2)
            (fun g => (Z₂ g.1).2.2) (fun g => (Z₁ g.1).1) (fun g => C g.1) (Cl v) g h) := by
    intro v g h
    simp only [hloc, id]
    rw [sum_levelForm_specialization d hT q (fun _ _ => rfl), Local.components_sub (by omega),
      Local.components_action hT (by omega)]
    change _ = quarterRoot D (top q (Local.components (C g.1) - Local.components (Cl v g))
          (translate (Local.cubeBits (Local.localVector η Z₁ Z₂ g.1))
            (diagonalAction (levelHom d a₀ η g.1) (Local.components (C h.1))))) -
        quarterRoot D (top q (Local.components (C g.1) - Local.components (Cl v g))
          (translate (Local.cubeBits (Local.localVector η Z₁ Z₂ g.1))
            (diagonalAction (levelHom d a₀ η g.1) (Local.components (C h.1)))) -
          cubeCochain d q a₀ η Z₁ Z₂ C g.1 h.1)
    rw [← map_sub, sub_sub_cancel]
  refine sum_phaseValue_eq_of_cycles d (k + 1) F₀ hF₀ a c₃ cornerSign z
    (fun ε => phaseValue_eq_of_lift d (a ε) (k + 1) hj F₀ hRP (c₃ ε) (hP ε) (hC ε) (hE ε) (l ε)
      (z ε) (hz ε)) w ?_ p hne hodd rfl (fun v => ?_) hb e he
  · refine ⟨fun g h => quarterRoot D (cubeCochain d q a₀ η Z₁ Z₂ C g h),
      (hG.cochain_locallyConstant q).comp _, ?_, fun v => ⟨0, IsLocallyConstant.zero, ?_⟩⟩
    · funext g h m
      rw [hval]
      simp only [Prod.fst_sub, Prod.fst_sum, Prod.smul_fst, Pi.sub_apply, Finset.sum_apply,
        Pi.smul_apply]
      exact (key g h m).trans (sub_zero _).symm
    · intro g h
      rw [hval, d₁_zero, add_zero]
      simp only [Prod.snd_sub, Prod.snd_sum, Prod.smul_snd, Pi.sub_apply, Finset.sum_apply,
        Pi.smul_apply]
      exact key₂ v g h
  · rw [← two_nsmul]
    exact h2 v

end B0198.Moment.Cube
