module

public import B0198.RamifiedCharacters.Algebra.IrreducibleLattices
public import B0198.RamifiedCharacters.Algebra.LatticeGraphs
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace B0198.RamifiedCharacters

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
  [IsScalarTower ℤ_[p] ℚ_[p] V]

set_option linter.unusedSectionVars false in
theorem map_eq_of_eqOn {L : Submodule ℤ_[p] V} {f g : V →ₗ[ℤ_[p]] V}
    (h : ∀ x ∈ L, f x = g x) : L.map f = L.map g := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (h x hx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, h x hx⟩

set_option linter.unusedSectionVars false in
theorem sup_split {W₁ U : Submodule ℚ_[p] V} {q : V →ₗ[ℚ_[p]] V} (hq₁ : ∀ x ∈ W₁, q x = 0)
    (hqU : ∀ x ∈ U, q x = x) {x : V} (hx : x ∈ W₁ ⊔ U) : q x ∈ U ∧ x - q x ∈ W₁ := by
  obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add, hq₁ w hw, zero_add, hqU u hu, add_sub_cancel_right]
  exact ⟨hu, hw⟩

noncomputable def projectionSum (q k k' : V →ₗ[ℚ_[p]] V) : V →ₗ[ℚ_[p]] V :=
  k ∘ₗ q + k' ∘ₗ (LinearMap.id - q)

set_option linter.unusedSectionVars false in
theorem projectionSum_apply (q k k' : V →ₗ[ℚ_[p]] V) (x : V) :
    projectionSum q k k' x = k (q x) + k' (x - q x) := rfl

theorem proj_projectionSum {W₁ U : Submodule ℚ_[p] V} {q : V →ₗ[ℚ_[p]] V}
    (hq₁ : ∀ x ∈ W₁, q x = 0) (hqU : ∀ x ∈ U, q x = x) {k k' : V →ₗ[ℚ_[p]] V}
    (hk : ∀ x ∈ U, k x ∈ U) (hk' : ∀ x ∈ W₁, k' x ∈ W₁) {x : V} (hx : x ∈ W₁ ⊔ U) :
    q (projectionSum q k k' x) = k (q x) := by
  have s := sup_split hq₁ hqU hx
  rw [projectionSum_apply, map_add, hqU _ (hk _ s.1), hq₁ _ (hk' _ s.2), add_zero]

theorem projectionSum_inverse {W₁ U : Submodule ℚ_[p] V} {q : V →ₗ[ℚ_[p]] V}
    (hq₁ : ∀ x ∈ W₁, q x = 0) (hqU : ∀ x ∈ U, q x = x) {k k' l l' : V →ₗ[ℚ_[p]] V}
    (hk : ∀ x ∈ U, k x ∈ U) (hk' : ∀ x ∈ W₁, k' x ∈ W₁) (hl : ∀ x ∈ U, l (k x) = x)
    (hl' : ∀ x ∈ W₁, l' (k' x) = x) {x : V} (hx : x ∈ W₁ ⊔ U) :
    projectionSum q l l' (projectionSum q k k' x) = x := by
  have s := sup_split hq₁ hqU hx
  have e1 := proj_projectionSum hq₁ hqU hk hk' hx
  have e2 : projectionSum q k k' x - q (projectionSum q k k' x) = k' (x - q x) := by
    rw [e1, projectionSum_apply]
    abel
  rw [projectionSum_apply q l l', e2, e1, hl _ s.1, hl' _ s.2]
  abel

theorem IsEquivariantOn.sum {G : Type} [Group G] {ρ : G →* V →ₗ[ℚ_[p]] V}
    {W₁ U : Submodule ℚ_[p] V} {q : V →ₗ[ℚ_[p]] V} (hq : ∀ g x, q (ρ g x) = ρ g (q x))
    (hq₁ : ∀ x ∈ W₁, q x = 0) (hqU : ∀ x ∈ U, q x = x) {f f' h h' : V →ₗ[ℚ_[p]] V}
    (hf : IsEquivariantOn ρ U f f') (hh : IsEquivariantOn ρ W₁ h h') :
    IsEquivariantOn ρ (W₁ ⊔ U) (projectionSum q f h) (projectionSum q f' h') := by
  obtain ⟨eqf, mf, mf', invf⟩ := hf
  obtain ⟨eqh, mh, mh', invh⟩ := hh
  refine ⟨fun g x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · have s := sup_split hq₁ hqU hx
    rw [projectionSum_apply, projectionSum_apply, hq, ← map_sub, eqf g _ s.1, eqh g _ s.2,
      map_add]
  · have s := sup_split hq₁ hqU hx
    rw [projectionSum_apply]
    exact Submodule.add_mem _ (Submodule.mem_sup_right (mf _ s.1))
      (Submodule.mem_sup_left (mh _ s.2))
  · have s := sup_split hq₁ hqU hx
    rw [projectionSum_apply]
    exact Submodule.add_mem _ (Submodule.mem_sup_right (mf' _ s.1))
      (Submodule.mem_sup_left (mh' _ s.2))
  · exact projectionSum_inverse hq₁ hqU mf' mh' (fun x hx => (invf x hx).1)
      (fun x hx => (invh x hx).1) hx
  · exact projectionSum_inverse hq₁ hqU mf mh (fun x hx => (invf x hx).2)
      (fun x hx => (invh x hx).2) hx

variable {n : ℕ}

theorem invariant_lattices_finite {G : Type} [Group G]
    (ρ : G →* (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] (Fin n → ℚ_[p]))
    (semisimple : ∀ W : Submodule ℚ_[p] (Fin n → ℚ_[p]), (∀ g, ∀ x ∈ W, ρ g x ∈ W) →
      ∃ U : Submodule ℚ_[p] (Fin n → ℚ_[p]), IsCompl W U ∧ ∀ g, ∀ x ∈ U, ρ g x ∈ U)
    (W : Submodule ℚ_[p] (Fin n → ℚ_[p])) (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) :
    ∃ S : Set (Submodule ℤ_[p] (Fin n → ℚ_[p])), S.Finite ∧
      (∀ R ∈ S, IsInvariantLattice ρ W R) ∧ ∀ L, IsInvariantLattice ρ W L →
        ∃ R ∈ S, ∃ f f' : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] (Fin n → ℚ_[p]),
          IsEquivariantOn ρ W f f' ∧ L = R.map (f.restrictScalars ℤ_[p]) := by
  classical
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank ℚ_[p] W = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing W with
  | _ k ih =>
  by_cases hsimple : ∀ W' : Submodule ℚ_[p] (Fin n → ℚ_[p]), (∀ g, ∀ x ∈ W', ρ g x ∈ W') →
      W' ≤ W → W' = ⊥ ∨ W' = W
  · by_cases hex : ∃ T, IsInvariantLattice ρ W T
    · obtain ⟨T, hT⟩ := hex
      obtain ⟨a, ha⟩ := irreducible_lattices ρ hsimple hT
      refine ⟨{R | IsInvariantLattice ρ W R ∧ (∀ x ∈ T, (p : ℤ_[p]) ^ a • x ∈ R) ∧ R ≤ T},
        (finite_between hT.1 a).subset fun R hR => hR.2, fun R hR => hR.1, fun L hL => ?_⟩
      obtain ⟨c, hc, sub, sup⟩ := ha L hL
      let f : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] (Fin n → ℚ_[p]) := c⁻¹ • LinearMap.id
      let f' : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] (Fin n → ℚ_[p]) := c • LinearMap.id
      have ff' : ∀ x, f (f' x) = x := fun x => by
        simp [f, f', smul_smul, mul_inv_cancel₀ hc]
      have f'f : ∀ x, f' (f x) = x := fun x => by
        simp [f, f', smul_smul, inv_mul_cancel₀ hc]
      have hff : IsEquivariantOn ρ W f f' := ⟨fun g x _ => by simp [f],
        fun x hx => W.smul_mem _ hx, fun x hx => W.smul_mem _ hx, fun x _ => ⟨ff' x, f'f x⟩⟩
      refine ⟨L.map (f'.restrictScalars ℤ_[p]), ⟨hL.map (hff.symm hW), fun t ht => ?_, ?_⟩,
        f, f', hff, ?_⟩
      · obtain ⟨y, hy, e⟩ := sup t ht
        exact ⟨y, hy, e.symm⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact sub y hy
      · rw [← Submodule.map_comp]
        have e : (f.restrictScalars ℤ_[p]).comp (f'.restrictScalars ℤ_[p]) = LinearMap.id :=
          LinearMap.ext ff'
        rw [e, Submodule.map_id]
    · exact ⟨∅, Set.finite_empty, fun R hR => hR.elim, fun L hL => (hex ⟨L, hL⟩).elim⟩
  push Not at hsimple
  obtain ⟨W₁, st₁, le₁, ne₁, neW⟩ := hsimple
  obtain ⟨W₁', hc, st'⟩ := semisimple W₁ st₁
  let U := W₁' ⊓ W
  have stU : ∀ g, ∀ x ∈ U, ρ g x ∈ U := fun g x hx => Submodule.mem_inf.mpr
    ⟨st' g x (Submodule.mem_inf.mp hx).1, hW g x (Submodule.mem_inf.mp hx).2⟩
  have hWU : W₁ ⊔ U = W := by
    simp only [U]
    rw [← sup_inf_assoc_of_le W₁' le₁, hc.sup_eq_top, top_inf_eq]
  let q := W₁'.projection W₁ hc.symm
  have hq₁ : ∀ x ∈ W₁, q x = 0 := fun x hx =>
    (Submodule.projection_apply_eq_zero_iff hc.symm).mpr hx
  have hq' : ∀ x ∈ W₁', q x = x := fun x hx => Submodule.projection_apply_of_mem_left hc.symm hx
  have hqU : ∀ x ∈ U, q x = x := fun x hx => hq' x (Submodule.mem_inf.mp hx).1
  have hq : ∀ g x, q (ρ g x) = ρ g (q x) := by
    intro g x
    have hx : x ∈ W₁ ⊔ W₁' := by
      rw [hc.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, map_add, map_add, hq₁ _ (st₁ g a ha), hq' _ (st' g b hb), hq₁ a ha, hq' b hb,
      zero_add, zero_add]
  have lt₁ : Module.finrank ℚ_[p] W₁ < k := by
    rw [← hk]
    exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le₁ neW)
  have ltU : Module.finrank ℚ_[p] U < k := by
    rw [← hk]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_right fun h => ne₁ ?_)
    have hWle : W ≤ W₁' := by
      rw [← h]
      exact inf_le_left
    rw [eq_bot_iff, ← hc.inf_eq_bot]
    exact le_inf le_rfl (le₁.trans hWle)
  obtain ⟨S₁, fin₁, inv₁, rep₁⟩ := ih _ lt₁ W₁ st₁ rfl
  obtain ⟨SU, finU, invU, repU⟩ := ih _ ltU U stU rfl
  have pairs : ∀ R₁ ∈ S₁, ∀ RU ∈ SU, ∃ T : Set (Submodule ℤ_[p] (Fin n → ℚ_[p])), T.Finite ∧
      (∀ M ∈ T, IsInvariantLattice ρ W M) ∧
      ∀ M, IsInvariantLattice ρ W M → M.map (q.restrictScalars ℤ_[p]) = RU →
        M ⊓ W₁.restrictScalars ℤ_[p] = R₁ →
        ∃ M' ∈ T, ∃ f f' : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] (Fin n → ℚ_[p]),
          IsEquivariantOn ρ W f f' ∧ M = M'.map (f.restrictScalars ℤ_[p]) :=
    fun R₁ h₁ RU hRU => graph_lattices ρ hWU q hq hq₁ hqU st₁ stU (inv₁ R₁ h₁) (invU RU hRU)
  choose! T hTfin hTinv hTrep using pairs
  refine ⟨⋃ R₁ ∈ S₁, ⋃ RU ∈ SU, T R₁ RU,
    fin₁.biUnion fun R₁ h₁ => finU.biUnion fun RU hRU => hTfin R₁ h₁ RU hRU, ?_, ?_⟩
  · intro M hM
    simp only [Set.mem_iUnion] at hM
    obtain ⟨R₁, h₁, RU, hRU, hM⟩ := hM
    exact hTinv R₁ h₁ RU hRU M hM
  intro L hL
  have hLW : ∀ x ∈ L, x ∈ W := hL.le
  have hLU : IsInvariantLattice ρ U (L.map (q.restrictScalars ℤ_[p])) := by
    refine ⟨hL.1.map _, ?_, ?_⟩
    · rw [Submodule.map_coe, LinearMap.coe_restrictScalars, Submodule.span_image, hL.2.1]
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact (sup_split hq₁ hqU (by rw [hWU]; exact hx)).1
      · intro u hu
        exact ⟨u, (Submodule.mem_inf.mp hu).2, hqU u hu⟩
    · rintro g _ ⟨x, hx, rfl⟩
      exact ⟨ρ g x, hL.2.2 g x hx, hq g x⟩
  have hL₁ : IsInvariantLattice ρ W₁ (L ⊓ W₁.restrictScalars ℤ_[p]) := by
    refine ⟨hL.1.of_le inf_le_left, le_antisymm ?_ ?_, ?_⟩
    · rw [Submodule.span_le]
      intro x hx
      exact (Submodule.mem_inf.mp hx).2
    · intro w hw
      have hw' : w ∈ Submodule.span ℚ_[p] (L : Set (Fin n → ℚ_[p])) := by
        rw [hL.2.1]
        exact le₁ hw
      obtain ⟨a, ha⟩ := exists_pow_smul_mem hw'
      have mem : (p : ℤ_[p]) ^ a • w ∈ L ⊓ W₁.restrictScalars ℤ_[p] :=
        Submodule.mem_inf.mpr ⟨ha, W₁.smul_of_tower_mem _ hw⟩
      have e : w = ((p : ℚ_[p]) ^ a)⁻¹ • ((p : ℤ_[p]) ^ a • w) := by
        rw [padicInt_smul_eq, smul_smul, PadicInt.coe_pow, PadicInt.coe_natCast,
          inv_mul_cancel₀ (pow_ne_zero _ hp0), one_smul]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span mem)
    · intro g x hx
      obtain ⟨hxL, hxW⟩ := Submodule.mem_inf.mp hx
      exact Submodule.mem_inf.mpr ⟨hL.2.2 g x hxL, st₁ g x hxW⟩
  obtain ⟨RU, hRU, fU, fU', hfU, eU⟩ := repU _ hLU
  obtain ⟨R₁, hR₁, f₁, f₁', hf₁, e₁⟩ := rep₁ _ hL₁
  have hRUinv := invU RU hRU
  have hR₁inv := inv₁ R₁ hR₁
  let A := projectionSum q fU f₁
  let A' := projectionSum q fU' f₁'
  have hA : IsEquivariantOn ρ W A A' := by
    rw [← hWU]
    exact IsEquivariantOn.sum hq hq₁ hqU hfU hf₁
  have hM : IsInvariantLattice ρ W (L.map (A'.restrictScalars ℤ_[p])) := hL.map (hA.symm hW)
  have hLM : L = (L.map (A'.restrictScalars ℤ_[p])).map (A.restrictScalars ℤ_[p]) := by
    rw [← Submodule.map_comp]
    conv_lhs => rw [← Submodule.map_id L]
    exact map_eq_of_eqOn fun x hx => ((hA.2.2.2 x (hLW x hx)).1).symm
  have hLsup : ∀ x ∈ L, x ∈ W₁ ⊔ U := fun x hx => by
    rw [hWU]
    exact hLW x hx
  have hqA' : L.map ((q.restrictScalars ℤ_[p]).comp (A'.restrictScalars ℤ_[p])) =
      L.map ((fU'.restrictScalars ℤ_[p]).comp (q.restrictScalars ℤ_[p])) :=
    map_eq_of_eqOn fun x hx => proj_projectionSum hq₁ hqU hfU.2.2.1 hf₁.2.2.1 (hLsup x hx)
  have hMq : (L.map (A'.restrictScalars ℤ_[p])).map (q.restrictScalars ℤ_[p]) = RU := by
    rw [← Submodule.map_comp, hqA', Submodule.map_comp, eU, ← Submodule.map_comp]
    conv_rhs => rw [← Submodule.map_id RU]
    exact map_eq_of_eqOn fun x hx => (hfU.2.2.2 x (hRUinv.le x hx)).2
  have Aon : ∀ z ∈ W₁, A z = f₁ z := by
    intro z hz
    change fU (q z) + f₁ (z - q z) = f₁ z
    rw [hq₁ z hz, map_zero, zero_add, sub_zero]
  have A'on : ∀ z ∈ W₁, A' z = f₁' z := by
    intro z hz
    change fU' (q z) + f₁' (z - q z) = f₁' z
    rw [hq₁ z hz, map_zero, zero_add, sub_zero]
  have hMW : L.map (A'.restrictScalars ℤ_[p]) ⊓ W₁.restrictScalars ℤ_[p] = R₁ := by
    apply le_antisymm
    · intro x hx
      obtain ⟨hxM, hxW⟩ := Submodule.mem_inf.mp hx
      obtain ⟨y, hy, rfl⟩ := hxM
      have hxW' : A' y ∈ W₁ := hxW
      have e1 : A (A' y) = y := (hA.2.2.2 y (hLW y hy)).1
      have hyW : y ∈ W₁ := by
        rw [← e1, Aon _ hxW']
        exact hf₁.2.1 _ hxW'
      have hyL₁ : y ∈ L ⊓ W₁.restrictScalars ℤ_[p] := Submodule.mem_inf.mpr ⟨hy, hyW⟩
      rw [e₁] at hyL₁
      obtain ⟨r, hr, hry⟩ := hyL₁
      have hry' : f₁ r = y := hry
      show A' y ∈ R₁
      have : A' y = r := by
        calc A' y = f₁' (f₁ (A' y)) := ((hf₁.2.2.2 _ hxW').2).symm
          _ = f₁' y := by rw [← Aon _ hxW', e1]
          _ = f₁' (f₁ r) := by rw [hry']
          _ = r := (hf₁.2.2.2 r (hR₁inv.le r hr)).2
      rw [this]
      exact hr
    · intro r hr
      have hrW : r ∈ W₁ := hR₁inv.le r hr
      have hf₁r : f₁ r ∈ L ⊓ W₁.restrictScalars ℤ_[p] := by
        rw [e₁]
        exact ⟨r, hr, rfl⟩
      refine Submodule.mem_inf.mpr ⟨⟨f₁ r, (Submodule.mem_inf.mp hf₁r).1, ?_⟩, hrW⟩
      show A' (f₁ r) = r
      rw [A'on _ (hf₁.2.1 r hrW)]
      exact (hf₁.2.2.2 r hrW).2
  obtain ⟨M', hM', F, F', hF, eM⟩ := hTrep R₁ hR₁ RU hRU _ hM hMq hMW
  refine ⟨M', Set.mem_iUnion₂.mpr ⟨R₁, hR₁, Set.mem_iUnion₂.mpr ⟨RU, hRU, hM'⟩⟩,
    A ∘ₗ F, F' ∘ₗ A', hA.comp hF, ?_⟩
  rw [hLM, eM, ← Submodule.map_comp]
  rfl

end B0198.RamifiedCharacters
