module

public import B0096.Construction.Formula

@[expose] public section

namespace B0096

noncomputable section

open Finsupp PrecubicalSet Pointwise

variable {r : ℕ} {V : Type} [DecidableEq V] [MulAction (FreeGroup (Fin r)) V]
  {L : AbstractSimplicialComplex V}

local notation "𝒴" => salvettiComplex (subdivisionGraph L) (subdivisionGraph_adj_iff L)

variable (hL : IsInvariant (FreeGroup (Fin r)) L) {Γ' : Subgroup (FreeGroup (Fin r))}
  [hf : Fact (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1)]

theorem salvetti_free {n : ℕ} (g : SemidirectGroup hL Γ') (y : (𝒴).cube (n + 1))
    (h : g • y = y) : g = 1 := by
  have hl := congrArg (fun z : (𝒴).cube (n + 1) => z.1.2 0) h
  change faceSmul hL g.right (y.1.2 0) = y.1.2 0 at hl
  have hr : g.right = 1 := Subtype.ext
    ((faceSmul_injective hL hf.out (y.1.2 0)).eq_iff.1 (hl.trans (faceSmul_one hL _).symm))
  have ha := congrArg (fun z : (𝒴).cube (n + 1) => z.1.1) h
  change g.left * artinAction L hL g.right y.1.1 = y.1.1 at ha
  rw [hr] at ha
  simp only [OneMemClass.coe_one, map_one, MulAut.one_apply, mul_eq_right] at ha
  exact SemidirectProduct.ext ha hr

variable [hLf : Fact (IsInvariant (FreeGroup (Fin r)) L)]

theorem chain_free_zero (γ : Γ') (σ : chainSet L 0) (h : γ • σ = σ) : γ = 1 := by
  have hl := congrArg (fun τ : chainSet L 0 => τ.1 0) h
  change faceSmul hLf.out (γ : FreeGroup (Fin r)) (σ.1 0) = σ.1 0 at hl
  exact Subtype.ext
    ((faceSmul_injective hLf.out hf.out (σ.1 0)).eq_iff.1 (hl.trans (faceSmul_one hLf.out _).symm))

def chainOfCube (y : (𝒴).cube 1) : chainSet L 0 :=
  ⟨y.1.2, y.2⟩

omit hf in
theorem card_salvetti_orbits_one :
    Nat.card (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube 1)) =
      Nat.card (MulAction.orbitRel.Quotient Γ' (chainSet L 0)) := by
  refine Nat.card_congr (Equiv.ofBijective (Quotient.map chainOfCube fun y y' h => ?_) ⟨?_, ?_⟩)
  · obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
    exact MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨g.right, rfl⟩)
  · intro o o' h
    induction o using Quotient.inductionOn with
    | h y =>
    induction o' using Quotient.inductionOn with
    | h y' =>
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h))
    refine Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2
      ⟨⟨y.1.1 * (artinAction L hL γ y'.1.1)⁻¹, γ⟩, Subtype.ext (Prod.ext ?_ ?_)⟩))
    · change y.1.1 * (artinAction L hL γ y'.1.1)⁻¹ * artinAction L hL γ y'.1.1 = y.1.1
      rw [inv_mul_cancel_right]
    · exact congrArg Subtype.val hγ
  · intro c
    induction c using Quotient.inductionOn with
    | h σ =>
    exact ⟨Quotient.mk _ ⟨(1, σ.1), σ.2⟩, rfl⟩

variable (Λ : Subgroup (SemidirectGroup hL Γ')) [Λ.Normal]

omit hf [Λ.Normal] in
theorem card_chain_orbits_zero :
    Nat.card (MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L 0)) =
      Nat.card (MulAction.orbitRel.Quotient (Λ.comap SemidirectProduct.inr) (chainSet L 0)) := by
  refine Nat.card_congr (Quotient.congr (Equiv.refl _) fun a b => ?_)
  constructor
  · rintro ⟨⟨_, ⟨γ, hγ, rfl⟩⟩, h⟩
    exact ⟨⟨γ, hγ⟩, h⟩
  · rintro ⟨⟨γ, hγ⟩, h⟩
    exact ⟨⟨_, ⟨γ, hγ, rfl⟩⟩, h⟩

theorem card_vertex_orbits_mul_index [Finite (MulAction.orbitRel.Quotient Λ ((𝒴).cube 0))]
    [∀ n, Finite (MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L n))] :
    Nat.card (MulAction.orbitRel.Quotient Λ ((𝒴).cube 0)) * (Λ.comap SemidirectProduct.inr).index *
        Nat.card (MulAction.orbitRel.Quotient Γ' (chainSet L 0)) =
      Λ.index * Nat.card (MulAction.orbitRel.Quotient Γ' (chainSet L 0)) := by
  have h1 : Nat.card (MulAction.orbitRel.Quotient Λ ((𝒴).cube 1)) =
      Nat.card (MulAction.orbitRel.Quotient Λ ((𝒴).cube 0)) *
        Nat.card (MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L 0)) := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (inducedEquiv hL Λ 0).symm
  have h2 := card_orbitRel_subgroup (X := (𝒴).cube 1) Λ (fun g y h => salvetti_free hL g y h)
  have h3 := card_orbitRel_subgroup (X := chainSet L 0) (Λ.comap SemidirectProduct.inr)
    (fun γ σ h => chain_free_zero γ σ h)
  rw [card_salvetti_orbits_one] at h2
  rw [card_chain_orbits_zero, h3] at h1
  rw [← h2, h1]
  ring

omit hf in
theorem finite_chain_orbits [Finite (MulAction.orbitRel.Quotient Λ ((𝒴).cube 0))]
    [∀ n, Finite (MulAction.orbitRel.Quotient Λ ((𝒴).cube n))] (n : ℕ) :
    Finite (MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L n)) := by
  let o₀ : MulAction.orbitRel.Quotient Λ ((𝒴).cube 0) :=
    Quotient.mk _ (vertexCube (subdivisionGraph L) (subdivisionGraph_adj_iff L) 1)
  exact Finite.of_injective (fun c => inducedEquiv hL Λ n (o₀, c))
    fun c c' h => (Prod.mk.inj ((inducedEquiv hL Λ n).injective h)).2

omit hf in
omit [Λ.Normal] in
theorem betti_chain_eq_zero (h : IsEmpty (chainSet L 0)) (k : Type) [Field k] (n : ℕ) :
    betti (C := fun n => MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L n) →₀ k)
      (fun n => descend (chainSubgroup hL Λ)
        (orderedBoundary (k := k) (isFaceClosed_chainSet L) n)) n = 0 := by
  have hf : IsEmpty L.faces := ⟨fun s => h.false ⟨fun _ => s, fun i j hij => absurd hij
    (by have := i.2; have := j.2; rw [Fin.lt_def]; omega)⟩⟩
  have : IsEmpty (MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L n)) :=
    ⟨fun o => hf.false (o.out.1 0)⟩
  exact Module.finrank_zero_of_subsingleton

variable (k : Type) [Field k] (R : ℕ) {R₀ : ℕ}
  (hR₀ : ∀ s ∈ L.faces, ∀ u ∈ s, ∀ w ∈ s,
    ((orbitCoordinate (Γ := FreeGroup (Fin r)) u)⁻¹ * orbitCoordinate w).norm ≤ R₀)
  (hR : R₀ ≤ R) (horb : Finite (MulAction.orbitRel.Quotient (FreeGroup (Fin r)) V))
  (hloc : ∀ v : V, {s | s ∈ L.faces ∧ v ∈ s}.Finite)

def errorConstant (m : ℕ) : ℝ :=
  ((m + 2) * Nat.card (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube (m + 2))) +
    2 * (m + 3) *
      Nat.card (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube (m + 3))) +
    (m + 4) * Nat.card (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube (m + 4))) : ℕ)

include hR₀ hR horb hloc in
theorem abs_groupBetti_sub_le [Γ'.FiniteIndex] [Λ.FiniteIndex] (N : ℕ)
    (hN : ∀ (s : L.faces) (m : ℕ), 0 < m → m < N →
      (SemidirectProduct.inl (PresentedGroup.of s ^ m) : SemidirectGroup hL Γ') ∉ Λ) (m : ℕ) :
    (N : ℝ) * |(groupBetti k Λ (m + 3) : ℝ) / Λ.index -
      (quotientBetti k L (chainSubgroup hL Λ) (m + 2) : ℝ) /
        (Λ.comap SemidirectProduct.inr).index| ≤ errorConstant (Γ' := Γ') hL m := by
  have hG : ∀ n, Finite (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube n)) :=
    fun n => finite_salvetti_orbits hL Γ' horb hloc n
  have hQ : ∀ n, Finite (MulAction.orbitRel.Quotient Λ ((𝒴).cube n)) := fun n => by
    have := hG n
    exact finite_orbitRel_subgroup Λ
  have hS : ∀ n, Finite (MulAction.orbitRel.Quotient (chainSubgroup hL Λ) (chainSet L n)) :=
    finite_chain_orbits hL Λ
  have hcard : ∀ n, Nat.card (MulAction.orbitRel.Quotient Λ ((𝒴).cube (n + 1))) =
      Λ.index * Nat.card (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube (n + 1))) :=
    fun n => card_orbitRel_subgroup Λ (fun g y h => salvetti_free hL g y h)
  have hqB := quotientBetti_eq_betti_chain (Γ := FreeGroup (Fin r)) k (L := L)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hf.out (chainSubgroup hL Λ) (m + 2)
  have hβ : groupBetti k Λ (m + 3) =
      betti (C := fun n => MulAction.orbitRel.Quotient Λ ((𝒴).cube n) →₀ k)
        (fun n => descend Λ (cubicalBoundary k 𝒴 n)) (m + 3) := by
    rw [groupBetti_eq_betti R k hL Γ' hR₀ hR Λ (m + 3)]
    exact betti_descend_collapse R k hL Γ' hR₀ hR horb hloc Λ m
  have hβ0 := betti_faceBoundary_descend hL Λ k (m + 1)
  have hD : ∀ n, (descend Λ (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k n)).comp
      (descend Λ (cubicalBoundary k 𝒴 n)) =
      (descend Λ (faceBoundary k 𝒴 false n)).comp
        (descend Λ (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k (n + 1))) :=
    fun n => by
      rw [← descend_comp Λ (isEquivariant_twistMap k hL Γ' n),
        ← descend_comp Λ (isEquivariant_faceBoundary k hL Γ' n),
        twistMap_comp_cubicalBoundary]
  have hdiff := abs_betti_succ_sub_le
    (isComplex_descend Λ (isEquivariant_salvettiBoundary k hL Γ')
      (isComplex_cubicalBoundary (k := k) (X := 𝒴)))
    (isComplex_descend Λ (isEquivariant_faceBoundary k hL Γ')
      (faceBoundary_comp (k := k) (X := 𝒴) (b := false)))
    (fun n => descend Λ (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k n)) hD (m + 2)
  have hk : ∀ n, N * Module.finrank k (LinearMap.ker (descend Λ
      (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k (n + 1)))) ≤
      (n + 1) * (Λ.index *
        Nat.card (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube (n + 1)))) :=
    fun n => by
      rw [← hcard]
      exact finrank_ker_descend_twistMap_le k hL Λ N hN
  have hidx : (0 : ℝ) < Λ.index := by
    exact_mod_cast Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hidx' : (0 : ℝ) < (Λ.comap SemidirectProduct.inr).index := by
    have : (Λ.comap SemidirectProduct.inr).FiniteIndex := inferInstance
    exact_mod_cast Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hratio : ((Nat.card (MulAction.orbitRel.Quotient Λ ((𝒴).cube 0)) *
      quotientBetti k L (chainSubgroup hL Λ) (m + 2) : ℕ) : ℝ) / Λ.index =
      (quotientBetti k L (chainSubgroup hL Λ) (m + 2) : ℝ) /
        (Λ.comap SemidirectProduct.inr).index := by
    by_cases hc : Nat.card (MulAction.orbitRel.Quotient Γ' (chainSet L 0)) = 0
    · have hcE : IsEmpty (chainSet L 0) := ⟨fun σ => by
        have := hG 1
        have : Nonempty (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube 1)) :=
          ⟨Quotient.mk _ ⟨(1, σ.1), σ.2⟩⟩
        have hpos := Nat.card_pos (α := MulAction.orbitRel.Quotient (SemidirectGroup hL Γ')
          ((𝒴).cube 1))
        rw [card_salvetti_orbits_one hL] at hpos
        omega⟩
      rw [hqB, betti_chain_eq_zero hL Λ hcE k]
      simp
    · have h := card_vertex_orbits_mul_index hL Λ
      have h' : Nat.card (MulAction.orbitRel.Quotient Λ ((𝒴).cube 0)) *
          (Λ.comap SemidirectProduct.inr).index = Λ.index := Nat.eq_of_mul_eq_mul_right
        (Nat.pos_of_ne_zero hc) h
      rw [div_eq_div_iff hidx.ne' hidx'.ne']
      rw [← h']
      push_cast
      ring
  have hK : N * (Module.finrank k (LinearMap.ker (descend Λ
      (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k (m + 2)))) +
      2 * Module.finrank k (LinearMap.ker (descend Λ
        (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k (m + 2 + 1)))) +
      Module.finrank k (LinearMap.ker (descend Λ
        (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k (m + 2 + 2))))) ≤
      Λ.index * ((m + 2) * Nat.card (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ')
        ((𝒴).cube (m + 2))) + 2 * (m + 3) * Nat.card (MulAction.orbitRel.Quotient
        (SemidirectGroup hL Γ') ((𝒴).cube (m + 3))) + (m + 4) * Nat.card
        (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube (m + 4)))) := by
    have h1 := hk (m + 1)
    have h2 := hk (m + 2)
    have h3 := hk (m + 3)
    nlinarith
  have h1 : |(betti (C := fun n => MulAction.orbitRel.Quotient Λ ((𝒴).cube n) →₀ k)
      (fun n => descend Λ (cubicalBoundary k 𝒴 n)) (m + 3) : ℝ) -
      (betti (C := fun n => MulAction.orbitRel.Quotient Λ ((𝒴).cube n) →₀ k)
      (fun n => descend Λ (faceBoundary k 𝒴 false n)) (m + 3) : ℝ)| ≤
      (Module.finrank k (LinearMap.ker (descend Λ
      (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k (m + 2)))) +
      2 * Module.finrank k (LinearMap.ker (descend Λ
        (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k (m + 2 + 1)))) +
      Module.finrank k (LinearMap.ker (descend Λ
        (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k (m + 2 + 2)))) : ℕ) := by
    push_cast
    exact_mod_cast hdiff
  rw [← hratio, ← sub_div, abs_div, abs_of_pos hidx, ← mul_div_assoc, div_le_iff₀ hidx, hβ,
    hqB, ← hβ0]
  unfold errorConstant
  have hKr : (N : ℝ) * ((Module.finrank k (LinearMap.ker (descend Λ
      (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k (m + 2)))) +
      2 * Module.finrank k (LinearMap.ker (descend Λ
        (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k (m + 2 + 1)))) +
      Module.finrank k (LinearMap.ker (descend Λ
        (twistMap (subdivisionGraph L) (subdivisionGraph_adj_iff L) k (m + 2 + 2)))) : ℕ) : ℝ) ≤
      ((m + 2) * Nat.card (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ')
        ((𝒴).cube (m + 2))) + 2 * (m + 3) * Nat.card (MulAction.orbitRel.Quotient
        (SemidirectGroup hL Γ') ((𝒴).cube (m + 3))) + (m + 4) * Nat.card
        (MulAction.orbitRel.Quotient (SemidirectGroup hL Γ') ((𝒴).cube (m + 4))) : ℕ) *
        (Λ.index : ℝ) := by
    rw [mul_comm _ (Λ.index : ℝ)]
    exact_mod_cast hK
  calc (N : ℝ) * |_ - _| ≤ N * _ := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
    _ ≤ _ := hKr

omit [Λ.Normal] in
include hR₀ hR horb hloc in
theorem tendsto_groupBetti_sub [Γ'.Normal] [Γ'.FiniteIndex]
    (c : ℕ → Subgroup (SemidirectGroup hL Γ')) (hc : IsResidualChain c) (q : ℕ) (hq : 3 ≤ q) :
    Filter.Tendsto (fun j => (groupBetti k (c j) q : ℝ) / (c j).index -
      (quotientBetti k L (((c j).comap SemidirectProduct.inr).map Γ'.subtype) (q - 1) : ℝ) /
        ((c j).comap SemidirectProduct.inr).index) Filter.atTop (nhds 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
  have hq1 : m + 3 - 1 = m + 2 := by omega
  have hev : ∀ N : ℕ, ∀ᶠ j in Filter.atTop, ∀ (s : L.faces) (m' : ℕ), 0 < m' → m' < N →
      (SemidirectProduct.inl (PresentedGroup.of s ^ m') : SemidirectGroup hL Γ') ∉ c j := by
    intro N
    have := finite_faceQuotient hL Γ' horb hloc
    have key : ∀ (o : FaceQuotient hL Γ') (m' : Fin N), ∀ᶠ j in Filter.atTop, 0 < (m' : ℕ) →
        (SemidirectProduct.inl (PresentedGroup.of o.out ^ (m' : ℕ)) : SemidirectGroup hL Γ') ∉
          c j := by
      intro o m'
      by_cases hm : 0 < (m' : ℕ)
      · have hne : (SemidirectProduct.inl (PresentedGroup.of o.out ^ (m' : ℕ)) :
            SemidirectGroup hL Γ') ≠ 1 := fun h =>
          RightAngledArtinGroup.pow_of_ne_one _ hm
            (SemidirectProduct.inl_injective (h.trans (map_one _).symm))
        have hnot : (SemidirectProduct.inl (PresentedGroup.of o.out ^ (m' : ℕ)) :
            SemidirectGroup hL Γ') ∉ ⨅ j, c j := by
          rw [hc.2.2.2, Subgroup.mem_bot]
          exact hne
        obtain ⟨j₀, hj₀⟩ := not_forall.1 fun h => hnot (Subgroup.mem_iInf.2 h)
        exact Filter.eventually_atTop.2 ⟨j₀, fun j hj _ h => hj₀ (hc.2.2.1 hj h)⟩
      · exact Filter.Eventually.of_forall fun _ h => absurd h hm
    refine (Filter.eventually_all.2 fun p : FaceQuotient hL Γ' × Fin N => key p.1 p.2).mono
      fun j hj s m' hm hmN hmem => ?_
    obtain ⟨γ, hγ, hγs⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (faceSetoid hL Γ') s))
    refine hj (Quotient.mk _ s, ⟨m', hmN⟩) hm ?_
    have e : (SemidirectProduct.inl (PresentedGroup.of s ^ m') : SemidirectGroup hL Γ') =
        SemidirectProduct.inr ⟨γ, hγ⟩ *
          SemidirectProduct.inl (PresentedGroup.of (Quotient.mk (faceSetoid hL Γ') s).out ^ m') *
          (SemidirectProduct.inr ⟨γ, hγ⟩)⁻¹ := by
      rw [← map_inv, ← SemidirectProduct.inl_aut]
      congr 1
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, map_pow, artinAction_of]
      exact (congrArg (fun u => (PresentedGroup.of u : RightAngledArtinGroup
        (subdivisionGraph L)) ^ m') hγs).symm
    have := (hc.1 j).conj_mem _ hmem (SemidirectProduct.inr ⟨γ, hγ⟩)⁻¹
    rw [e] at this
    simpa [mul_assoc] using this
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hC : 0 ≤ errorConstant (Γ' := Γ') hL m := Nat.cast_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_gt (errorConstant (Γ' := Γ') hL m / ε)
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.1 (hev N)
  refine ⟨j₀, fun j hj => ?_⟩
  have := hc.1 j
  have := hc.2.1 j
  have hb := abs_groupBetti_sub_le hL (c j) k R hR₀ hR horb hloc N (hj₀ j hj) m
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hC hε.le) hN
  rw [Real.dist_eq, sub_zero, hq1]
  have h1 : errorConstant (Γ' := Γ') hL m < ε * N := by
    rwa [div_lt_iff₀ hε, mul_comm] at hN
  have h2 := lt_of_le_of_lt hb h1
  rw [mul_comm ε] at h2
  exact lt_of_mul_lt_mul_left h2 hNpos.le

end

end B0096
