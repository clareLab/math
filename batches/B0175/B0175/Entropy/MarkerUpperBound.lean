module

public import B0175.Entropy.MarkerResidual
public import B0175.Entropy.UpperBound
public import B0175.Entropy.ProductSubshift
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

namespace B0175

open Real Filter Topology

section Orbits

variable {Γ : Type*} [Group Γ] {N : Subgroup Γ}

theorem exists_iterate_inv_smul_eq [Finite (Γ ⧸ N)] (c : Γ) (v : Γ ⧸ N) :
    ∃ k : ℕ, (fun u : Γ ⧸ N => c⁻¹ • u)^[k]
      (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers c) (Γ ⧸ N)) v).out = v := by
  obtain ⟨l, hl⟩ := exists_smul_eq_out (L := Subgroup.zpowers c) v
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp l.2
  let f : Equiv.Perm (Γ ⧸ N) := MulAction.toPerm (c⁻¹ : Γ)
  have hs : f.SameCycle
      (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers c) (Γ ⧸ N)) v).out v := by
    refine ⟨a, ?_⟩
    have e : f ^ a = MulAction.toPerm ((c⁻¹ : Γ) ^ a) :=
      (map_zpow (MulAction.toPermHom Γ (Γ ⧸ N)) c⁻¹ a).symm
    rw [e, MulAction.toPerm_apply, ← hl, ← ha, smul_smul, inv_zpow, inv_mul_cancel, one_smul]
  obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
  refine ⟨k, ?_⟩
  have hf : (fun u : Γ ⧸ N => c⁻¹ • u) = ⇑f :=
    funext fun u => (MulAction.toPerm_apply _ _).symm
  rw [hf, Equiv.Perm.iterate_eq_pow]
  exact hk

open Classical in
noncomputable def orbitRepresentatives [Finite (Γ ⧸ N)] (c : Γ) : Finset (Γ ⧸ N) :=
  letI : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers c) (Γ ⧸ N)) := Quotient.finite _
  letI := Fintype.ofFinite (MulAction.orbitRel.Quotient (Subgroup.zpowers c) (Γ ⧸ N))
  Finset.univ.image fun O : MulAction.orbitRel.Quotient (Subgroup.zpowers c) (Γ ⧸ N) => O.out

theorem exists_mem_orbitRepresentatives [Finite (Γ ⧸ N)] (c : Γ) (v : Γ ⧸ N) :
    ∃ t ∈ orbitRepresentatives c, ∃ k : ℕ, (fun u : Γ ⧸ N => c⁻¹ • u)^[k] t = v := by
  classical
  have : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers c) (Γ ⧸ N)) := Quotient.finite _
  let := Fintype.ofFinite (MulAction.orbitRel.Quotient (Subgroup.zpowers c) (Γ ⧸ N))
  obtain ⟨k, hk⟩ := exists_iterate_inv_smul_eq c v
  refine ⟨_, ?_, k, hk⟩
  unfold orbitRepresentatives
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem card_orbitRepresentatives_mul_le [N.Normal] [N.FiniteIndex] (c : Γ) :
    (orbitRepresentatives (N := N) c).card * (N.subgroupOf (Subgroup.zpowers c)).index ≤
      N.index := by
  classical
  have : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers c) (Γ ⧸ N)) := Quotient.finite _
  let := Fintype.ofFinite (MulAction.orbitRel.Quotient (Subgroup.zpowers c) (Γ ⧸ N))
  have h1 : (orbitRepresentatives (N := N) c).card ≤
      Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers c) (Γ ⧸ N)) := by
    unfold orbitRepresentatives
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  rw [← card_orbits_mul_index (L := Subgroup.zpowers c) (N := N)]
  exact Nat.mul_le_mul_right _ h1

end Orbits

section Count

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] {M : Subgroup Γ}
  (ψ : M →* Multiplicative ℤ) {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {d : ℕ}
  {L : Λ → MarkerClass p → Subgroup Γ} {Y : ∀ i κ, AddSubgroup (L i κ → Fin d → ZMod p)}
  {W₀ : ∀ i κ, Finset (L i κ)} {P : ∀ i κ, AddSubgroup (W₀ i κ → Fin d → ZMod p)}

variable (W₀) in
open Classical in
noncomputable def upperWindow (σ c₀ : Γ) (J : ℕ) : Finset Γ :=
  insert 1 (insert c₀ ((Finset.range ((p ^ 2) ^ J + 1)).image (fun n => σ ^ n) ∪
    (Finset.univ ×ˢ classesBelow (p := p) J).biUnion fun q : Λ × MarkerClass p =>
      ((W₀ q.1 q.2) ×ˢ Finset.range ((p ^ 2) ^ J + 1)).image
        fun r => ((r.1 : L q.1 q.2) : Γ) * σ ^ r.2))

omit [Fact p.Prime] [DecidableEq Λ] in
theorem one_mem_upperWindow (σ c₀ : Γ) (J : ℕ) : (1 : Γ) ∈ upperWindow W₀ σ c₀ J := by
  classical
  unfold upperWindow
  exact Finset.mem_insert_self _ _

omit [Fact p.Prime] [DecidableEq Λ] in
theorem mem_upperWindow_of_eq (σ c₀ : Γ) (J : ℕ) : c₀ ∈ upperWindow W₀ σ c₀ J := by
  classical
  unfold upperWindow
  exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

omit [Fact p.Prime] [DecidableEq Λ] in
theorem pow_mem_upperWindow (σ c₀ : Γ) (J : ℕ) {n : ℕ} (hn : n ≤ (p ^ 2) ^ J) :
    σ ^ n ∈ upperWindow W₀ σ c₀ J := by
  classical
  unfold upperWindow
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))))

omit [Fact p.Prime] [DecidableEq Λ] in
theorem mul_pow_mem_upperWindow (σ c₀ : Γ) (J : ℕ) (i : Λ) (κ : MarkerClass p)
    (hκ : κ.1.1 < J) {w : L i κ} (hw : w ∈ W₀ i κ) {n : ℕ} (hn : n ≤ (p ^ 2) ^ J) :
    (w : Γ) * σ ^ n ∈ upperWindow W₀ σ c₀ J := by
  classical
  unfold upperWindow
  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨(i, κ), Finset.mem_product.2 ⟨Finset.mem_univ _,
      mem_classesBelow.2 hκ⟩, Finset.mem_image.2 ⟨(w, n), Finset.mem_product.2 ⟨hw,
        Finset.mem_range.2 (by omega)⟩, rfl⟩⟩)))

theorem card_supported_ker_le {N : Subgroup Γ} [N.Normal] [Fintype (Γ ⧸ N)]
    [DecidableEq (Γ ⧸ N)] (L : Subgroup Γ) (W₀ : Finset L)
    (P : AddSubgroup (W₀ → Fin d → ZMod p)) (S : Finset (Γ ⧸ N)) :
    (Nat.card (supportedSubgroup (factorResidual N L W₀ P).ker S) : ℝ) ≤
      exp (S.card / Fintype.card (Γ ⧸ N) * Real.log (Nat.card (windowMicrostates N L W₀ P))) := by
  have h := card_supportedSubgroup_pow_le (factorResidual N L W₀ P).ker
    (fun c f hf => mul_right_mem_ker_factorResidual hf c) S
  rw [natCard_ker_factorResidual] at h
  have hn : (0 : ℝ) < Fintype.card (Γ ⧸ N) := Nat.cast_pos.mpr Fintype.card_pos
  have ha : (0 : ℝ) < Nat.card (supportedSubgroup (factorResidual N L W₀ P).ker S) :=
    Nat.cast_pos.mpr Nat.card_pos
  have hb : (0 : ℝ) < Nat.card (windowMicrostates N L W₀ P) := by
    rw [← natCard_ker_factorResidual]
    exact Nat.cast_pos.mpr Nat.card_pos
  have h' : (Nat.card (supportedSubgroup (factorResidual N L W₀ P).ker S) : ℝ) ^
      Fintype.card (Γ ⧸ N) ≤ (Nat.card (windowMicrostates N L W₀ P) : ℝ) ^ S.card := by
    exact_mod_cast h
  have hlog := Real.log_le_log (pow_pos ha _) h'
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [← Real.exp_log ha]
  refine Real.exp_le_exp.mpr ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hn]
  linarith

noncomputable def markerUpperExponent (J : ℕ) (n T δ : ℝ) (q K : Λ → MarkerClass p → ℝ) : ℝ :=
  n * binEntropy δ + (T + δ * n) * Real.log ((p : ℝ) ^ 2) +
    ∑ i, (∑ κ ∈ classesBelow (p := p) J, (n * binEntropy δ + δ * n * Real.log (q i κ) +
      (1 + ((p : ℝ) ^ 2) ^ J * (((p : ℝ) ^ 2) ^ J + 2) * δ) / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) *
        Real.log (K i κ)) +
      (1 + ((p : ℝ) ^ 2) ^ J * (((p : ℝ) ^ 2) ^ J + 2) * δ) * n / ((p : ℝ) ^ 2) ^ J *
        Real.log ((p : ℝ) ^ d))

theorem pow_le_exp_mul_log {x : ℝ} (hx : 1 ≤ x) {k : ℕ} {t : ℝ} (hk : (k : ℝ) ≤ t) :
    x ^ k ≤ exp (t * Real.log x) := by
  rw [← Real.exp_log (pow_pos (lt_of_lt_of_le one_pos hx) k), Real.log_pow]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk (Real.log_nonneg hx))

theorem card_topologicalMicrostates_markerSystem_le (hL : ∀ i κ, L i κ ≤ M)
    (hψ : ∀ i κ (m : M), (m : Γ) ∈ L i κ → ψ m = 1)
    (hYZ : ∀ i κ, (Y i κ : Set (L i κ → Fin d → ZMod p)) ⊆
      finiteTypeSubshift (L i κ) (W₀ i κ) (P i κ))
    {σ c₀ : M} (hσ : ψ σ = Multiplicative.ofAdd 1) (hc₀ : ψ c₀ = 1)
    (N : Subgroup Γ) [N.Normal] [N.FiniteIndex] (J : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    (Nat.card (topologicalMicrostates (markerSystem ψ L Y) N
      (upperWindow W₀ (σ : Γ) (c₀ : Γ) J) δ) : ℝ) ≤
      exp (markerUpperExponent (Λ := Λ) (p := p) (d := d) J N.index
        (orbitRepresentatives (N := N) (c₀ : Γ)).card δ
        (fun i κ => Nat.card (((W₀ i κ → Fin d → ZMod p) ⧸ P i κ) × (Fin d → ZMod p)))
        (fun i κ => Nat.card (windowMicrostates N (L i κ) (W₀ i κ) (P i κ)))) := by
  classical
  let := Fintype.ofFinite (Γ ⧸ N)
  have : Nonempty (Fin (p ^ 2)) := ⟨⟨0, pow_pos (Fact.out : p.Prime).pos 2⟩⟩
  have hidx : N.index = Fintype.card (Γ ⧸ N) := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  rw [hidx]
  have hn0 : (0 : ℝ) < Fintype.card (Γ ⧸ N) := Nat.cast_pos.mpr Fintype.card_pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hβ1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ hp1
  have hβ0 : (0 : ℝ) < (p : ℝ) ^ 2 := lt_of_lt_of_le one_pos hβ1
  have hMf : (topologicalMicrostates (markerSystem ψ L Y) N
      (upperWindow W₀ (σ : Γ) (c₀ : Γ) J) δ).Finite := Set.toFinite _
  rw [Nat.card_eq_card_finite_toFinset hMf]
  let Bd : (Γ ⧸ N → Fin (p ^ 2) × (Λ → Fin d → ZMod p)) → Finset (Γ ⧸ N) :=
    fun φ => Finset.univ.filter fun v => ∀ x ∈ markerSystem ψ L Y,
      ∃ w ∈ upperWindow W₀ (σ : Γ) (c₀ : Γ) J, x w ≠ φ (w⁻¹ • v)
  have hBd : ∀ φ ∈ hMf.toFinset, ((Bd φ).card : ℝ) ≤ δ * Fintype.card (Γ ⧸ N) := by
    intro φ hφ
    have h := (Set.Finite.mem_toFinset hMf).mp hφ
    simp only [topologicalMicrostates, Set.mem_ofPred_eq] at h
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hidx] at h
    exact h
  have hgood : ∀ φ, ∀ v ∉ Bd φ, ∃ x ∈ markerSystem ψ L Y,
      ∀ w ∈ upperWindow W₀ (σ : Γ) (c₀ : Γ) J, x w = φ (w⁻¹ • v) := by
    intro φ v hv
    have h : ¬ ∀ x ∈ markerSystem ψ L Y,
        ∃ w ∈ upperWindow W₀ (σ : Γ) (c₀ : Γ) J, x w ≠ φ (w⁻¹ • v) := fun h =>
      hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    push Not at h
    exact h
  let mk : (Γ ⧸ N → Fin (p ^ 2) × (Λ → Fin d → ZMod p)) → Γ ⧸ N → Fin (p ^ 2) :=
    fun φ u => (φ u).1
  have hWσ : ∀ n ≤ (p ^ 2) ^ J, (σ : Γ) ^ n ∈ upperWindow W₀ (σ : Γ) (c₀ : Γ) J :=
    fun n hn => pow_mem_upperWindow _ _ J hn
  have hchg : ∀ φ, ∀ v ∉ Bd φ, mk φ ((c₀ : Γ)⁻¹ • v) = mk φ v := by
    intro φ v hv
    obtain ⟨x, ⟨z, hz, hxz⟩, h⟩ := hgood φ v hv
    have h1 := h _ (mem_upperWindow_of_eq (W₀ := W₀) (σ : Γ) (c₀ : Γ) J)
    have h0 := h _ (one_mem_upperWindow (W₀ := W₀) (σ : Γ) (c₀ : Γ) J)
    rw [inv_one, one_smul] at h0
    show (φ ((c₀ : Γ)⁻¹ • v)).1 = (φ v).1
    rw [← h1, ← h0]
    have := hxz.1 1 c₀ hc₀
    rwa [one_mul] at this
  have hph : ∀ φ, ∀ v ∉ Bd φ, v ∈ legalSet J (σ : Γ) (mk φ) ∧
      (σ : Γ)⁻¹ • v ∈ legalSet J (σ : Γ) (mk φ) ∧
        windowPhase J (σ : Γ) (mk φ) ((σ : Γ)⁻¹ • v) = windowPhase J (σ : Γ) (mk φ) v + 1 := by
    intro φ v hv
    obtain ⟨x, ⟨z, hz, hxz⟩, h⟩ := hgood φ v hv
    exact good_phase ψ hσ hz hxz J fun n hn => h _ (hWσ n hn)
  have hres : ∀ φ, ∀ v ∉ Bd φ, ∀ i, ∀ κ ∈ classesBelow (p := p) J,
      factorResidual N (L i κ) (W₀ i κ) (P i κ) (fun u =>
        if u ∈ classSet J (σ : Γ) (mk φ) κ then (φ u).2 i else 0) v = 0 := by
    intro φ v hv i κ hκ
    obtain ⟨x, ⟨z, hz, hxz⟩, h⟩ := hgood φ v hv
    exact good_residual ψ hσ hz hxz hL hψ hYZ J (fun n hn => h _ (hWσ n hn)) i κ
      (mem_classesBelow.1 hκ) fun w hw n hn =>
        h _ (mul_pow_mem_upperWindow _ _ J i κ (mem_classesBelow.1 hκ) hw hn)
  have himg : (((hMf.toFinset).image mk).card : ℝ) ≤
      exp (Fintype.card (Γ ⧸ N) * binEntropy δ) * ((p : ℝ) ^ 2) ^
        ((orbitRepresentatives (N := N) (c₀ : Γ)).card + ⌊δ * Fintype.card (Γ ⧸ N)⌋₊) := by
    have h := card_le_of_few_changes (D := Fin (p ^ 2)) (fun v => (c₀ : Γ)⁻¹ • v)
      (orbitRepresentatives (N := N) (c₀ : Γ)) (exists_mem_orbitRepresentatives (c₀ : Γ)) hδ0 hδ
      ((hMf.toFinset).image mk) (fun f hf => ?_)
    · rw [Fintype.card_fin] at h
      exact_mod_cast h
    · obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hf
      refine le_trans ?_ (hBd φ hφ)
      refine Nat.cast_le.mpr (Finset.card_le_card fun v hv => ?_)
      by_contra hvB
      exact (Finset.mem_filter.mp hv).2 (hchg φ v hvB)
  let C : ℝ := ((p : ℝ) ^ 2) ^ J * (((p : ℝ) ^ 2) ^ J + 2)
  have hC0 : 0 ≤ C := by positivity
  let q : Λ → MarkerClass p → ℝ := fun i κ =>
    Nat.card (((W₀ i κ → Fin d → ZMod p) ⧸ P i κ) × (Fin d → ZMod p))
  let K : Λ → MarkerClass p → ℝ := fun i κ =>
    Nat.card (windowMicrostates N (L i κ) (W₀ i κ) (P i κ))
  let a : Λ → MarkerClass p → ℝ := fun i κ =>
    Fintype.card (Γ ⧸ N) * binEntropy δ + δ * Fintype.card (Γ ⧸ N) * Real.log (q i κ) +
      (1 + C * δ) / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) * Real.log (K i κ)
  let b : ℝ := (1 + C * δ) * Fintype.card (Γ ⧸ N) / ((p : ℝ) ^ 2) ^ J * Real.log ((p : ℝ) ^ d)
  have hq1 : ∀ i κ, 1 ≤ q i κ := by
    intro i κ
    have : Finite ((W₀ i κ → Fin d → ZMod p) ⧸ P i κ) :=
      Finite.of_surjective _ (QuotientAddGroup.mk'_surjective _)
    exact Nat.one_le_cast.mpr Nat.card_pos
  have hK1 : ∀ i κ, 1 ≤ K i κ := by
    intro i κ
    have h0 : (0 : Γ ⧸ N → Fin d → ZMod p) ∈ windowMicrostates N (L i κ) (W₀ i κ) (P i κ) :=
      fun _ => zero_mem _
    have : Nonempty (windowMicrostates N (L i κ) (W₀ i κ) (P i κ)) := ⟨⟨0, h0⟩⟩
    exact Nat.one_le_cast.mpr Nat.card_pos
  have hfib : ∀ φM ∈ (hMf.toFinset).image mk,
      (((hMf.toFinset).filter fun φ => mk φ = φM).card : ℝ) ≤
        ∏ i, ((∏ κ ∈ classesBelow (p := p) J, exp (a i κ)) * exp b) := by
    intro φM hφM
    obtain ⟨φ₀, hφ₀, rfl⟩ := Finset.mem_image.mp hφM
    have hB := hph φ₀
    have hBc := hBd φ₀ hφ₀
    have hCB : ((p : ℝ) ^ 2) ^ J * (((p : ℝ) ^ 2) ^ J + 1) * (Bd φ₀).card ≤
        C * (δ * Fintype.card (Γ ⧸ N)) := by
      refine mul_le_mul ?_ hBc (Nat.cast_nonneg _) hC0
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hS : ∀ κ ∈ classesBelow (p := p) J,
        ((classSet J (σ : Γ) (mk φ₀) κ).card : ℝ) / Fintype.card (Γ ⧸ N) ≤
          (1 + C * δ) / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) := by
      intro κ hκ
      have h := card_classSet_le hB κ (mem_classesBelow.1 hκ)
      have h' : ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) * (classSet J (σ : Γ) (mk φ₀) κ).card ≤
          Fintype.card (Γ ⧸ N) + ((p : ℝ) ^ 2) ^ J * (((p : ℝ) ^ 2) ^ J + 1) * (Bd φ₀).card := by
        exact_mod_cast h
      rw [div_le_div_iff₀ hn0 (pow_pos hβ0 _)]
      nlinarith
    have hR : ((remainderSet J (σ : Γ) (mk φ₀)).card : ℝ) ≤
        (1 + C * δ) * Fintype.card (Γ ⧸ N) / ((p : ℝ) ^ 2) ^ J := by
      have h := card_remainderSet_le hB
      have h' : ((p : ℝ) ^ 2) ^ J * (remainderSet J (σ : Γ) (mk φ₀)).card ≤
          Fintype.card (Γ ⧸ N) + ((p : ℝ) ^ 2) ^ J * (((p : ℝ) ^ 2) ^ J + 2) * (Bd φ₀).card := by
        exact_mod_cast h
      have h'' : ((p : ℝ) ^ 2) ^ J * (remainderSet J (σ : Γ) (mk φ₀)).card ≤
          Fintype.card (Γ ⧸ N) + C * (Bd φ₀).card := h'
      have hCB' : C * (Bd φ₀).card ≤ C * (δ * Fintype.card (Γ ⧸ N)) :=
        mul_le_mul_of_nonneg_left hBc hC0
      rw [le_div_iff₀ (pow_pos hβ0 _)]
      nlinarith
    have hΞ : ∀ i, ∀ κ ∈ classesBelow (p := p) J,
        ((smallResidualSet (L i κ) (W₀ i κ) (P i κ) (classSet J (σ : Γ) (mk φ₀) κ) δ).card :
          ℝ) ≤ exp (a i κ) := by
      intro i κ hκ
      have h1 := card_smallResidualSet_le (L i κ) (W₀ i κ) (P i κ)
        (classSet J (σ : Γ) (mk φ₀) κ) hδ0 hδ
      have h2 := card_supported_ker_le (L i κ) (W₀ i κ) (P i κ) (classSet J (σ : Γ) (mk φ₀) κ)
      have h3 : (q i κ) ^ ⌊δ * Fintype.card (Γ ⧸ N)⌋₊ ≤
          exp (δ * Fintype.card (Γ ⧸ N) * Real.log (q i κ)) :=
        pow_le_exp_mul_log (hq1 i κ) (Nat.floor_le (by positivity))
      have h4 : exp ((classSet J (σ : Γ) (mk φ₀) κ).card / Fintype.card (Γ ⧸ N) *
          Real.log (K i κ)) ≤ exp ((1 + C * δ) / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) *
            Real.log (K i κ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hS κ hκ) (Real.log_nonneg (hK1 i κ)))
      calc _ ≤ _ := h1
        _ ≤ exp (Fintype.card (Γ ⧸ N) * binEntropy δ) *
            exp (δ * Fintype.card (Γ ⧸ N) * Real.log (q i κ)) *
              exp ((1 + C * δ) / ((p : ℝ) ^ 2) ^ (κ.1.1 + 1) * Real.log (K i κ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3 (exp_pos _).le) (h2.trans h4)
              (Nat.cast_nonneg _) (by positivity)
        _ = exp (a i κ) := by rw [← Real.exp_add, ← Real.exp_add]
    have hRb : (((p : ℝ) ^ d) ^ (remainderSet J (σ : Γ) (mk φ₀)).card) ≤ exp b :=
      pow_le_exp_mul_log (one_le_pow₀ hp1) hR
    let tgt : Finset (Λ → (classesBelow (p := p) J → Γ ⧸ N → Fin d → ZMod p) ×
        (remainderSet J (σ : Γ) (mk φ₀) → Fin d → ZMod p)) :=
      Fintype.piFinset fun i => (Fintype.piFinset fun κ : classesBelow (p := p) J =>
        smallResidualSet (L i κ) (W₀ i κ) (P i κ) (classSet J (σ : Γ) (mk φ₀) κ) δ) ×ˢ
          Finset.univ
    have hinj : ((hMf.toFinset).filter fun φ => mk φ = mk φ₀).card ≤ tgt.card := by
      refine Finset.card_le_card_of_injOn (fun φ i => (fun κ u =>
          if u ∈ classSet J (σ : Γ) (mk φ₀) κ then (φ u).2 i else 0, fun u => (φ u).2 i))
        ?_ ?_
      · intro φ hφ
        have hφ' := Finset.mem_filter.mp (Finset.mem_coe.mp hφ)
        refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i =>
          Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun κ => ?_, Finset.mem_univ _⟩)
        unfold smallResidualSet
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ite_eq_right hv, ?_⟩
        refine le_trans ?_ (hBd φ hφ'.1)
        refine Nat.cast_le.mpr (Finset.card_le_card fun v hv => ?_)
        by_contra hvB
        have := hres φ v hvB i κ κ.2
        rw [hφ'.2] at this
        exact (Finset.mem_filter.mp hv).2 this
      · intro φ hφ φ' hφ' h
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hφ)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hφ')).2
        funext u
        refine Prod.ext ?_ (funext fun i => ?_)
        · exact (congrFun h1 u).trans (congrFun h2 u).symm
        · have hi := congrFun h i
          simp only [Prod.mk.injEq] at hi
          by_cases hu : ∃ κ ∈ classesBelow (p := p) J, u ∈ classSet J (σ : Γ) (mk φ₀) κ
          · obtain ⟨κ, hκ, huκ⟩ := hu
            have := congrFun (congrFun hi.1 ⟨κ, hκ⟩) u
            simp only [ite_eq_left huκ] at this
            exact this
          · push Not at hu
            have hRu : u ∈ remainderSet J (σ : Γ) (mk φ₀) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
            exact congrFun hi.2 ⟨u, hRu⟩
    have htgt : (tgt.card : ℝ) ≤ ∏ i, ((∏ κ ∈ classesBelow (p := p) J, exp (a i κ)) * exp b) := by
      simp only [tgt, Fintype.card_piFinset, Nat.cast_prod]
      refine Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
      rw [Finset.card_product, Fintype.card_piFinset, Finset.card_univ, Fintype.card_fun,
        Nat.cast_mul, Nat.cast_prod, Fintype.card_coe, Nat.cast_pow]
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · rw [Finset.prod_coe_sort (classesBelow (p := p) J) (fun κ =>
          ((smallResidualSet (L i κ) (W₀ i κ) (P i κ) (classSet J (σ : Γ) (mk φ₀) κ) δ).card :
            ℝ))]
        exact Finset.prod_le_prod₀ (fun κ _ => Nat.cast_nonneg _) fun κ hκ => hΞ i κ hκ
      · have hA : ((Fintype.card (Fin d → ZMod p) : ℕ) : ℝ) = (p : ℝ) ^ d := by
          rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
        rw [hA]
        exact hRb
    exact (Nat.cast_le.mpr hinj).trans htgt
  have hsum : ((hMf.toFinset).card : ℝ) ≤ (((hMf.toFinset).image mk).card : ℝ) *
      ∏ i, ((∏ κ ∈ classesBelow (p := p) J, exp (a i κ)) * exp b) := by
    rw [Finset.card_eq_sum_card_image mk (hMf.toFinset), Nat.cast_sum]
    calc ∑ φM ∈ (hMf.toFinset).image mk,
          (((hMf.toFinset).filter fun φ => mk φ = φM).card : ℝ)
        ≤ ∑ _φM ∈ (hMf.toFinset).image mk,
            ∏ i, ((∏ κ ∈ classesBelow (p := p) J, exp (a i κ)) * exp b) :=
          Finset.sum_le_sum hfib
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hUB : ∏ i, ((∏ κ ∈ classesBelow (p := p) J, exp (a i κ)) * exp b) =
      exp (∑ i, (∑ κ ∈ classesBelow (p := p) J, a i κ + b)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.exp_add, Real.exp_sum]
  have himg' : (((hMf.toFinset).image mk).card : ℝ) ≤
      exp (Fintype.card (Γ ⧸ N) * binEntropy δ) *
        exp (((orbitRepresentatives (N := N) (c₀ : Γ)).card + δ * Fintype.card (Γ ⧸ N)) *
          Real.log ((p : ℝ) ^ 2)) := by
    refine himg.trans (mul_le_mul_of_nonneg_left (pow_le_exp_mul_log hβ1 ?_) (exp_pos _).le)
    push_cast
    exact add_le_add le_rfl (Nat.floor_le (show (0 : ℝ) ≤ δ * Fintype.card (Γ ⧸ N) by positivity))
  calc ((hMf.toFinset).card : ℝ) ≤ _ := hsum
    _ ≤ (exp (Fintype.card (Γ ⧸ N) * binEntropy δ) *
        exp (((orbitRepresentatives (N := N) (c₀ : Γ)).card + δ * Fintype.card (Γ ⧸ N)) *
          Real.log ((p : ℝ) ^ 2))) *
        exp (∑ i, (∑ κ ∈ classesBelow (p := p) J, a i κ + b)) := by
      rw [← hUB]
      exact mul_le_mul_of_nonneg_right himg' (by positivity)
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      rfl

end Count

end B0175
