module

public import B0175.Entropy.MarkerWindows
public import B0175.Entropy.Support
public import B0175.Entropy.FiniteType

@[expose] public section

namespace B0175

open Real

section Residual

variable {Γ : Type*} [Group Γ] {B : Type*} [AddCommGroup B]

theorem smul_mul_quotient {N : Subgroup Γ} [N.Normal] (g : Γ) (v u : Γ ⧸ N) :
    (g • v) * u = g • (v * u) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective v
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective u
  simp only [MulAction.Quotient.smul_mk, smul_eq_mul, ← QuotientGroup.mk_mul, mul_assoc]

noncomputable def factorResidual (N L : Subgroup Γ) (W₀ : Finset L) (P : AddSubgroup (W₀ → B)) :
    (Γ ⧸ N → B) →+ (Γ ⧸ N → (W₀ → B) ⧸ P) :=
  AddMonoidHom.mk' (fun f v => (QuotientAddGroup.mk (fun w : W₀ => f (((w : L) : Γ)⁻¹ • v)) :
      (W₀ → B) ⧸ P))
    (fun f g => by
      funext v
      exact QuotientAddGroup.mk_add P (fun w : W₀ => f (((w : L) : Γ)⁻¹ • v))
        (fun w : W₀ => g (((w : L) : Γ)⁻¹ • v)))

variable {N L : Subgroup Γ} {W₀ : Finset L} {P : AddSubgroup (W₀ → B)}

theorem factorResidual_apply_eq_zero_iff (f : Γ ⧸ N → B) (v : Γ ⧸ N) :
    factorResidual N L W₀ P f v = 0 ↔ (fun w : W₀ => f (((w : L) : Γ)⁻¹ • v)) ∈ P :=
  QuotientAddGroup.eq_zero_iff _

theorem mem_ker_factorResidual_iff (f : Γ ⧸ N → B) :
    f ∈ (factorResidual N L W₀ P).ker ↔ f ∈ windowMicrostates N L W₀ P := by
  rw [AddMonoidHom.mem_ker, funext_iff]
  exact forall_congr' fun v => factorResidual_apply_eq_zero_iff f v

theorem natCard_ker_factorResidual :
    Nat.card (factorResidual N L W₀ P).ker = Nat.card (windowMicrostates N L W₀ P) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun f => mem_ker_factorResidual_iff f)

theorem mul_right_mem_ker_factorResidual [N.Normal] {f : Γ ⧸ N → B}
    (hf : f ∈ (factorResidual N L W₀ P).ker) (u : Γ ⧸ N) :
    (fun v => f (v * u)) ∈ (factorResidual N L W₀ P).ker := by
  rw [mem_ker_factorResidual_iff] at hf ⊢
  intro v
  have := hf (v * u)
  simpa only [smul_mul_quotient] using this

end Residual

section Count

variable {Γ : Type*} [Group Γ] {p d : ℕ} [Fact p.Prime] {N : Subgroup Γ} [N.Normal]
  [Fintype (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)] (L : Subgroup Γ) (W₀ : Finset L)
  (P : AddSubgroup (W₀ → Fin d → ZMod p))

open Classical in
noncomputable def smallResidualSet (S : Finset (Γ ⧸ N)) (δ : ℝ) :
    Finset (Γ ⧸ N → Fin d → ZMod p) :=
  Finset.univ.filter fun f => (∀ v ∉ S, f v = 0) ∧
    ((Finset.univ.filter fun v => factorResidual N L W₀ P f v ≠ 0).card : ℝ) ≤
      δ * Fintype.card (Γ ⧸ N)

omit [N.Normal] in
theorem zero_mem_smallResidualSet (S : Finset (Γ ⧸ N)) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ∈ smallResidualSet L W₀ P S δ := by
  classical
  unfold smallResidualSet
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl, ?_⟩
  have : (Finset.univ.filter fun v => factorResidual N L W₀ P 0 v ≠ 0) = ∅ := by
    ext v
    simp
  rw [this, Finset.card_empty, Nat.cast_zero]
  positivity

omit [N.Normal] in
theorem card_smallResidualSet_le (S : Finset (Γ ⧸ N)) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    ((smallResidualSet L W₀ P S δ).card : ℝ) ≤ exp (Fintype.card (Γ ⧸ N) * binEntropy δ) *
      (Nat.card (((W₀ → Fin d → ZMod p) ⧸ P) × (Fin d → ZMod p)) : ℝ) ^
        ⌊δ * Fintype.card (Γ ⧸ N)⌋₊ *
          Nat.card (supportedSubgroup (factorResidual N L W₀ P).ker S) := by
  classical
  have : Finite ((W₀ → Fin d → ZMod p) ⧸ P) :=
    Finite.of_surjective _ (QuotientAddGroup.mk'_surjective P)
  let : Fintype ((W₀ → Fin d → ZMod p) ⧸ P) := Fintype.ofFinite _
  set ρ := factorResidual N L W₀ P with hρ
  let f : (Γ ⧸ N → Fin d → ZMod p) →+
      (Γ ⧸ N → ((W₀ → Fin d → ZMod p) ⧸ P) × (Fin d → ZMod p)) :=
    AddMonoidHom.mk' (fun φ v => (ρ φ v, if v ∈ S then 0 else φ v)) (fun φ φ' => by
      funext v
      refine Prod.ext ?_ ?_
      · simp only [map_add, Pi.add_apply, Prod.fst_add]
      · by_cases hv : v ∈ S <;> simp [hv])
  have hf0 : ∀ φ, f φ = 0 ↔ φ ∈ supportedSubgroup ρ.ker S := by
    intro φ
    have hv0 : ∀ v, f φ v = (ρ φ v, if v ∈ S then 0 else φ v) := fun v => rfl
    constructor
    · intro h
      have h' : ∀ v, ρ φ v = 0 ∧ (if v ∈ S then 0 else φ v) = 0 := by
        intro v
        have := congrFun h v
        rw [hv0, Pi.zero_apply, Prod.ext_iff] at this
        exact this
      refine ⟨AddMonoidHom.mem_ker.mpr (funext fun v => (h' v).1), fun v hv => ?_⟩
      have := (h' v).2
      rwa [ite_eq_right hv] at this
    · rintro ⟨h1, h2⟩
      funext v
      rw [hv0, Pi.zero_apply]
      refine Prod.ext (congrFun (AddMonoidHom.mem_ker.mp h1) v) ?_
      by_cases hv : v ∈ S
      · rw [ite_eq_left hv]
        rfl
      · rw [ite_eq_right hv, h2 v hv]
        rfl
  have h := card_le_of_additive_residual f hδ0 hδ (smallResidualSet L W₀ P S δ)
    (Finset.univ.filter fun φ => f φ = 0) (fun φ hφ => ?_) (fun φ hφ => ?_)
  · have hK : ((Finset.univ.filter fun φ => f φ = 0).card : ℝ) =
        Nat.card (supportedSubgroup ρ.ker S) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 2
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf0]
    rw [hK, Fintype.card_eq_nat_card (α := ((W₀ → Fin d → ZMod p) ⧸ P) × (Fin d → ZMod p))] at h
    exact h
  · have hφ' := (Finset.mem_filter.mp hφ).2
    refine le_trans (le_of_eq ?_) hφ'.2
    congr 2
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, AddMonoidHom.mk'_apply, ne_eq,
      Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, not_and]
    constructor
    · intro h h'
      exact h h' (by by_cases hv : v ∈ S <;> simp [hv, hφ'.1 v])
    · intro h h'
      exact (h h').elim
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ⟩

end Count

section Good

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] {M : Subgroup Γ}
  (ψ : M →* Multiplicative ℤ) {Λ A : Type*} [AddCommGroup A]
  {L : Λ → MarkerClass p → Subgroup Γ} {Y : ∀ i κ, AddSubgroup (L i κ → A)}
  {N : Subgroup Γ} {σ : M} (hσ : ψ σ = Multiplicative.ofAdd 1)
  {z : Γ → PadicInt p} (hz : IsPhaseFunction ψ z) {x : Γ → Fin (p ^ 2) × (Λ → A)}
  (hx : x ∈ markerConditions ψ L Y z) {φ : Γ ⧸ N → Fin (p ^ 2) × (Λ → A)} {v : Γ ⧸ N}

include hσ in
theorem phaseOf_pow (n : ℕ) : phaseOf (p := p) ψ (σ ^ n) = n := by
  simp [phaseOf, hσ]

include hσ hz in
theorem phaseFunction_pow (n : ℕ) : z ((σ : Γ) ^ n) = z 1 + n := by
  have := hz 1 (σ ^ n)
  rw [one_mul, SubgroupClass.coe_pow, phaseOf_pow ψ hσ] at this
  exact this

include hσ hz hx in
theorem isWindowLegal_of_agree (J k : ℕ) (hk : k ≤ 1)
    (hagree : ∀ n ≤ (p ^ 2) ^ J, x ((σ : Γ) ^ n) = φ (((σ : Γ) ^ n)⁻¹ • v)) :
    IsWindowLegal J (z 1 + (k : PadicInt p))
      (markerWindow (σ : Γ) (fun u => (φ u).1) (((σ : Γ) ^ k)⁻¹ • v)) := by
  intro n hn hzn
  have hkn : k + n ≤ (p ^ 2) ^ J := by omega
  simp only [markerWindow]
  rw [smul_smul, ← mul_inv_rev, ← pow_add, ← hagree _ hkn]
  have e : z 1 + (k : PadicInt p) + (n : PadicInt p) = z ((σ : Γ) ^ (k + n)) := by
    rw [phaseFunction_pow ψ hσ hz, Nat.cast_add, add_assoc]
  rw [e] at hzn ⊢
  exact hx.2.1 _ hzn

variable [Fintype (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)]

include hσ hz hx in
omit [DecidableEq (Γ ⧸ N)] in
theorem good_phase (J : ℕ)
    (hagree : ∀ n ≤ (p ^ 2) ^ J, x ((σ : Γ) ^ n) = φ (((σ : Γ) ^ n)⁻¹ • v)) :
    v ∈ legalSet J (σ : Γ) (fun u => (φ u).1) ∧
      (σ : Γ)⁻¹ • v ∈ legalSet J (σ : Γ) (fun u => (φ u).1) ∧
        windowPhase J (σ : Γ) (fun u => (φ u).1) ((σ : Γ)⁻¹ • v) =
          windowPhase J (σ : Γ) (fun u => (φ u).1) v + 1 := by
  classical
  have h0 := isWindowLegal_of_agree ψ hσ hz hx J 0 (by omega) hagree
  simp only [pow_zero, inv_one, one_smul, Nat.cast_zero, add_zero] at h0
  have h1 := isWindowLegal_of_agree ψ hσ hz hx J 1 le_rfl hagree
  simp only [pow_one, Nat.cast_one] at h1
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h0⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, h1⟩, ?_⟩
  rw [windowPhase_eq h1, windowPhase_eq h0]
  have := phaseResidue_add_natCast J (z 1) 1
  rw [Nat.cast_one] at this
  rw [this, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]

include hσ hz hx in
theorem good_residual [N.Normal] (hL : ∀ i κ, L i κ ≤ M)
    (hψ : ∀ i κ (m : M), (m : Γ) ∈ L i κ → ψ m = 1) {W₀ : ∀ i κ, Finset (L i κ)}
    {P : ∀ i κ, AddSubgroup (W₀ i κ → A)}
    (hYZ : ∀ i κ, (Y i κ : Set (L i κ → A)) ⊆ finiteTypeSubshift (L i κ) (W₀ i κ) (P i κ))
    (J : ℕ) (hagree : ∀ n ≤ (p ^ 2) ^ J, x ((σ : Γ) ^ n) = φ (((σ : Γ) ^ n)⁻¹ • v))
    (i : Λ) (κ : MarkerClass p) (hκ : κ.1.1 < J)
    (hagreeW : ∀ w ∈ W₀ i κ, ∀ n ≤ (p ^ 2) ^ J,
      x (((w : L i κ) : Γ) * (σ : Γ) ^ n) = φ ((((w : L i κ) : Γ) * (σ : Γ) ^ n)⁻¹ • v)) :
    factorResidual N (L i κ) (W₀ i κ) (P i κ) (fun u =>
      if u ∈ classSet J (σ : Γ) (fun u => (φ u).1) κ then (φ u).2 i else 0) v = 0 := by
  classical
  rw [factorResidual_apply_eq_zero_iff]
  have hwin : ∀ w ∈ W₀ i κ, ∀ n < (p ^ 2) ^ J,
      markerWindow (σ : Γ) (fun u => (φ u).1) (((w : L i κ) : Γ)⁻¹ • v) n =
        markerWindow (σ : Γ) (fun u => (φ u).1) v n := by
    intro w hw n hn
    simp only [markerWindow]
    rw [smul_smul, ← mul_inv_rev, ← hagreeW w hw n hn.le, ← hagree n hn.le]
    have hwM : ((w : L i κ) : Γ) ∈ M := hL i κ w.2
    let m : M := (σ ^ n)⁻¹ * ⟨(w : Γ), hwM⟩ * σ ^ n
    have hm : ψ m = 1 := by
      simp only [m, map_mul, map_inv, hψ i κ ⟨(w : Γ), hwM⟩ w.2, mul_one, inv_mul_cancel]
    have e : ((w : L i κ) : Γ) * (σ : Γ) ^ n = (σ : Γ) ^ n * (m : Γ) := by
      simp only [m, Subgroup.coe_mul, Subgroup.coe_inv, SubgroupClass.coe_pow, mul_assoc,
        mul_inv_cancel_left]
    rw [e, hx.1 _ m hm]
  have hclass : ∀ w ∈ W₀ i κ,
      (((w : L i κ) : Γ)⁻¹ • v ∈ classSet J (σ : Γ) (fun u => (φ u).1) κ ↔
        v ∈ classSet J (σ : Γ) (fun u => (φ u).1) κ) :=
    fun w hw => mem_classSet_iff_of_window κ (hwin w hw)
  by_cases hv : v ∈ classSet J (σ : Γ) (fun u => (φ u).1) κ
  · have h0 := isWindowLegal_of_agree ψ hσ hz hx J 0 (by omega) hagree
    simp only [pow_zero, inv_one, one_smul, Nat.cast_zero, add_zero] at h0
    have hcl : InMarkerClass κ (z 1) := by
      have := (Finset.mem_filter.mp hv).2
      rw [windowPhase_eq h0] at this
      exact (isWindowClass_iff hκ _).1 this
    have e : (fun w : W₀ i κ => (fun u =>
        if u ∈ classSet J (σ : Γ) (fun u => (φ u).1) κ then (φ u).2 i else 0)
          (((w : L i κ) : Γ)⁻¹ • v)) =
        fun w : W₀ i κ => (x (1 * ((1 * (w : L i κ) : L i κ) : Γ))).2 i := by
      funext w
      simp only
      rw [ite_eq_left ((hclass w w.2).2 hv)]
      have := hagreeW w w.2 0 (Nat.zero_le _)
      rw [pow_zero, mul_one] at this
      rw [one_mul, one_mul, ← this]
    rw [e]
    exact hYZ i κ (hx.2.2 1 i κ hcl) 1
  · have e : (fun w : W₀ i κ => (fun u =>
        if u ∈ classSet J (σ : Γ) (fun u => (φ u).1) κ then (φ u).2 i else 0)
          (((w : L i κ) : Γ)⁻¹ • v)) = 0 :=
      funext fun w => ite_eq_right fun h => hv ((hclass w w.2).1 h)
    rw [e]
    exact zero_mem _

end Good

end B0175
