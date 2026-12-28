module

public import B0175.Entropy.Odometer
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Algebra.Ring.Basic

@[expose] public section

namespace B0175

open Topology

section Classes

variable {p : ℕ} [Fact p.Prime]

theorem continuous_phaseResidue (J : ℕ) : Continuous (phaseResidue p J) :=
  (IsLocallyConstant.iff_isOpen_fiber_apply.2 fun z =>
    isOpen_setOf_phaseResidue_eq J z).continuous

variable (p) in
abbrev MarkerClass : Type := {κ : ℕ × ℕ // 0 < κ.2 ∧ κ.2 < p ^ 2}

def InMarkerClass (κ : MarkerClass p) (z : PadicInt p) : Prop :=
  phaseResidue p (κ.1.1 + 1) z = κ.1.2 * (p ^ 2) ^ κ.1.1

theorem isClopen_setOf_inMarkerClass (κ : MarkerClass p) :
    IsClopen {z : PadicInt p | InMarkerClass κ z} :=
  (isClopen_discrete {κ.1.2 * (p ^ 2) ^ κ.1.1}).preimage (continuous_phaseResidue _)

theorem inMarkerClass_unique {κ κ' : MarkerClass p} {z : PadicInt p} (h : InMarkerClass κ z)
    (h' : InMarkerClass κ' z) : κ = κ' := by
  obtain ⟨⟨m, l⟩, hl0, hlb⟩ := κ
  obtain ⟨⟨m', l'⟩, hl0', hlb'⟩ := κ'
  unfold InMarkerClass at h h'
  simp only at h h' hl0 hl0' hlb hlb'
  have hb0 : 0 < p ^ 2 := lt_trans zero_lt_one one_lt_sq_prime
  have key : ∀ {m m' l l' : ℕ}, m < m' → 0 < l →
      phaseResidue p (m + 1) z = l * (p ^ 2) ^ m →
        phaseResidue p (m' + 1) z = l' * (p ^ 2) ^ m' → False := by
    intro m m' l l' hmm hl hz hz'
    have e := phaseResidue_mod (show m + 1 ≤ m' + 1 by omega) z
    rw [hz', hz, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ hmm) l')] at e
    exact (mul_pos hl (pow_pos hb0 m)).ne' e.symm
  rcases lt_trichotomy m m' with hmm | rfl | hmm
  · exact (key hmm hl0 h h').elim
  · have e : l = l' := Nat.eq_of_mul_eq_mul_right (pow_pos hb0 m) (h.symm.trans h')
    subst e
    rfl
  · exact (key hmm hl0' h' h).elim

theorem exists_inMarkerClass {z : PadicInt p} {J : ℕ} (h : phaseResidue p J z ≠ 0) :
    ∃ κ : MarkerClass p, InMarkerClass κ z ∧ κ.1.1 < J := by
  set b := p ^ 2 with hb
  have hb1 : 1 < b := one_lt_sq_prime
  have hb0 : 0 < b := lt_trans zero_lt_one hb1
  set x := phaseResidue p J z with hx
  have hxlt : x < b ^ J := phaseResidue_lt J z
  have hxm : x % b ^ J ≠ 0 := by rwa [Nat.mod_eq_of_lt hxlt]
  obtain ⟨e1, e2⟩ := mod_pow_digitValuation hb0 hxm
  have ha := digitValuation_lt hb0 hxm
  refine ⟨⟨(digitValuation b x, firstDigit b x), Nat.pos_of_ne_zero e2,
    firstDigit_lt hb1 x⟩, ?_, ha⟩
  unfold InMarkerClass
  simp only
  rw [← phaseResidue_mod (show digitValuation b x + 1 ≤ J by omega) z, ← hx, e1, mul_comm]

theorem exists_inMarkerClass_of_ne_zero {z : PadicInt p} (hz : z ≠ 0) :
    ∃ κ : MarkerClass p, InMarkerClass κ z := by
  by_contra hc
  apply hz
  refine eq_zero_of_forall_phaseResidue fun J => ?_
  by_contra hJ
  obtain ⟨κ, hκ, -⟩ := exists_inMarkerClass hJ
  exact hc ⟨κ, hκ⟩

theorem ne_zero_of_inMarkerClass {κ : MarkerClass p} {z : PadicInt p} (h : InMarkerClass κ z) :
    z ≠ 0 := by
  refine ne_zero_of_phaseResidue_ne_zero (J := κ.1.1 + 1) ?_
  rw [h]
  exact (mul_pos κ.2.1 (pow_pos (lt_trans zero_lt_one one_lt_sq_prime) _)).ne'

theorem inMarkerClass_iff_of_le {κ : MarkerClass p} {z : PadicInt p} {J : ℕ}
    (hJ : κ.1.1 + 1 ≤ J) :
    InMarkerClass κ z ↔
      phaseResidue p J z % (p ^ 2) ^ (κ.1.1 + 1) = κ.1.2 * (p ^ 2) ^ κ.1.1 := by
  unfold InMarkerClass
  rw [phaseResidue_mod hJ]

theorem markerDigit_ne_zero_iff_forall (z : PadicInt p) (v : ℕ) :
    (z ≠ 0 → v = markerDigit p z) ↔
      ∀ J, phaseResidue p J z ≠ 0 → v = firstDigit (p ^ 2) (phaseResidue p J z) := by
  constructor
  · intro h J hJ
    rw [h (ne_zero_of_phaseResidue_ne_zero hJ), markerDigit_eq hJ]
  · intro h hz
    by_contra hv
    apply hz
    refine eq_zero_of_forall_phaseResidue fun J => ?_
    by_contra hJ
    exact hv ((h J hJ).trans (markerDigit_eq hJ).symm)

end Classes

section Window

variable {p : ℕ} [Fact p.Prime]

def IsWindowLegal (J : ℕ) (z : PadicInt p) (t : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, n < (p ^ 2) ^ J → z + (n : PadicInt p) ≠ 0 →
    t n = markerDigit p (z + (n : PadicInt p))

theorem isLegal_extend {J : ℕ} {z : PadicInt p} {t : ℕ → ℕ} (ht : IsWindowLegal J z t) :
    IsLegal z fun n : ℤ => if 0 ≤ n ∧ n.toNat < (p ^ 2) ^ J then t n.toNat
      else markerDigit p (z + (n : PadicInt p)) := by
  intro n hn
  dsimp only
  split_ifs with hc
  · have e : ((n.toNat : ℕ) : PadicInt p) = (n : PadicInt p) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hc.1]
    rw [ht _ hc.2 (by rwa [e]), e]
  · rfl

theorem phaseResidue_eq_of_isWindowLegal {J : ℕ} {z z' : PadicInt p} {t t' : ℕ → ℕ}
    (ht : IsWindowLegal J z t) (ht' : IsWindowLegal J z' t')
    (h : ∀ n : ℕ, n < (p ^ 2) ^ J → t n = t' n) :
    phaseResidue p J z = phaseResidue p J z' := by
  refine phaseResidue_eq_of_isLegal (isLegal_extend ht) (isLegal_extend ht') J fun n hn => ?_
  have hc : (0 : ℤ) ≤ (n : ℤ) ∧ n < (p ^ 2) ^ J := ⟨Int.natCast_nonneg n, hn⟩
  simp only [Int.toNat_natCast, ite_eq_left hc]
  exact h n hn

theorem isWindowLegal_add_one {J : ℕ} {z : PadicInt p} {t : ℕ → ℕ}
    (ht : ∀ n : ℕ, n ≤ (p ^ 2) ^ J → z + (n : PadicInt p) ≠ 0 →
      t n = markerDigit p (z + (n : PadicInt p))) :
    IsWindowLegal J (z + 1) fun n => t (n + 1) := by
  intro n hn hz
  have e : z + 1 + (n : PadicInt p) = z + ((n + 1 : ℕ) : PadicInt p) := by
    push_cast
    ring
  rw [e] at hz ⊢
  exact ht (n + 1) hn hz

end Window

section System

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] {M : Subgroup Γ}
  (ψ : M →* Multiplicative ℤ) {Λ A : Type*} [AddCommGroup A]
  (L : Λ → MarkerClass p → Subgroup Γ) (Y : ∀ i κ, AddSubgroup (L i κ → A))

noncomputable def phaseOf (m : M) : PadicInt p := ((Multiplicative.toAdd (ψ m) : ℤ) : PadicInt p)

theorem phaseOf_mul (m m' : M) : phaseOf (p := p) ψ (m * m') = phaseOf ψ m + phaseOf ψ m' := by
  simp [phaseOf]

theorem phaseOf_of_eq_one {m : M} (hm : ψ m = 1) : phaseOf (p := p) ψ m = 0 := by
  simp [phaseOf, hm]

def IsPhaseFunction (z : Γ → PadicInt p) : Prop :=
  ∀ (g : Γ) (m : M), z (g * m) = z g + phaseOf ψ m

def markerConditions (z : Γ → PadicInt p) : Set (Γ → Fin (p ^ 2) × (Λ → A)) :=
  {x | (∀ (h : Γ) (m : M), ψ m = 1 → (x (h * m)).1 = (x h).1) ∧
    (∀ h, z h ≠ 0 → ((x h).1 : ℕ) = markerDigit p (z h)) ∧
    ∀ h i κ, InMarkerClass κ (z h) → (fun l : L i κ => (x (h * l)).2 i) ∈ Y i κ}

def markerSystem : Set (Γ → Fin (p ^ 2) × (Λ → A)) :=
  {x | ∃ z, IsPhaseFunction ψ z ∧ x ∈ markerConditions ψ L Y z}

theorem IsPhaseFunction.shift {z : Γ → PadicInt p} (hz : IsPhaseFunction ψ z) (g : Γ) :
    IsPhaseFunction ψ fun h => z (g⁻¹ * h) := by
  intro h m
  show z (g⁻¹ * (h * m)) = z (g⁻¹ * h) + phaseOf ψ m
  rw [← mul_assoc]
  exact hz _ m

theorem shift_mem_markerConditions {z : Γ → PadicInt p} {x : Γ → Fin (p ^ 2) × (Λ → A)}
    (hx : x ∈ markerConditions ψ L Y z) (g : Γ) :
    (fun h => x (g⁻¹ * h)) ∈ markerConditions ψ L Y fun h => z (g⁻¹ * h) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨fun h m hm => ?_, fun h hz => h2 _ hz, fun h i κ hκ => ?_⟩
  · simpa only [mul_assoc] using h1 (g⁻¹ * h) m hm
  · simpa only [mul_assoc] using h3 (g⁻¹ * h) i κ hκ

theorem shift_mem_markerSystem {x : Γ → Fin (p ^ 2) × (Λ → A)} (hx : x ∈ markerSystem ψ L Y)
    (g : Γ) : (fun h => x (g⁻¹ * h)) ∈ markerSystem ψ L Y := by
  obtain ⟨z, hz, hxz⟩ := hx
  exact ⟨_, hz.shift ψ g, shift_mem_markerConditions ψ L Y hxz g⟩

variable [TopologicalSpace A]

theorem isClosed_markerSystemGraph (hY : ∀ i κ, IsClosed (Y i κ : Set (L i κ → A))) :
    IsClosed {q : (Γ → PadicInt p) × (Γ → Fin (p ^ 2) × (Λ → A)) |
      IsPhaseFunction ψ q.1 ∧ q.2 ∈ markerConditions ψ L Y q.1} := by
  have hc : ∀ h, Continuous fun q : (Γ → PadicInt p) × (Γ → Fin (p ^ 2) × (Λ → A)) => q.2 h :=
    fun h => (continuous_apply h).comp continuous_snd
  have hz : ∀ h, Continuous fun q : (Γ → PadicInt p) × (Γ → Fin (p ^ 2) × (Λ → A)) => q.1 h :=
    fun h => (continuous_apply h).comp continuous_fst
  have e : {q : (Γ → PadicInt p) × (Γ → Fin (p ^ 2) × (Λ → A)) |
      IsPhaseFunction ψ q.1 ∧ q.2 ∈ markerConditions ψ L Y q.1} =
      (⋂ g, ⋂ m : M, {q | q.1 (g * m) = q.1 g + phaseOf ψ m}) ∩
      ((⋂ h, ⋂ m : M, {q | ψ m = 1 → (q.2 (h * m)).1 = (q.2 h).1}) ∩
      ((⋂ h, ⋂ J, {q | phaseResidue p J (q.1 h) ≠ 0 →
        ((q.2 h).1 : ℕ) = firstDigit (p ^ 2) (phaseResidue p J (q.1 h))}) ∩
      (⋂ h, ⋂ i, ⋂ κ, ({q | InMarkerClass κ (q.1 h)}ᶜ ∪
        {q | (fun l : L i κ => (q.2 (h * l)).2 i) ∈ Y i κ})))) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, markerConditions, IsPhaseFunction]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
    · exact forall_congr' fun h => markerDigit_ne_zero_iff_forall _ _
    · exact forall_congr' fun h => forall_congr' fun i => forall_congr' fun κ =>
        imp_iff_not_or
  rw [e]
  refine (isClosed_iInter fun g => isClosed_iInter fun m => ?_).inter
    ((isClosed_iInter fun h => isClosed_iInter fun m => ?_).inter
    ((isClosed_iInter fun h => isClosed_iInter fun J => ?_).inter
    (isClosed_iInter fun h => isClosed_iInter fun i => isClosed_iInter fun κ => ?_)))
  · exact isClosed_eq (hz _) ((hz g).add continuous_const)
  · by_cases hm : ψ m = 1
    · simp only [hm, true_imp_iff]
      exact isClosed_eq (continuous_fst.comp (hc _)) (continuous_fst.comp (hc h))
    · simp only [hm, false_imp_iff, Set.ofPred_true]
      exact isClosed_univ
  · have hF : Continuous fun q : (Γ → PadicInt p) × (Γ → Fin (p ^ 2) × (Λ → A)) =>
        (phaseResidue p J (q.1 h), ((q.2 h).1 : ℕ)) :=
      ((continuous_phaseResidue J).comp (hz h)).prodMk
        (continuous_of_discreteTopology.comp (continuous_fst.comp (hc h)))
    exact (isClosed_discrete {r : ℕ × ℕ | r.1 ≠ 0 → r.2 = firstDigit (p ^ 2) r.1}).preimage hF
  · refine IsClosed.union ?_ ?_
    · exact ((isClopen_setOf_inMarkerClass κ).compl.isClosed).preimage (hz h)
    · have hR : Continuous fun q : (Γ → PadicInt p) × (Γ → Fin (p ^ 2) × (Λ → A)) =>
          fun l : L i κ => (q.2 (h * l)).2 i :=
        continuous_pi fun l => (continuous_apply i).comp (continuous_snd.comp (hc _))
      exact (hY i κ).preimage hR

theorem isClosed_markerSystem (hY : ∀ i κ, IsClosed (Y i κ : Set (L i κ → A))) :
    IsClosed (markerSystem ψ L Y) := by
  have e : markerSystem ψ L Y = Prod.snd '' {q : (Γ → PadicInt p) × (Γ → Fin (p ^ 2) × (Λ → A)) |
      IsPhaseFunction ψ q.1 ∧ q.2 ∈ markerConditions ψ L Y q.1} := by
    ext x
    simp only [markerSystem, Set.mem_image, Set.mem_ofPred_eq, Prod.exists, exists_eq_right]
  rw [e]
  exact isClosedMap_snd_of_compactSpace _ (isClosed_markerSystemGraph ψ L Y hY)

end System

end B0175
