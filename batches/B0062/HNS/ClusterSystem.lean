module

public import HNS.Improve

/-!
# Cluster groups of almost-centralizers

For a finite permutation system `ρ : ι → Perm V` that expands at rate `h`:

* `gap_dist`: two permutations of small commutation defect are either close or
  almost disjoint, quantitatively;
* `exists_small_defect_near`: with the improvement property at the scales
  `t, 2t, …, 2^(k-1) t`, every permutation of defect at most `2^k t` is close to
  one of defect at most `t`;
* `ClusterSystem`: the cluster group of the OpenAI development with a small API:
  `cls`, `cls_eq_iff`, `cls_mul`, `cls_one`, `cls_inv`, `exists_rep`.
-/

@[expose] public section

namespace HNS

open Finset

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]

/-- The commutation defect of a permutation against the generators. -/
abbrev defect (ρ : ι → Equiv.Perm V) (p : Equiv.Perm V) : ℕ :=
  SoficGroups.permutationCommutationDefect ρ p

/-- The Hamming distance between two permutations, as a number of points. -/
abbrev pdist (p q : Equiv.Perm V) : ℕ := SoficGroups.permutationDistance p q

omit [Fintype ι] in
theorem pdist_comm (p q : Equiv.Perm V) : pdist p q = pdist q p :=
  SoficGroups.permutationDistance_comm p q

omit [Fintype ι] in
theorem pdist_self (p : Equiv.Perm V) : pdist p p = 0 :=
  SoficGroups.permutationDistance_self p

omit [Fintype ι] in
theorem pdist_triangle (p q r : Equiv.Perm V) : pdist p r ≤ pdist p q + pdist q r :=
  SoficGroups.permutationDistance_triangle p q r

/-- **Gap, quantitative form.**  For an expanding system, two permutations are at
distance at most `(defect p + defect q) / h`, or at least `|V|` minus that. -/
theorem gap_dist (ρ : ι → Equiv.Perm V) {h : ℝ}
    (hexp : ∀ A : Finset V, h * min (A.card : ℝ) ((Fintype.card V : ℝ) - A.card) ≤
      (bdry ρ A : ℝ))
    (p q : Equiv.Perm V) :
    h * (pdist p q : ℝ) ≤ defect ρ p + defect ρ q ∨
      h * ((Fintype.card V : ℝ) - pdist p q) ≤ defect ρ p + defect ρ q := by
  have hcard : ((SoficGroups.agreementSet p q).card : ℝ) + (pdist p q : ℝ) =
      Fintype.card V := by
    exact_mod_cast SoficGroups.agreementSet_card_add_hammingDist p q
  have hb : (bdry ρ (SoficGroups.agreementSet p q) : ℝ) ≤ defect ρ p + defect ρ q := by
    exact_mod_cast SoficGroups.boundary_agreementSet_le_commutationDefect ρ p q
  have he := hexp (SoficGroups.agreementSet p q)
  have hA : ((SoficGroups.agreementSet p q).card : ℝ) = Fintype.card V - pdist p q := by
    linarith
  rw [hA] at he
  have hsub : (Fintype.card V : ℝ) - ((Fintype.card V : ℝ) - pdist p q) = pdist p q := by
    ring
  rw [hsub] at he
  rcases le_total ((Fintype.card V : ℝ) - pdist p q) (pdist p q : ℝ) with hle | hle
  · right
    rw [min_eq_left hle] at he
    linarith
  · left
    rw [min_eq_right hle] at he
    linarith

/-- If two permutations are within a fifth of the points and their defects are
small, they are within `(defect p + defect q) / h`. -/
theorem dist_le_of_close (ρ : ι → Equiv.Perm V) {h : ℝ} (hh : 0 < h)
    (hexp : ∀ A : Finset V, h * min (A.card : ℝ) ((Fintype.card V : ℝ) - A.card) ≤
      (bdry ρ A : ℝ))
    (p q : Equiv.Perm V) (hclose : 5 * pdist p q ≤ Fintype.card V)
    (hsmall : 5 * ((defect ρ p : ℝ) + defect ρ q) < 4 * h * Fintype.card V) :
    h * (pdist p q : ℝ) ≤ defect ρ p + defect ρ q := by
  rcases gap_dist ρ hexp p q with h1 | h2
  · exact h1
  · exfalso
    have hc : 5 * (pdist p q : ℝ) ≤ Fintype.card V := by exact_mod_cast hclose
    nlinarith [mul_le_mul_of_nonneg_left hc hh.le]

/-- **Descent across scales.**  With the improvement property at the scales
`2^i t` for `i < k`, a permutation of defect at most `2^k t` is within
`3 · 2^k t / h` of one of defect at most `t`. -/
theorem exists_small_defect_near (ρ : ι → Equiv.Perm V) {h : ℝ} (hh : 0 < h)
    (hexp : ∀ A : Finset V, h * min (A.card : ℝ) ((Fintype.card V : ℝ) - A.card) ≤
      (bdry ρ A : ℝ))
    (t : ℕ) :
    ∀ k : ℕ, (∀ i < k, SoficGroups.HasAlmostCentralizerImprovement ρ (2 ^ i * t)) →
      (5 * (3 * 2 ^ k * (t : ℝ)) < 4 * h * Fintype.card V) →
      ∀ p : Equiv.Perm V, defect ρ p ≤ 2 ^ k * t →
        ∃ q : Equiv.Perm V, defect ρ q ≤ t ∧ h * (pdist p q : ℝ) ≤ 3 * 2 ^ k * (t : ℝ) := by
  intro k
  induction k with
  | zero =>
      intro _ _ p hp
      refine ⟨p, by simpa using hp, ?_⟩
      have h0 : pdist p p = 0 := SoficGroups.permutationDistance_self p
      rw [h0]
      have ht : (0 : ℝ) ≤ t := by positivity
      simp only [Nat.cast_zero, mul_zero, pow_zero, mul_one]
      linarith
  | succ k ih =>
      intro himp hsmall p hp
      have ht : (0 : ℝ) ≤ t := by positivity
      have hpow : (0 : ℝ) ≤ 2 ^ k * (t : ℝ) := by positivity
      have hp' : defect ρ p ≤ 2 * (2 ^ k * t) := by
        have : 2 ^ (k + 1) * t = 2 * (2 ^ k * t) := by ring
        omega
      obtain ⟨q₁, hq₁, hclose⟩ := (himp k (Nat.lt_succ_self k)).improve p hp'
      have hsmall' : 5 * (3 * 2 ^ k * (t : ℝ)) < 4 * h * Fintype.card V := by
        have : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
        rw [this] at hsmall
        nlinarith
      have hpR : (defect ρ p : ℝ) ≤ 2 * (2 ^ k * (t : ℝ)) := by exact_mod_cast hp'
      have hq₁R : (defect ρ q₁ : ℝ) ≤ 2 ^ k * (t : ℝ) := by exact_mod_cast hq₁
      have hd1 : h * (pdist p q₁ : ℝ) ≤ defect ρ p + defect ρ q₁ := by
        apply dist_le_of_close ρ hh hexp p q₁
        · have hcomm : pdist p q₁ = pdist q₁ p := SoficGroups.permutationDistance_comm p q₁
          rw [hcomm]
          exact hclose
        · linarith
      obtain ⟨q, hq, hd2⟩ := ih (fun i hi ↦ himp i (Nat.lt_succ_of_lt hi)) hsmall' q₁ hq₁
      refine ⟨q, hq, ?_⟩
      have htri : (pdist p q : ℝ) ≤ pdist p q₁ + pdist q₁ q := by
        exact_mod_cast SoficGroups.permutationDistance_triangle p q₁ q
      have h2k : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [h2k]
      nlinarith [mul_le_mul_of_nonneg_left htri hh.le]

/-- A permutation system with a gap and a repair: the data of a cluster group. -/
structure ClusterSystem (V ι : Type) [Fintype V] [DecidableEq V] [Fintype ι] where
  /-- the generators -/
  ρ : ι → Equiv.Perm V
  /-- the tolerance -/
  tol : ℕ
  gap : SoficGroups.AlmostCentralizerGap ρ tol
  repair : SoficGroups.AlmostCentralizerRepair ρ tol

namespace ClusterSystem

variable (X : ClusterSystem V ι)

/-- The cluster group. -/
def H : Type := SoficGroups.AlmostCentralizerClusters X.ρ X.tol X.gap

noncomputable instance : Group X.H :=
  SoficGroups.almostCentralizerClusterGroup X.gap X.repair

instance : Finite X.H :=
  inferInstanceAs (Finite (Quotient (SoficGroups.almostCentralizerSetoid X.ρ X.tol X.gap)))

/-- The class of a permutation of defect at most the tolerance. -/
def cls (p : Equiv.Perm V) (hp : defect X.ρ p ≤ X.tol) : X.H :=
  SoficGroups.almostCentralizerCluster X.gap ⟨p, hp⟩

theorem cls_eq_iff (p q : Equiv.Perm V) (hp : defect X.ρ p ≤ X.tol)
    (hq : defect X.ρ q ≤ X.tol) :
    X.cls p hp = X.cls q hq ↔ 5 * pdist p q ≤ Fintype.card V :=
  Quotient.eq (r := SoficGroups.almostCentralizerSetoid X.ρ X.tol X.gap)

theorem exists_rep (x : X.H) : ∃ (p : Equiv.Perm V) (hp : defect X.ρ p ≤ X.tol),
    X.cls p hp = x := by
  induction x using Quotient.inductionOn with
  | _ a => exact ⟨a.permutation, a.defect_le, rfl⟩

theorem cls_mul (p q : Equiv.Perm V) (hp : defect X.ρ p ≤ X.tol)
    (hq : defect X.ρ q ≤ X.tol) (hpq : defect X.ρ (p * q) ≤ X.tol) :
    X.cls p hp * X.cls q hq = X.cls (p * q) hpq := by
  exact Quotient.sound (s := SoficGroups.almostCentralizerSetoid X.ρ X.tol X.gap)
    (X.repair.corrected_distance ⟨p, hp⟩ ⟨q, hq⟩)

theorem one_defect : defect X.ρ 1 ≤ X.tol := by
  rw [defect, SoficGroups.permutationCommutationDefect_one]
  exact Nat.zero_le _

theorem cls_one : X.cls 1 X.one_defect = 1 := rfl

theorem inv_defect (p : Equiv.Perm V) (hp : defect X.ρ p ≤ X.tol) :
    defect X.ρ p⁻¹ ≤ X.tol := by
  rw [defect, SoficGroups.permutationCommutationDefect_inv]
  exact hp

theorem cls_inv (p : Equiv.Perm V) (hp : defect X.ρ p ≤ X.tol) :
    (X.cls p hp)⁻¹ = X.cls p⁻¹ (X.inv_defect p hp) := rfl

end ClusterSystem

/-- The cluster system of an expanding system with the improvement property. -/
noncomputable def ClusterSystem.ofImprovement (ρ : ι → Equiv.Perm V) (tol : ℕ) (h : ℝ)
    (hh : 0 < h)
    (hexp : ∀ A : Finset V, h * min (A.card : ℝ) ((Fintype.card V : ℝ) - A.card) ≤
      (bdry ρ A : ℝ))
    (hsmall : (10 : ℝ) * tol < h * Fintype.card V)
    (himp : SoficGroups.HasAlmostCentralizerImprovement ρ tol) : ClusterSystem V ι where
  ρ := ρ
  tol := tol
  gap := SoficGroups.almostCentralizerGap_of_expansion ρ tol h hh hexp hsmall
  repair := SoficGroups.almostCentralizerRepairOfImprovement himp

end HNS
