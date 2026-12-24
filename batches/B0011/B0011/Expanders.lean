module

public import B0011.Statements.Main
public import OAI.Computability.VPVNP.Expanders
public import OAI.Computability.VPVNP.WireCATZero
public import OAI.Computability.VPVNP.ConfigurationCompletion

@[expose] public section

namespace B0011

open OAI.Computability.VPVNP
open OAI.Computability.VPVNP.Grassmann
open OAI.Computability.VPVNP.SpectralGeometry
open OAI.Computability.VPVNP.WireTensor
open OAI.Computability.VPVNP.WireGeometry

universe u

theorem sq_area_of_mem_closure_line {J : Type*} {D : J → J → ℝ}
    (hD : D ∈ closure (markedDistances (fun _ : Unit => ℝ) J)) (a b c : J) :
    (D a c ^ 2 - D a b ^ 2 - D b c ^ 2) ^ 2 = 4 * D a b ^ 2 * D b c ^ 2 := by
  let S : Set (J → J → ℝ) := {A | (A a c ^ 2 - A a b ^ 2 - A b c ^ 2) ^ 2 =
    4 * A a b ^ 2 * A b c ^ 2}
  have hclosed : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  apply closure_minimal (t := S) _ hclosed hD
  rintro _ ⟨_, s, _, x, rfl⟩
  simp only [S, Set.mem_ofPred_eq, Real.dist_eq, mul_pow, sq_abs]
  ring

theorem withRealLine_exclusion {κ J : Type*} (X : κ → Type u) [∀ a, PseudoMetricSpace (X a)]
    {Q : J → J → ℝ} (a b c : J)
    (habc : (Q a c ^ 2 - Q a b ^ 2 - Q b c ^ 2) ^ 2 ≠ 4 * Q a b ^ 2 * Q b c ^ 2)
    (hQ : Q ∉ closure (markedDistances X J)) :
    Q ∉ closure (markedDistances (withRealLine X) J) := by
  have hs : markedDistances (withRealLine X) J ⊆
      markedDistances X J ∪ markedDistances (fun _ : Unit => ℝ) J := by
    rintro _ ⟨k, s, hs, x, rfl⟩
    cases k with
    | none => exact Or.inr ⟨(), s, hs, fun A => (x A).down, rfl⟩
    | some k => exact Or.inl ⟨k, s, hs, x, rfl⟩
  intro hmem
  have h := closure_mono hs hmem
  rw [closure_union] at h
  exact h.elim hQ fun hl => habc (sq_area_of_mem_closure_line hl a b c)

theorem exists_pow_two_dvd (k C : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ e : ℕ, 2 * 2 ^ e ≤ 16 * C * 2 ^ d →
      2 ^ k * (2 * 2 ^ e) ^ (2 ^ k) ∣ (2 ^ d) ^ (4 * 2 ^ k) := by
  refine ⟨k + 16 * C + 1, by omega, fun e he => ?_⟩
  have h1 : 16 * C < 2 ^ (k + 16 * C + 1) := (by omega : 16 * C < k + 16 * C + 1).trans
    Nat.lt_two_pow_self
  have h2 : 2 ^ (e + 1) < 2 ^ (2 * (k + 16 * C + 1)) := by
    rw [pow_succ', pow_mul', sq]
    exact he.trans_lt (Nat.mul_lt_mul_of_pos_right h1 (by positivity))
  have h3 := Nat.mul_le_mul_right (2 ^ k) ((Nat.pow_lt_pow_iff_right (by norm_num)).1 h2).le
  have h4 : k < 2 ^ k := Nat.lt_two_pow_self
  rw [← pow_succ', ← pow_mul, ← pow_mul, ← pow_add]
  exact Nat.pow_dvd_pow 2 (by nlinarith [Nat.zero_le (k * 2 ^ k), Nat.zero_le (C * 2 ^ k)])

theorem exists_regular_graph_of_gap {κ : Type*} (Y : κ → Type u) [∀ i, PseudoMetricSpace (Y i)]
    {r : ℕ} (hr : 0 < r) {η : ℝ} (hη : 0 < η)
    (hgap : ∀ a (x : Plane (2 ^ r) → Y a),
      energy x (2 ^ r) ≤ (((2 ^ r : ℕ) : ℝ) - η) * energy x 1) :
    ∃ (s e n : ℕ) (β : ℝ) (H : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℕ),
      0 < s ∧ 0 < n ∧ 1 ≤ β ∧ 1776 * β ≤ 2 * (n : ℝ) ∧
      (2 * n) * (2 * (2 * 2 ^ e)) ^ (2 * n) ∣ 2 ^ s ∧
      (∀ i j, H i j = H j i) ∧ (∀ i, ∑ j, H i j = 2 ^ e) ∧
      ∀ a, HasPoincareBound (Y a) (normalizeArcs H (2 ^ e)) β := by
  obtain ⟨α, C', hα, hsmall, _, hgraphs⟩ :=
    exists_sparse_rounded_family Y (Nat.one_lt_two_pow hr.ne') (sub_lt_self _ hη) hgap
  push_cast at hsmall
  obtain ⟨j, k, hk, hfour, hβ⟩ := exists_walk_smoothing_scale r hr hα.le hsmall C'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨Cj, _, hCj⟩ := hgraphs j
  obtain ⟨d, hd, hdvd⟩ := exists_pow_two_dvd (k+1) Cj
  let s := d * ((2 ^ r) ^ j)
  have hs : 0 < s := Nat.mul_pos hd (pow_pos (pow_pos (by decide) _) _)
  have hsize : ((2 ^ d) ^ ((2 ^ r) ^ j) : ℕ) = 2 ^ s := (pow_mul _ _ _).symm
  have h := hCj d hd
  rw [hsize] at h
  obtain ⟨e, he, H, hsym, hrow, hH⟩ := h
  have hdiv := hdvd (e+1) (by rw [pow_succ']; nlinarith only [he])
  rw [← hfour, hsize, pow_succ' 2 e, pow_succ' 2 k] at hdiv
  let β := max 1 (2 * C' * α ^ j)
  refine ⟨s, e, 2 ^ k, β, H, hs, by positivity, le_max_left _ _, ?_, hdiv, hsym, hrow, ?_⟩
  · simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_succ'] using hβ
  · intro a x
    apply (hH a x).trans
    apply mul_le_mul_of_nonneg_right (le_max_right _ _)
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (show 0 ≤ normalizeArcs H (2 ^ e) i j by unfold normalizeArcs; positivity)
        (sq_nonneg _)

structure RealizableCATZeroSpace (k : Type*) [Field k] where
  carrier : Type
  metric : MetricSpace carrier
  complete : CompleteSpace carrier
  nonempty : Nonempty carrier
  realizable : RealizableConfigurations k carrier
  catZero : HasCATZeroSegments carrier

attribute [local instance] RealizableCATZeroSpace.metric RealizableCATZeroSpace.complete
  RealizableCATZeroSpace.nonempty

theorem hasSpectralPointExpanders_of_exclusion (k : Type*) [Field k] {ι : Type*}
    [Fintype ι] {r : ℕ} (hr : 0 < r) (q : ι → ι → ℕ) (e : ι → Plane (2 ^ r))
    (hq : ∀ i j, q i j < 2 ^ r) (he : ∀ i j, HasType (q i j) (e i) (e j)) (a b c : ι)
    (habc : ((q a c : ℝ) - q a b - q b c) ^ 2 ≠ 4 * (q a b : ℝ) * q b c)
    (hnot : ¬ RealizableUpToScale k (fun i j => √(q i j : ℝ))) :
    HasSpectralPointExpanders k := by
  classical
  let Y := RealizableCATZeroSpace.carrier (k := k)
  have hclosed : (fun i j => √(q i j : ℝ)) ∉ closure (markedDistances Y ι) := by
    apply RealizableUpToScale.notMem_closure_markedDistances Y _ hnot
    intro t x
    let v := Fintype.equivFin ι
    simpa only [Equiv.symm_apply_apply] using
      (t.realizable _ (fun i ↦ x (v.symm i))).relabel v
  have hsq (i j : ι) : √(q i j : ℝ) ^ 2 = q i j := Real.sq_sqrt (Nat.cast_nonneg _)
  have hline := withRealLine_exclusion Y a b c (by simpa only [hsq] using habc) hclosed
  have hcat' := withRealLine_hasCATZeroSegments Y (fun t ↦ t.catZero)
  obtain ⟨η, hη, hgap⟩ : ∃ η > 0, ∀ a (x : Plane (2 ^ r) → withRealLine Y a),
      energy x (2 ^ r) ≤ (((2 ^ r : ℕ) : ℝ) - η) * energy x 1 :=
    strict_grassmann_bound_of_rigidity (withRealLine Y) (2 ^ r) (fun i j => (q i j : ℝ)) hcat'
      hline (fun _ hD _ hle => mean_le_mul_one hD.quad hD.diag hle)
      (fun _ hD h1 hm => ⟨e, fun i j => value_eq_type_of_saturated hD h1 hm (hq i j) (he i j)⟩)
  obtain ⟨s, e', n, β, H, hs, hn, hβ, ht, hdiv, hsym, hrow, hH⟩ :=
    exists_regular_graph_of_gap (withRealLine Y) hr hη hgap
  refine ⟨2 ^ (e' + 2), 6 + 12 * (444 * β), fun N ↦ ?_⟩
  obtain ⟨o, ho, G, hsym', -, hrow', -, hbound⟩ :=
    exists_expander_orders (withRealLine Y) hs hn H hsym hrow hβ ht hdiv hcat' hH none
      (fun x ↦ ULift.up x) (fun _ _ ↦ rfl) N
  refine ⟨2 ^ o, G, ho, hsym', hrow', fun J _ F x ↦ ?_⟩
  have hpos : (0 : ℝ) < ((2 ^ o : ℕ) : ℝ) := by positivity
  rcases subsingleton_or_nontrivial J with hJ | hJ
  · have hz (i j : Fin (2 ^ o)) : F.wireDistance (x i) (x j) = 0 := by
      rw [Subsingleton.elim (x i) (x j), F.wireDistance_self]
    simp [hz]
  · obtain ⟨Z, _, _, p, hp, hreal, hcz⟩ := F.exists_catZero_completion
    let t : RealizableCATZeroSpace k :=
      ⟨Z, inferInstance, inferInstance, ⟨p (Classical.arbitrary J)⟩, hreal, hcz⟩
    have hb : HasPoincareBound Z (normalizeArcs G (2 ^ (e' + 2))) (6 + 12 * (444 * β)) :=
      hbound (some t)
    have h := hb (p ∘ x)
    simp only [walkEnergy, normalizeArcs, Function.comp_apply, hp, Fintype.card_fin] at h
    have hsum : (∑ i, ∑ j, (G i j : ℝ) / ((2 ^ (e' + 2) : ℕ) : ℝ) *
          F.wireDistance (x j) (x i) ^ 2) =
        ∑ i, ∑ j, (G i j : ℝ) / ((2 ^ (e' + 2) : ℕ) : ℝ) * F.wireDistance (x i) (x j) ^ 2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [F.wireDistance_comm]
    rw [hsum] at h
    rw [pow_two, ← div_div, mul_div_assoc']
    exact (div_le_div_iff_of_pos_right hpos).mpr h

end B0011
