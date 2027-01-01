module

public import B0177.Length.Step
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0177

open LinearMap Submodule

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

theorem commute_shift {f T : Module.End R V} (h : Commute f T) (c : R) :
    Commute f (T + c • 1) := by
  refine h.add_right ?_
  show f * (c • 1) = (c • 1) * f
  rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

theorem commute_shift_self (T : Module.End R V) (c : R) : Commute (T + c • 1) T :=
  (commute_shift (Commute.refl T) c).symm

def kerSqShift (T : Module.End R V) (c : R) : Submodule R V :=
  ker ((T + c • 1) * (T + c • 1))

theorem map_kerSqShift_le {f T : Module.End R V} (h : Commute f T) (c : R) :
    (kerSqShift T c).map f ≤ kerSqShift T c := by
  have hc : Commute f ((T + c • 1) * (T + c • 1)) :=
    (commute_shift h c).mul_right (commute_shift h c)
  rintro _ ⟨x, hx, rfl⟩
  have hx' : ((T + c • 1) * (T + c • 1)) x = 0 := hx
  show ((T + c • 1) * (T + c • 1)) (f x) = 0
  rw [← mul_apply_eq_comp, ← hc.eq, mul_apply_eq_comp, hx', map_zero]

def partialSup (B : ℕ → Submodule R V) : ℕ → Submodule R V
  | 0 => ⊥
  | k + 1 => partialSup B k ⊔ B (k + 1)

theorem map_partialSup_le {f T : Module.End R V} (h : Commute f T) (k : ℕ) :
    (partialSup (fun j => kerSqShift T (j : R)) k).map f ≤
      partialSup (fun j => kerSqShift T (j : R)) k := by
  induction k with
  | zero => simp [partialSup]
  | succ k ih =>
    rw [partialSup, Submodule.map_sup]
    exact sup_le_sup ih (map_kerSqShift_le h _)

theorem eq_zero_of_mem_kerSqShift {T : Module.End R V} {c a : R} (ha : IsUnit a) {x : V}
    (hx : x ∈ kerSqShift T c) (h : (T + c • 1 + a • 1) x = 0) : x = 0 := by
  rw [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self] at h
  have h1 : (T + c • 1) x = -(a • x) := eq_neg_of_add_eq_zero_left h
  have hx' : (T + c • 1) ((T + c • 1) x) = 0 := hx
  rw [h1, map_neg, map_smul, h1, smul_neg, neg_neg, smul_smul] at hx'
  exact (ha.mul ha).smul_eq_zero.1 hx'

theorem eq_zero_of_shift_eq_zero {T : Module.End R V} {c d : R} (hu : IsUnit (d - c)) {x : V}
    (hx : x ∈ kerSqShift T c) (h : (T + d • 1) x = 0) : x = 0 := by
  have he : T + d • 1 = T + c • 1 + (d - c) • 1 := by
    rw [add_assoc, ← add_smul, add_sub_cancel]
  rw [he] at h
  exact eq_zero_of_mem_kerSqShift hu hx h

theorem eq_zero_of_sq_shift_eq_zero {T : Module.End R V} {c d : R} (hu : IsUnit (d - c)) {x : V}
    (hx : x ∈ kerSqShift T c) (h : ((T + d • 1) * (T + d • 1)) x = 0) : x = 0 := by
  have hy : (T + d • 1) x ∈ kerSqShift T c :=
    map_kerSqShift_le (commute_shift_self T d) c (Submodule.mem_map_of_mem hx)
  exact eq_zero_of_shift_eq_zero hu hx (eq_zero_of_shift_eq_zero hu hy h)

theorem partialSup_inf_kerSqShift (T : Module.End R V) (k : ℕ) (c : R)
    (hu : ∀ i : ℕ, 1 ≤ i → i ≤ k → IsUnit ((i : R) - c)) :
    partialSup (fun j => kerSqShift T (j : R)) k ⊓ kerSqShift T c = ⊥ := by
  induction k with
  | zero => simp [partialSup]
  | succ k ih =>
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
    rw [partialSup] at hx1
    obtain ⟨s, hs, b, hb, rfl⟩ := Submodule.mem_sup.1 hx1
    have hMb : ((T + ((k + 1 : ℕ) : R) • 1) * (T + ((k + 1 : ℕ) : R) • 1)) b = 0 := hb
    have hcomm : Commute ((T + ((k + 1 : ℕ) : R) • 1) * (T + ((k + 1 : ℕ) : R) • 1)) T :=
      (commute_shift_self T _).mul_left (commute_shift_self T _)
    have hM : ((T + ((k + 1 : ℕ) : R) • 1) * (T + ((k + 1 : ℕ) : R) • 1)) (s + b) ∈
        partialSup (fun j => kerSqShift T (j : R)) k ⊓ kerSqShift T c := by
      refine Submodule.mem_inf.2 ⟨?_, map_kerSqShift_le hcomm c (Submodule.mem_map_of_mem hx2)⟩
      rw [map_add, hMb, add_zero]
      exact map_partialSup_le hcomm k (Submodule.mem_map_of_mem hs)
    rw [ih (fun i h1 h2 => hu i h1 (by omega))] at hM
    exact eq_zero_of_sq_shift_eq_zero (hu (k + 1) (by omega) le_rfl) hx2
      ((Submodule.mem_bot R).1 hM)

theorem isUnit_natCast_sub {p : ℕ} (hu : ∀ j : ℕ, 0 < j → j < p → IsUnit (j : R)) {i j : ℕ}
    (h1 : i ≠ j) (h2 : i < j + p) (h3 : j < i + p) : IsUnit ((i : R) - j) := by
  rcases lt_or_gt_of_ne h1 with h | h
  · have := (hu (j - i) (by omega) (by omega)).neg
    rwa [Nat.cast_sub h.le, neg_sub] at this
  · have := hu (i - j) (by omega) (by omega)
    rwa [Nat.cast_sub h.le] at this

theorem rangeInfKer_le_range {T : Module.End R V} {c : R} (hc : IsUnit c) :
    rangeInfKer (T + c • 1) ≤ range T := by
  intro x hx
  obtain ⟨u, rfl⟩ := hc
  have h : T x + (u : R) • x = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hx).2
  refine LinearMap.mem_range.2 ⟨(-(↑u⁻¹ : R)) • x, ?_⟩
  rw [map_smul, eq_neg_of_add_eq_zero_left h, smul_neg, neg_smul, neg_neg, smul_smul,
    Units.inv_mul, one_smul]

variable {p : ℕ} [hp : Fact p.Prime]

theorem two_mul_logCard_le_kerSqShift [Finite V] (hV : ∃ k, Nat.card V = p ^ k)
    (T : Module.End R V) (c : R) :
    2 * logCard p (rangeInfKer (T + c • 1)) ≤ logCard p (kerSqShift T c) := by
  have L := logCard_eq_add hV hV (T + c • 1) (kerSqShift T c)
  have h1 : rangeInfKer (T + c • 1) ≤ kerSqShift T c ⊓ ker (T + c • 1) := by
    intro x hx
    have hx2 : (T + c • 1) x = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hx).2
    refine Submodule.mem_inf.2 ⟨?_, (Submodule.mem_inf.1 hx).2⟩
    show ((T + c • 1) * (T + c • 1)) x = 0
    rw [mul_apply_eq_comp, hx2, map_zero]
  have h2 : rangeInfKer (T + c • 1) ≤ (kerSqShift T c).map (T + c • 1) := by
    intro x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 (Submodule.mem_inf.1 hx).1
    have hx2 : (T + c • 1) ((T + c • 1) y) = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hx).2
    exact Submodule.mem_map_of_mem hx2
  have := logCard_mono hV h1
  have := logCard_mono hV h2
  omega

theorem logCard_partialSup [Finite V] (hV : ∃ k, Nat.card V = p ^ k) (T : Module.End R V)
    (hu : ∀ j : ℕ, 0 < j → j < p → IsUnit (j : R)) {k : ℕ} (hk : k ≤ p) :
    logCard p (partialSup (fun j => kerSqShift T (j : R)) k) =
      ∑ i ∈ Finset.range k, logCard p (kerSqShift T ((i + 1 : ℕ) : R)) := by
  induction k with
  | zero => simp [partialSup, logCard_bot]
  | succ k ih =>
    rw [partialSup, logCard_sup_of_inf_eq_bot hV, ih (by omega), Finset.sum_range_succ]
    exact partialSup_inf_kerSqShift T k _ fun i h1 h2 =>
      isUnit_natCast_sub hu (by omega) (by omega) (by omega)

theorem le_logCard_rangeInfKer [Finite V] (hV : ∃ k, Nat.card V = p ^ k)
    (hu : ∀ j : ℕ, 0 < j → j < p → IsUnit (j : R)) (T J₁ J₂ : Module.End R V)
    (h : defectBound p T J₁ J₂ < logCard p (rangeInfKer T)) :
    ∀ j ≤ p, defectBound p T J₁ J₂ + 2 ^ j ≤ logCard p (rangeInfKer (T + (j : R) • 1)) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [pow_zero, Nat.cast_zero, zero_smul, add_zero]
    omega
  | succ j ih =>
    intro hj
    have hc : rangeInfKer (T + (j : R) • 1) ≤ range T := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        simp only [Nat.cast_zero, zero_smul, add_zero]
        exact inf_le_left
      · exact rangeInfKer_le_range (hu j h0 (by omega))
    have := two_mul_logCard_rangeInfKer_le hV T J₁ J₂ (j : R) hc
    have := ih (by omega)
    rw [Nat.cast_add_one, pow_succ]
    omega

theorem sum_range_two_pow_succ (p : ℕ) : ∑ i ∈ Finset.range p, 2 ^ (i + 1) + 2 = 2 ^ (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ 2 (p + 1)]
    omega

end B0177
