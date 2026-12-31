module

public import B0197.Heis.Metric
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.Group.Submonoid.BigOperators

@[expose] public section

namespace B0197

open Statements

noncomputable section

variable {k : ℕ}

def IsWord (n : ℕ) (g : Heis k) : Prop :=
  ∃ l : List (Heis k), l.length = n ∧
    (∀ s ∈ l, s ∈ latticeGens k ∨ s⁻¹ ∈ latticeGens k) ∧ l.prod = g

theorem isWord_zero : IsWord 0 (1 : Heis k) :=
  ⟨[], rfl, by simp, rfl⟩

theorem IsWord.mul {m n : ℕ} {g h : Heis k} (hg : IsWord m g) (hh : IsWord n h) :
    IsWord (m + n) (g * h) := by
  obtain ⟨l, hl, hs, hp⟩ := hg
  obtain ⟨l', hl', hs', hp'⟩ := hh
  refine ⟨l ++ l', by simp [hl, hl'], fun s hs'' => ?_, by simp [hp, hp']⟩
  rcases List.mem_append.1 hs'' with h | h
  · exact hs s h
  · exact hs' s h

theorem IsWord.inv {n : ℕ} {g : Heis k} (hg : IsWord n g) : IsWord n g⁻¹ := by
  obtain ⟨l, hl, hs, hp⟩ := hg
  refine ⟨(l.map fun x => x⁻¹).reverse, by simp [hl], fun s hs' => ?_, by
    rw [← hp, List.prod_inv_reverse]⟩
  rw [List.mem_reverse, List.mem_map] at hs'
  obtain ⟨u, hu, rfl⟩ := hs'
  rcases hs u hu with h | h
  · exact Or.inr (by simpa using h)
  · exact Or.inl h

theorem IsWord.of_mem {g : Heis k} (hg : g ∈ latticeGens k) : IsWord 1 g :=
  ⟨[g], rfl, by simp [hg], by simp⟩

theorem IsWord.mem_lattice {n : ℕ} {g : Heis k} (hg : IsWord n g) : g ∈ lattice k := by
  obtain ⟨l, -, hs, rfl⟩ := hg
  refine list_prod_mem fun s hs' => ?_
  rcases hs s hs' with h | h
  · exact Subgroup.subset_closure h
  · simpa using (lattice k).inv_mem (Subgroup.subset_closure h)

theorem exists_isWord {g : Heis k} (hg : g ∈ lattice k) : ∃ n, IsWord n g := by
  change g ∈ Subgroup.closure (latticeGens k) at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨1, IsWord.of_mem hx⟩
  | one => exact ⟨0, isWord_zero⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨m + n, hm.mul hn⟩
  | inv x _ hx =>
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, hn.inv⟩

theorem wordDist_le {g h : lattice k} {n : ℕ}
    (hn : IsWord n ((g : Heis k)⁻¹ * (h : Heis k))) : wordDist g h ≤ n :=
  Nat.sInf_le hn

theorem isWord_wordDist (g h : lattice k) :
    IsWord (wordDist g h) ((g : Heis k)⁻¹ * (h : Heis k)) := by
  show sInf {n | IsWord n ((g : Heis k)⁻¹ * (h : Heis k))} ∈
    {n | IsWord n ((g : Heis k)⁻¹ * (h : Heis k))}
  exact Nat.sInf_mem (exists_isWord (mul_mem (inv_mem g.2) h.2))

theorem wordDist_self (g : lattice k) : wordDist g g = 0 :=
  Nat.le_zero.1 (wordDist_le (by rw [inv_mul_cancel]; exact isWord_zero))

theorem exists_horiz_of_letter {s : Heis k} (hs : s ∈ latticeGens k ∨ s⁻¹ ∈ latticeGens k) :
    ∃ p, s = horiz p ∧ horizNorm p = 1 := by
  have base : ∀ u ∈ latticeGens k, ∃ p, u = horiz p ∧ horizNorm p = 1 := by
    rintro u ⟨i, rfl | rfl⟩
    · refine ⟨(basisVec i, 0), rfl, ?_⟩
      have := horizNorm_basis i 1
      rwa [one_smul, abs_one] at this
    · refine ⟨(0, basisVec i), rfl, ?_⟩
      have := horizNorm_basis' i 1
      rwa [one_smul, abs_one] at this
  rcases hs with h | h
  · exact base s h
  · obtain ⟨p, hp, hn⟩ := base s⁻¹ h
    refine ⟨-p, ?_, by rw [horizNorm_neg, hn]⟩
    rw [horiz_neg, ← hp, inv_inv]

theorem exists_path_of_isWord {n : ℕ} {g : Heis k} (hg : IsWord n g) :
    ∃ l, pathProd l = g ∧ pathLength l = n := by
  obtain ⟨w, rfl, hs, rfl⟩ := hg
  induction w with
  | nil => exact ⟨[], rfl, by simp [pathLength_nil]⟩
  | cons s w ih =>
    obtain ⟨l, hl, hlen⟩ := ih fun u hu => hs u (List.mem_cons_of_mem s hu)
    obtain ⟨p, rfl, hp⟩ := exists_horiz_of_letter (hs s (by simp))
    refine ⟨p :: l, by rw [pathProd_cons, hl, List.prod_cons], ?_⟩
    rw [pathLength_cons, hp, hlen, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

theorem heisDist_le_of_isWord {n : ℕ} {g : Heis k} (hg : IsWord n g) : heisDist 1 g ≤ n := by
  obtain ⟨l, hl, hlen⟩ := exists_path_of_isWord hg
  rw [← hlen]
  exact heisDist_le_pathLength l (by rw [one_mul, hl])

theorem heisDist_le_wordDist (g h : lattice k) : heisDist (g : Heis k) h ≤ wordDist g h := by
  rw [heisDist_eq_one_left]
  exact heisDist_le_of_isWord (isWord_wordDist g h)

def polar (a b : Fin k → ℤ) (s : ℤ) : Heis k :=
  ⟨fun i => a i, fun i => b i, s - (∑ i, (a i : ℝ) * b i) / 2⟩

theorem polar_mul (a b a' b' : Fin k → ℤ) (s s' : ℤ) :
    polar a b s * polar a' b' s' = polar (a + a') (b + b') (s + s' + ∑ i, a i * b' i) := by
  ext i
  · simp [polar, Heis.mul_x]
  · simp [polar, Heis.mul_y]
  · simp only [polar, Heis.mul_t, symp, Pi.add_apply, Int.cast_add, Int.cast_sum, Int.cast_mul]
    have e1 : ∑ j, ((a j : ℝ) + a' j) * ((b j : ℝ) + b' j) = ∑ j, (a j : ℝ) * b j +
        ∑ j, (a' j : ℝ) * b' j + ∑ j, (a j : ℝ) * b' j + ∑ j, (a' j : ℝ) * b j := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, ((a j : ℝ) * b' j - b j * a' j) =
        ∑ j, (a j : ℝ) * b' j - ∑ j, (a' j : ℝ) * b j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith [e1, e2]

theorem polar_inv (a b : Fin k → ℤ) (s : ℤ) :
    (polar a b s)⁻¹ = polar (-a) (-b) (-s + ∑ i, a i * b i) := by
  ext i
  · simp [polar, Heis.inv_x]
  · simp [polar, Heis.inv_y]
  · simp only [polar, Heis.inv_t, Pi.neg_apply, Int.cast_neg, Int.cast_add, Int.cast_sum,
      Int.cast_mul, neg_mul_neg]
    ring

theorem polar_zero : polar (0 : Fin k → ℤ) 0 0 = 1 := by
  ext i <;> simp [polar, Heis.one_x, Heis.one_y, Heis.one_t]

theorem latticeGens_subset_polar {g : Heis k} (hg : g ∈ latticeGens k) :
    ∃ a b s, g = polar a b s := by
  obtain ⟨i, rfl | rfl⟩ := hg
  · refine ⟨Pi.single i 1, 0, 0, ?_⟩
    ext j
    · by_cases h : j = i <;> simp [polar, h]
    · simp [polar]
    · simp [polar]
  · refine ⟨0, Pi.single i 1, 0, ?_⟩
    ext j
    · simp [polar]
    · by_cases h : j = i <;> simp [polar, h]
    · simp [polar]

theorem exists_polar_of_mem_lattice {g : Heis k} (hg : g ∈ lattice k) :
    ∃ a b s, g = polar a b s := by
  change g ∈ Subgroup.closure (latticeGens k) at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact latticeGens_subset_polar hx
  | one => exact ⟨0, 0, 0, polar_zero.symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, s, rfl⟩ := hx
    obtain ⟨a', b', s', rfl⟩ := hy
    exact ⟨_, _, _, polar_mul a b a' b' s s'⟩
  | inv x _ hx =>
    obtain ⟨a, b, s, rfl⟩ := hx
    exact ⟨_, _, _, polar_inv a b s⟩

def hpoint (u w : Fin k → ℝ) : Heis k := ⟨u, w, 0⟩

theorem hpoint_mul_smul (u w : Fin k → ℝ) (c : ℝ) :
    hpoint u w * hpoint (c • u) (c • w) = hpoint ((1 + c) • u) ((1 + c) • w) := by
  ext i
  · simp [hpoint, Heis.mul_x, add_mul]
  · simp [hpoint, Heis.mul_y, add_mul]
  · have h := symp_smul 1 c u w u w
    rw [one_smul, one_smul, symp_self, mul_zero] at h
    simp [hpoint, Heis.mul_t, h]

theorem hpoint_zero : hpoint (0 : Fin k → ℝ) 0 = 1 := by
  ext i <;> simp [hpoint, Heis.one_x, Heis.one_y, Heis.one_t]

theorem isWord_hpoint_nat {u w : Fin k → ℝ} (h1 : IsWord 1 (hpoint u w)) (n : ℕ) :
    IsWord n (hpoint ((n : ℝ) • u) ((n : ℝ) • w)) := by
  induction n with
  | zero => simpa [hpoint_zero] using isWord_zero
  | succ n ih =>
    have := (h1.mul ih)
    rw [hpoint_mul_smul] at this
    rw [add_comm n 1]
    push_cast
    exact this

theorem isWord_hpoint_int {u w : Fin k → ℝ} (h1 : IsWord 1 (hpoint u w)) (n : ℤ) :
    IsWord n.natAbs (hpoint ((n : ℝ) • u) ((n : ℝ) • w)) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using isWord_hpoint_nat h1 m
  · have := (isWord_hpoint_nat h1 m).inv
    have e : (hpoint ((m : ℝ) • u) ((m : ℝ) • w))⁻¹ =
        hpoint (((-(m : ℤ) : ℤ) : ℝ) • u) (((-(m : ℤ) : ℤ) : ℝ) • w) := by
      ext i <;> simp [hpoint, Heis.inv_x, Heis.inv_y, Heis.inv_t]
    rw [e] at this
    simpa using this

theorem isWord_genA (i : Fin k) : IsWord 1 (hpoint (basisVec i) 0) :=
  IsWord.of_mem ⟨i, Or.inl rfl⟩

theorem isWord_genB (i : Fin k) : IsWord 1 (hpoint 0 (basisVec i)) :=
  IsWord.of_mem ⟨i, Or.inr rfl⟩

theorem hpoint_mul_hpoint_left (u u' : Fin k → ℝ) :
    hpoint u 0 * hpoint u' 0 = hpoint (u + u') 0 := by
  ext i
  · rfl
  · simp [hpoint, Heis.mul_y]
  · simp [hpoint, Heis.mul_t, symp]

theorem hpoint_mul_hpoint_right (w w' : Fin k → ℝ) :
    hpoint 0 w * hpoint 0 w' = hpoint 0 (w + w') := by
  ext i
  · simp [hpoint, Heis.mul_x]
  · rfl
  · simp [hpoint, Heis.mul_t, symp]

theorem isWord_hpoint_left (a : Fin k → ℤ) :
    IsWord (∑ i, (a i).natAbs) (hpoint (fun i => (a i : ℝ)) 0) := by
  have key : ∀ s : Finset (Fin k), IsWord (∑ i ∈ s, (a i).natAbs)
      (hpoint (∑ i ∈ s, (a i : ℝ) • basisVec i) 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [hpoint_zero] using isWord_zero
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← hpoint_mul_hpoint_left]
      have h := isWord_hpoint_int (isWord_genA i) (a i)
      rw [smul_zero] at h
      exact h.mul ih
  have e : ∑ i, (a i : ℝ) • basisVec i = fun i => (a i : ℝ) := by
    funext j
    simp [basisVec, Finset.sum_apply, Pi.single_apply]
  have h := key Finset.univ
  rwa [e] at h

theorem isWord_hpoint_right (b : Fin k → ℤ) :
    IsWord (∑ i, (b i).natAbs) (hpoint 0 (fun i => (b i : ℝ))) := by
  have key : ∀ s : Finset (Fin k), IsWord (∑ i ∈ s, (b i).natAbs)
      (hpoint 0 (∑ i ∈ s, (b i : ℝ) • basisVec i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [hpoint_zero] using isWord_zero
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← hpoint_mul_hpoint_right]
      have h := isWord_hpoint_int (isWord_genB i) (b i)
      rw [smul_zero] at h
      exact h.mul ih
  have e : ∑ i, (b i : ℝ) • basisVec i = fun i => (b i : ℝ) := by
    funext j
    simp [basisVec, Finset.sum_apply, Pi.single_apply]
  have h := key Finset.univ
  rwa [e] at h

theorem commutator_hpoint (i : Fin k) (a b : ℝ) :
    hpoint (a • basisVec i) 0 * hpoint 0 (b • basisVec i) * hpoint (-(a • basisVec i)) 0 *
      hpoint 0 (-(b • basisVec i)) = ⟨0, 0, a * b⟩ := by
  have h := pathProd_loopPath ((a • basisVec i, 0) : (Fin k → ℝ) × (Fin k → ℝ))
    (0, b • basisVec i)
  simp only [loopPath, pathProd_cons, pathProd_nil, mul_one] at h
  rw [symp_basis] at h
  have e1 : hpoint (-(a • basisVec i)) 0 =
      horiz (-((a • basisVec i, 0) : (Fin k → ℝ) × (Fin k → ℝ))) := by
    ext j <;> simp [hpoint, horiz]
  have e2 : hpoint 0 (-(b • basisVec i)) =
      horiz (-((0, b • basisVec i) : (Fin k → ℝ) × (Fin k → ℝ))) := by
    ext j <;> simp [hpoint, horiz]
  rw [e1, e2, ← h, mul_assoc, mul_assoc]
  rfl

theorem central_mul (a b : ℝ) : (⟨0, 0, a⟩ : Heis k) * ⟨0, 0, b⟩ = ⟨0, 0, a + b⟩ := by
  ext i
  · simp [Heis.mul_x]
  · simp [Heis.mul_y]
  · simp [Heis.mul_t, symp]

theorem isWord_central_nat (hk : 0 < k) (N : ℕ) :
    ∃ L : ℕ, IsWord L (⟨0, 0, N⟩ : Heis k) ∧ (L : ℝ) ≤ 8 * √(N : ℝ) + 2 := by
  obtain ⟨n, hn_def⟩ : ∃ n, n = Nat.sqrt N := ⟨_, rfl⟩
  have hn : n * n ≤ N := hn_def ▸ Nat.sqrt_le N
  have hadd : N ≤ n * n + n + n := hn_def ▸ Nat.sqrt_le_add N
  obtain ⟨r, hr_def⟩ := Nat.exists_eq_add_of_le hn
  have hr : r ≤ n + n := by
    generalize n * n = q at hr_def hadd
    omega
  have i : Fin k := ⟨0, hk⟩
  have hsq : ∀ c : ℕ, IsWord c (hpoint ((c : ℝ) • basisVec i) 0) := fun c => by
    simpa using isWord_hpoint_nat (isWord_genA i) c
  have hsq' : ∀ c : ℕ, IsWord c (hpoint 0 ((c : ℝ) • basisVec i)) := fun c => by
    simpa using isWord_hpoint_nat (isWord_genB i) c
  have hw1 : IsWord (n + n + n + n) (⟨0, 0, (n : ℝ) * n⟩ : Heis k) := by
    rw [← commutator_hpoint i]
    refine (((hsq n).mul (hsq' n)).mul ?_).mul ?_
    · have := (hsq n).inv
      convert this using 1
      ext j <;> simp [hpoint, Heis.inv_x, Heis.inv_y, Heis.inv_t]
    · have := (hsq' n).inv
      convert this using 1
      ext j <;> simp [hpoint, Heis.inv_x, Heis.inv_y, Heis.inv_t]
  have hw2 : IsWord (r + 1 + r + 1) (⟨0, 0, (r : ℝ) * 1⟩ : Heis k) := by
    rw [← commutator_hpoint i]
    have h1 : IsWord 1 (hpoint 0 ((1 : ℝ) • basisVec i)) := by
      rw [one_smul]
      exact isWord_genB i
    refine (((hsq r).mul h1).mul ?_).mul ?_
    · have := (hsq r).inv
      convert this using 1
      ext j <;> simp [hpoint, Heis.inv_x, Heis.inv_y, Heis.inv_t]
    · have := h1.inv
      convert this using 1
      ext j <;> simp [hpoint, Heis.inv_x, Heis.inv_y, Heis.inv_t]
  refine ⟨n + n + n + n + (r + 1 + r + 1), ?_, ?_⟩
  · have := hw1.mul hw2
    rw [central_mul] at this
    convert this using 2
    rw [hr_def]
    push_cast
    ring
  · have hnN : (n : ℝ) ≤ √(N : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast (by rw [sq]; exact hn : n ^ 2 ≤ N)
    have hr' : (r : ℝ) ≤ n + n := by exact_mod_cast hr
    push_cast
    linarith

theorem isWord_central (hk : 0 < k) (m : ℤ) :
    ∃ L : ℕ, IsWord L (⟨0, 0, m⟩ : Heis k) ∧ (L : ℝ) ≤ 8 * √|(m : ℝ)| + 2 := by
  obtain ⟨N, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · obtain ⟨L, hL, hle⟩ := isWord_central_nat (k := k) hk N
    exact ⟨L, by simpa using hL, by simpa using hle⟩
  · obtain ⟨L, hL, hle⟩ := isWord_central_nat (k := k) hk N
    refine ⟨L, ?_, by simpa using hle⟩
    have e : (⟨0, 0, (N : ℝ)⟩ : Heis k)⁻¹ = ⟨0, 0, ((-(N : ℤ) : ℤ) : ℝ)⟩ := by
      ext j <;> simp [Heis.inv_x, Heis.inv_y, Heis.inv_t]
    rw [← e]
    exact hL.inv

theorem polar_eq_mul (a b : Fin k → ℤ) (s : ℤ) :
    polar a b s = hpoint (fun i => (a i : ℝ)) 0 * hpoint 0 (fun i => (b i : ℝ)) *
      ⟨0, 0, ((s - ∑ i, a i * b i : ℤ) : ℝ)⟩ := by
  ext i
  · simp [polar, hpoint, Heis.mul_x]
  · simp [polar, hpoint, Heis.mul_y]
  · simp only [polar, hpoint, Heis.mul_t, symp, Pi.zero_apply, mul_zero, sub_zero,
      Finset.sum_const_zero, Int.cast_sub, Int.cast_sum, Int.cast_mul, add_zero,
      zero_add, zero_div]
    ring

theorem abs_le_horizNorm_left (g : Heis k) (i : Fin k) : |g.x i| ≤ horizNorm (hproj g) := by
  apply Real.abs_le_sqrt
  have h : g.x i ^ 2 + g.y i ^ 2 ≤ ∑ j, (g.x j ^ 2 + g.y j ^ 2) :=
    Finset.single_le_sum (f := fun j => g.x j ^ 2 + g.y j ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i)
  simp only [hproj]
  nlinarith [sq_nonneg (g.y i)]

theorem abs_le_horizNorm_right (g : Heis k) (i : Fin k) : |g.y i| ≤ horizNorm (hproj g) := by
  apply Real.abs_le_sqrt
  have h : g.x i ^ 2 + g.y i ^ 2 ≤ ∑ j, (g.x j ^ 2 + g.y j ^ 2) :=
    Finset.single_le_sum (f := fun j => g.x j ^ 2 + g.y j ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i)
  simp only [hproj]
  nlinarith [sq_nonneg (g.x i)]

theorem abs_sum_mul_le (g : Heis k) :
    |∑ i, g.x i * g.y i| ≤ horizNorm (hproj g) ^ 2 / 2 := by
  rw [horizNorm_sq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [hproj]
  have h := abs_mul (g.x i) (g.y i)
  nlinarith [sq_nonneg (|g.x i| - |g.y i|), sq_abs (g.x i), sq_abs (g.y i)]

theorem one_le_heisDist_polar (hk : 0 < k) (a b : Fin k → ℤ) (s : ℤ) (hne : polar a b s ≠ 1) :
    1 ≤ heisDist 1 (polar a b s) := by
  by_cases hab : ∃ i, a i ≠ 0 ∨ b i ≠ 0
  · obtain ⟨i, hi⟩ := hab
    refine le_trans ?_ (horizNorm_le_heisDist hk _)
    rcases hi with hi | hi
    · refine le_trans ?_ (abs_le_horizNorm_left (polar a b s) i)
      show (1 : ℝ) ≤ |((a i : ℤ) : ℝ)|
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hi
    · refine le_trans ?_ (abs_le_horizNorm_right (polar a b s) i)
      show (1 : ℝ) ≤ |((b i : ℤ) : ℝ)|
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hi
  · simp only [not_exists, not_or, ne_eq, not_not] at hab
    have ha : a = 0 := funext fun i => (hab i).1
    have hb : b = 0 := funext fun i => (hab i).2
    subst ha hb
    have hs : s ≠ 0 := by
      rintro rfl
      exact hne polar_zero
    refine le_trans ?_ (two_sqrt_le_heisDist hk _)
    have ht : (polar (0 : Fin k → ℤ) 0 s).t = s := by simp [polar]
    rw [ht]
    have h1 : (1 : ℝ) ≤ |(s : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hs
    have h2 : (1 : ℝ) ≤ √|(s : ℝ)| := by
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_le_sqrt h1
    linarith

theorem wordLength_le_heisDist (hk : 0 < k) (a b : Fin k → ℤ) (s : ℤ) (hne : polar a b s ≠ 1) :
    ∃ L : ℕ, IsWord L (polar a b s) ∧
      (L : ℝ) ≤ (2 * k + 10) * heisDist 1 (polar a b s) := by
  obtain ⟨L, hL, hle⟩ := isWord_central (k := k) hk (s - ∑ i, a i * b i)
  refine ⟨∑ i, (a i).natAbs + ∑ i, (b i).natAbs + L, ?_, ?_⟩
  · rw [polar_eq_mul]
    exact ((isWord_hpoint_left a).mul (isWord_hpoint_right b)).mul hL
  · have hND := horizNorm_le_heisDist hk (polar a b s)
    have htD := two_sqrt_le_heisDist hk (polar a b s)
    have hD1 := one_le_heisDist_polar hk a b s hne
    have hN0 := horizNorm_nonneg (hproj (polar a b s))
    have hA : ((∑ i, (a i).natAbs : ℕ) : ℝ) ≤ k * horizNorm (hproj (polar a b s)) := by
      rw [Nat.cast_sum]
      calc ∑ i, (((a i).natAbs : ℕ) : ℝ) ≤ ∑ _i : Fin k, horizNorm (hproj (polar a b s)) :=
            Finset.sum_le_sum fun i _ => by
              rw [Nat.cast_natAbs, Int.cast_abs]
              exact abs_le_horizNorm_left (polar a b s) i
        _ = k * horizNorm (hproj (polar a b s)) := by simp
    have hB : ((∑ i, (b i).natAbs : ℕ) : ℝ) ≤ k * horizNorm (hproj (polar a b s)) := by
      rw [Nat.cast_sum]
      calc ∑ i, (((b i).natAbs : ℕ) : ℝ) ≤ ∑ _i : Fin k, horizNorm (hproj (polar a b s)) :=
            Finset.sum_le_sum fun i _ => by
              rw [Nat.cast_natAbs, Int.cast_abs]
              exact abs_le_horizNorm_right (polar a b s) i
        _ = k * horizNorm (hproj (polar a b s)) := by simp
    have hm : ((s - ∑ i, a i * b i : ℤ) : ℝ) =
        (polar a b s).t - (∑ i, (polar a b s).x i * (polar a b s).y i) / 2 := by
      simp only [polar, Int.cast_sub, Int.cast_sum, Int.cast_mul]
      ring
    have hmb : |((s - ∑ i, a i * b i : ℤ) : ℝ)| ≤
        |(polar a b s).t| + horizNorm (hproj (polar a b s)) ^ 2 / 4 := by
      rw [hm]
      have h4 := abs_sum_mul_le (polar a b s)
      have h3 := abs_sub ((polar a b s).t) ((∑ i, (polar a b s).x i * (polar a b s).y i) / 2)
      rw [abs_div, abs_two] at h3
      linarith
    have hsq : √|((s - ∑ i, a i * b i : ℤ) : ℝ)| ≤
        √|(polar a b s).t| + horizNorm (hproj (polar a b s)) / 2 := by
      rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (div_nonneg hN0 zero_le_two))]
      have := Real.sq_sqrt (abs_nonneg (polar a b s).t)
      nlinarith [Real.sqrt_nonneg |(polar a b s).t|]
    have hkN : (k : ℝ) * horizNorm (hproj (polar a b s)) ≤ k * heisDist 1 (polar a b s) :=
      mul_le_mul_of_nonneg_left hND (Nat.cast_nonneg k)
    rw [Nat.cast_add, Nat.cast_add]
    linarith

theorem wordDist_le_heisDist (hk : 0 < k) (g h : lattice k) :
    (wordDist g h : ℝ) ≤ (2 * k + 10) * heisDist (g : Heis k) h := by
  by_cases hgh : (g : Heis k)⁻¹ * (h : Heis k) = 1
  · have : g = h := by
      apply Subtype.ext
      rw [← mul_inv_cancel_left (g : Heis k) (h : Heis k), hgh, mul_one]
    subst this
    rw [wordDist_self, Nat.cast_zero]
    exact mul_nonneg (by positivity) (heisDist_nonneg _ _)
  · obtain ⟨a, b, s, hp⟩ := exists_polar_of_mem_lattice (mul_mem (inv_mem g.2) h.2)
    rw [hp] at hgh
    obtain ⟨L, hL, hle⟩ := wordLength_le_heisDist hk a b s hgh
    rw [heisDist_eq_one_left, hp]
    refine le_trans ?_ hle
    rw [← hp] at hL
    exact_mod_cast wordDist_le hL

theorem one_le_heisDist_of_ne (hk : 0 < k) {g h : lattice k} (hgh : g ≠ h) :
    1 ≤ heisDist (g : Heis k) h := by
  obtain ⟨a, b, s, hp⟩ := exists_polar_of_mem_lattice (mul_mem (inv_mem g.2) h.2)
  rw [heisDist_eq_one_left, hp]
  refine one_le_heisDist_polar hk a b s fun h1 => hgh ?_
  apply Subtype.ext
  rw [← hp] at h1
  rw [← mul_inv_cancel_left (g : Heis k) (h : Heis k), h1, mul_one]

end

end B0197
