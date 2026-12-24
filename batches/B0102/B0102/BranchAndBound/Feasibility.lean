module

public import B0102.BranchAndBound.Extension

@[expose] public section

namespace B0102.BranchAndBound

open Finset

variable {n : ℕ} {A B : ℕ → ℕ → Bool}

theorem packStride_eq_sum (s : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    packStride s f k = ∑ j ∈ range k, f j * 2 ^ (s * j) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [packStride_succ, ih, sum_range_succ]

theorem sum_range_update (k i c : ℕ) (α w : ℕ → ℕ) :
    ∑ j ∈ range (k + 1), (if i + j = i then c else α (i + j)) * w (i + j) =
      c * w i + ∑ j ∈ range k, α (i + 1 + j) * w (i + 1 + j) := by
  rw [sum_range_succ', add_comm]
  congr 1
  · simp
  · refine sum_congr rfl fun j _ => ?_
    rw [ite_eq_right (by omega), show i + (j + 1) = i + 1 + j by omega]

theorem sum_range_update' (k i c : ℕ) (α : ℕ → ℕ) :
    ∑ j ∈ range (k + 1), (if i + j = i then c else α (i + j)) =
      c + ∑ j ∈ range k, α (i + 1 + j) := by
  have h := sum_range_update k i c α fun _ => 1
  simpa using h

theorem spread_spec (set stride : ℕ) : ∀ (k i d v t : ℕ), ∃ α : ℕ → ℕ, (∀ j, α j < 256) ∧
    (∀ j, set.testBit j = false → α j = 0) ∧
    (spread set stride i k d v t).1 = v + ∑ j ∈ range k, α (i + j) * 2 ^ (stride * (i + j)) ∧
    (spread set stride i k d v t).2.1 = t + ∑ j ∈ range k, α (i + j) := by
  intro k
  induction k with
  | zero =>
    intro i d v t
    exact ⟨fun _ => 0, fun _ => by norm_num, fun _ _ => rfl, by simp [spread], by simp [spread]⟩
  | succ k ih =>
    intro i d v t
    by_cases hb : set.testBit i = true
    · obtain ⟨α, h1, h2, h3, h4⟩ :=
        ih (i + 1) (d >>> 8) (v + (d % 256) <<< (stride * i)) (t + d % 256)
      have hs : spread set stride i (k + 1) d v t =
          spread set stride (i + 1) k (d >>> 8) (v + (d % 256) <<< (stride * i))
            (t + d % 256) := by
        simp [spread, hb]
      refine ⟨fun j => if j = i then d % 256 else α j, fun j => ?_, fun j hj => ?_, ?_, ?_⟩
      · dsimp only
        split_ifs
        · exact Nat.mod_lt _ (by norm_num)
        · exact h1 j
      · have hji : j ≠ i := by
          rintro rfl
          rw [hb] at hj
          exact Bool.noConfusion hj
        simp [hji, h2 j hj]
      · rw [hs, h3, sum_range_update k i (d % 256) α fun j => 2 ^ (stride * j),
          Nat.shiftLeft_eq]
        ring
      · rw [hs, h4, sum_range_update' k i (d % 256) α]
        ring
    · obtain ⟨α, h1, h2, h3, h4⟩ := ih (i + 1) d v t
      have hs : spread set stride i (k + 1) d v t = spread set stride (i + 1) k d v t := by
        simp [spread, hb]
      refine ⟨fun j => if j = i then 0 else α j, fun j => ?_, fun j hj => ?_, ?_, ?_⟩
      · dsimp only
        split_ifs
        · norm_num
        · exact h1 j
      · by_cases hji : j = i
        · simp [hji]
        · simp [hji, h2 j hj]
      · rw [hs, h3, sum_range_update k i 0 α fun j => 2 ^ (stride * j)]
        ring
      · rw [hs, h4, sum_range_update' k i 0 α]
        ring

theorem spread_zero (set stride k d : ℕ) : ∃ α : ℕ → ℕ, (∀ j, α j < 256) ∧
    (∀ j, set.testBit j = false → α j = 0) ∧
    (spread set stride 0 k d 0 0).1 = packStride stride α k ∧
    (spread set stride 0 k d 0 0).2.1 = ∑ j ∈ range k, α j := by
  obtain ⟨α, h1, h2, h3, h4⟩ := spread_spec set stride k 0 d 0 0
  refine ⟨α, h1, h2, ?_, ?_⟩
  · rw [h3, packStride_eq_sum]
    simp
  · rw [h4]
    simp

theorem field_packStride_wide (β : ℕ → ℕ) {k y : ℕ} (hy : y < k) (hβ : ∀ j, β j < 2 ^ 16) :
    field (packStride (16 * k) β k) (k * y) = β y := by
  unfold field
  have hβ' : ∀ j < k, β j < 2 ^ (16 * k) := fun j _ =>
    lt_of_lt_of_le (hβ j) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [Nat.shiftRight_eq_div_pow, show 16 * (k * y) = 16 * k * y by ring,
    packStride_div _ _ _ _ hy.le hβ']
  obtain ⟨r, hr⟩ : ∃ r, k - y = 1 + r := ⟨k - y - 1, by omega⟩
  rw [hr, packStride_append, show 2 ^ (16 * k * 1) = 2 ^ 16 * 2 ^ (16 * (k - 1)) by
    rw [← pow_add]; congr 1; omega]
  rw [show (65536 : ℕ) = 2 ^ 16 by norm_num, mul_assoc, Nat.add_mul_mod_self_left]
  simp only [packStride, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
  exact Nat.mod_eq_of_lt (hβ y)

theorem testBit_of_and_eq {z g p : ℕ} (h : z &&& g = g) (hg : g.testBit p = true) :
    z.testBit p = true := by
  have := congrArg (fun v => v.testBit p) h
  simp only [Nat.testBit_and, hg, Bool.and_true] at this
  exact this

theorem feasible_spec (hn : n ≤ 32) (bound : ℕ) {s : State} {L : List (ℕ × ℕ)}
    (hL : Valid n L) (hs : Invariant n A B s L) {α β : ℕ → ℕ} (hα : ∀ j, α j < 256)
    (hβ : ∀ j, β j < 256) {K : ℕ} (hK : K < 256)
    (h : s.feasible (Instance.ofGraphs n bound A B) (packStride 16 α n)
      (packStride (16 * n) β n) K = true)
    {x y : ℕ} (hx : x < n) (hy : y < n) (hxL : x ∉ L.map Prod.fst)
    (hyL : y ∉ L.map Prod.snd) : α x + β y ≤ entryCost A B n L x y + K := by
  have hlen := hL.length_le
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have hm : ∀ x y, mismatch A B L x y ≤ n := fun x y => le_trans (mismatch_le L x y) hlen
  have hdr : ∀ x, freeDegree A n L x ≤ n := fun x => freeDegree_le L x
  have hdc : ∀ y, freeDegreeCol B n L y ≤ n := fun y => freeDegreeCol_le L y
  have hab : packStride 16 α n * packStride (16 * n) (fun _ => 1) n =
      packMatrix n fun x _ => α x := by
    rw [packMatrix_mul]
    exact packMatrix_congr fun x _ y _ => by ring
  have hbb : packStride 16 (fun _ => 1) n * packStride (16 * n) β n =
      packMatrix n fun _ y => β y := by
    rw [packMatrix_mul]
    exact packMatrix_congr fun x _ y _ => by ring
  have hbase : 2 * s.mismatch + (K + 1024) * packMatrix n (fun _ _ => 1) =
      packMatrix n fun x y => 2 * mismatch A B L x y + (K + 1024) := by
    rw [hs.mismatch, packMatrix_mul_left, packMatrix_mul_left, packMatrix_add]
    exact packMatrix_congr fun x _ y _ => by ring
  have hz1 : 2 * s.mismatch + (K + 1024) * packMatrix n (fun _ _ => 1) + s.degRow -
      (s.degCol + packStride 16 α n * packStride (16 * n) (fun _ => 1) n +
        packStride 16 (fun _ => 1) n * packStride (16 * n) β n) =
      packMatrix n fun x y => 2 * mismatch A B L x y + (K + 1024) + freeDegree A n L x -
        (freeDegreeCol B n L y + α x + β y) := by
    rw [hbase, hab, hbb, hs.degRow, hs.degCol, packMatrix_add, packMatrix_add, packMatrix_add,
      packMatrix_sub]
    intro x _ y _
    have := hdc y; have := hα x; have := hβ y
    omega
  have hz2 : 2 * s.mismatch + (K + 1024) * packMatrix n (fun _ _ => 1) + s.degCol -
      (s.degRow + packStride 16 α n * packStride (16 * n) (fun _ => 1) n +
        packStride 16 (fun _ => 1) n * packStride (16 * n) β n) =
      packMatrix n fun x y => 2 * mismatch A B L x y + (K + 1024) + freeDegreeCol B n L y -
        (freeDegree A n L x + α x + β y) := by
    rw [hbase, hab, hbb, hs.degRow, hs.degCol, packMatrix_add, packMatrix_add, packMatrix_add,
      packMatrix_sub]
    intro x _ y _
    have := hdr x; have := hα x; have := hβ y
    omega
  have hbound : ∀ x < n, ∀ y < n, 2 * mismatch A B L x y + (K + 1024) + freeDegree A n L x -
      (freeDegreeCol B n L y + α x + β y) < 2 ^ 16 := by
    intro x _ y _
    have := hm x y; have := hdr x
    omega
  have hbound2 : ∀ x < n, ∀ y < n, 2 * mismatch A B L x y + (K + 1024) + freeDegreeCol B n L y -
      (freeDegree A n L x + α x + β y) < 2 ^ 16 := by
    intro x _ y _
    have := hm x y; have := hdc y
    omega
  have hor := packMatrix_bitwise n _ _ Nat.testBit_or rfl _ _ hbound hbound2
    fun x hx y hy => Nat.or_lt_two_pow (hbound x hx y hy) (hbound2 x hx y hy)
  have hind : ∀ x < n, ∀ y < n, (if x ∈ L.map Prod.fst then 0 else 1 : ℕ) < 2 ^ 16 :=
    fun x _ y _ => by split_ifs <;> norm_num
  have hind2 : ∀ x < n, ∀ y < n, (if y ∈ L.map Prod.snd then 0 else 1 : ℕ) < 2 ^ 16 :=
    fun x _ y _ => by split_ifs <;> norm_num
  have hand := packMatrix_bitwise n _ _ Nat.testBit_and rfl _ _ hind hind2
    fun x _ y hy => Nat.and_lt_two_pow _ (hind2 x ‹_› y hy)
  simp only [State.feasible, Instance.ofGraphs, hz1, hz2, hor, hs.rowInd, hs.colInd, hand,
    beq_iff_eq] at h
  have hg : (packMatrix n fun x y => (if x ∈ L.map Prod.fst then 0 else 1) &&&
      (if y ∈ L.map Prod.snd then 0 else 1)) <<< 10 =
      packMatrix n fun x y => 2 ^ 10 * ((if x ∈ L.map Prod.fst then 0 else 1) &&&
        (if y ∈ L.map Prod.snd then 0 else 1)) := by
    rw [Nat.shiftLeft_eq, mul_comm, packMatrix_mul_left]
  rw [hg] at h
  have hp := testBit_of_and_eq h (p := 16 * (x + n * y) + 10) (by
    rw [testBit_packMatrix _ hx hy (by norm_num)]
    · simp only [hxL, hyL, ↓reduceIte]
      decide
    · intro x' _ y' _
      split_ifs <;> decide)
  have h1024 : (2 : ℕ) ^ 10 = 1024 := by norm_num
  rw [testBit_packMatrix _ hx hy (by norm_num), Nat.testBit_or] at hp
  · rcases Bool.or_eq_true_iff.1 hp with hp | hp
    · have := Nat.ge_two_pow_of_testBit hp
      rw [h1024] at this
      unfold entryCost Nat.dist
      omega
    · have := Nat.ge_two_pow_of_testBit hp
      rw [h1024] at this
      unfold entryCost Nat.dist
      omega
  · intro x' hx' y' hy'
    exact Nat.or_lt_two_pow (hbound x' hx' y' hy') (hbound2 x' hx' y' hy')

end B0102.BranchAndBound
