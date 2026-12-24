module

public import B0102.BranchAndBound.Checker
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace B0102.BranchAndBound

theorem packStride_succ (s : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    packStride s f (k + 1) = packStride s f k + f k * 2 ^ (s * k) := by
  rw [packStride, Nat.shiftLeft_eq]

theorem packStride_congr {s k : ℕ} {f g : ℕ → ℕ} (h : ∀ i < k, f i = g i) :
    packStride s f k = packStride s g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [packStride_succ, packStride_succ, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem packStride_add (s : ℕ) (f g : ℕ → ℕ) (k : ℕ) :
    packStride s (fun i => f i + g i) k = packStride s f k + packStride s g k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [packStride_succ, packStride_succ, packStride_succ, ih]; ring

theorem packStride_mul_left (s c : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    packStride s (fun i => c * f i) k = c * packStride s f k := by
  induction k with
  | zero => simp [packStride]
  | succ k ih => rw [packStride_succ, packStride_succ, ih]; ring

theorem packStride_zero (s k : ℕ) : packStride s (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [packStride_succ, ih]; simp

theorem packStride_sub (s : ℕ) (f g : ℕ → ℕ) (k : ℕ) (h : ∀ i < k, g i ≤ f i) :
    packStride s (fun i => f i - g i) k = packStride s f k - packStride s g k := by
  have e : packStride s f k = packStride s (fun i => f i - g i) k + packStride s g k := by
    rw [← packStride_add]
    exact packStride_congr fun i hi => by have := h i hi; omega
  omega

theorem packStride_lt (s : ℕ) (f : ℕ → ℕ) (k : ℕ) (h : ∀ i < k, f i < 2 ^ s) :
    packStride s f k < 2 ^ (s * k) := by
  induction k with
  | zero => simp [packStride]
  | succ k ih =>
    rw [packStride_succ]
    have h1 := ih fun i hi => h i (by omega)
    have h2 : f k + 1 ≤ 2 ^ s := h k (by omega)
    calc packStride s f k + f k * 2 ^ (s * k) < 2 ^ (s * k) + f k * 2 ^ (s * k) := by omega
      _ = (f k + 1) * 2 ^ (s * k) := by ring
      _ ≤ 2 ^ s * 2 ^ (s * k) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (s * (k + 1)) := by ring

theorem packStride_append (s : ℕ) (f : ℕ → ℕ) (a b : ℕ) :
    packStride s f (a + b) =
      packStride s f a + 2 ^ (s * a) * packStride s (fun j => f (a + j)) b := by
  induction b with
  | zero => simp [packStride]
  | succ b ih =>
    rw [← Nat.add_assoc, packStride_succ, ih, packStride_succ]
    ring

theorem packStride_div (s : ℕ) (f : ℕ → ℕ) (k i : ℕ) (hi : i ≤ k) (h : ∀ j < k, f j < 2 ^ s) :
    packStride s f k / 2 ^ (s * i) = packStride s (fun j => f (i + j)) (k - i) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [packStride_append, Nat.add_sub_cancel_left, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (packStride_lt s f i fun j hj => h j (by omega)), Nat.zero_add]

theorem packStride_field (s : ℕ) (f : ℕ → ℕ) (k i : ℕ) (hi : i < k) (h : ∀ j < k, f j < 2 ^ s) :
    packStride s f k / 2 ^ (s * i) % 2 ^ s = f i := by
  rw [packStride_div s f k i hi.le h]
  obtain ⟨r, hr⟩ : ∃ r, k - i = r + 1 := ⟨k - i - 1, by omega⟩
  rw [hr, Nat.add_comm r 1, packStride_append, Nat.mul_one, Nat.add_mul_mod_self_left,
    packStride_succ]
  simp only [packStride, Nat.zero_add, Nat.mul_zero, pow_zero, Nat.mul_one, Nat.add_zero]
  exact Nat.mod_eq_of_lt (h i hi)

theorem testBit_packStride (s : ℕ) (f : ℕ → ℕ) (k i j : ℕ) (hi : i < k) (hj : j < s)
    (h : ∀ j < k, f j < 2 ^ s) : (packStride s f k).testBit (s * i + j) = (f i).testBit j := by
  rw [← Nat.testBit_shiftRight, ← packStride_field s f k i hi h, Nat.testBit_mod_two_pow,
    Nat.shiftRight_eq_div_pow]
  simp [hj]

theorem testBit_packStride_of_le (s : ℕ) (f : ℕ → ℕ) (k p : ℕ) (hp : s * k ≤ p)
    (h : ∀ j < k, f j < 2 ^ s) : (packStride s f k).testBit p = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (packStride_lt s f k h)
    (Nat.pow_le_pow_right (by norm_num) hp))

theorem packStride_bitwise (s : ℕ) (hs : 0 < s) (op : ℕ → ℕ → ℕ) (bop : Bool → Bool → Bool)
    (hop : ∀ x y i, (op x y).testBit i = bop (x.testBit i) (y.testBit i))
    (hff : bop false false = false)
    (f g : ℕ → ℕ) (k : ℕ) (hf : ∀ i < k, f i < 2 ^ s) (hg : ∀ i < k, g i < 2 ^ s)
    (hfg : ∀ i < k, op (f i) (g i) < 2 ^ s) :
    packStride s (fun i => op (f i) (g i)) k = op (packStride s f k) (packStride s g k) := by
  apply Nat.eq_of_testBit_eq
  intro p
  have hp : p = s * (p / s) + p % s := (Nat.div_add_mod p s).symm
  have hj : p % s < s := Nat.mod_lt p hs
  rw [hop]
  by_cases hi : p / s < k
  · rw [hp, testBit_packStride s _ k _ _ hi hj hfg, testBit_packStride s _ k _ _ hi hj hf,
      testBit_packStride s _ k _ _ hi hj hg, hop]
  · have hle : s * k ≤ p := by
      have : s * k ≤ s * (p / s) := Nat.mul_le_mul_left s (by omega)
      omega
    rw [testBit_packStride_of_le s _ k p hle hfg, testBit_packStride_of_le s _ k p hle hf,
      testBit_packStride_of_le s _ k p hle hg, hff]

theorem packStride_xor (s : ℕ) (hs : 0 < s) (f g : ℕ → ℕ) (k : ℕ) (hf : ∀ i < k, f i < 2 ^ s)
    (hg : ∀ i < k, g i < 2 ^ s) :
    packStride s (fun i => f i ^^^ g i) k = packStride s f k ^^^ packStride s g k :=
  packStride_bitwise s hs _ _ Nat.testBit_xor rfl f g k hf hg
    fun i hi => Nat.xor_lt_two_pow (hf i hi) (hg i hi)

theorem packStride_or (s : ℕ) (hs : 0 < s) (f g : ℕ → ℕ) (k : ℕ) (hf : ∀ i < k, f i < 2 ^ s)
    (hg : ∀ i < k, g i < 2 ^ s) :
    packStride s (fun i => f i ||| g i) k = packStride s f k ||| packStride s g k :=
  packStride_bitwise s hs _ _ Nat.testBit_or rfl f g k hf hg
    fun i hi => Nat.or_lt_two_pow (hf i hi) (hg i hi)

theorem packStride_and (s : ℕ) (hs : 0 < s) (f g : ℕ → ℕ) (k : ℕ) (hf : ∀ i < k, f i < 2 ^ s)
    (hg : ∀ i < k, g i < 2 ^ s) :
    packStride s (fun i => f i &&& g i) k = packStride s f k &&& packStride s g k :=
  packStride_bitwise s hs _ _ Nat.testBit_and rfl f g k hf hg
    fun i hi => Nat.and_lt_two_pow _ (hg i hi)

theorem mod_of_index {n x y : ℕ} (hx : x < n) : (x + n * y) % n = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem div_of_index {n x y : ℕ} (hx : x < n) : (x + n * y) / n = y := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem index_lt {n x y : ℕ} (hx : x < n) (hy : y < n) : x + n * y < n * n := by
  have : n * y + n ≤ n * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n hy
  omega

theorem packMatrix_mul (n : ℕ) (f g : ℕ → ℕ) :
    packStride 16 f n * packStride (16 * n) g n = packMatrix n fun x y => f x * g y := by
  unfold packMatrix
  suffices h : ∀ m, packStride 16 f n * packStride (16 * n) g m =
      packStride 16 (fun i => f (i % n) * g (i / n)) (n * m) from h n
  intro m
  induction m with
  | zero => simp [packStride]
  | succ m ih =>
    rw [packStride_succ, mul_add, ih, mul_add_one, packStride_append]
    congr 1
    have e : packStride 16 (fun j => f ((n * m + j) % n) * g ((n * m + j) / n)) n =
        g m * packStride 16 f n := by
      rw [← packStride_mul_left]
      refine packStride_congr fun j hj => ?_
      rw [Nat.add_comm (n * m) j, mod_of_index hj, div_of_index hj, mul_comm]
    rw [e]
    ring

theorem packMatrix_congr {n : ℕ} {F G : ℕ → ℕ → ℕ} (h : ∀ x < n, ∀ y < n, F x y = G x y) :
    packMatrix n F = packMatrix n G := by
  unfold packMatrix
  refine packStride_congr fun i hi => h _ (Nat.mod_lt _ ?_) _ ?_
  · rcases Nat.eq_zero_or_pos n with rfl | h0
    · simp at hi
    · exact h0
  · exact Nat.div_lt_of_lt_mul hi

theorem field_packMatrix {n : ℕ} {F : ℕ → ℕ → ℕ} (hF : ∀ x < n, ∀ y < n, F x y < 2 ^ 16)
    {x y : ℕ} (hx : x < n) (hy : y < n) : field (packMatrix n F) (x + n * y) = F x y := by
  unfold field packMatrix
  rw [Nat.shiftRight_eq_div_pow, show (65536 : ℕ) = 2 ^ 16 by norm_num,
    packStride_field 16 _ _ _ (index_lt hx hy), mod_of_index hx, div_of_index hx]
  intro j hj
  have hn : 0 < n := by omega
  exact hF _ (Nat.mod_lt _ hn) _ (Nat.div_lt_of_lt_mul hj)

theorem field_packStride (f : ℕ → ℕ) {k i : ℕ} (hi : i < k) (h : ∀ j < k, f j < 2 ^ 16) :
    field (packStride 16 f k) i = f i := by
  unfold field
  rw [Nat.shiftRight_eq_div_pow, show (65536 : ℕ) = 2 ^ 16 by norm_num,
    packStride_field 16 _ _ _ hi h]

end B0102.BranchAndBound
