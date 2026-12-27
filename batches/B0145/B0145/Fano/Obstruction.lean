module

public import B0145.Fano.Graph
public import B0145.Fano.Duality
public import B0145.Statements.Main

@[expose] public section

namespace B0145.Fano

open B0017.Statements B0017.Z4Cube Finset
open Statements (Bits4)

noncomputable section

def dot (n u : V) : Fin 2 := n.1 * u.1 + n.2.1 * u.2.1 + n.2.2 * u.2.2

def ev (b : Bits4) (u : V) (c : Fin 2) : Fin 2 :=
  b.1 * u.1 + b.2.1 * u.2.1 + b.2.2.1 * u.2.2 + b.2.2.2 * c

def extend (p q r : Bits4) : Label → Bits4 := ![p, q, p + q, r, p + r, q + r, p + q + r]

def standard (x : Label) : Bits4 := ((normal x).1, (normal x).2.1, (normal x).2.2, 0)

def basisA (x : Label) : V := vec (![2, 1, 3, 1, 2, 1, 3] x)

def basisB (x : Label) : V := vec (![4, 4, 4, 2, 5, 6, 5] x)

theorem mem_line_six : ∀ x : Label, x ∈ line 6 ↔ x = 2 ∨ x = 4 ∨ x = 5 := by decide +kernel

def KernelCondition (p q r : Bits4) : Prop :=
  ∀ x : Label, ∀ m : V, ortho x m → ev (extend p q r x) m (phi x m) = 0

instance (p q r : Bits4) : Decidable (KernelCondition p q r) := by
  unfold KernelCondition
  infer_instance

def DeltaCondition (p q r : Bits4) : Prop :=
  ∀ x : Label, x ≠ 2 → x ≠ 4 → x ≠ 5 → ev (extend p q r x) 0 1 = 0

instance (p q r : Bits4) : Decidable (DeltaCondition p q r) := by
  unfold DeltaCondition
  infer_instance

def TrivialOrStandard (p q r : Bits4) : Prop :=
  (∀ x, extend p q r x = 0) ∨ (∀ x, extend p q r x = standard x)

instance (p q r : Bits4) : Decidable (TrivialOrStandard p q r) := by
  unfold TrivialOrStandard
  infer_instance

theorem extend_cases : ∀ p q r : Bits4, KernelCondition p q r → DeltaCondition p q r →
    TrivialOrStandard p q r := by
  decide +kernel

theorem ev_zero : ∀ u c, ev 0 u c = 0 := by decide

theorem ev_standard : ∀ x u c, ev (standard x) u c = dot (normal x) u := by decide

theorem outside_sum : ∀ x y : Label, x ≠ y → point x y ≠ 6 → ∀ u : V, ∃ m c m' c',
    ortho x m ∧ ((x = 2 ∨ x = 4 ∨ x = 5) → c = phi x m) ∧ ortho y m' ∧
      ((y = 2 ∨ y = 4 ∨ y = 5) → c' = phi y m') ∧ m + m' = u ∧ c + c' = 0 := by
  decide +kernel

theorem same_point : ∀ i j k : Label, i ≠ j → k ≠ i → k ≠ j → k ∈ line (point i j) →
    point i k = point i j ∧ point j k = point i j := by
  decide +kernel

theorem exists_dot_one : ∀ x : Label, ∃ u, dot (normal x) u = 1 := by decide

theorem vec_decomp : ∀ u : V, u = (u.1, 0, 0) + (0, u.2.1, 0) + (0, 0, u.2.2) + 0 := by decide

theorem bit_decomp : ∀ c : Fin 2, c = 0 + 0 + 0 + c := by decide

variable {E : Type} [AddCommGroup E]

def target (x : Label) : Digits E :=
  digitVec (carry (basisA x) (basisB x)) (phi x (basisA x) * phi x (basisB x))

def bitsOf (f : Digits E →+ Fin 2) : Bits4 :=
  (f (digitVec (1, 0, 0) 0), f (digitVec (0, 1, 0) 0), f (digitVec (0, 0, 1) 0), f (digitVec 0 1))

theorem digitVec_decomp (u : V) (c : Fin 2) : (digitVec u c : Digits E) =
    digitVec (u.1, 0, 0) 0 + digitVec (0, u.2.1, 0) 0 + digitVec (0, 0, u.2.2) 0 +
      digitVec 0 c := by
  conv_lhs => rw [vec_decomp u, bit_decomp c]
  rw [digitVec_add, digitVec_add, digitVec_add]

theorem eval_bit (f : Digits E →+ Fin 2) (g : Fin 2 → Digits E) (g0 : g 0 = 0) (a : Fin 2) :
    f (g a) = a * f (g 1) := by
  rcases bit_cases a with rfl | rfl
  · rw [g0, map_zero, zero_mul]
  · rw [one_mul]

theorem bit_comm : ∀ a b c d u v w e : Fin 2,
    u * a + v * b + w * c + e * d = a * u + b * v + c * w + d * e := by
  decide

theorem eval_bits (f : Digits E →+ Fin 2) (u : V) (c : Fin 2) :
    f (digitVec u c) = ev (bitsOf f) u c := by
  rw [digitVec_decomp, map_add, map_add, map_add,
    eval_bit f (fun a => digitVec (a, 0, 0) 0) rfl u.1,
    eval_bit f (fun a => digitVec (0, a, 0) 0) rfl u.2.1,
    eval_bit f (fun a => digitVec (0, 0, a) 0) rfl u.2.2,
    eval_bit f (fun a => digitVec 0 a) rfl c]
  rw [ev, bitsOf]
  exact bit_comm _ _ _ _ _ _ _ _

theorem bitsOf_add (f g h : Digits E →+ Fin 2) (e : ∀ m, f m = g m + h m) :
    bitsOf f = bitsOf g + bitsOf h := by
  simp only [bitsOf, e, Prod.mk_add_mk]

theorem line_relations (l : Label → (Digits E →+ Fin 2)) (h : ∀ a m, ∑ x ∈ line a, l x m = 0)
    (m : Digits E) :
    l 2 m = l 0 m + l 1 m ∧ l 4 m = l 0 m + l 3 m ∧ l 5 m = l 1 m + l 3 m ∧
      l 6 m = l 2 m + l 3 m := by
  have e3 : line 3 = {0, 1, 2} := by decide +kernel
  have e1 : line 1 = {0, 3, 4} := by decide +kernel
  have e0 : line 0 = {1, 3, 5} := by decide +kernel
  have e2 : line 2 = {2, 3, 6} := by decide +kernel
  have h3 := h 3 m
  have h1 := h 1 m
  have h0 := h 0 m
  have h2 := h 2 m
  rw [e3, sum_insert (by decide), sum_insert (by decide), sum_singleton] at h3
  rw [e1, sum_insert (by decide), sum_insert (by decide), sum_singleton] at h1
  rw [e0, sum_insert (by decide), sum_insert (by decide), sum_singleton] at h0
  rw [e2, sum_insert (by decide), sum_insert (by decide), sum_singleton] at h2
  have key : ∀ a b c : Fin 2, a + (b + c) = 0 → c = a + b := by decide
  exact ⟨key _ _ _ h3, key _ _ _ h1, key _ _ _ h0, key _ _ _ h2⟩

variable (exp : ∀ t : E, t + t = 0) {H : Label → AddSubgroup (Ambient E)} (dc : DigitCondition H)

include dc in
theorem standard_of_obstruction (l : Label → (Digits E →+ Fin 2))
    (vanish : ∀ x, ∀ m ∈ U exp H x, l x m = 0) (lines : ∀ a m, ∑ x ∈ line a, l x m = 0)
    (total : ∑ x, l x (target x) ≠ 0) :
    ∀ x u c, l x (digitVec u c) = dot (normal x) u := by
  have rel := line_relations l lines
  have b2 := bitsOf_add (l 2) (l 0) (l 1) fun m => (rel m).1
  have b4 := bitsOf_add (l 4) (l 0) (l 3) fun m => (rel m).2.1
  have b5 := bitsOf_add (l 5) (l 1) (l 3) fun m => (rel m).2.2.1
  have b6 := bitsOf_add (l 6) (l 2) (l 3) fun m => (rel m).2.2.2
  rw [b2] at b6
  have hb : ∀ x, bitsOf (l x) = extend (bitsOf (l 0)) (bitsOf (l 1)) (bitsOf (l 3)) x := by
    intro x
    fin_cases x
    exacts [rfl, rfl, b2, rfl, b4, b5, b6]
  have c1 : ∀ x m, ortho x m →
      ev (extend (bitsOf (l 0)) (bitsOf (l 1)) (bitsOf (l 3)) x) m (phi x m) = 0 := by
    intro x m hm
    rw [← hb x, ← eval_bits]
    exact vanish x _ (plane_mem exp dc hm)
  have c2 : ∀ x : Label, x ≠ 2 → x ≠ 4 → x ≠ 5 →
      ev (extend (bitsOf (l 0)) (bitsOf (l 1)) (bitsOf (l 3)) x) 0 1 = 0 := by
    intro x h2 h4 h5
    have hx : x ∉ line 6 := by
      rw [mem_line_six]
      rintro (h | h | h)
      exacts [h2 h, h4 h, h5 h]
    rw [← hb x, ← eval_bits]
    exact vanish x _ (delta_mem exp dc hx)
  rcases extend_cases _ _ _ c1 c2 with h0 | hs
  · exfalso
    apply total
    apply Finset.sum_eq_zero
    intro x _
    rw [target, eval_bits, hb x, h0 x]
    exact ev_zero _ _
  · intro x u c
    rw [eval_bits, hb x, hs x]
    exact ev_standard x u c

include dc in
theorem not_obstructed {i j k : Label} (ik : i ≠ k) (jk : j ≠ k) (ij : i ≠ j)
    (hk : k ∈ line (point i j)) (out : point i j ≠ 6) (l : Label → (Digits E →+ Fin 2))
    (std : ∀ x u c, l x (digitVec u c) = dot (normal x) u) (μ ν : Digits E →+ Fin 2)
    (sum : ∀ κ, μ κ + ν κ = l k κ) (μi : ∀ m ∈ U exp H i, μ m = 0)
    (μk : ∀ m ∈ U exp H k, μ m = 0) (νj : ∀ m ∈ U exp H j, ν m = 0)
    (νk : ∀ m ∈ U exp H k, ν m = 0) : False := by
  obtain ⟨pik, pjk⟩ := same_point i j k ij (Ne.symm ik) (Ne.symm jk) hk
  obtain ⟨u, hu⟩ := exists_dot_one k
  have conv : ∀ {x : Label} {c : Fin 2} {m : V}, ((x = 2 ∨ x = 4 ∨ x = 5) → c = phi x m) →
      x ∈ line 6 → c = phi x m := fun h hx => h ((mem_line_six _).mp hx)
  obtain ⟨m, c, m', c', h1, h2, h3, h4, h5, h6⟩ := outside_sum i k ik (pik ▸ out) u
  obtain ⟨n, d, n', d', g1, g2, g3, g4, g5, g6⟩ := outside_sum j k jk (pjk ▸ out) u
  have e1 : (digitVec u 0 : Digits E) = digitVec m c + digitVec m' c' := by
    rw [← digitVec_add, h5, h6]
  have e2 : (digitVec u 0 : Digits E) = digitVec n d + digitVec n' d' := by
    rw [← digitVec_add, g5, g6]
  have hμ : μ (digitVec u 0) = 0 := by
    rw [e1, map_add, μi _ (min_mem exp dc h1 (conv h2)), μk _ (min_mem exp dc h3 (conv h4)),
      add_zero]
  have hν : ν (digitVec u 0) = 0 := by
    rw [e2, map_add, νj _ (min_mem exp dc g1 (conv g2)), νk _ (min_mem exp dc g3 (conv g4)),
      add_zero]
  have hs := sum (digitVec u 0)
  rw [hμ, hν, add_zero, std, hu] at hs
  exact absurd hs (by decide)

end

end B0145.Fano
