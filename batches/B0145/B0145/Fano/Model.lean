module

public import B0145.Fano.Split
public import B0017.ModelCount

@[expose] public section

namespace B0145.Fano

open B0017.Statements B0017.Z4Cube Finset

noncomputable section

def pairBit (a b c : Bool) (x y : Label) : Bool :=
  (decide (x = 2 ∧ y = 4 ∨ x = 4 ∧ y = 2) && a) || (decide (x = 2 ∧ y = 5 ∨ x = 5 ∧ y = 2) && b) ||
    (decide (x = 4 ∧ y = 5 ∨ x = 5 ∧ y = 4) && c)

def coefBit (a b c : Bool) (x m : Label) : Bool :=
  (decide (x = 2 ∧ m = 5) && a) || (decide (x = 2 ∧ m = 4) && b) || (decide (x = 4 ∧ m = 2) && c)

theorem coefBit_pair : ∀ a b c : Bool, ∀ x y z : Label, x ∈ line 6 → y ∈ line 6 → z ∈ line 6 →
    x ≠ y → z ≠ x → z ≠ y → (coefBit a b c x z ≠ coefBit a b c y z ↔ pairBit a b c x y = true) := by
  decide +kernel

theorem coefBit_outside : ∀ a b c : Bool, ∀ x m : Label, m ∉ line 6 →
    coefBit a b c x m = false := by
  decide +kernel

theorem point_in_line : ∀ x y : Label, x ∈ line 6 → y ∈ line 6 → x ≠ y → point x y = 6 := by
  decide +kernel

theorem third_in_line : ∀ x y : Label, x ∈ line 6 → y ∈ line 6 → x ≠ y →
    ∃ z, z ∈ line 6 ∧ z ≠ x ∧ z ≠ y := by
  decide +kernel

variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
theorem eval_comm (u y : Triple K) : eval u y = eval y u := by
  simp only [eval, mul_comm]

omit [Fintype K] in
theorem eval_sum (f : Label → Triple K) (y : Triple K) :
    eval (∑ m, f m) y = ∑ m, eval (f m) y := by
  rw [eval_comm]
  change forms y (∑ m, f m) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => eval_comm y (f m)

omit [Fintype K] in
theorem eval_ite (c : Bool) (u y : Triple K) :
    eval (if c = true then u else 0) y = if c = true then eval u y else 0 := by
  cases c
  · change eval 0 y = 0
    simp only [eval, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]
  · rfl

omit [Fintype K] in
theorem ite_sub_ite (c d : Bool) (e : K) :
    (if c = true then e else 0) - (if d = true then e else 0) = 0 ↔ (c ≠ d → e = 0) := by
  cases c <;> cases d <;> simp

def shift (a b c : Bool) (v : Label → Triple K) (x : Label) : Triple K :=
  ∑ m, if coefBit a b c x m = true then v m else 0

def lifted (a b c : Bool) (v : Label → Triple K) (x : Label) : AddSubgroup (Triple K × K) where
  carrier := {p | eval (v x) p.1 = 0 ∧ (x ∈ line 6 → p.2 = eval (shift a b c v x) p.1)}
  zero_mem' := ⟨(forms (v x)).map_zero, fun _ => ((forms (shift a b c v x)).map_zero).symm⟩
  add_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    refine ⟨?_, fun hx => ?_⟩
    · change forms (v x) (p.1 + q.1) = 0
      rw [map_add]
      change eval (v x) p.1 + eval (v x) q.1 = 0
      rw [hp, hq, add_zero]
    · change p.2 + q.2 = forms (shift a b c v x) (p.1 + q.1)
      rw [map_add]
      exact congrArg₂ (· + ·) (hp' hx) (hq' hx)
  neg_mem' := by
    rintro p ⟨hp, hp'⟩
    refine ⟨?_, fun hx => ?_⟩
    · change forms (v x) (-p.1) = 0
      rw [map_neg]
      change -eval (v x) p.1 = 0
      rw [hp, neg_zero]
    · change -p.2 = forms (shift a b c v x) (-p.1)
      rw [map_neg]
      exact congrArg Neg.neg (hp' hx)

variable {a b c : Bool} {v : Label → Triple K}

omit [Fintype K] in
theorem shift_difference {x y z : Label} (hx : x ∈ line 6) (hy : y ∈ line 6) (hz : z ∈ line 6)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) {w : Triple K} (ex : eval (v x) w = 0)
    (ey : eval (v y) w = 0) :
    eval (shift a b c v x) w = eval (shift a b c v y) w ↔
      (pairBit a b c x y = true → eval (v z) w = 0) := by
  rw [← sub_eq_zero (a := eval (shift a b c v x) w), shift, shift, eval_sum, eval_sum,
    ← Finset.sum_sub_distrib]
  simp only [eval_ite]
  rw [Finset.sum_eq_single z, ite_sub_ite, ← coefBit_pair a b c x y z hx hy hz xy zx zy]
  · intro m _ mz
    by_cases hm : m ∈ line 6
    · have eq := third xy (Ne.symm zx) (Ne.symm zy) hx hy hz
      rw [eq, mem_insert, mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · rw [ex]
        simp
      · rw [ey]
        simp
      · exact absurd rfl mz
    · rw [coefBit_outside a b c x m hm, coefBit_outside a b c y m hm]
      simp
  · intro h
    exact absurd (mem_univ z) h

omit [Fintype K] in
theorem mem_lifted_meet (s : Finset Label) (p : Triple K × K) :
    p ∈ s.inf (lifted a b c v) ↔ p.1 ∈ s.inf (zeros v) ∧
      ∀ x ∈ s, x ∈ line 6 → p.2 = eval (shift a b c v x) p.1 := by
  rw [mem_meet, mem_meet]
  constructor
  · intro h
    exact ⟨fun x hx => (mem_zeros v x p.1).mpr (h x hx).1, fun x hx => (h x hx).2⟩
  · rintro ⟨h1, h2⟩ x hx
    exact ⟨(mem_zeros v x p.1).mp (h1 x hx), h2 x hx⟩

omit [Fintype K] in
theorem card_outer (s : Finset Label) (out : ∀ x ∈ s, x ∉ line 6) :
    Nat.card ↥(s.inf (lifted a b c v)) = Nat.card ↥(s.inf (zeros v)) * Nat.card K := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun p => (⟨p.1.1, ((mem_lifted_meet s p.1).mp p.2).1⟩, p.1.2)
      invFun := fun q => ⟨(q.1.1, q.2), (mem_lifted_meet s _).mpr
        ⟨q.1.2, fun x hx hl => absurd hl (out x hx)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [Fintype K] in
theorem card_inner (s : Finset Label) {x : Label} (hx : x ∈ s) (hl : x ∈ line 6) :
    Nat.card ↥(s.inf (lifted a b c v)) = Nat.card {w : Triple K // w ∈ s.inf (zeros v) ∧
      ∀ x' ∈ s, x' ∈ line 6 → eval (shift a b c v x') w = eval (shift a b c v x) w} := by
  apply Nat.card_congr
  exact
    { toFun := fun p => ⟨p.1.1, ((mem_lifted_meet s p.1).mp p.2).1, fun x' hx' hl' => by
        have h := ((mem_lifted_meet s p.1).mp p.2).2
        rw [← h x' hx' hl', ← h x hx hl]⟩
      invFun := fun q => ⟨(q.1, eval (shift a b c v x) q.1), (mem_lifted_meet s _).mpr
        ⟨q.2.1, fun x' hx' hl' => (q.2.2 x' hx' hl').symm⟩⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl
        (((mem_lifted_meet s p.1).mp p.2).2 x hx hl).symm)
      right_inv := fun _ => rfl }

omit [Fintype K] in
theorem eval_zero_right (u : Triple K) : eval u 0 = 0 := (forms u).map_zero

omit [Fintype K] in
theorem card_one_of_zero {s : Finset Label} {P : Triple K → Prop}
    (zero : ∀ w ∈ s.inf (zeros v), P w → w = 0) (h0 : P 0) :
    Nat.card {w : Triple K // w ∈ s.inf (zeros v) ∧ P w} = 1 :=
  Nat.card_eq_one_iff_unique.mpr ⟨⟨fun p q => Subtype.ext ((zero p.1 p.2.1 p.2.2).trans
    (zero q.1 q.2.1 q.2.2).symm)⟩, ⟨⟨0, (s.inf (zeros v)).zero_mem, h0⟩⟩⟩

omit [Fintype K] in
theorem card_subtype_true (s : Finset Label) {P : Triple K → Prop} (h : ∀ w, P w) :
    Nat.card {w : Triple K // w ∈ s.inf (zeros v) ∧ P w} = Nat.card ↥(s.inf (zeros v)) :=
  Nat.card_congr ⟨fun w => ⟨w.1, w.2.1⟩, fun w => ⟨w.1, w.2, h w.1⟩, fun _ => rfl, fun _ => rfl⟩

omit [Fintype K] in
theorem card_lifted_of_zero (s : Finset Label)
    (zero : ∀ w ∈ s.inf (zeros v), w = 0) :
    Nat.card ↥(s.inf (lifted a b c v)) = Nat.card K ^ outerBit s := by
  have one : Nat.card ↥(s.inf (zeros v)) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun p q => Subtype.ext ((zero p.1 p.2).trans
      (zero q.1 q.2).symm)⟩, ⟨⟨0, (s.inf (zeros v)).zero_mem⟩⟩⟩
  by_cases out : ∀ x ∈ s, x ∉ line 6
  · rw [card_outer s out, one, one_mul, outerBit, ite_eq_left out, pow_one]
  · push Not at out
    obtain ⟨x, hx, hl⟩ := out
    have hn : ¬ ∀ y ∈ s, y ∉ line 6 := fun h => h x hx hl
    rw [card_inner s hx hl, card_one_of_zero (fun w hw _ => zero w hw)
      (fun _ _ _ => by simp only [eval_zero_right]),
      outerBit, ite_eq_right hn, pow_zero]

omit [Fintype K] in
theorem card_inner_single (s : Finset Label) {x : Label} (hx : x ∈ s) (hl : x ∈ line 6)
    (single : ∀ x' ∈ s, x' ∈ line 6 → x' = x) :
    Nat.card ↥(s.inf (lifted a b c v)) = Nat.card ↥(s.inf (zeros v)) := by
  rw [card_inner s hx hl]
  exact card_subtype_true s fun w x' hx' lx' => by rw [single x' hx' lx']

variable {keep : Label → Bool} (ok : Model keep v) (k6 : keep 6 = false)

omit [Fintype K] in
include ok k6 in
theorem third_independent {x y z : Label} (hx : x ∈ line 6) (hy : y ∈ line 6) (xy : x ≠ y)
    (zx : z ≠ x) (zy : z ≠ y) : det (v x) (v y) (v z) ≠ 0 := by
  intro d
  rcases (ok x y xy z).mp d with h | h | ⟨-, h⟩
  · exact zx h
  · exact zy h
  · rw [point_in_line x y hx hy xy, k6] at h
    exact Bool.false_ne_true h

include ok k6 in
theorem card_pair (s : Finset Label) {x y : Label} (hx : x ∈ s) (hy : y ∈ s) (lx : x ∈ line 6)
    (ly : y ∈ line 6) (xy : x ≠ y) (only : ∀ k ∈ s, k = x ∨ k = y) :
    Nat.card ↥(s.inf (lifted a b c v)) = if pairBit a b c x y = true then 1 else Nat.card K := by
  obtain ⟨z, lz, zx, zy⟩ := third_in_line x y lx ly xy
  have meet : ∀ w, w ∈ s.inf (zeros v) ↔ eval (v x) w = 0 ∧ eval (v y) w = 0 := fun w => by
    rw [mem_meet]
    constructor
    · intro h
      exact ⟨(mem_zeros v x w).mp (h x hx), (mem_zeros v y w).mp (h y hy)⟩
    · rintro ⟨h1, h2⟩ k hk
      rcases only k hk with rfl | rfl
      · exact (mem_zeros v _ w).mpr h1
      · exact (mem_zeros v _ w).mpr h2
  have cond : ∀ w, w ∈ s.inf (zeros v) → ((∀ x' ∈ s, x' ∈ line 6 →
      eval (shift a b c v x') w = eval (shift a b c v x) w) ↔
        (pairBit a b c x y = true → eval (v z) w = 0)) := fun w hw => by
    obtain ⟨e1, e2⟩ := (meet w).mp hw
    rw [← shift_difference lx ly lz xy zx zy e1 e2]
    constructor
    · intro h
      exact (h y hy ly).symm
    · intro h x' hx' _
      rcases only x' hx' with rfl | rfl
      · rfl
      · exact h.symm
  rw [card_inner s hx lx]
  by_cases pb : pairBit a b c x y = true
  · rw [ite_eq_left pb]
    refine card_one_of_zero (fun w hw hP => ?_) fun _ _ _ => by
      simp only [eval_zero_right]
    obtain ⟨e1, e2⟩ := (meet w).mp hw
    exact collapse (third_independent ok k6 lx ly xy zx zy) e1 e2 (((cond w hw).mp hP) pb)
  · rw [ite_eq_right pb]
    have all : ∀ w, w ∈ s.inf (zeros v) ∧ (∀ x' ∈ s, x' ∈ line 6 →
        eval (shift a b c v x') w = eval (shift a b c v x) w) ↔ w ∈ s.inf (zeros v) :=
      fun w => ⟨fun h => h.1, fun h => ⟨h, (cond w h).mpr fun h' => absurd h' pb⟩⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight all)]
    have adm : ∀ k ∈ s, Admissible keep x y k := fun k hk => by
      rcases only k hk with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    have size := ok.size hx hy xy
    rw [ite_eq_left adm] at size
    exact size

end

end B0145.Fano
