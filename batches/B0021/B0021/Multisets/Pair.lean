module

public import B0021.Multisets.Identity
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0021

open Finset

structure TwoThirdsPair (n : ℕ) (p q : Multiset Graph) : Prop where
  merge : MergeEquivalent p q
  triangle_mem : triangle n 0 ∈ p
  triangle_mem' : triangle n 1 ∈ q
  common : ∀ t ∈ ({triangle n 2, triangle n 3, cherry n} : Multiset Graph), t ∈ p ∧ t ∈ q
  degreeSum_le : ∀ g ∈ p, degSumExcept 1 g ≤ 4 * n + 1
  degreeSum_le' : ∀ g ∈ q, degSumExcept 0 g ≤ 4 * n + 1
  degrees_le : ∀ g ∈ p + q, ∀ v : Fin 4, v ≠ 0 → degrees g v ≤ 2 * n
  blocks : combine p p ≤ combine q (combine q q)
  blocks' : combine q q ≤ combine p (combine p p)

theorem combine_comm (p q : Multiset Graph) : combine p q = combine q p := by
  unfold combine
  conv_rhs => rw [← Multiset.map_swap_product p q, Multiset.map_map]
  exact congrArg (fun f => (p ×ˢ q).map f) (funext fun z => add_comm _ _)

private theorem combine_add_left (p q r : Multiset Graph) :
    combine (p + q) r = combine p r + combine q r := by
  simp [combine, Multiset.add_product]

private theorem combine_add_right (p q r : Multiset Graph) :
    combine p (q + r) = combine p q + combine p r := by
  simp [combine, Multiset.product_add]

private theorem combine_le_combine {p q r s : Multiset Graph} (h : p ≤ r) (g : q ≤ s) :
    combine p q ≤ combine r s := by
  obtain ⟨x, rfl⟩ := exists_add_of_le h
  obtain ⟨y, rfl⟩ := exists_add_of_le g
  rw [combine_add_left, combine_add_right]
  exact (Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _)

private theorem combine_singleton (x y : Graph) : combine {x} {y} = {x + y} := by
  simp [combine, Multiset.product_singleton]

private theorem combine_zero_left (p : Multiset Graph) : combine {0} p = p := by
  rw [show ({0} : Multiset Graph) = 0 ::ₘ 0 from rfl]
  unfold combine
  rw [Multiset.cons_product]
  simp

private def quad (p : Multiset Graph) : Multiset Graph := p + p + p + p

private theorem quad_left (p q : Multiset Graph) : combine (quad p) q = quad (combine p q) := by
  simp only [quad, combine_add_left]

private theorem quad_right (p q : Multiset Graph) : combine p (quad q) = quad (combine p q) := by
  simp only [quad, combine_add_right]

private def multiples (x : Graph) : Multiset Graph := ({x + x} + quad {x}) + quad {0}

private theorem square_le {x : Graph} {q t : Multiset Graph} (hq : multiples x + t ≤ q) :
    ({(x + x) + (x + x)} + quad {x + x + x}) + quad t ≤ combine q q := by
  have hs := (Multiset.le_add_right (multiples x) t).trans hq
  have h₁ := combine_le_combine hs hq
  rw [combine_add_right] at h₁
  have hx : ({x + x} : Multiset Graph) ≤ multiples x :=
    (Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _)
  have h₂ := combine_le_combine hx (Multiset.le_add_right ({x + x} + quad {x}) (quad {0}))
  rw [combine_add_right, quad_right, combine_singleton, combine_singleton] at h₂
  have h₃ := combine_le_combine (show quad {0} ≤ multiples x from Multiset.le_add_left _ _)
    (le_refl t)
  rw [quad_left, combine_zero_left] at h₃
  exact (add_le_add h₂ h₃).trans h₁

private theorem combine_le_cube {x : Graph} {p q t : Multiset Graph}
    (hp : p ≤ {x + x + x} + (t + t)) (hq : multiples x + t ≤ q) :
    combine p p ≤ combine (combine q q) q := by
  let X : Multiset Graph := {x + x + x}
  have h₄ : combine p p ≤ combine X X + combine (quad X + quad t) t := by
    refine (combine_le_combine hp hp).trans (le_of_eq ?_)
    change combine (X + (t + t)) (X + (t + t)) = _
    simp only [quad, combine_add_left, combine_add_right, combine_comm t X]
    ac_rfl
  have hq₂ := square_le hq
  rw [add_assoc] at hq₂
  have h₅ := combine_le_combine hq₂ hq
  rw [combine_add_left] at h₅
  have h₆ : combine X X ≤ combine {(x + x) + (x + x)} (multiples x + t) := by
    have hx : ({x + x} : Multiset Graph) ≤ multiples x + t :=
      ((Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _)).trans
        (Multiset.le_add_right _ _)
    refine le_trans ?_ (combine_le_combine (le_refl _) hx)
    unfold X
    rw [combine_singleton, combine_singleton]
    exact le_of_eq (by congr 1; ac_rfl)
  exact h₄.trans
    ((add_le_add h₆ (combine_le_combine (le_refl _) (Multiset.le_add_left _ _))).trans h₅)

private theorem combine_le_of_multiples {p q t s : Multiset Graph} {x : Graph} (ht : p + s ≤ t)
    (hs : multiples x ≤ s) (g : Graph) :
    combine (((x + x + x) ::ₘ p) + (s + t)) (((x + x + x) ::ₘ p) + (s + t)) ≤
      combine ((g ::ₘ q) + (s + t)) (combine ((g ::ₘ q) + (s + t)) ((g ::ₘ q) + (s + t))) := by
  refine (combine_le_cube (t := t) (x := x) ?_ ?_).trans (le_of_eq (combine_comm _ _))
  · rw [← Multiset.singleton_add, add_assoc, ← add_assoc p]
    exact add_le_add le_rfl (add_le_add ht le_rfl)
  · exact (add_le_add hs (le_refl _)).trans (Multiset.le_add_left _ _)

private theorem degrees_le_iff (n : ℕ) (g : Graph) :
    (∀ v : Fin 4, v ≠ 0 → degrees g v ≤ 2 * n) ↔
      g 0 + g 3 + g 4 ≤ 2 * n ∧ g 1 + g 3 + g 5 ≤ 2 * n ∧ g 2 + g 4 + g 5 ≤ 2 * n := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [degrees] using h 1 (by decide)
    · simpa [degrees] using h 2 (by decide)
    · simpa [degrees] using h 3 (by decide)
  · rintro ⟨a, b, c⟩ v hv
    fin_cases v <;> simp [degrees] at hv ⊢ <;> omega

private def WithinBounds (n : ℕ) (g : Graph) : Prop :=
  degSumExcept 0 g ≤ 4 * n + 1 ∧ degSumExcept 1 g ≤ 4 * n + 1 ∧
    ∀ v : Fin 4, v ≠ 0 → degrees g v ≤ 2 * n

private theorem withinBounds_iff (n : ℕ) (g : Graph) : WithinBounds n g ↔
    g 0 + g 1 + g 2 + 2 * g 3 + 2 * g 4 + 2 * g 5 ≤ 4 * n + 1 ∧
      g 0 + 2 * g 1 + 2 * g 2 + g 3 + g 4 + 2 * g 5 ≤ 4 * n + 1 ∧
        g 0 + g 3 + g 4 ≤ 2 * n ∧ g 1 + g 3 + g 5 ≤ 2 * n ∧ g 2 + g 4 + g 5 ≤ 2 * n := by
  rw [WithinBounds, degSumExcept_zero_eq, degSumExcept_one_eq, degrees_le_iff]

private theorem withinBounds_add {n : ℕ} {p q : Multiset Graph} (hp : ∀ g ∈ p, WithinBounds n g)
    (hq : ∀ g ∈ q, WithinBounds n g) : ∀ g ∈ p + q, WithinBounds n g := fun g hg =>
  (Multiset.mem_add.mp hg).elim (hp g) (hq g)

private theorem withinBounds_multiples {n : ℕ} {x : Graph} (h₂ : WithinBounds n (x + x))
    (h₁ : WithinBounds n x) (h₀ : WithinBounds n 0) : ∀ g ∈ multiples x, WithinBounds n g := by
  intro g hg
  have cases : g = x + x ∨ g = x ∨ g = 0 := by
    simp only [multiples, quad, Multiset.mem_add, Multiset.mem_singleton] at hg
    tauto
  rcases cases with rfl | rfl | rfl <;> assumption

private theorem withinBounds_fixed (n : ℕ) :
    ∀ g ∈ ({triangle n 2, triangle n 3, cherry n} : Multiset Graph), WithinBounds n g := by
  intro g hg
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl <;> simp [withinBounds_iff, triangle, cherry] <;> omega

theorem exists_twoThirdsPair (j : ℕ) (hj : 0 < j) : ∃ p q, TwoThirdsPair (3 * j) p q := by
  obtain ⟨p, q, h, c⟩ := exists_balanced_multisets (3 * j) (by omega)
  let s := multiples (triangle j 0) + multiples (triangle j 1)
  let t := p + q + s +
    ({triangle (3 * j) 2, triangle (3 * j) 3, cherry (3 * j)} : Multiset Graph)
  have a : triangle (3 * j) 0 = triangle j 0 + triangle j 0 + triangle j 0 := by
    funext e
    fin_cases e <;> simp [triangle] <;> omega
  have b : triangle (3 * j) 1 = triangle j 1 + triangle j 1 + triangle j 1 := by
    funext e
    fin_cases e <;> simp [triangle] <;> omega
  have zero : WithinBounds (3 * j) 0 := by simp [withinBounds_iff]
  have gs : ∀ g ∈ s, WithinBounds (3 * j) g := by
    refine withinBounds_add (withinBounds_multiples ?_ ?_ zero)
      (withinBounds_multiples ?_ ?_ zero) <;>
      simp [withinBounds_iff, triangle] <;> omega
  have gpq : ∀ g ∈ p + q, WithinBounds (3 * j) g := fun g hg =>
    ⟨(c g hg).1, (c g hg).2.1, fun v _ => (c g hg).2.2 v⟩
  have hall : ∀ g ∈ s + t, WithinBounds (3 * j) g :=
    withinBounds_add gs (withinBounds_add (withinBounds_add gpq gs) (withinBounds_fixed _))
  have hfix : ({triangle (3 * j) 2, triangle (3 * j) 3, cherry (3 * j)} : Multiset Graph) ≤
      s + t :=
    (Multiset.le_add_left _ _).trans (Multiset.le_add_left _ _)
  refine ⟨(triangle (3 * j) 0 ::ₘ p) + (s + t), (triangle (3 * j) 1 ::ₘ q) + (s + t),
    ⟨fun i => by simp only [Multiset.map_add, h i], by simp, by simp,
      fun u hu => ⟨Multiset.mem_add.mpr (.inr (Multiset.mem_of_le hfix hu)),
        Multiset.mem_add.mpr (.inr (Multiset.mem_of_le hfix hu))⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro g hg
    rcases Multiset.mem_add.mp hg with hg | hg
    · rcases Multiset.mem_cons.mp hg with rfl | hg
      · rw [degSumExcept_one_eq]
        simp [triangle]
        omega
      · exact (c g (Multiset.mem_add.mpr (.inl hg))).2.1
    · exact (hall g hg).2.1
  · intro g hg
    rcases Multiset.mem_add.mp hg with hg | hg
    · rcases Multiset.mem_cons.mp hg with rfl | hg
      · rw [degSumExcept_zero_eq]
        simp [triangle]
        omega
      · exact (c g (Multiset.mem_add.mpr (.inr hg))).1
    · exact (hall g hg).1
  · intro g hg v hv
    rcases Multiset.mem_add.mp hg with hg | hg <;> rcases Multiset.mem_add.mp hg with hg | hg
    · rcases Multiset.mem_cons.mp hg with rfl | hg
      · exact (degrees_le_iff _ _).mpr (by simp [triangle]; omega) v hv
      · exact (c g (Multiset.mem_add.mpr (.inl hg))).2.2 v
    · exact (hall g hg).2.2 v hv
    · rcases Multiset.mem_cons.mp hg with rfl | hg
      · exact (degrees_le_iff _ _).mpr (by simp [triangle]; omega) v hv
      · exact (c g (Multiset.mem_add.mpr (.inr hg))).2.2 v
    · exact (hall g hg).2.2 v hv
  · rw [a]
    exact combine_le_of_multiples (t := t) ((add_le_add (Multiset.le_add_right _ _) le_rfl).trans
      (Multiset.le_add_right _ _)) (Multiset.le_add_right _ _) _
  · rw [b]
    exact combine_le_of_multiples (t := t) ((add_le_add (Multiset.le_add_left _ _) le_rfl).trans
      (Multiset.le_add_right _ _)) (Multiset.le_add_left _ _) _

theorem TwoThirdsPair.card_eq {n : ℕ} {p q : Multiset Graph} (h : TwoThirdsPair n p q) :
    Multiset.card p = Multiset.card q := by
  simpa using congrArg Multiset.card (h.merge 0)

theorem TwoThirdsPair.card_pos {n : ℕ} {p q : Multiset Graph} (h : TwoThirdsPair n p q) :
    0 < Multiset.card p :=
  Multiset.card_pos_iff_exists_mem.mpr ⟨_, h.triangle_mem⟩

theorem TwoThirdsPair.le_bound {n : ℕ} {p q : Multiset Graph} (h : TwoThirdsPair n p q) :
    ∀ g ∈ p + q, ∀ e, g e ≤ 4 * n + 1 := by
  intro g hg e
  rcases Multiset.mem_add.mp hg with hg | hg
  · exact (le_degSumExcept 1 g e).trans (h.degreeSum_le g hg)
  · exact (le_degSumExcept 0 g e).trans (h.degreeSum_le' g hg)

def ObstructionCase (n : ℕ) (p q : Multiset Graph) (π : Equiv.Perm (Fin 4)) : Prop :=
  (∃ i : Fin 4, (∀ g ∈ p, degrees g i ≤ 2 * n) ∧ ∃ g ∈ q, degrees g (π i) = 3 * n) ∨
  ((∀ g ∈ p, degSumExcept 0 g ≤ 4 * n + 1) ∧ triangle n (π 0) ∈ q) ∨
  ((∀ g ∈ p, degSumExcept 1 g ≤ 4 * n + 1) ∧ triangle n (π 1) ∈ q)

private theorem degrees_cherry (n : ℕ) : degrees (cherry n) 0 = 3 * n := by
  simp [degrees, cherry]
  omega

theorem TwoThirdsPair.obstruction {n : ℕ} {p q : Multiset Graph} (h : TwoThirdsPair n p q)
    (π : Equiv.Perm (Fin 4)) : ObstructionCase n p q π ∧ ObstructionCase n q p π := by
  by_cases hπ : π 0 = 0
  · have hπ₁ : π 1 ≠ 0 := fun e =>
      (by decide : (1 : Fin 4) ≠ 0) (π.injective (e.trans hπ.symm))
    refine ⟨.inr (.inr ⟨h.degreeSum_le, ?_⟩),
      .inr (.inl ⟨h.degreeSum_le', by rw [hπ]; exact h.triangle_mem⟩)⟩
    generalize π 1 = i at hπ₁ ⊢
    fin_cases i
    · exact (hπ₁ rfl).elim
    · exact h.triangle_mem'
    · exact (h.common (triangle n 2) (by simp)).2
    · exact (h.common (triangle n 3) (by simp)).2
  · have h₀ : π.symm 0 ≠ 0 := fun e => hπ (by simpa using (congrArg π e).symm)
    have hp := (h.common (cherry n) (by simp)).1
    have hq := (h.common (cherry n) (by simp)).2
    refine ⟨.inl ⟨π.symm 0, fun g hg => h.degrees_le g (Multiset.mem_add.mpr (.inl hg)) _ h₀,
      cherry n, hq, by rw [π.apply_symm_apply, degrees_cherry]⟩,
      .inl ⟨π.symm 0, fun g hg => h.degrees_le g (Multiset.mem_add.mpr (.inr hg)) _ h₀,
      cherry n, hp, by rw [π.apply_symm_apply, degrees_cherry]⟩⟩

theorem exponent_bound_of_slice {Q n h m r : ℕ} (hQ : 1 < Q) (hr : r ^ 3 ≤ Q)
    (hb : (Q ^ (n * h)) ^ 2 ≤ r ^ m * Q ^ ((4 * n + 1) * m / 3)) :
    6 * n * h ≤ (4 * n + 2) * m := by
  have h₁ := Nat.pow_le_pow_left hb 3
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h₁
  have h₂ := Nat.pow_le_pow_left hr m
  rw [← pow_mul, mul_comm 3 m] at h₂
  have h₄ := h₁.trans (Nat.mul_le_mul_right _ h₂)
  rw [← pow_add] at h₄
  have h₃ := (Nat.pow_le_pow_iff_right hQ).mp h₄
  have h₅ := Nat.div_mul_le_self ((4 * n + 1) * m) 3
  nlinarith

theorem exponent_bound_of_rank {Q n h m r : ℕ} (hQ : 1 < Q) (hr : r ^ 3 ≤ Q)
    (hb : Q ^ (3 * n * h) ≤ r ^ m * Q ^ (2 * n * m)) : 6 * n * h ≤ (4 * n + 2) * m := by
  have h₁ := Nat.pow_le_pow_left hb 2
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h₁
  have h₂ := Nat.pow_le_pow_left
    ((Nat.le_self_pow (by decide : 3 ≠ 0) r).trans hr) (m * 2)
  have h₄ := h₁.trans (Nat.mul_le_mul_right _ h₂)
  rw [← pow_add] at h₄
  have h₃ := (Nat.pow_le_pow_iff_right hQ).mp h₄
  nlinarith

theorem exponent_bound_mono {n n' h m : ℕ} (hnn : n ≤ n') (hn' : 0 < n')
    (hb : 6 * n' * h ≤ (4 * n' + 2) * m) : 6 * n * h ≤ (4 * n + 2) * m := by
  have h₁ := Nat.mul_le_mul_left n hb
  have h₂ : n * m ≤ n' * m := Nat.mul_le_mul_right m hnn
  refine Nat.le_of_mul_le_mul_left ?_ hn'
  nlinarith

private theorem map_product_map {α β γ δ : Type*} (s : Multiset α) (t : Multiset β)
    (f : α → γ) (g : β → δ) : s.map f ×ˢ t.map g = (s ×ˢ t).map (Prod.map f g) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.cons_product, ih, Multiset.map_map]

private theorem combine_map_univ {α β : Type*} [Fintype α] [Fintype β] (p : α → Graph)
    (q : β → Graph) : combine (univ.val.map p) (univ.val.map q) =
      univ.val.map fun k : α × β => p k.1 + q k.2 := by
  rw [combine, map_product_map, Multiset.map_map, ← Finset.product_val, Finset.univ_product_univ]
  rfl

private theorem map_univ_equiv {α β γ : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (g : β → γ) : (univ : Finset β).val.map g = (univ : Finset α).val.map fun a => g (e a) := by
  conv_lhs => rw [← Finset.univ_map_equiv_to_embedding e]
  rw [Finset.map_val, Multiset.map_map]
  rfl

theorem map_sum_succ {N k : ℕ} (p : Fin N → Graph) :
    univ.val.map (fun f : Fin (k + 1) → Fin N => ∑ j, p (f j)) =
      combine (univ.val.map p) (univ.val.map fun f : Fin k → Fin N => ∑ j, p (f j)) := by
  rw [combine_map_univ, map_univ_equiv (Fin.consEquiv fun _ : Fin (k + 1) => Fin N)]
  congr 1
  funext z
  simp [Fin.sum_univ_succ]

theorem map_sum_one {N : ℕ} (p : Fin N → Graph) :
    univ.val.map (fun f : Fin 1 → Fin N => ∑ j, p (f j)) = univ.val.map p := by
  rw [map_univ_equiv (Equiv.funUnique (Fin 1) (Fin N)) p]
  congr 1

private theorem exists_enum {N : ℕ} (l : List Graph) (hl : l.length = N) :
    ∃ f : Fin N → Graph, univ.val.map f = (l : Multiset Graph) := by
  subst hl
  exact ⟨fun i => l[i.val], by simp⟩

theorem exists_enum_pair {p q : Multiset Graph} (h : Multiset.card p = Multiset.card q) :
    ∃ (N : ℕ) (p' q' : Fin N → Graph), N = Multiset.card p ∧ univ.val.map p' = p ∧
      univ.val.map q' = q := by
  obtain ⟨p', hp⟩ := exists_enum p.toList (Multiset.length_toList p)
  obtain ⟨q', hq⟩ := exists_enum q.toList ((Multiset.length_toList q).trans h.symm)
  exact ⟨_, p', q', rfl, hp.trans (Multiset.coe_toList p), hq.trans (Multiset.coe_toList q)⟩

end B0021
