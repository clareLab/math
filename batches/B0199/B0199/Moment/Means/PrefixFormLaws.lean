module

public import B0199.Moment.Means.BoolForm
public import B0199.Moment.Means.ResidueFormLaws

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube Finset

section Generic

variable {V : Type} [AddCommGroup V] {p : ℕ}

theorem boolForm_add_left (β : V →+ V →+ ZMod p) {t : ℕ} (X X' Y : Finset (Fin t) → V) :
    boolForm β (X + X') Y = boolForm β X Y + boolForm β X' Y := by
  unfold boolForm
  rw [← sum_add_distrib]
  refine sum_congr rfl fun J _ => ?_
  rw [Pi.add_apply, map_add, AddMonoidHom.add_apply, mul_add]

theorem boolForm_add_right (β : V →+ V →+ ZMod p) {t : ℕ} (X Y Y' : Finset (Fin t) → V) :
    boolForm β X (Y + Y') = boolForm β X Y + boolForm β X Y' := by
  unfold boolForm
  rw [← sum_add_distrib]
  refine sum_congr rfl fun J _ => ?_
  rw [Pi.add_apply, map_add, mul_add]

theorem boolForm_neg_left (β : V →+ V →+ ZMod p) {t : ℕ} (X Y : Finset (Fin t) → V) :
    boolForm β (-X) Y = -boolForm β X Y := by
  have h := boolForm_add_left β X (-X) Y
  rw [add_neg_cancel] at h
  have h0 : boolForm β (0 : Finset (Fin t) → V) Y = 0 := by
    unfold boolForm
    simp
  rw [h0] at h
  linear_combination -h

theorem boolForm_nsmul_left (β : V →+ V →+ ZMod p) {t : ℕ} (n : ℕ) (X Y : Finset (Fin t) → V) :
    boolForm β (n • X) Y = (n : ZMod p) * boolForm β X Y := by
  induction n with
  | zero =>
    unfold boolForm
    simp
  | succ n ih => rw [succ_nsmul, boolForm_add_left, ih]; push_cast; ring

theorem boolForm_nsmul_right (β : V →+ V →+ ZMod p) {t : ℕ} (n : ℕ) (X Y : Finset (Fin t) → V) :
    boolForm β X (n • Y) = (n : ZMod p) * boolForm β X Y := by
  induction n with
  | zero =>
    unfold boolForm
    simp
  | succ n ih => rw [succ_nsmul, boolForm_add_right, ih]; push_cast; ring

end Generic

variable {D : Datum} {T : Set (SpaceP D.p D.n)}

section Laws

variable (hfs : Main.FormScaleSpec) (hll : Main.LowLatticesSpec) (hls : Main.LevelSignSpec)
  (hT : T ∈ lowLattices D)
include hfs hll hls hT

def residueBilin : Residue D T 1 →+ Residue D T 1 →+ ZMod D.p :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => residueForm D T x y)
    (residueForm_add_right hfs hll hls hT x))
    (fun x x' => AddMonoidHom.ext fun y => residueForm_add D T hfs hll hT x x' y)

theorem prefixForm_eq_boolForm (t : ℕ) (X Y : PrefixRingP D T t) :
    prefixForm D T t X Y = boolForm (residueBilin hfs hll hls hT) X Y := rfl

theorem prefixForm_act (t : ℕ) (η : Fin t → Gal(D.L/D.F) → ZMod D.p) (g : Gal(D.L/D.F))
    (X Y : PrefixRingP D T t) :
    prefixForm D T t (prefixActionP D T η g X) (prefixActionP D T η g Y) =
      cyclotomicModP D g * prefixForm D T t X Y := by
  have : NeZero D.p := ⟨D.prime.out.ne_zero⟩
  rw [prefixForm_eq_boolForm hfs hll hls hT, prefixForm_eq_boolForm hfs hll hls hT]
  exact boolForm_act (residueBilin hfs hll hls hT) (act := fun g x => residueAct D T 1 g x) η g
    _ (fun x y => residueForm_act hfs hll hls hT g x y) X Y

theorem prefixForm_swap (t : ℕ) (X Y : PrefixRingP D T t) :
    prefixForm D T t Y X =
      ((levelSign D T : ℤ) : ZMod D.p) * (-1) ^ t * prefixForm D T t X Y := by
  rw [prefixForm_eq_boolForm hfs hll hls hT, prefixForm_eq_boolForm hfs hll hls hT]
  exact boolForm_swap _ _ (fun x y => residueForm_symm hfs hll hls hT x y) X Y

theorem prefixForm_comm {m : ℕ} (hm : 2 ≤ m) (hsign : (-1 : ℤˣ) ^ m = levelSign D T)
    (X Y : PrefixRingP D T (m - 2)) :
    prefixForm D T (m - 2) Y X = prefixForm D T (m - 2) X Y := by
  rw [prefixForm_swap hfs hll hls hT, ← hsign]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h2 : ((-1 : ZMod D.p) ^ k) * (-1) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  simp only [Nat.add_sub_cancel, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one, pow_add, neg_one_sq, mul_one]
  linear_combination prefixForm D T (k + 2 - 2) X Y * h2

end Laws

end B0199.Moment.Means
