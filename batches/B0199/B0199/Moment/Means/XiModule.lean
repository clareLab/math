module

public import B0199.Moment.Means.PrefixFormLaws

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube Finset

variable {D : Datum} {T : Set (SpaceP D.p D.n)} {t : ℕ}

def xiAct (η : Fin t → Gal(D.L/D.F) → ZMod D.p) (F : Gal(D.L/D.F) → PrefixRingP D T t)
    (g : Gal(D.L/D.F)) (X : Xi D T t) : Xi D T t :=
  (cyclotomicModP D g * X.1 - prefixForm D T t (F g) (prefixActionP D T η g X.2.1) -
      (2 : ZMod D.p)⁻¹ * X.2.2 * prefixForm D T t (F g) (F g),
    prefixActionP D T η g X.2.1 + X.2.2.val • F g, X.2.2)

theorem prefixRing_torsion (v : PrefixRingP D T t) : D.p • v = 0 := by
  funext J
  rw [Pi.smul_apply, residue_p_smul, Pi.zero_apply]

theorem prefixAction_distrib {η : Fin t → Gal(D.L/D.F) → ZMod D.p}
    (hη : ∀ i g h, η i (g * h) = η i g + η i h) :
    IsDistribAction (prefixActionP D T (t := t) η) := by
  have : Fact (1 < D.p) := ⟨D.prime.out.one_lt⟩
  exact isDistribAction_boolAct (residueAct_distrib D T 1) (fun v => residue_p_smul D T v) hη

theorem neg_val_nsmul (a : ZMod D.p) (v : PrefixRingP D T t) :
    (-a).val • v = -(a.val • v) := by
  have : NeZero D.p := ⟨D.prime.out.ne_zero⟩
  have h := val_add_nsmul' prefixRing_torsion (-a) a v
  rw [neg_add_cancel, ZMod.val_zero, zero_nsmul] at h
  exact eq_neg_of_add_eq_zero_left h.symm

section Laws

variable (hfs : Main.FormScaleSpec) (hll : Main.LowLatticesSpec) (hls : Main.LevelSignSpec)
  (hT : T ∈ lowLattices D)
include hfs hll hls hT

theorem prefixForm_zero_left (Y : PrefixRingP D T t) : prefixForm D T t 0 Y = 0 := by
  rw [prefixForm_eq_boolForm hfs hll hls hT]
  unfold boolForm
  simp

theorem prefixForm_add_left' (X X' Y : PrefixRingP D T t) :
    prefixForm D T t (X + X') Y = prefixForm D T t X Y + prefixForm D T t X' Y := by
  simp only [prefixForm_eq_boolForm hfs hll hls hT, boolForm_add_left]

theorem prefixForm_add_right' (X Y Y' : PrefixRingP D T t) :
    prefixForm D T t X (Y + Y') = prefixForm D T t X Y + prefixForm D T t X Y' := by
  simp only [prefixForm_eq_boolForm hfs hll hls hT, boolForm_add_right]

theorem prefixForm_nsmul_right' (n : ℕ) (X Y : PrefixRingP D T t) :
    prefixForm D T t X (n • Y) = (n : ZMod D.p) * prefixForm D T t X Y := by
  simp only [prefixForm_eq_boolForm hfs hll hls hT, boolForm_nsmul_right]

theorem prefixForm_sub_right' (X Y Y' : PrefixRingP D T t) :
    prefixForm D T t X (Y - Y') = prefixForm D T t X Y - prefixForm D T t X Y' := by
  have h := prefixForm_add_right' hfs hll hls hT X (Y - Y') Y'
  rw [sub_add_cancel] at h
  rw [h]
  ring

theorem xiAct_distrib {η : Fin t → Gal(D.L/D.F) → ZMod D.p} {F : Gal(D.L/D.F) → PrefixRingP D T t}
    (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (hF : ∀ g h, F (g * h) = F g + prefixActionP D T η g (F h))
    (hcomm : ∀ X Y : PrefixRingP D T t, prefixForm D T t Y X = prefixForm D T t X Y) :
    IsDistribAction (xiAct η F) := by
  have : NeZero D.p := ⟨D.prime.out.ne_zero⟩
  have hP := prefixAction_distrib (T := T) hη
  have hκ := cyclotomicModP_character D
  have hF1 : F 1 = 0 := by
    have h := hF 1 1
    rw [mul_one, hP.1] at h
    exact (add_eq_left.mp h.symm)
  have h2 : (2 : ZMod D.p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod D.p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact D.odd ((Nat.prime_dvd_prime_iff_eq D.prime.out Nat.prime_two).mp h')
  have h2i : (2 : ZMod D.p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  refine ⟨fun X => ?_, fun g h X => ?_, fun g X X' => ?_⟩
  · obtain ⟨a, y, c⟩ := X
    simp only [xiAct, hF1, hκ.1, one_mul, hP.1, prefixForm_zero_left hfs hll hls hT, nsmul_zero,
      add_zero, sub_zero, mul_zero]
  · obtain ⟨a, y, c⟩ := X
    simp only [xiAct, Prod.mk.injEq]
    have eP : prefixActionP D T η (g * h) y = prefixActionP D T η g (prefixActionP D T η h y) :=
      hP.2.1 g h y
    have eQ : prefixActionP D T η g (prefixActionP D T η h y + c.val • F h) =
        prefixActionP D T η g (prefixActionP D T η h y) +
          c.val • prefixActionP D T η g (F h) := by
      rw [hP.2.2, act_nsmul hP]
    refine ⟨?_, ?_, trivial⟩
    · rw [eP, eQ, hF g h, hκ.2 g h]
      simp only [prefixForm_add_left' hfs hll hls hT, prefixForm_add_right' hfs hll hls hT,
        prefixForm_nsmul_right' hfs hll hls hT, prefixForm_act hfs hll hls hT]
      have hs := hcomm (F g) (prefixActionP D T η g (F h))
      rw [ZMod.natCast_zmod_val]
      linear_combination (-(2 : ZMod D.p)⁻¹ * c) * hs -
        (c * prefixForm D T t (F g) (prefixActionP D T η g (F h))) * h2i
    · rw [eP, eQ, hF g h, nsmul_add]
      abel
  · obtain ⟨a, y, c⟩ := X
    obtain ⟨a', y', c'⟩ := X'
    simp only [xiAct, Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨?_, ?_, trivial⟩
    · rw [hP.2.2, prefixForm_add_right' hfs hll hls hT]
      ring
    · rw [hP.2.2, val_add_nsmul' prefixRing_torsion]
      abel

end Laws

theorem prefixAction_add (η : Fin t → Gal(D.L/D.F) → ZMod D.p) (g : Gal(D.L/D.F))
    (x y : PrefixRingP D T t) :
    prefixActionP D T η g (x + y) = prefixActionP D T η g x + prefixActionP D T η g y :=
  boolAct_add (residueAct_distrib D T 1) η g x y

theorem prefixAction_nsmul (η : Fin t → Gal(D.L/D.F) → ZMod D.p) (g : Gal(D.L/D.F)) (n : ℕ)
    (x : PrefixRingP D T t) :
    prefixActionP D T η g (n • x) = n • prefixActionP D T η g x := by
  induction n with
  | zero =>
    have h := prefixAction_add (T := T) η g 0 0
    rw [add_zero] at h
    rw [zero_nsmul, zero_nsmul]
    exact (add_eq_left.mp h.symm)
  | succ n ih => rw [succ_nsmul, prefixAction_add, ih, succ_nsmul]

theorem prefixAction_sub (η : Fin t → Gal(D.L/D.F) → ZMod D.p) (g : Gal(D.L/D.F))
    (x y : PrefixRingP D T t) :
    prefixActionP D T η g (x - y) = prefixActionP D T η g x - prefixActionP D T η g y := by
  have h := prefixAction_add (T := T) η g (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem controlLaws_of_cocycle {d : LowDatum D} {m : ℕ} (Q : CubeData D d m)
    (K : ControlData D d m)
    (hF : ∀ g h, K.F (g * h) = K.F g + Q.prefixAct g (K.F h))
    (hZA : IsCocycle (xiAct Q.prefixDifferences K.F) K.ZA)
    (hZB : IsCocycle (xiAct Q.prefixDifferences K.F) K.ZB) : ControlLaws Q K := by
  have : NeZero D.p := ⟨D.prime.out.ne_zero⟩
  intro g h
  have eA := hZA g h
  have eB := hZB g h
  simp only [ControlData.ZA, ControlData.ZB, xiAct, Prod.mk_add_mk, Prod.mk.injEq] at eA eB
  obtain ⟨a1, a2, a3⟩ := eA
  obtain ⟨b1, b2, b3⟩ := eB
  have hu : K.u (g * h) = K.u g + K.u h := by linear_combination -a3
  have hv : K.v' (g * h) = K.v' g + K.v' h := by linear_combination -b3
  have hFg := hF g h
  unfold CubeData.prefixAct at hFg
  rw [hu, hFg, val_add_nsmul' prefixRing_torsion, nsmul_add, nsmul_add, neg_val_nsmul,
    prefixAction_sub, prefixAction_nsmul] at a2
  rw [hv, hFg, val_add_nsmul' prefixRing_torsion, nsmul_add, nsmul_add, neg_val_nsmul,
    prefixAction_sub, prefixAction_nsmul] at b2
  rw [prefixAction_sub, prefixAction_nsmul] at a1 b1
  refine ⟨hu, hv, ?_, ?_, ?_, ?_⟩
  · unfold CubeData.prefixAct
    rw [sub_eq_iff_eq_add.mp a2]
    abel
  · unfold CubeData.prefixAct
    rw [sub_eq_iff_eq_add.mp b2]
    abel
  · unfold CubeData.prefixAct
    rw [a1]
    ring
  · unfold CubeData.prefixAct
    rw [b1]
    ring

end B0199.Moment.Means
