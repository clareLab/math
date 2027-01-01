module

public import B0199.Moment.Local.Conditions
public import B0198.Cohomology.Cup
import Mathlib.Tactic.Abel

public section

namespace B0199.Moment.Local

open B0198.Cohomology

section Pairing

variable {X : DiscreteModule} (P : LamPairing X)

def IsLamAdjoint (μ : P.D →+ P.D) : Prop :=
  (∀ x y, P.form (P.lam x) y = P.form x (μ y)) ∧ (∀ x y, P.form x (P.lam y) = P.form (μ x) y) ∧
    ∀ x, P.lam^[2] x = 0 → μ^[2] x = 0

theorem lam_iterate_smul (k : ℕ) (g : X.G) (a : P.D) :
    P.lam^[k] (g • a) = g • P.lam^[k] a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, P.lam_smul, ih]

theorem lam_iterate_sub (k : ℕ) (a b : P.D) :
    P.lam^[k] (a - b) = P.lam^[k] a - P.lam^[k] b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, map_sub, ih]

theorem lam_iterate_of_two {k : ℕ} (hk : 2 ≤ k) {a : P.D} (ha : P.lam^[2] a = 0) :
    P.lam^[k] a = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, Function.iterate_add_apply, ha]
  exact Function.iterate_fixed (map_zero P.lam) n

variable {P}

theorem form_zero_left {μ : P.D →+ P.D} (hμ : IsLamAdjoint P μ) {m : ℕ}
    (he : IsExactLamLevel P m) {x y : P.D} (hx : P.lam^[2] x = 0) (hy : P.lam^[m] y = 0) :
    P.form x y = 0 := by
  obtain ⟨z, rfl⟩ := (he y).mp hy
  have e : P.form x (P.lam^[2] z) = P.form (μ^[2] x) z := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hμ.2.1]
  rw [e, hμ.2.2 x hx, map_zero, AddMonoidHom.zero_apply]

theorem form_zero_right {μ : P.D →+ P.D} (hμ : IsLamAdjoint P μ) {m : ℕ}
    (he : IsExactLamLevel P m) {x y : P.D} (hx : P.lam^[m] x = 0) (hy : P.lam^[2] y = 0) :
    P.form x y = 0 := by
  obtain ⟨z, rfl⟩ := (he x).mp hx
  have e : P.form (P.lam^[2] z) y = P.form z (μ^[2] y) := by
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hμ.1]
  rw [e, hμ.2.2 y hy, map_zero]

end Pairing

section Lift

variable {V : Type} {X : DiscreteModule} {Y : V → DiscreteModule}
  {r : ∀ v, Localization X (Y v)} {P : LamPairing X} {C : LamLocalConditions r P}
  {m : ℕ} {c : X.G → P.D}

theorem lift_differential_continuous (a : LamLift C m c) :
    IsLocallyConstant (Function.uncurry (P.differential a.u)) :=
  ((a.continuous.comp_continuous continuous_fst).add
    (P.orbit_comp continuous_fst (a.continuous.comp_continuous continuous_snd))).sub
      (a.continuous.comp_continuous continuous_mul)

theorem lift_global_continuous (a : LamLift C m c) : X.Continuous₃ a.pair.1 := by
  have hd : IsLocallyConstant (fun x : X.G × X.G × X.G =>
      P.differential a.u x.1 x.2.1) :=
    (lift_differential_continuous a).comp_continuous (continuous_fst.prodMk continuous_snd.fst)
  exact hd.comp₂ (P.orbit_comp (continuous_fst.mul continuous_snd.fst)
    (a.continuous.comp_continuous continuous_snd.snd)) (fun x y => P.form x y)

theorem lift_local_continuous (a : LamLift C m c) (v : V) :
    (Y v).Continuous₂ (a.pair.2 v) := by
  have hu := a.continuous.comp_continuous (r v).continuous
  have hy := (C.cocycle v _ (a.admissible v)).1
  have hf := (hu.sub hy).comp_continuous (continuous_fst (Y := (Y v).G))
  exact hf.comp₂ (P.orbit_comp ((r v).continuous.comp continuous_fst)
    (hu.comp_continuous continuous_snd)) (fun x y => (r v).incl (P.form x y))

variable {μ : P.D →+ P.D}

theorem lift_cycle (hm : 2 ≤ m) (he : IsExactLamLevel P m) (hμ : IsLamAdjoint P μ)
    (a : LamLift C m c) : a.pair ∈ relativeCycles r := by
  refine ⟨lift_global_continuous a, ?_, fun v => ⟨lift_local_continuous a v, ?_⟩⟩
  · funext g h k l
    unfold LamLift.pair
    rw [P.differential_three]
    apply form_zero_left hμ he (a.crossed g h)
    rw [lam_iterate_smul, lam_iterate_of_two P hm (a.crossed k l), smul_zero]
  · intro g h k
    let s := (r v).res
    change (Y v).d₂ (P.localCup (r v) (fun x => a.u (s x) - a.y v x)
      (fun x => a.u (s x))) g h k = _
    rw [P.local_differential]
    have e : a.u (s g) - a.y v g + s g • (a.u (s h) - a.y v h) -
        (a.u (s (g * h)) - a.y v (g * h)) = P.differential a.u (s g) (s h) := by
      rw [(C.cocycle v _ (a.admissible v)).2, smul_sub, map_mul, Pairing.differential]
      change _ - (_ - (_ + s g • _)) = _
      grind
    have z : P.form (a.u (s g) - a.y v g)
        (s g • P.differential a.u (s h) (s k)) = 0 := by
      apply form_zero_left hμ he (a.matchAt v g)
      rw [lam_iterate_smul, lam_iterate_of_two P hm (a.crossed (s h) (s k)), smul_zero]
    simp only [s, map_mul, Pairing.differential] at e z
    simp only [s, map_mul, e, z, sub_zero, LamLift.pair, Pairing.differential]

def liftCycle (hm : 2 ≤ m) (he : IsExactLamLevel P m) (hμ : IsLamAdjoint P μ)
    (a : LamLift C m c) : relativeCycles r :=
  ⟨a.pair, lift_cycle hm he hμ a⟩

theorem lift_pair_nsmul {N : ℕ} (hN : ∀ x : P.D, P.lam^[2] x = 0 → N • x = 0)
    (a : LamLift C m c) : N • a.pair = 0 := by
  apply Prod.ext
  · funext g h k
    change N • P.form (P.differential a.u g h) ((g * h) • a.u k) = 0
    rw [← AddMonoidHom.smul_apply, ← map_nsmul, hN _ (a.crossed g h), map_zero]
    rfl
  · funext v g h
    change N • (r v).incl (P.form (a.u ((r v).res g) - a.y v g)
      ((r v).res g • a.u ((r v).res h))) = 0
    rw [← map_nsmul, ← AddMonoidHom.smul_apply, ← map_nsmul, hN _ (a.matchAt v g), map_zero]
    exact map_zero _

theorem lift_difference (a b : LamLift C m c) (g : X.G) :
    P.lam^[m] (a.u g - b.u g) = 0 := by
  rw [lam_iterate_sub, a.reduction, b.reduction, sub_self]

theorem lift_local_difference (hm : 2 ≤ m) (a b : LamLift C m c) (v : V) (g : (Y v).G) :
    P.lam^[m] (a.y v g - b.y v g) = 0 := by
  have ea := lam_iterate_of_two P hm (a.matchAt v g)
  have eb := lam_iterate_of_two P hm (b.matchAt v g)
  rw [lam_iterate_sub, a.reduction] at ea
  rw [lam_iterate_sub, b.reduction] at eb
  rw [lam_iterate_sub, ← sub_eq_zero.mp ea, ← sub_eq_zero.mp eb, sub_self]

theorem lift_change_global (he : IsExactLamLevel P m) (hμ : IsLamAdjoint P μ)
    (a b : LamLift C m c) :
    X.d₂ (P.cup (a.u - b.u) a.u) = (a.pair - b.pair).1 := by
  funext g h k
  have e : P.form (a.u g - b.u g) (g • P.differential a.u h k) = 0 := by
    apply form_zero_right hμ he (lift_difference a b g)
    rw [lam_iterate_smul, a.crossed, smul_zero]
  have f : P.form (P.differential b.u g h) ((g * h) • (a.u k - b.u k)) = 0 := by
    apply form_zero_left hμ he (b.crossed g h)
    rw [lam_iterate_smul, lift_difference a b, smul_zero]
  rw [smul_sub, map_sub, sub_eq_zero] at f
  have d : P.differential (a.u - b.u) g h =
      P.differential a.u g h - P.differential b.u g h := by
    simp only [Pairing.differential, Pi.sub_apply, smul_sub]
    abel
  rw [P.cup_differential, d, map_sub, AddMonoidHom.sub_apply, f, Pi.sub_apply, e, sub_zero]
  rfl

theorem lift_change_local (hm : 2 ≤ m) (he : IsExactLamLevel P m) (hμ : IsLamAdjoint P μ)
    (a b : LamLift C m c) (v : V) (g h : (Y v).G) :
    (r v).incl (P.cup (a.u - b.u) a.u ((r v).res g) ((r v).res h)) -
      P.localCup (r v) (a.y v - b.y v) (a.y v) g h = (a.pair - b.pair).2 v g h := by
  let s := (r v).res
  have e : P.form (a.y v g - b.y v g) (s g • (a.u (s h) - a.y v h)) = 0 := by
    apply form_zero_right hμ he (lift_local_difference hm a b v g)
    rw [lam_iterate_smul, a.matchAt, smul_zero]
  have f : P.form (b.u (s g) - b.y v g) (s g • (a.u (s h) - b.u (s h))) = 0 := by
    apply form_zero_left hμ he (b.matchAt v g)
    rw [lam_iterate_smul, lift_difference a b, smul_zero]
  rw [smul_sub, map_sub, sub_eq_zero] at e f
  change (r v).incl (P.form (a.u (s g) - b.u (s g)) (s g • a.u (s h))) -
    (r v).incl (P.form (a.y v g - b.y v g) (s g • a.y v h)) =
    (r v).incl (P.form (a.u (s g) - a.y v g) (s g • a.u (s h))) -
    (r v).incl (P.form (b.u (s g) - b.y v g) (s g • b.u (s h)))
  rw [← e, ← f]
  simp only [map_sub, AddMonoidHom.sub_apply]
  abel

theorem lift_change (hm : 2 ≤ m) (he : IsExactLamLevel P m) (hμ : IsLamAdjoint P μ)
    (a b : LamLift C m c) :
    liftCycle hm he hμ a - liftCycle hm he hμ b ∈ relativeBoundaries r := by
  refine ⟨P.cup (a.u - b.u) a.u, ?_, lift_change_global he hμ a b, fun v => ?_⟩
  · have hu := a.continuous.sub b.continuous
    exact (hu.comp_continuous continuous_fst).comp₂
      (P.orbit_comp continuous_fst (a.continuous.comp_continuous continuous_snd))
      (fun x y => P.form x y)
  · obtain ⟨l, hl, dl⟩ := C.isotropic v (a.y v - b.y v) (a.y v)
      ((C.allowed v).sub_mem (a.admissible v) (b.admissible v)) (a.admissible v)
    refine ⟨-l, hl.neg, fun g h => ?_⟩
    have d : (Y v).d₁ (-l) g h = -P.localCup (r v) (a.y v - b.y v) (a.y v) g h := by
      rw [← dl]
      simp only [DiscreteModule.d₁, Pi.neg_apply, smul_neg]
      abel
    rw [d, ← sub_eq_add_neg]
    exact lift_change_local hm he hμ a b v g h

theorem lam_phase_eq (F : RelativeGroup r →+ Circle) (hm : 2 ≤ m) (he : IsExactLamLevel P m)
    (hμ : IsLamAdjoint P μ) (a : LamLift C m c) :
    lamPhase F C m c = F (QuotientAddGroup.mk (liftCycle hm he hμ a)) := by
  have h : ∃ z : relativeCycles r, ∃ b : LamLift C m c, z.val = b.pair :=
    ⟨liftCycle hm he hμ a, a, rfl⟩
  rw [lamPhase, dite_eq_left h]
  obtain ⟨b, hb⟩ := h.choose_spec
  have e : h.choose = liftCycle hm he hμ b := Subtype.ext hb
  rw [e]
  apply congrArg F
  apply sub_eq_zero.mp
  change QuotientAddGroup.mk' (relativeBoundaries r) (liftCycle hm he hμ b) -
    QuotientAddGroup.mk' (relativeBoundaries r) (liftCycle hm he hμ a) = 0
  rw [← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (lift_change hm he hμ b a)

end Lift

theorem lamRelativePhase : LamRelativePhase := by
  intro V X Y r P C F m hm he ⟨μ, h₁, h₂, h₃⟩ c a
  have hμ : IsLamAdjoint P μ := ⟨h₁, h₂, h₃⟩
  refine ⟨liftCycle hm he hμ a, rfl,
    fun b => ⟨liftCycle hm he hμ b, rfl, lift_change hm he hμ a b⟩,
    (lam_phase_eq F hm he hμ a).symm, fun N hN => ?_, ?_⟩
  · have h : N • liftCycle hm he hμ a = 0 := Subtype.ext (lift_pair_nsmul hN a)
    rw [lam_phase_eq F hm he hμ a]
    change N • (F.comp (QuotientAddGroup.mk' (relativeBoundaries r))) _ = 0
    rw [← map_nsmul, h, map_zero]
  · rintro ⟨b, db, eb⟩
    have h : liftCycle hm he hμ b = 0 := by
      apply Subtype.ext
      change b.pair = 0
      apply Prod.ext
      · funext g h k
        simp [LamLift.pair, db]
      · funext v g h
        simp [LamLift.pair, eb]
    rw [lam_phase_eq F hm he hμ b, h]
    exact (F.comp (QuotientAddGroup.mk' (relativeBoundaries r))).map_zero

end B0199.Moment.Local
