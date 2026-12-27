module

public import B0040.Main.IntForm
public import Mathlib.Algebra.Algebra.Basic

@[expose] public section

namespace B0064

open B0040

theorem holds_map {V : Type} {m : ℕ} {H K : Type*} [Group H] [Group K] {X : V → H} {j : H}
    (f : H →* K) {c : LinCons V m} (h : c.Holds X j) : c.Holds (f ∘ X) (f j) := by
  cases c with
  | zero x =>
    show f (X x) = 1
    rw [show X x = 1 from h, map_one]
  | tri x y z c =>
    obtain ⟨h1, h2, h3, h4⟩ := (LinCons.holds_tri _ _ _ _ _ _).mp h
    refine (LinCons.holds_tri _ _ _ _ _ _).mpr ⟨h1.map f, h2.map f, h3.map f, ?_⟩
    simp only [Function.comp_apply, ← map_mul, h4, map_pow]

namespace LinList

variable {m : ℕ} (L : LinList m)

structure IsSol {H : Type*} [Group H] (X : L.V → H) (j : H) : Prop where
  pow_X : ∀ v, X v ^ m = 1
  pow_j : j ^ m = 1
  comm_j : ∀ v, Commute (X v) j
  holds : ∀ c ∈ L.cons, c.Holds X j

variable {L}

theorem IsSol.map {H K : Type*} [Group H] [Group K] {X : L.V → H} {j : H}
    (h : IsSol L X j) (f : H →* K) : IsSol L (f ∘ X) (f j) where
  pow_X v := by rw [Function.comp_apply, ← map_pow, h.pow_X, map_one]
  pow_j := by rw [← map_pow, h.pow_j, map_one]
  comm_j v := (h.comm_j v).map f
  holds c hc := holds_map f (h.holds c hc)

variable (L)

theorem isSol_intSys : IsSol L (fun v => (PresentedGroup.of (some (Fintype.equivFin L.V v)) :
    IntSys.Γ m L.denseA L.denseB)) (IntSys.J m L.denseA L.denseB) :=
  ⟨fun _ => IntSys.pow_x m _ _ _, IntSys.pow_J m _ _, fun _ => IntSys.comm_J m _ _ _,
    fun _ hc => L.holds_intSys hc⟩

variable {L}

noncomputable def lift {H : Type*} [Group H] {X : L.V → H} {j : H} (h : IsSol L X j) :
    IntSys.Γ m L.denseA L.denseB →* H :=
  PresentedGroup.toGroup (L.rep_rels X j h.pow_X h.pow_j h.comm_j h.holds)

theorem lift_J {H : Type*} [Group H] {X : L.V → H} {j : H} (h : IsSol L X j) :
    lift h (IntSys.J m L.denseA L.denseB) = j :=
  PresentedGroup.toGroup.of _

end LinList

instance IntSys.Γ_fg (m : ℕ) {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ) :
    Group.FG (IntSys.Γ m A b) := by
  rw [Group.fg_iff]
  exact ⟨Set.range PresentedGroup.of, PresentedGroup.closure_range_of _, Set.finite_range _⟩

namespace LinSys

variable {m : ℕ} (S : LinSys m) {H : Type*} [Group H]

theorem isSol_of_linOf (hm : 0 < m) {Y : (linOf m S).V → H} {j : H}
    (h : LinList.IsSol (linOf m S) Y j) : S.IsSol (fun v => Y (LVar.base v)) j := by
  have h' := S.restrict hm hm dvd_rfl Y j h.holds h.pow_j h.comm_j
  rwa [Nat.div_self hm, pow_one] at h'

theorem commute_ext {X : S.V → H} {j : H} (h : S.IsSol X j) (v : LVar S) :
    Commute (S.ext X v) j := by
  have hl : ∀ l : List S.V, Commute (l.map X).prod j := fun l =>
    Commute.list_prod_left _ _ fun g hg => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hg
      exact h.comm_j u
  cases v with
  | base v => exact h.comm_j v
  | o => exact Commute.one_left _
  | pr x => exact ((h.comm_j _).mul_left (h.comm_j _)).inv_left
  | sm x => exact hl _
  | ng x => exact (hl _).inv_left
  | sm' v i => exact (h.comm_j v).pow_left _
  | ng' v i => exact ((h.comm_j v).pow_left _).inv_left

theorem linOf_isSol_of_isSol (hm : 0 < m) {X : S.V → H} {j : H} (h : S.IsSol X j) :
    LinList.IsSol (linOf m S) (S.ext X) j := by
  have h' : S.IsSol X (j ^ (m / m)) := by rwa [Nat.div_self hm, pow_one]
  obtain ⟨h1, h2⟩ := S.extend hm hm dvd_rfl X j h'
  exact ⟨h1, h.pow_j, commute_ext S h, h2⟩

end LinSys

section Scalar

variable (A : Type*) [Ring A] [Algebra ℂ A]

noncomputable def scalarUnit (q : ℕ) : Aˣ :=
  Units.map (algebraMap ℂ A).toMonoidHom (Units.mk0 (ω q) (Complex.exp_ne_zero _))

variable {A}

theorem coe_scalarUnit (q : ℕ) : ((scalarUnit A q : Aˣ) : A) = algebraMap ℂ A (ω q) := rfl

theorem coe_scalarUnit_pow (q n : ℕ) :
    ((scalarUnit A q ^ n : Aˣ) : A) = algebraMap ℂ A (ω q ^ n) := by
  rw [Units.val_pow_eq_pow_val, coe_scalarUnit, map_pow]

theorem scalarUnit_pow_eq_one {q : ℕ} (hq : 0 < q) : scalarUnit A q ^ q = 1 :=
  Units.ext (by rw [coe_scalarUnit_pow, (ω_prim hq).pow_eq_one, map_one, Units.val_one])

theorem orderOf_scalarUnit [Nontrivial A] {q : ℕ} (hq : 0 < q) :
    orderOf (scalarUnit A q) = q := by
  rw [orderOf_eq_iff hq]
  refine ⟨scalarUnit_pow_eq_one hq, fun k hk hk0 h => ?_⟩
  have e := congrArg (fun u : Aˣ => (u : A)) h
  simp only [coe_scalarUnit_pow, Units.val_one] at e
  rw [← map_one (algebraMap ℂ A)] at e
  exact (ω_prim hq).pow_ne_one_of_pos_of_lt (by omega) hk ((algebraMap ℂ A).injective e)

end Scalar

end B0064
