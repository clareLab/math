module

public import Mathlib.SetTheory.Ordinal.CantorNormalForm
public import Mathlib.SetTheory.Ordinal.Family
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace B0192

noncomputable section

open Ordinal Pointwise

structure NatOrdinal : Type 1 where
  toOrdinal : Ordinal.{0}

namespace NatOrdinal

theorem toOrdinal_injective : Function.Injective toOrdinal := fun a b h => by
  cases a
  cases b
  cases h
  rfl

def equivOrdinal : NatOrdinal ≃ Ordinal.{0} where
  toFun := toOrdinal
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : LinearOrder NatOrdinal := LinearOrder.lift' toOrdinal toOrdinal_injective

instance : WellFoundedLT NatOrdinal :=
  StrictMono.wellFoundedLT (f := toOrdinal) fun _ _ h => h

theorem toOrdinal_lt_toOrdinal {a b : NatOrdinal} : a.toOrdinal < b.toOrdinal ↔ a < b :=
  Iff.rfl

theorem toOrdinal_le_toOrdinal {a b : NatOrdinal} : a.toOrdinal ≤ b.toOrdinal ↔ a ≤ b :=
  Iff.rfl

def natOf (o : Ordinal.{0}) : ℕ := if h : o < ω then (lt_omega0.1 h).choose else 0

theorem natCast_natOf {o : Ordinal.{0}} (h : o < ω) : (natOf o : Ordinal.{0}) = o := by
  unfold natOf
  split
  · rename_i h'
    exact (lt_omega0.1 h').choose_spec.symm
  · contradiction

theorem natOf_natCast (n : ℕ) : natOf n = n := by
  have h := natCast_natOf (natCast_lt_omega0 n)
  exact_mod_cast h

theorem natOf_zero : natOf 0 = 0 := by
  simpa using natOf_natCast 0

theorem coeff_lt_omega0 (o e : Ordinal.{0}) : CNF.coeff ω o e < ω := by
  by_cases he : e ∈ (CNF ω o).map Prod.fst
  · obtain ⟨⟨e', c⟩, hm, rfl⟩ := List.mem_map.1 he
    change CNF.coeff ω o e' < ω
    rw [CNF.coeff_of_mem_CNF hm]
    exact CNF.snd_lt one_lt_omega0 hm
  · rw [CNF.coeff_of_notMem_CNF he]
    exact omega0_pos

def toOrdFinsupp (f : NatOrdinal →₀ ℕ) : Ordinal.{0} →₀ Ordinal.{0} :=
  (f.equivMapDomain equivOrdinal).mapRange Nat.cast Nat.cast_zero

theorem toOrdFinsupp_apply (f : NatOrdinal →₀ ℕ) (o : Ordinal.{0}) :
    toOrdFinsupp f o = (f ⟨o⟩ : Ordinal.{0}) := by
  rw [toOrdFinsupp, Finsupp.mapRange_apply, Finsupp.equivMapDomain_apply]
  rfl

theorem toOrdFinsupp_add (f g : NatOrdinal →₀ ℕ) :
    toOrdFinsupp (f + g) = toOrdFinsupp f + toOrdFinsupp g := by
  ext o
  rw [Finsupp.add_apply, toOrdFinsupp_apply, toOrdFinsupp_apply, toOrdFinsupp_apply,
    Finsupp.add_apply, Nat.cast_add]

theorem toOrdFinsupp_zero : toOrdFinsupp 0 = 0 := by
  ext o
  rw [toOrdFinsupp_apply, Finsupp.zero_apply, Finsupp.zero_apply, Nat.cast_zero]

theorem toOrdFinsupp_single (e : NatOrdinal) (n : ℕ) :
    toOrdFinsupp (Finsupp.single e n) = Finsupp.single e.toOrdinal (n : Ordinal.{0}) := by
  ext o
  rw [toOrdFinsupp_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by rw [h1]) h2
  · exact absurd (by rw [← h2]) h1
  · rfl

theorem mem_support_toOrdFinsupp {f : NatOrdinal →₀ ℕ} {o : Ordinal.{0}} :
    o ∈ (toOrdFinsupp f).support ↔ (⟨o⟩ : NatOrdinal) ∈ f.support := by
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, toOrdFinsupp_apply]
  exact ⟨fun h h' => h (by rw [h', Nat.cast_zero]), fun h h' => h (by exact_mod_cast h')⟩

theorem mem_support_toOrdFinsupp_filter {f : NatOrdinal →₀ ℕ} {p : NatOrdinal → Prop}
    [DecidablePred p] {o : Ordinal.{0}} (ho : o ∈ (toOrdFinsupp (f.filter p)).support) :
    p ⟨o⟩ := by
  rw [mem_support_toOrdFinsupp, Finsupp.support_filter, Finset.mem_filter] at ho
  exact ho.2

def coeffs (a : NatOrdinal) : NatOrdinal →₀ ℕ :=
  ((CNF.coeff ω a.toOrdinal).mapRange natOf natOf_zero).equivMapDomain equivOrdinal.symm

theorem coeffs_apply (a e : NatOrdinal) :
    coeffs a e = natOf (CNF.coeff ω a.toOrdinal e.toOrdinal) := by
  rw [coeffs, Finsupp.equivMapDomain_apply, Finsupp.mapRange_apply]
  rfl

def ofCoeffs (f : NatOrdinal →₀ ℕ) : NatOrdinal :=
  ⟨CNF.eval ω (toOrdFinsupp f)⟩

theorem toOrdinal_ofCoeffs (f : NatOrdinal →₀ ℕ) :
    (ofCoeffs f).toOrdinal = CNF.eval ω (toOrdFinsupp f) :=
  rfl

theorem toOrdFinsupp_coeffs (a : NatOrdinal) :
    toOrdFinsupp (coeffs a) = CNF.coeff ω a.toOrdinal := by
  ext o
  rw [toOrdFinsupp_apply, coeffs_apply]
  exact natCast_natOf (coeff_lt_omega0 _ _)

theorem ofCoeffs_coeffs (a : NatOrdinal) : ofCoeffs (coeffs a) = a := by
  apply toOrdinal_injective
  rw [toOrdinal_ofCoeffs, toOrdFinsupp_coeffs, CNF.eval_coeff]

theorem coeffs_ofCoeffs (f : NatOrdinal →₀ ℕ) : coeffs (ofCoeffs f) = f := by
  ext e
  rw [coeffs_apply, toOrdinal_ofCoeffs, CNF.coeff_eval one_lt_omega0
    (fun o => by rw [toOrdFinsupp_apply]; exact natCast_lt_omega0 _), toOrdFinsupp_apply,
    natOf_natCast]

def coeffsEquiv : NatOrdinal ≃ (NatOrdinal →₀ ℕ) where
  toFun := coeffs
  invFun := ofCoeffs
  left_inv := ofCoeffs_coeffs
  right_inv := coeffs_ofCoeffs

theorem coeffs_injective : Function.Injective coeffs :=
  coeffsEquiv.injective

instance : AddCommMonoid NatOrdinal := coeffsEquiv.addCommMonoid

theorem coeffs_add (a b : NatOrdinal) : coeffs (a + b) = coeffs a + coeffs b := by
  change coeffsEquiv (coeffsEquiv.symm (coeffsEquiv a + coeffsEquiv b)) = _
  exact coeffsEquiv.apply_symm_apply _

theorem coeffs_zero : coeffs 0 = 0 := by
  change coeffsEquiv (coeffsEquiv.symm 0) = 0
  exact coeffsEquiv.apply_symm_apply _

theorem toOrdinal_zero : (0 : NatOrdinal).toOrdinal = 0 := by
  change (ofCoeffs 0).toOrdinal = 0
  rw [toOrdinal_ofCoeffs, toOrdFinsupp_zero, CNF.eval_zero_right]

theorem zero_le (a : NatOrdinal) : 0 ≤ a := by
  rw [← toOrdinal_le_toOrdinal, toOrdinal_zero]
  exact _root_.zero_le

theorem toOrdinal_ofCoeffs_split (f : NatOrdinal →₀ ℕ) (e : NatOrdinal) :
    (ofCoeffs f).toOrdinal = (ofCoeffs (f.filter (e < ·))).toOrdinal +
      (ω ^ e.toOrdinal * (f e : Ordinal.{0}) + (ofCoeffs (f.filter (· < e))).toOrdinal) := by
  have hsplit : f = f.filter (e < ·) + (Finsupp.single e (f e) + f.filter (· < e)) := by
    ext x
    simp only [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.single_apply]
    rcases lt_trichotomy e x with h | rfl | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp
    · simp [h, h.ne', not_lt.2 h.le]
  conv_lhs => rw [hsplit]
  rw [toOrdinal_ofCoeffs, toOrdinal_ofCoeffs, toOrdinal_ofCoeffs, toOrdFinsupp_add,
    toOrdFinsupp_add, toOrdFinsupp_single]
  rw [CNF.eval_add, CNF.eval_single_add]
  · intro x hx
    have h : (⟨x⟩ : NatOrdinal) < e := mem_support_toOrdFinsupp_filter (p := (· < e)) hx
    exact (toOrdinal_lt_toOrdinal.2 h).le
  · intro x₁ hx₁ x₂ hx₂
    have h₁ : e < ⟨x₁⟩ := mem_support_toOrdFinsupp_filter (p := (e < ·)) hx₁
    rcases Finset.mem_union.1 (Finsupp.support_add hx₂) with h₂ | h₂
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h₂)]
      exact (toOrdinal_lt_toOrdinal.2 h₁).le
    · have h : (⟨x₂⟩ : NatOrdinal) < e := mem_support_toOrdFinsupp_filter (p := (· < e)) h₂
      exact (toOrdinal_lt_toOrdinal.2 (h.trans h₁)).le

theorem ofCoeffs_lt_ofCoeffs {f g : NatOrdinal →₀ ℕ} {e : NatOrdinal} (he : f e < g e)
    (hgt : ∀ x, e < x → f x = g x) : ofCoeffs f < ofCoeffs g := by
  have hhi : f.filter (e < ·) = g.filter (e < ·) := by
    ext x
    simp only [Finsupp.filter_apply]
    split_ifs with h
    · exact hgt x h
    · rfl
  rw [← toOrdinal_lt_toOrdinal, toOrdinal_ofCoeffs_split f e, toOrdinal_ofCoeffs_split g e, hhi]
  have hlo : (ofCoeffs (f.filter (· < e))).toOrdinal < ω ^ e.toOrdinal := by
    rw [toOrdinal_ofCoeffs]
    exact CNF.eval_lt (fun x => by rw [toOrdFinsupp_apply]; exact natCast_lt_omega0 _)
      (fun x hx => toOrdinal_lt_toOrdinal.2
        (mem_support_toOrdFinsupp_filter (p := (· < e)) hx))
  have h1 : ω ^ e.toOrdinal * (f e : Ordinal.{0}) + (ofCoeffs (f.filter (· < e))).toOrdinal <
      ω ^ e.toOrdinal * (g e : Ordinal.{0}) := by
    calc _ < ω ^ e.toOrdinal * ((f e + 1 : ℕ) : Ordinal.{0}) :=
          opow_mul_add_lt_opow_mul hlo (by exact_mod_cast Nat.lt_succ_self _)
      _ ≤ _ := by
          gcongr
          exact_mod_cast Nat.succ_le_of_lt he
  have h2 : ω ^ e.toOrdinal * (f e : Ordinal.{0}) + (ofCoeffs (f.filter (· < e))).toOrdinal <
      ω ^ e.toOrdinal * (g e : Ordinal.{0}) + (ofCoeffs (g.filter (· < e))).toOrdinal :=
    h1.trans_le le_self_add
  gcongr

theorem exists_max_ne {f g : NatOrdinal →₀ ℕ} (h : f ≠ g) :
    ∃ e, f e ≠ g e ∧ ∀ x, e < x → f x = g x := by
  classical
  have hmem : ∀ x, f x ≠ g x → x ∈ f.support ∪ g.support := fun x hx => by
    rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    by_contra hc
    exact hx ((not_not.1 fun h => hc (Or.inl h)).trans (not_not.1 fun h => hc (Or.inr h)).symm)
  let S := (f.support ∪ g.support).filter (fun x => f x ≠ g x)
  have hS : S.Nonempty := by
    obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 h
    exact ⟨x, Finset.mem_filter.2 ⟨hmem x hx, hx⟩⟩
  refine ⟨S.max' hS, (Finset.mem_filter.1 (S.max'_mem hS)).2, fun x hx => ?_⟩
  by_contra hne
  exact absurd (S.le_max' x (Finset.mem_filter.2 ⟨hmem x hne, hne⟩)) (not_le.2 hx)

theorem lt_iff_coeffs {a b : NatOrdinal} :
    a < b ↔ ∃ e, coeffs a e < coeffs b e ∧ ∀ x, e < x → coeffs a x = coeffs b x := by
  constructor
  · intro hab
    have hne : coeffs a ≠ coeffs b := fun h => hab.ne (coeffs_injective h)
    obtain ⟨e, he, hgt⟩ := exists_max_ne hne
    rcases lt_or_gt_of_ne he with h | h
    · exact ⟨e, h, hgt⟩
    · have h' := ofCoeffs_lt_ofCoeffs h (fun x hx => (hgt x hx).symm)
      rw [ofCoeffs_coeffs, ofCoeffs_coeffs] at h'
      exact absurd hab (not_lt.2 h'.le)
  · rintro ⟨e, he, hgt⟩
    have h' := ofCoeffs_lt_ofCoeffs he hgt
    rwa [ofCoeffs_coeffs, ofCoeffs_coeffs] at h'

theorem add_lt_add_of_lt {a b : NatOrdinal} (h : a < b) (c : NatOrdinal) : c + a < c + b := by
  obtain ⟨e, he, hgt⟩ := lt_iff_coeffs.1 h
  refine lt_iff_coeffs.2 ⟨e, ?_, fun x hx => ?_⟩
  · rw [coeffs_add, coeffs_add, Finsupp.add_apply, Finsupp.add_apply]
    omega
  · rw [coeffs_add, coeffs_add, Finsupp.add_apply, Finsupp.add_apply, hgt x hx]

instance : AddLeftStrictMono NatOrdinal := ⟨fun c _ _ h => add_lt_add_of_lt h c⟩

instance : AddLeftMono NatOrdinal := ⟨fun c a b h => by
  rcases h.lt_or_eq with h | rfl
  · exact (add_lt_add_of_lt h c).le
  · exact le_rfl⟩

instance : AddRightStrictMono NatOrdinal := ⟨fun c a b h => by
  change a + c < b + c
  rw [add_comm a, add_comm b]
  exact add_lt_add_of_lt h c⟩

instance : AddRightMono NatOrdinal := ⟨fun c a b h => by
  change a + c ≤ b + c
  rw [add_comm a, add_comm b]
  gcongr⟩

theorem self_le_add (a b : NatOrdinal) : a ≤ a + b := by
  have hb := zero_le b
  calc a = a + 0 := (add_zero a).symm
    _ ≤ a + b := by gcongr

theorem self_lt_add (a : NatOrdinal) {b : NatOrdinal} (hb : b ≠ 0) : a < a + b := by
  have hb' : 0 < b := lt_of_le_of_ne (zero_le b) (Ne.symm hb)
  calc a = a + 0 := (add_zero a).symm
    _ < a + b := by gcongr

def omegaPow (e : NatOrdinal) : NatOrdinal :=
  ofCoeffs (Finsupp.single e 1)

theorem coeffs_omegaPow (e : NatOrdinal) : coeffs (omegaPow e) = Finsupp.single e 1 :=
  coeffs_ofCoeffs _

theorem toOrdinal_omegaPow (e : NatOrdinal) : toOrdinal (omegaPow e) = ω ^ toOrdinal e := by
  rw [omegaPow, toOrdinal_ofCoeffs, toOrdFinsupp_single, Nat.cast_one, CNF.eval_single, mul_one]

theorem omegaPow_lt_omegaPow {x y : NatOrdinal} : omegaPow x < omegaPow y ↔ x < y := by
  rw [← toOrdinal_lt_toOrdinal, toOrdinal_omegaPow, toOrdinal_omegaPow]
  exact opow_lt_opow_iff_right one_lt_omega0

theorem omegaPow_le_omegaPow {x y : NatOrdinal} : omegaPow x ≤ omegaPow y ↔ x ≤ y := by
  rw [← toOrdinal_le_toOrdinal, toOrdinal_omegaPow, toOrdinal_omegaPow]
  exact opow_le_opow_iff_right one_lt_omega0

theorem omegaPow_injective : Function.Injective omegaPow := fun x y h => by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (omegaPow_lt_omegaPow.2 hxy).ne
  · exact hxy
  · exact absurd h (omegaPow_lt_omegaPow.2 hxy).ne'

def toAlg (a : NatOrdinal) : AddMonoidAlgebra ℕ NatOrdinal :=
  AddMonoidAlgebra.ofCoeff (coeffs a)

def ofAlg (x : AddMonoidAlgebra ℕ NatOrdinal) : NatOrdinal :=
  ofCoeffs x.coeff

theorem coeff_toAlg (a : NatOrdinal) : (toAlg a).coeff = coeffs a :=
  rfl

theorem toAlg_ofAlg (x : AddMonoidAlgebra ℕ NatOrdinal) : toAlg (ofAlg x) = x :=
  AddMonoidAlgebra.coeff_injective (by rw [coeff_toAlg, ofAlg, coeffs_ofCoeffs])

theorem toAlg_injective : Function.Injective toAlg := fun a b h =>
  coeffs_injective (by rw [← coeff_toAlg, ← coeff_toAlg, h])

instance : Mul NatOrdinal := ⟨fun a b => ofAlg (toAlg a * toAlg b)⟩

instance : One NatOrdinal := ⟨ofAlg 1⟩

instance : NatCast NatOrdinal := ⟨fun n => ofAlg n⟩

instance : Pow NatOrdinal ℕ := ⟨fun a n => ofAlg (toAlg a ^ n)⟩

theorem toAlg_mul (a b : NatOrdinal) : toAlg (a * b) = toAlg a * toAlg b :=
  toAlg_ofAlg _

theorem toAlg_one : toAlg 1 = 1 :=
  toAlg_ofAlg _

theorem toAlg_natCast (n : ℕ) : toAlg n = n :=
  toAlg_ofAlg _

theorem toAlg_pow (a : NatOrdinal) (n : ℕ) : toAlg (a ^ n) = toAlg a ^ n :=
  toAlg_ofAlg _

theorem toAlg_zero : toAlg 0 = 0 :=
  AddMonoidAlgebra.coeff_injective (by rw [coeff_toAlg, coeffs_zero, AddMonoidAlgebra.coeff_zero])

theorem toAlg_add (a b : NatOrdinal) : toAlg (a + b) = toAlg a + toAlg b :=
  AddMonoidAlgebra.coeff_injective (by
    rw [coeff_toAlg, coeffs_add, AddMonoidAlgebra.coeff_add, coeff_toAlg, coeff_toAlg])

theorem toAlg_nsmul (n : ℕ) (a : NatOrdinal) : toAlg (n • a) = n • toAlg a := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, toAlg_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, toAlg_add, ih]

instance : CommSemiring NatOrdinal :=
  Function.Injective.commSemiring toAlg toAlg_injective toAlg_zero toAlg_one toAlg_add toAlg_mul
    toAlg_nsmul toAlg_pow toAlg_natCast

theorem coeffs_mul (a b : NatOrdinal) : coeffs (a * b) = (toAlg a * toAlg b).coeff := by
  rw [← coeff_toAlg, toAlg_mul]

theorem toAlg_omegaPow (e : NatOrdinal) : toAlg (omegaPow e) = AddMonoidAlgebra.single e 1 :=
  AddMonoidAlgebra.coeff_injective (by
    rw [coeff_toAlg, coeffs_omegaPow, AddMonoidAlgebra.coeff_single])

theorem omegaPow_add (x y : NatOrdinal) : omegaPow (x + y) = omegaPow x * omegaPow y := by
  apply toAlg_injective
  rw [toAlg_mul, toAlg_omegaPow, toAlg_omegaPow, toAlg_omegaPow,
    AddMonoidAlgebra.single_mul_single, mul_one]

theorem omegaPow_zero : omegaPow 0 = 1 := by
  apply toAlg_injective
  rw [toAlg_omegaPow, toAlg_one, AddMonoidAlgebra.one_def]

theorem toOrdinal_one : toOrdinal 1 = 1 := by
  rw [← omegaPow_zero, toOrdinal_omegaPow, toOrdinal_zero, opow_zero]

instance : Nontrivial NatOrdinal := ⟨⟨1, 0, fun h => by
  have h' := congrArg toOrdinal h
  rw [toOrdinal_one, toOrdinal_zero] at h'
  exact one_ne_zero h'⟩⟩

def log (a : NatOrdinal) : WithBot NatOrdinal :=
  (coeffs a).support.max

theorem log_zero : log 0 = ⊥ := by
  rw [log, coeffs_zero, Finsupp.support_zero, Finset.max_empty]

theorem log_eq_bot_iff {a : NatOrdinal} : log a = ⊥ ↔ a = 0 := by
  rw [log, Finset.max_eq_bot, Finsupp.support_eq_empty]
  exact ⟨fun h => coeffs_injective (h.trans coeffs_zero.symm), fun h => h ▸ coeffs_zero⟩

theorem exists_log_eq {a : NatOrdinal} (ha : a ≠ 0) : ∃ e : NatOrdinal, log a = e := by
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.1 (fun h => ha (log_eq_bot_iff.1 h))
  exact ⟨e, he.symm⟩

theorem log_omegaPow (e : NatOrdinal) : log (omegaPow e) = e := by
  have hs : (Finsupp.single e (1 : ℕ)).support = {e} := by
    ext x
    rw [Finsupp.mem_support_iff, Finset.mem_singleton, Finsupp.single_apply]
    split_ifs with h
    · exact ⟨fun _ => h.symm, fun _ => one_ne_zero⟩
    · exact ⟨fun h' => absurd rfl h', fun h' => absurd h'.symm h⟩
  rw [log, coeffs_omegaPow, hs, Finset.max_singleton]

theorem support_coeffs_add (a b : NatOrdinal) :
    (coeffs (a + b)).support = (coeffs a).support ∪ (coeffs b).support := by
  ext x
  simp only [coeffs_add, Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]
  omega

theorem log_add (a b : NatOrdinal) : log (a + b) = max (log a) (log b) := by
  rw [log, support_coeffs_add, Finset.max_union]
  rfl

theorem lt_of_log_lt {a b : NatOrdinal} (h : log a < log b) : a < b := by
  have hb : b ≠ 0 := fun hb => by
    rw [hb, log_zero] at h
    exact absurd h not_lt_bot
  obtain ⟨e, he⟩ := exists_log_eq hb
  have hmem : e ∈ (coeffs b).support := Finset.mem_of_max he
  have hae : ∀ x, e ≤ x → coeffs a x = 0 := fun x hx => by
    by_contra hx0
    have h1 := Finset.le_max (Finsupp.mem_support_iff.2 hx0)
    have h2 : log a < (x : WithBot NatOrdinal) :=
      h.trans_le (by rw [he]; exact WithBot.coe_le_coe.2 hx)
    exact absurd (h1.trans_lt h2) (lt_irrefl _)
  refine lt_iff_coeffs.2 ⟨e, ?_, fun x hx => ?_⟩
  · rw [hae e le_rfl]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hmem)
  · rw [hae x hx.le]
    by_contra hx0
    exact absurd (Finset.le_max_of_eq (Finsupp.mem_support_iff.2 (Ne.symm hx0)) he) (not_le.2 hx)

theorem log_mono {a b : NatOrdinal} (h : a ≤ b) : log a ≤ log b :=
  not_lt.1 fun h' => not_lt.2 h (lt_of_log_lt h')

theorem lt_omegaPow_of_log_lt {a e : NatOrdinal} (h : log a < e) : a < omegaPow e :=
  lt_of_log_lt (by rwa [log_omegaPow])

theorem omegaPow_le_of_log_eq {a e : NatOrdinal} (h : log a = e) : omegaPow e ≤ a := by
  have hmem := Finset.mem_of_max h
  have hle : Finsupp.single e 1 ≤ coeffs a := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hmem)
  obtain ⟨c, hc⟩ := exists_add_of_le hle
  have ha : a = omegaPow e + ofCoeffs c :=
    coeffs_injective (by rw [coeffs_add, coeffs_omegaPow, coeffs_ofCoeffs, hc])
  rw [ha]
  exact self_le_add _ _

theorem log_mul (a b : NatOrdinal) : log (a * b) = log a + log b := by
  classical
  by_cases ha : a = 0
  · rw [ha, zero_mul, log_zero, WithBot.bot_add]
  by_cases hb : b = 0
  · rw [hb, mul_zero, log_zero, WithBot.add_bot]
  obtain ⟨x, hx⟩ := exists_log_eq ha
  obtain ⟨y, hy⟩ := exists_log_eq hb
  rw [hx, hy, ← WithBot.coe_add]
  have hxm := Finset.mem_of_max hx
  have hym := Finset.mem_of_max hy
  have huniq : UniqueAdd (toAlg a).coeff.support (toAlg b).coeff.support x y := by
    intro x' y' hx' hy' hsum
    have h1 : x' ≤ x := Finset.le_max_of_eq hx' hx
    have h2 : y' ≤ y := Finset.le_max_of_eq hy' hy
    have hx'' : x' = x := by
      by_contra hne
      have hlt : x' < x := lt_of_le_of_ne h1 hne
      have : x' + y' < x + y :=
        calc x' + y' < x + y' := by gcongr
          _ ≤ x + y := by gcongr
      exact this.ne hsum
    refine ⟨hx'', ?_⟩
    by_contra hne
    have hlt : y' < y := lt_of_le_of_ne h2 hne
    have : x' + y' < x + y :=
      calc x' + y' < x' + y := by gcongr
        _ ≤ x + y := by gcongr
    exact this.ne hsum
  have htop : coeffs (a * b) (x + y) = coeffs a x * coeffs b y := by
    rw [coeffs_mul]
    exact AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd huniq
  apply le_antisymm
  · apply Finset.max_le
    intro z hz
    rw [coeffs_mul] at hz
    obtain ⟨x', hx', y', hy', rfl⟩ :=
      Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset (toAlg a) (toAlg b) hz)
    exact WithBot.coe_le_coe.2
      (add_le_add (Finset.le_max_of_eq hx' hx) (Finset.le_max_of_eq hy' hy))
  · apply Finset.le_max
    rw [Finsupp.mem_support_iff, htop]
    exact mul_ne_zero (Finsupp.mem_support_iff.1 hxm) (Finsupp.mem_support_iff.1 hym)

instance : NoZeroDivisors NatOrdinal := ⟨fun {a b} h => by
  by_contra hab
  obtain ⟨x, hx⟩ := exists_log_eq fun h' => hab (Or.inl h')
  obtain ⟨y, hy⟩ := exists_log_eq fun h' => hab (Or.inr h')
  have h' := log_mul a b
  rw [h, log_zero, hx, hy, ← WithBot.coe_add] at h'
  exact WithBot.bot_ne_coe h'⟩

theorem lt_mul_of_ne_one {a b : NatOrdinal} (ha : a ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    a < a * b := by
  by_cases h0 : coeffs b 0 = 0
  · obtain ⟨x, hx⟩ := exists_log_eq ha
    obtain ⟨e, he⟩ := exists_log_eq hb0
    have hne : e ≠ 0 := fun h => by
      have hmem := Finset.mem_of_max he
      rw [h, Finsupp.mem_support_iff] at hmem
      exact hmem h0
    apply lt_of_log_lt
    rw [log_mul, hx, he, ← WithBot.coe_add, WithBot.coe_lt_coe]
    exact self_lt_add x hne
  · have hle : Finsupp.single 0 1 ≤ coeffs b := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.2 h0
    obtain ⟨c, hc⟩ := exists_add_of_le hle
    have hb : b = 1 + ofCoeffs c :=
      coeffs_injective (by rw [coeffs_add, ← omegaPow_zero, coeffs_omegaPow, coeffs_ofCoeffs, hc])
    have hc0 : ofCoeffs c ≠ 0 := fun h => hb1 (by rw [hb, h, add_zero])
    rw [hb, mul_add, mul_one]
    exact self_lt_add a (mul_ne_zero ha hc0)

def tower : ℕ → Ordinal.{0}
  | 0 => 0
  | n + 1 => ω ^ tower n

def epsilonZero : NatOrdinal :=
  ⟨⨆ n, tower n⟩

theorem lt_epsilonZero_iff {a : NatOrdinal} : a < epsilonZero ↔ ∃ n, toOrdinal a < tower n :=
  Ordinal.lt_iSup_iff

theorem lt_opow_self_of_lt_tower : ∀ (n : ℕ) (o : Ordinal.{0}), o < tower n → o < ω ^ o
  | 0, o, h => absurd h (not_lt.2 _root_.zero_le)
  | n + 1, o, h => by
    refine lt_of_not_ge fun hle => ?_
    have ho : o < tower n := (opow_lt_opow_iff_right one_lt_omega0).1 (hle.trans_lt h)
    exact absurd (lt_opow_self_of_lt_tower n o ho) (not_lt.2 hle)

theorem lt_omegaPow_self {a : NatOrdinal} (h : a < epsilonZero) : a < omegaPow a := by
  obtain ⟨n, hn⟩ := lt_epsilonZero_iff.1 h
  rw [← toOrdinal_lt_toOrdinal, toOrdinal_omegaPow]
  exact lt_opow_self_of_lt_tower n _ hn

theorem omegaPow_lt_epsilonZero {a : NatOrdinal} (h : a < epsilonZero) :
    omegaPow a < epsilonZero := by
  obtain ⟨n, hn⟩ := lt_epsilonZero_iff.1 h
  refine lt_epsilonZero_iff.2 ⟨n + 1, ?_⟩
  rw [toOrdinal_omegaPow]
  exact (opow_lt_opow_iff_right one_lt_omega0).2 hn

theorem one_lt_epsilonZero : (1 : NatOrdinal) < epsilonZero := by
  rw [← omegaPow_zero]
  refine omegaPow_lt_epsilonZero (lt_epsilonZero_iff.2 ⟨1, ?_⟩)
  rw [toOrdinal_zero]
  change (0 : Ordinal.{0}) < ω ^ (0 : Ordinal.{0})
  rw [opow_zero]
  exact zero_lt_one

theorem log_lt_self {a : NatOrdinal} (h : a < epsilonZero) (ha : a ≠ 0) : log a < a := by
  obtain ⟨e, he⟩ := exists_log_eq ha
  rw [he, WithBot.coe_lt_coe]
  refine lt_of_not_ge fun hle => ?_
  exact absurd (lt_omegaPow_self h)
    (not_lt.2 ((omegaPow_le_omegaPow.2 hle).trans (omegaPow_le_of_log_eq he)))

theorem add_lt_epsilonZero {a b : NatOrdinal} (ha : a < epsilonZero) (hb : b < epsilonZero) :
    a + b < epsilonZero := by
  by_cases ha0 : a = 0
  · rwa [ha0, zero_add]
  by_cases hb0 : b = 0
  · rwa [hb0, add_zero]
  have hlog : log (a + b) < (max a b : NatOrdinal) := by
    rw [log_add]
    exact max_lt ((log_lt_self ha ha0).trans_le (WithBot.coe_le_coe.2 (le_max_left a b)))
      ((log_lt_self hb hb0).trans_le (WithBot.coe_le_coe.2 (le_max_right a b)))
  exact (lt_omegaPow_of_log_lt hlog).trans (omegaPow_lt_epsilonZero (max_lt ha hb))

theorem mul_lt_epsilonZero {a b : NatOrdinal} (ha : a < epsilonZero) (hb : b < epsilonZero) :
    a * b < epsilonZero := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul]
    exact (zero_le 1).trans_lt one_lt_epsilonZero
  by_cases hb0 : b = 0
  · rw [hb0, mul_zero]
    exact (zero_le 1).trans_lt one_lt_epsilonZero
  obtain ⟨x, hx⟩ := exists_log_eq ha0
  obtain ⟨y, hy⟩ := exists_log_eq hb0
  have hxa : x < a := by
    have h' := log_lt_self ha ha0
    rwa [hx, WithBot.coe_lt_coe] at h'
  have hyb : y < b := by
    have h' := log_lt_self hb hb0
    rwa [hy, WithBot.coe_lt_coe] at h'
  have hs : x + y + 1 < epsilonZero :=
    add_lt_epsilonZero (add_lt_epsilonZero (hxa.trans ha) (hyb.trans hb)) one_lt_epsilonZero
  have hlog : log (a * b) < ((x + y + 1 : NatOrdinal) : WithBot NatOrdinal) := by
    rw [log_mul, hx, hy, ← WithBot.coe_add, WithBot.coe_lt_coe]
    exact self_lt_add _ one_ne_zero
  exact (lt_omegaPow_of_log_lt hlog).trans (omegaPow_lt_epsilonZero hs)

end NatOrdinal

end

end B0192
