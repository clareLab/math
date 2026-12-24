module

public import B0090.PolynomialFamily
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

universe u

namespace B0090

open Module

variable {K : Type*} [Field K]
variable {Y Z : Type*} [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]

def IsPolynomialPathConnected {Θ : Type*} (P : Θ → Y →ₗ[K] Z) : Prop :=
  ∀ a b : Θ, ∃ γ : ℕ → Θ, γ 0 = a ∧ γ 1 = b ∧ IsPolynomialFamily fun n => P (γ n)

theorem exists_common_surjective [CharZero K] [FiniteDimensional K Z] {Θ : Type*}
    {P : Θ → Y →ₗ[K] Z} (hP : IsPolynomialPathConnected P) {V V' : Type*} [AddCommGroup V]
    [Module K V] [AddCommGroup V'] [Module K V'] {n : ℕ} (G : Fin n → V' →ₗ[K] Y)
    (H : V →ₗ[K] Y) {a b : Θ}
    (ha : Function.Surjective (LinearMap.pi fun j => (P a).comp (G j)))
    (hb : Function.Surjective ((P b).comp H)) :
    ∃ c, Function.Surjective (LinearMap.pi fun j => (P c).comp (G j)) ∧
      Function.Surjective ((P c).comp H) := by
  obtain ⟨γ, h0, h1, hγ⟩ := hP a b
  have h₁ : IsPolynomialFamily fun m => LinearMap.pi fun j => (P (γ m)).comp (G j) :=
    IsPolynomialFamily.pi (L := fun j m => (P (γ m)).comp (G j)) fun j => hγ.comp_right (G j)
  have h₂ : IsPolynomialFamily fun m => (P (γ m)).comp H := hγ.comp_right H
  have f₁ := h₁.finite_setOf_not_surjective (n₀ := 0) (by simpa only [h0] using ha)
  have f₂ := h₂.finite_setOf_not_surjective (n₀ := 1) (by simpa only [h1] using hb)
  obtain ⟨m, hm⟩ := (f₁.union f₂).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hm
  exact ⟨γ m, hm.1, hm.2⟩

variable {ι : Type*}

def JointlyInjective {V : Type*} [AddCommGroup V] [Module K V] (F : ι → V →ₗ[K] Y) : Prop :=
  ∀ x, (∀ i, F i x = 0) → x = 0

def restrictToKer {V : Type*} [AddCommGroup V] [Module K V] (F : ι → V →ₗ[K] Y) (i : ι) :
    ι → LinearMap.ker (F i) →ₗ[K] Y :=
  fun j => (F j).comp (LinearMap.ker (F i)).subtype

def slices {N : Type*} (W : Submodule K (N → Y)) : N → W →ₗ[K] Y :=
  fun u => (LinearMap.proj u).comp W.subtype

theorem jointlyInjective_slices {N : Type*} (W : Submodule K (N → Y)) :
    JointlyInjective (slices W) :=
  fun _ hx => Subtype.ext (funext hx)

def ExistsSurjectiveTuple {V : Type*} [AddCommGroup V] [Module K V] {Θ : Type*}
    (F : ι → V →ₗ[K] Y) (P : Θ → Y →ₗ[K] Z) (n : ℕ) : Prop :=
  ∃ (s : Fin n → ι) (a : Θ), Function.Surjective (LinearMap.pi fun j => (P a).comp (F (s j)))

def SurjectiveOnSubspacesOfFinrankGt {Θ : Type*} (P : Θ → Y →ₗ[K] Z) (t : ℕ) : Prop :=
  ∀ W : Submodule K Y, t < finrank K W → ∃ a, ∀ z, ∃ y ∈ W, P a y = z

section Family

variable {V : Type*} [AddCommGroup V] [Module K V] {F : ι → V →ₗ[K] Y}
variable {Θ : Type*} {P : Θ → Y →ₗ[K] Z}

theorem JointlyInjective.restrictToKer (hF : JointlyInjective F) (i : ι) :
    JointlyInjective (restrictToKer F i) :=
  fun x hx => Subtype.ext (hF x.1 hx)

theorem JointlyInjective.exists_lt_finrank_range [Fintype ι] [FiniteDimensional K V]
    [FiniteDimensional K Y] (hF : JointlyInjective F) {t : ℕ}
    (h : Fintype.card ι * t < finrank K V) : ∃ i, t < finrank K (LinearMap.range (F i)) := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  let Φ : V →ₗ[K] ((i : ι) → LinearMap.range (F i)) := LinearMap.pi fun i => (F i).rangeRestrict
  have hΦ : Function.Injective Φ :=
    (injective_iff_map_eq_zero Φ).2 fun x hx =>
      hF x fun i => congrArg Subtype.val (congrFun hx i)
  have h1 := LinearMap.finrank_le_finrank_of_injective hΦ
  rw [Module.finrank_pi_fintype] at h1
  have h2 : ∑ i, finrank K (LinearMap.range (F i)) ≤ Fintype.card ι * t := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ t fun i _ => hcon i
  linarith

theorem ExistsSurjectiveTuple.zero [Nonempty Θ] : ExistsSurjectiveTuple F P 0 := by
  obtain ⟨a⟩ := ‹Nonempty Θ›
  exact ⟨Fin.elim0, a, fun z => ⟨0, funext fun j => j.elim0⟩⟩

theorem ExistsSurjectiveTuple.of_restrictToKer {i : ι} {n : ℕ}
    (h : ExistsSurjectiveTuple (restrictToKer F i) P n) : ExistsSurjectiveTuple F P n := by
  obtain ⟨s, a, hs⟩ := h
  refine ⟨s, a, fun z => ?_⟩
  obtain ⟨x, hx⟩ := hs z
  exact ⟨x.1, hx⟩

theorem ExistsSurjectiveTuple.succ [CharZero K] [FiniteDimensional K Z]
    (hP : IsPolynomialPathConnected P) {i : ι} {n : ℕ}
    (h : ExistsSurjectiveTuple (restrictToKer F i) P n) {b : Θ}
    (hb : ∀ z, ∃ y ∈ LinearMap.range (F i), P b y = z) :
    ExistsSurjectiveTuple F P (n + 1) := by
  obtain ⟨s, a, hs⟩ := h
  have hb' : Function.Surjective ((P b).comp (F i)) := fun z => by
    obtain ⟨y, ⟨x, rfl⟩, hy⟩ := hb z
    exact ⟨x, hy⟩
  obtain ⟨c, hc₁, hc₂⟩ :=
    exists_common_surjective hP (fun j => restrictToKer F i (s j)) (F i) hs hb'
  refine ⟨Fin.cons i s, c, fun z => ?_⟩
  obtain ⟨x, hx⟩ := hc₂ (z 0)
  obtain ⟨y, hy⟩ := hc₁ fun j => z j.succ - P c (F (s j) x)
  refine ⟨x + y.1, funext fun j => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) j
  · have hy0 : F i y.1 = 0 := LinearMap.mem_ker.1 y.2
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, Fin.cons_zero, map_add, hy0,
      map_zero, add_zero]
    exact hx
  · have hyj := congrFun hy j
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, restrictToKer,
      Submodule.subtype_apply] at hyj
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, Fin.cons_succ, map_add]
    rw [hyj]
    abel

theorem ExistsSurjectiveTuple.mono {m n : ℕ} (h : ExistsSurjectiveTuple F P n) (hmn : m ≤ n) :
    ExistsSurjectiveTuple F P m := by
  obtain ⟨s, a, hs⟩ := h
  refine ⟨s ∘ Fin.castLE hmn, a, fun z => ?_⟩
  obtain ⟨x, hx⟩ := hs fun j => if hj : (j : ℕ) < m then z ⟨j, hj⟩ else 0
  refine ⟨x, funext fun j => ?_⟩
  have hxj := congrFun hx (Fin.castLE hmn j)
  simpa using hxj

theorem injective_of_surjective_pi [Nontrivial Z] {n : ℕ} {s : Fin n → ι} {a : Θ}
    (hs : Function.Surjective (LinearMap.pi fun j => (P a).comp (F (s j)))) :
    Function.Injective s := by
  intro j j' hjj'
  by_contra hne
  obtain ⟨z, z', hzz'⟩ := exists_pair_ne Z
  obtain ⟨x, hx⟩ := hs fun l => if l = j then z else z'
  have h1 := congrFun hx j
  have h2 := congrFun hx j'
  simp [hjj'] at h1
  simp [Ne.symm hne] at h2
  exact hzz' (h1.symm.trans h2)

theorem ExistsSurjectiveTuple.le_card [Fintype ι] [Nontrivial Z] {n : ℕ}
    (h : ExistsSurjectiveTuple F P n) : n ≤ Fintype.card ι := by
  obtain ⟨s, a, hs⟩ := h
  simpa using Fintype.card_le_of_injective s (injective_of_surjective_pi hs)

end Family

theorem existsSurjectiveTuple_of_finrank [CharZero K] [Fintype ι] [FiniteDimensional K Y]
    [FiniteDimensional K Z] {Θ : Type*} [Nonempty Θ] {P : Θ → Y →ₗ[K] Z}
    (hP : IsPolynomialPathConnected P) {t : ℕ} (ht : SurjectiveOnSubspacesOfFinrankGt P t)
    (hY : 0 < finrank K Y) (n : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (F : ι → V →ₗ[K] Y), JointlyInjective F →
      Fintype.card ι * t + n * finrank K Y ≤ finrank K V → ExistsSurjectiveTuple F P n := by
  induction n with
  | zero =>
    intro V _ _ _ F _ _
    exact ExistsSurjectiveTuple.zero
  | succ n ih =>
    intro V _ _ _ F hF hdim
    have hpos : 0 < (n + 1) * finrank K Y := Nat.mul_pos (Nat.succ_pos n) hY
    obtain ⟨i, hi⟩ := hF.exists_lt_finrank_range (t := t) (by linarith)
    obtain ⟨b, hb⟩ := ht _ hi
    have hrn := LinearMap.finrank_range_add_finrank_ker (F i)
    have hle : finrank K (LinearMap.range (F i)) ≤ finrank K Y := Submodule.finrank_le _
    have hexp : (n + 1) * finrank K Y = n * finrank K Y + finrank K Y := by ring
    have hker := ih (LinearMap.ker (F i)) (restrictToKer F i) (hF.restrictToKer i)
      (by linarith)
    exact ExistsSurjectiveTuple.succ hP hker hb

section UpToFactor

variable {S : Type*} {Zs : S → Type*} [∀ k, AddCommGroup (Zs k)] [∀ k, Module K (Zs k)]
variable {Θs : S → Type*}

def IsSurjectiveUpToFactor (P : ∀ k, Θs k → Y →ₗ[K] Zs k) (r : ℕ) : Prop :=
  ∀ W : Submodule K Y, 0 < finrank K W →
    ∃ k, finrank K W ≤ r * finrank K (Zs k) ∧ ∃ a, ∀ z, ∃ y ∈ W, P k a y = z

theorem exists_existsSurjectiveTuple_sum [CharZero K] [Fintype ι] [Fintype S]
    [FiniteDimensional K Y] [∀ k, FiniteDimensional K (Zs k)] [∀ k, Nonempty (Θs k)]
    {P : ∀ k, Θs k → Y →ₗ[K] Zs k} (hP : ∀ k, IsPolynomialPathConnected (P k)) {r : ℕ}
    (hr : IsSurjectiveUpToFactor P r) (d : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (F : ι → V →ₗ[K] Y), JointlyInjective F → finrank K V = d →
      ∃ c : S → ℕ, (∀ k, ExistsSurjectiveTuple F (P k) (c k)) ∧
        finrank K V ≤ ∑ k, r * finrank K (Zs k) * c k := by
  classical
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V _ _ _ F hF hd
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · exact ⟨0, fun k => ExistsSurjectiveTuple.zero, by simp [hd, h0]⟩
  · obtain ⟨i, hi⟩ := hF.exists_lt_finrank_range (t := 0) (by rw [mul_zero]; omega)
    obtain ⟨k, hk, b, hb⟩ := hr _ hi
    have hrn := LinearMap.finrank_range_add_finrank_ker (F i)
    obtain ⟨c, hc, hcd⟩ := ih (finrank K (LinearMap.ker (F i))) (by omega)
      (LinearMap.ker (F i)) (restrictToKer F i) (hF.restrictToKer i) rfl
    refine ⟨fun k' => c k' + if k' = k then 1 else 0, fun k' => ?_, ?_⟩
    · by_cases hk' : k' = k
      · rw [hk']
        simp only [ite_true]
        exact ExistsSurjectiveTuple.succ (hP k) (hc k) hb
      · simp only [hk', ite_false, add_zero]
        exact (hc k').of_restrictToKer
    · have hsum : ∑ k', r * finrank K (Zs k') * (c k' + if k' = k then 1 else 0) =
          ∑ k', r * finrank K (Zs k') * c k' + r * finrank K (Zs k) := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum]
      linarith

theorem exists_existsSurjectiveTuple_card_mul [CharZero K] [Fintype ι] [Fintype S]
    [Nonempty S] [FiniteDimensional K Y] [∀ k, FiniteDimensional K (Zs k)]
    [∀ k, Nonempty (Θs k)] {P : ∀ k, Θs k → Y →ₗ[K] Zs k}
    (hP : ∀ k, IsPolynomialPathConnected (P k)) {r : ℕ} (hr : IsSurjectiveUpToFactor P r)
    (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (F : ι → V →ₗ[K] Y)
    (hF : JointlyInjective F) :
    ∃ k n, ExistsSurjectiveTuple F (P k) n ∧
      finrank K V ≤ Fintype.card S * r * finrank K (Zs k) * n := by
  obtain ⟨c, hc, hle⟩ := exists_existsSurjectiveTuple_sum hP hr _ V F hF rfl
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
    (fun k => r * finrank K (Zs k) * c k) Finset.univ_nonempty
  refine ⟨k, c k, hc k, ?_⟩
  have hsum := Finset.sum_le_card_nsmul Finset.univ (fun k => r * finrank K (Zs k) * c k) _
    fun k' _ => hk k' (Finset.mem_univ _)
  simp only [Finset.card_univ, smul_eq_mul] at hsum
  calc finrank K V ≤ _ := hle
    _ ≤ _ := hsum
    _ = _ := by ring

end UpToFactor

end B0090
