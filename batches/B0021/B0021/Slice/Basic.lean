module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0021

open Finset

noncomputable section

variable {K : Type*} [CommSemiring K] {α β γ α' β' γ' : Type*}

def SliceBound (T : α → β → γ → K) (d : ℕ) : Prop :=
  ∃ (I J L : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype L),
    Fintype.card I + Fintype.card J + Fintype.card L ≤ d ∧
    ∃ (f : I → α → K) (g : I → β → γ → K) (f' : J → β → K) (g' : J → α → γ → K)
      (f'' : L → γ → K) (g'' : L → α → β → K), ∀ a b c,
        T a b c = ∑ i, f i a * g i b c + ∑ j, f' j b * g' j a c + ∑ l, f'' l c * g'' l a b

private theorem sliceBound_zero : SliceBound (0 : α → β → γ → K) 0 :=
  ⟨Fin 0, Fin 0, Fin 0, inferInstance, inferInstance, inferInstance, by simp,
    fun _ _ => 0, fun _ _ _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ _ => 0, fun _ _ _ => 0,
    fun _ _ _ => by simp⟩

theorem SliceBound.add {T U : α → β → γ → K} {d e : ℕ} (h₁ : SliceBound T d)
    (h₂ : SliceBound U e) : SliceBound (T + U) (d + e) := by
  obtain ⟨I, J, L, _, _, _, hc, f, g, f', g', f'', g'', hT⟩ := h₁
  obtain ⟨I₂, J₂, L₂, _, _, _, hc₂, e₁, k₁, e₂, k₂, e₃, k₃, hU⟩ := h₂
  refine ⟨I ⊕ I₂, J ⊕ J₂, L ⊕ L₂, inferInstance, inferInstance, inferInstance, ?_,
    Sum.elim f e₁, Sum.elim g k₁, Sum.elim f' e₂, Sum.elim g' k₂, Sum.elim f'' e₃,
    Sum.elim g'' k₃, ?_⟩
  · simp only [Fintype.card_sum]
    omega
  · intro a b c
    simp only [Pi.add_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hT, hU]
    ring

theorem SliceBound.sum {F : Type*} [Fintype F] {T : F → α → β → γ → K} {d : F → ℕ}
    (h : ∀ f, SliceBound (T f) (d f)) : SliceBound (∑ f, T f) (∑ f, d f) := by
  classical
  have key : ∀ s : Finset F, SliceBound (∑ f ∈ s, T f) (∑ f ∈ s, d f) := by
    intro s
    refine Finset.induction_on s (by simpa using (sliceBound_zero (K := K))) ?_
    intro x s hx ih
    rw [sum_insert hx, sum_insert hx]
    exact (h x).add ih
  exact key univ

private theorem sum_sum_sum_comm [Fintype α] [Fintype β] [Fintype γ] {I : Type*} [Fintype I]
    (u : α → β → γ → I → K) :
    ∑ x, ∑ y, ∑ z, ∑ i, u x y z i = ∑ i, ∑ x, ∑ y, ∑ z, u x y z i := by
  calc ∑ x, ∑ y, ∑ z, ∑ i, u x y z i = ∑ x, ∑ i, ∑ y, ∑ z, u x y z i := by
        refine sum_congr rfl fun x _ => ?_
        calc ∑ y, ∑ z, ∑ i, u x y z i = ∑ y, ∑ i, ∑ z, u x y z i :=
              sum_congr rfl fun y _ => sum_comm
          _ = ∑ i, ∑ y, ∑ z, u x y z i := sum_comm
    _ = ∑ i, ∑ x, ∑ y, ∑ z, u x y z i := sum_comm

private theorem split_first [Fintype α] [Fintype β] [Fintype γ] {I : Type*} [Fintype I]
    (x : α → K) (y : β → K) (z : γ → K) (f : I → α → K) (g : I → β → γ → K) :
    ∑ a, ∑ b, ∑ c, x a * y b * z c * ∑ i, f i a * g i b c =
      ∑ i, (∑ a, x a * f i a) * ∑ b, ∑ c, y b * z c * g i b c := by
  trans ∑ i, ∑ a, ∑ b, ∑ c, x a * y b * z c * (f i a * g i b c)
  · simp only [mul_sum]
    exact sum_sum_sum_comm (fun a b c i => x a * y b * z c * (f i a * g i b c))
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    ring

private theorem split_second [Fintype α] [Fintype β] [Fintype γ] {J : Type*} [Fintype J]
    (x : α → K) (y : β → K) (z : γ → K) (f : J → β → K) (g : J → α → γ → K) :
    ∑ a, ∑ b, ∑ c, x a * y b * z c * ∑ j, f j b * g j a c =
      ∑ j, (∑ b, y b * f j b) * ∑ a, ∑ c, x a * z c * g j a c := by
  trans ∑ j, ∑ a, ∑ b, ∑ c, x a * y b * z c * (f j b * g j a c)
  · simp only [mul_sum]
    exact sum_sum_sum_comm (fun a b c j => x a * y b * z c * (f j b * g j a c))
  · refine sum_congr rfl fun j _ => ?_
    rw [sum_mul_sum]
    refine sum_comm.trans (sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    ring

private theorem split_third [Fintype α] [Fintype β] [Fintype γ] {L : Type*} [Fintype L]
    (x : α → K) (y : β → K) (z : γ → K) (f : L → γ → K) (g : L → α → β → K) :
    ∑ a, ∑ b, ∑ c, x a * y b * z c * ∑ l, f l c * g l a b =
      ∑ l, (∑ c, z c * f l c) * ∑ a, ∑ b, x a * y b * g l a b := by
  trans ∑ l, ∑ a, ∑ b, ∑ c, x a * y b * z c * (f l c * g l a b)
  · simp only [mul_sum]
    exact sum_sum_sum_comm (fun a b c l => x a * y b * z c * (f l c * g l a b))
  · refine sum_congr rfl fun l _ => ?_
    rw [sum_mul_sum]
    refine (sum_congr rfl fun a _ => sum_comm).trans
      (sum_comm.trans (sum_congr rfl fun c _ => sum_congr rfl fun a _ => ?_))
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    ring

theorem SliceBound.map [Fintype α] [Fintype β] [Fintype γ] (A : α' → α → K) (B : β' → β → K)
    (C : γ' → γ → K) {T : α → β → γ → K} {d : ℕ} (h : SliceBound T d) :
    SliceBound (fun a b c => ∑ x, ∑ y, ∑ z, A a x * B b y * C c z * T x y z) d := by
  obtain ⟨I, J, L, _, _, _, hc, f, g, f', g', f'', g'', hT⟩ := h
  refine ⟨I, J, L, inferInstance, inferInstance, inferInstance, hc,
    fun i a => ∑ x, A a x * f i x, fun i b c => ∑ y, ∑ z, B b y * C c z * g i y z,
    fun j b => ∑ y, B b y * f' j y, fun j a c => ∑ x, ∑ z, A a x * C c z * g' j x z,
    fun l c => ∑ z, C c z * f'' l z, fun l a b => ∑ x, ∑ y, A a x * B b y * g'' l x y, ?_⟩
  intro a b c
  simp only [hT, mul_add, sum_add_distrib]
  rw [split_first, split_second, split_third]

theorem SliceBound.of_first {T : α → β → γ → K} {d : ℕ} (v : Fin d → α → K)
    (h : ∀ b c, ∃ w : Fin d → K, ∀ a, T a b c = ∑ k, w k * v k a) : SliceBound T d := by
  choose w hw using h
  refine ⟨Fin d, Fin 0, Fin 0, inferInstance, inferInstance, inferInstance, by simp,
    v, fun k b c => w b c k, fun _ _ => 0, fun _ _ _ => 0, fun _ _ => 0, fun _ _ _ => 0, ?_⟩
  intro a b c
  rw [hw b c a]
  simp only [Fin.sum_univ_zero, add_zero]
  exact sum_congr rfl fun k _ => mul_comm _ _

theorem SliceBound.of_second {T : α → β → γ → K} {d : ℕ} (v : Fin d → β → K)
    (h : ∀ a c, ∃ w : Fin d → K, ∀ b, T a b c = ∑ k, w k * v k b) : SliceBound T d := by
  choose w hw using h
  refine ⟨Fin 0, Fin d, Fin 0, inferInstance, inferInstance, inferInstance, by simp,
    fun _ _ => 0, fun _ _ _ => 0, v, fun k a c => w a c k, fun _ _ => 0, fun _ _ _ => 0, ?_⟩
  intro a b c
  rw [hw a c b]
  simp only [Fin.sum_univ_zero, add_zero, zero_add]
  exact sum_congr rfl fun k _ => mul_comm _ _

theorem SliceBound.of_third {T : α → β → γ → K} {d : ℕ} (v : Fin d → γ → K)
    (h : ∀ a b, ∃ w : Fin d → K, ∀ c, T a b c = ∑ k, w k * v k c) : SliceBound T d := by
  choose w hw using h
  refine ⟨Fin 0, Fin 0, Fin d, inferInstance, inferInstance, inferInstance, by simp,
    fun _ _ => 0, fun _ _ _ => 0, fun _ _ => 0, fun _ _ _ => 0, v, fun k a b => w a b k, ?_⟩
  intro a b c
  rw [hw a b c]
  simp only [Fin.sum_univ_zero, zero_add]
  exact sum_congr rfl fun k _ => mul_comm _ _

def matMul (K : Type*) [CommSemiring K] (q : ℕ) :
    Fin q × Fin q → Fin q × Fin q → Fin q × Fin q → K :=
  fun a b c => if a.2 = b.1 ∧ b.2 = c.2 ∧ a.1 = c.1 then 1 else 0

private def linearOf {L ι κ : Type*} [Field L] [Fintype ι] (f : κ → ι → L) :
    (ι → L) →ₗ[L] (κ → L) where
  toFun x k := ∑ a, x a * f k a
  map_add' x y := by
    ext k
    simp [add_mul, sum_add_distrib]
  map_smul' c x := by
    ext k
    simp [mul_sum, mul_assoc]

private def IsLeadingIndex {L ι κ : Type*} [Field L] (A : (ι → L) →ₗ[L] (κ → L)) (w : ι → ℤ)
    (i : ι) : Prop :=
  ∃ x, A x = 0 ∧ x i ≠ 0 ∧ ∀ j, x j ≠ 0 → w j ≤ w i

private theorem exists_leadingIndex {L ι κ : Type*} [Field L] [Fintype ι] [Fintype κ]
    (A : (ι → L) →ₗ[L] (κ → L)) (w : ι → ℤ) :
    ∃ s : Finset ι, s.card ≤ Fintype.card κ ∧ ∀ i ∉ s, IsLeadingIndex A w i := by
  classical
  let s := univ.filter (IsLeadingIndex A w)
  let proj : LinearMap.ker A →ₗ[L] (s → L) :=
    { toFun := fun x i => x.val i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective proj := by
    intro x y he
    apply Subtype.ext
    by_contra ne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    let u := x.val - y.val
    let t := univ.filter (fun j => u j ≠ 0)
    have mem : i ∈ t := mem_filter.mpr ⟨mem_univ _, sub_ne_zero.mpr hi⟩
    obtain ⟨j, hj, mx⟩ := exists_max_image t w ⟨_, mem⟩
    have hu := (mem_filter.mp hj).2
    have hlead : IsLeadingIndex A w j :=
      ⟨u, LinearMap.mem_ker.mp ((LinearMap.ker A).sub_mem x.property y.property), hu,
        fun r hr => mx _ (mem_filter.mpr ⟨mem_univ _, hr⟩)⟩
    exact hu (sub_eq_zero.mpr (congrFun he ⟨j, mem_filter.mpr ⟨mem_univ _, hlead⟩⟩))
  have hsmall := LinearMap.finrank_le_finrank_of_injective hinj
  have hrange := (LinearMap.range A).finrank_le
  have hsum := A.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_coe] at hsmall
  rw [Module.finrank_pi] at hrange hsum
  refine ⟨sᶜ, ?_, fun i hi => (mem_filter.mp (not_not.mp (mt mem_compl.mpr hi))).2⟩
  rw [card_compl]
  omega

private theorem exists_uncovered {q : ℕ} (a b c : Finset (Fin q × Fin q))
    (hsmall : a.card + b.card + c.card < q ^ 2) :
    ∃ i j k, (i, j) ∉ a ∧ (j, k) ∉ b ∧ (i, k) ∉ c := by
  let I := univ (α := Fin q)
  let A := (a ×ˢ I).image (fun t => (t.1.1, t.1.2, t.2))
  let B := I ×ˢ b
  let C := (c ×ˢ I).image (fun t => (t.1.1, t.2, t.1.2))
  have hcard (t : Finset (Fin q × Fin q)) : (t ×ˢ I).card = t.card * q := by simp [I]
  have x : A.card ≤ a.card * q := card_image_le.trans_eq (hcard a)
  have y : B.card = b.card * q := by simp [B, I, mul_comm]
  have z : C.card ≤ c.card * q := card_image_le.trans_eq (hcard c)
  have hupper : (A ∪ B ∪ C).card ≤ (a.card + b.card + c.card) * q := by
    rw [add_mul, add_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le A B).trans (Nat.add_le_add x y.le)) z)
  by_contra! h
  have hcover : univ ⊆ A ∪ B ∪ C := by
    rintro ⟨i, j, k⟩ _
    rw [mem_union, mem_union]
    by_cases ha : (i, j) ∈ a
    · exact .inl (.inl (mem_image.mpr ⟨((i, j), k), mem_product.mpr ⟨ha, mem_univ _⟩, rfl⟩))
    by_cases hb : (j, k) ∈ b
    · exact .inl (.inr (mem_product.mpr ⟨mem_univ _, hb⟩))
    exact .inr (mem_image.mpr ⟨((i, k), j), mem_product.mpr ⟨h i j k ha hb, mem_univ _⟩, rfl⟩)
  have hlower := (card_le_card hcover).trans hupper
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at hlower
  have pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq
      simp at hsmall
    · exact hq
  exact (Nat.mul_lt_mul_of_pos_right hsmall pos).not_ge (by simpa [pow_two, mul_assoc] using hlower)

private def weight₁ {q : ℕ} (x : Fin q × Fin q) : ℤ := (q : ℤ) * x.1.val - x.2.val

private def weight₂ {q : ℕ} (x : Fin q × Fin q) : ℤ := (x.1.val : ℤ) - x.2.val

private def weight₃ {q : ℕ} (x : Fin q × Fin q) : ℤ := (x.2.val : ℤ) - q * x.1.val

private theorem eq_of_weight_le {q : ℕ} {i j k x y z : Fin q}
    (a : weight₁ (x, y) ≤ weight₁ (i, j)) (b : weight₂ (y, z) ≤ weight₂ (j, k))
    (c : weight₃ (x, z) ≤ weight₃ (i, k)) : x = i ∧ y = j ∧ z = k := by
  simp only [weight₁, weight₂, weight₃] at a b c
  have gap (v w : Fin q) (h : v < w) : (q : ℤ) * v.val + q ≤ q * w.val := by
    have e := Nat.mul_le_mul_left q (show v.val + 1 ≤ w.val from h)
    rw [Nat.mul_add, Nat.mul_one] at e
    exact_mod_cast e
  have eq : x = i := by
    rcases lt_trichotomy x i with lo | eq | hi
    · have h := gap x i lo
      omega
    · exact eq
    · have h := gap i x hi
      omega
  subst x
  exact ⟨rfl, Fin.ext (by omega), Fin.ext (by omega)⟩

theorem sq_le_of_sliceBound_matMul {L : Type*} [Field L] {q d : ℕ}
    (h : SliceBound (matMul L q) d) : q ^ 2 ≤ d := by
  obtain ⟨I, J, M, _, _, _, hc, f, g, f', g', f'', g'', hT⟩ := h
  refine le_trans ?_ hc
  by_contra! hlt
  have hzero : ∀ x y z, linearOf f x = 0 → linearOf f' y = 0 → linearOf f'' z = 0 →
      ∑ a, ∑ b, ∑ c, x a * y b * z c * matMul L q a b c = 0 := by
    intro x y z hx hy hz
    have hx' : ∀ i, ∑ a, x a * f i a = 0 := fun i => congrFun hx i
    have hy' : ∀ j, ∑ b, y b * f' j b = 0 := fun j => congrFun hy j
    have hz' : ∀ l, ∑ c, z c * f'' l c = 0 := fun l => congrFun hz l
    simp only [hT, mul_add, sum_add_distrib]
    rw [split_first, split_second, split_third]
    simp [hx', hy', hz']
  obtain ⟨s₁, hs₁, p₁⟩ := exists_leadingIndex (linearOf f) weight₁
  obtain ⟨s₂, hs₂, p₂⟩ := exists_leadingIndex (linearOf f') weight₂
  obtain ⟨s₃, hs₃, p₃⟩ := exists_leadingIndex (linearOf f'') weight₃
  obtain ⟨i, j, k, hi, hj, hk⟩ := exists_uncovered s₁ s₂ s₃ (by omega)
  obtain ⟨x, hx, nx, mx⟩ := p₁ _ hi
  obtain ⟨y, hy, ny, my⟩ := p₂ _ hj
  obtain ⟨z, hz, nz, mz⟩ := p₃ _ hk
  have supp : ∀ a b c, x a * y b * z c * matMul L q a b c ≠ 0 →
      a = (i, j) ∧ b = (j, k) ∧ c = (i, k) := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ hne
    have hm := right_ne_zero_of_mul hne
    have hxyz := left_ne_zero_of_mul hne
    have hzc := right_ne_zero_of_mul hxyz
    have hxa := left_ne_zero_of_mul (left_ne_zero_of_mul hxyz)
    have hyb := right_ne_zero_of_mul (left_ne_zero_of_mul hxyz)
    have hcond : a₂ = b₁ ∧ b₂ = c₂ ∧ a₁ = c₁ := by
      by_contra hcond
      exact hm (ite_eq_right hcond)
    obtain ⟨rfl, rfl, rfl⟩ := hcond
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_weight_le (mx _ hxa) (my _ hyb) (mz _ hzc)
    exact ⟨rfl, rfl, rfl⟩
  have h₁ : ∀ a, a ≠ (i, j) → ∑ b, ∑ c, x a * y b * z c * matMul L q a b c = 0 :=
    fun a ha => sum_eq_zero fun b _ => sum_eq_zero fun c _ =>
      not_not.mp fun hne => ha (supp a b c hne).1
  have h₂ : ∀ b, b ≠ (j, k) → ∑ c, x (i, j) * y b * z c * matMul L q (i, j) b c = 0 :=
    fun b hb => sum_eq_zero fun c _ => not_not.mp fun hne => hb (supp _ b c hne).2.1
  have h₃ : ∀ c, c ≠ (i, k) → x (i, j) * y (j, k) * z c * matMul L q (i, j) (j, k) c = 0 :=
    fun c hc => not_not.mp fun hne => hc (supp _ _ c hne).2.2
  have one : matMul L q (i, j) (j, k) (i, k) = 1 := ite_eq_left ⟨rfl, rfl, rfl⟩
  have eq := hzero x y z hx hy hz
  rw [Fintype.sum_eq_single (i, j) h₁, Fintype.sum_eq_single (j, k) h₂,
    Fintype.sum_eq_single (i, k) h₃, one, mul_one] at eq
  exact mul_ne_zero (mul_ne_zero nx ny) nz eq

end

end B0021
