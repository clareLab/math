module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Star.Orthogonal
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace B0060

section Ring

variable {R : Type*} [Ring R]

theorem isStarProjection_list_prod [StarRing R] : ∀ (l : List R),
    (∀ x ∈ l, IsStarProjection x) → l.Pairwise Commute → IsStarProjection l.prod
  | [], _, _ => by simp
  | x :: l, hl, hc => by
    rw [List.pairwise_cons] at hc
    rw [List.prod_cons]
    exact (hl x (by simp)).mul
      (isStarProjection_list_prod l (fun y hy => hl y (by simp [hy])) hc.2)
      (Commute.list_prod_right l x hc.1)

theorem isStarProjection_sum_of_orth [StarRing R] {S : Type*} (s : Finset S) (p : S → R)
    (hp : ∀ a ∈ s, IsStarProjection (p a)) (ho : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → p a * p b = 0) :
    IsStarProjection (∑ a ∈ s, p a) :=
  IsStarProjection.sum hp fun a ha b hb hab =>
    ((hp a ha).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero (hp b hb).isSelfAdjoint).mpr
      (ho a ha b hb hab)

theorem prod_ofFn_sum : ∀ {l : ℕ} {S : Fin l → Type*} [∀ i, Fintype (S i)]
    (x : (i : Fin l) → S i → R),
    (List.ofFn fun i => ∑ a, x i a).prod =
      ∑ t : (i : Fin l) → S i, (List.ofFn fun i => x i (t i)).prod
  | 0, S, _, x => by simp
  | l + 1, S, _, x => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_sum (fun i => x i.succ), Finset.sum_mul_sum,
      ← Finset.sum_product', Finset.univ_product_univ]
    refine Fintype.sum_equiv (Fin.consEquiv S) _ _ fun q => ?_
    simp [Fin.consEquiv, List.ofFn_succ]

theorem prod_ofFn_mul_of_commute : ∀ {l : ℕ} (x y : Fin l → R), (∀ i j, Commute (x i) (y j)) →
    (List.ofFn fun i => x i * y i).prod = (List.ofFn x).prod * (List.ofFn y).prod
  | 0, x, y, _ => by simp
  | l + 1, x, y, h => by
    simp only [List.ofFn_succ, List.prod_cons]
    rw [prod_ofFn_mul_of_commute (fun i => x i.succ) (fun i => y i.succ) fun i j => h _ _]
    have hc : Commute (y 0) (List.ofFn fun i => x i.succ).prod :=
      Commute.list_prod_right _ _ fun z hz => by
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hz
        exact (h _ _).symm
    simp only [mul_assoc]
    rw [← mul_assoc (y 0), hc.eq, mul_assoc]

theorem mul_coarse_eq {S T : Type*} [Fintype S] [Fintype T] (p : S → R) (q : T → R)
    (hq : ∑ b, q b = 1) (f : S → T) (h : ∀ a b, b ≠ f a → p a * q b = 0) (a : S) :
    p a * q (f a) = p a := by
  calc p a * q (f a) = ∑ b, p a * q b :=
        (Finset.sum_eq_single (f a) (fun b _ hb => h a b hb)
          (fun h' => absurd (Finset.mem_univ _) h')).symm
    _ = p a := by rw [← Finset.mul_sum, hq, mul_one]

theorem coarse_eq {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T] (p : S → R) (q : T → R)
    (hp : ∑ a, p a = 1) (hq : ∑ b, q b = 1) (f : S → T) (h : ∀ a b, b ≠ f a → p a * q b = 0)
    (b : T) : q b = ∑ a with f a = b, p a := by
  calc q b = ∑ a, p a * q b := by rw [← Finset.sum_mul, hp, one_mul]
    _ = ∑ a with f a = b, p a * q b := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with hab
        · rfl
        · exact h a b (Ne.symm hab)
    _ = ∑ a with f a = b, p a := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← (Finset.mem_filter.mp ha).2]
        exact mul_coarse_eq p q hq f h a

theorem sum_mul_sum_of_orth {S : Type*} [DecidableEq S] (p : S → R)
    (hi : ∀ a, p a * p a = p a) (ho : ∀ a b, a ≠ b → p a * p b = 0) (U V : Finset S) :
    (∑ a ∈ U, p a) * (∑ a ∈ V, p a) = ∑ a ∈ U ∩ V, p a := by
  rw [Finset.sum_mul_sum]
  have h1 : ∀ a ∈ U, ∑ b ∈ V, p a * p b = if a ∈ V then p a else 0 := by
    intro a _
    split_ifs with ha
    · rw [Finset.sum_eq_single a (fun b _ hb => ho a b (Ne.symm hb)) (fun h => absurd ha h), hi]
    · exact Finset.sum_eq_zero fun b hb => ho a b fun hab => ha (hab ▸ hb)
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter]

theorem prod_ofFn_sum_filter {S : Type*} [Fintype S] [DecidableEq S] (p : S → R)
    (hi : ∀ a, p a * p a = p a) (ho : ∀ a b, a ≠ b → p a * p b = 0) (hs : ∑ a, p a = 1) :
    ∀ {l : ℕ} (U : Fin l → Finset S),
      (List.ofFn fun i => ∑ a ∈ U i, p a).prod = ∑ a with ∀ i, a ∈ U i, p a
  | 0, U => by simp [hs]
  | l + 1, U => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_sum_filter p hi ho hs (fun i => U i.succ),
      sum_mul_sum_of_orth p hi ho]
    congr 1
    ext a
    simp [Fin.forall_fin_succ]

end Ring

section CStar

variable {𝒜 : Type*} [CStarAlgebra 𝒜]

theorem mul_eq_zero_of_sum_eq_proj {S : Type*} [Fintype S] {p : S → 𝒜} {Q : 𝒜}
    (hp : ∀ a, IsStarProjection (p a)) (hs : ∑ a, p a = Q) (hQ : ∀ a, p a * Q = p a)
    {a b : S} (hab : a ≠ b) : p a * p b = 0 := by
  classical
  let _ := CStarAlgebra.spectralOrder 𝒜
  let _ := CStarAlgebra.spectralOrderedRing 𝒜
  have hsa : ∀ c, star (p c) = p c := fun c => (hp c).isSelfAdjoint.star_eq
  have hid : ∀ c, p c * p c = p c := fun c => (hp c).isIdempotentElem.eq
  have key : ∑ c ∈ Finset.univ.erase a, star (p c * p a) * (p c * p a) = 0 := by
    have h1 : ∀ c, star (p c * p a) * (p c * p a) = p a * p c * p a := by
      intro c
      rw [star_mul, hsa, hsa, mul_assoc, ← mul_assoc (p c) (p c), hid, mul_assoc]
    simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), hs, mul_sub, hQ a, hid, sub_self,
      zero_mul]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
    star_mul_self_nonneg (p c * p a)).mp key b hb
  have h3 : p b * p a = 0 := star_mul_self_eq_zero.mp h2
  calc p a * p b = star (p b * p a) := by rw [star_mul, hsa, hsa]
    _ = 0 := by rw [h3, star_zero]

theorem mul_eq_zero_of_sum_eq_one {S : Type*} [Fintype S] {p : S → 𝒜}
    (hp : ∀ a, IsStarProjection (p a)) (hs : ∑ a, p a = 1) {a b : S} (hab : a ≠ b) :
    p a * p b = 0 :=
  mul_eq_zero_of_sum_eq_proj hp hs (fun _ => mul_one _) hab

end CStar

end B0060
