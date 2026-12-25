module

public import B0113.Merge
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace B0113

open Finset

theorem sum_pow_agree {A : Type} [Fintype A] [DecidableEq A] (x : Word A) :
    ∑ z : Word A, 3 ^ (univ.filter fun i => z i = x i).card = 4 ^ Fintype.card A := by
  have h1 : ∀ z : Word A, 3 ^ (univ.filter fun i => z i = x i).card =
      ∏ i, (if z i = x i then 3 else 1) := by
    intro z
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  simp only [h1]
  rw [← Fintype.prod_sum (fun i c => if c = x i then (3 : ℕ) else 1)]
  have h2 : ∀ i, ∑ c : Bool, (if c = x i then (3 : ℕ) else 1) = 4 := by
    intro i
    cases x i <;> simp
  simp only [h2, prod_const, card_univ]

theorem two_pow_le_three_pow {k n : ℕ} (hk : 6 * k ≤ n) : 2 ^ (k + n) ≤ 3 ^ (n - n / 4) := by
  have h1 : (2 ^ (k + n)) ^ 24 ≤ (3 ^ (n - n / 4)) ^ 24 := by
    rw [← pow_mul, ← pow_mul]
    calc 2 ^ ((k + n) * 24) ≤ 2 ^ (28 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ 28) ^ n := by rw [pow_mul]
      _ ≤ (3 ^ 18) ^ n := Nat.pow_le_pow_left (by norm_num) n
      _ = 3 ^ (18 * n) := by rw [pow_mul]
      _ ≤ 3 ^ ((n - n / 4) * 24) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h1

theorem exists_far_word {A : Type} [Fintype A] [DecidableEq A] (P : Finset (Word A)) {k : ℕ}
    (hP : P.card < 2 ^ k) (hk : 6 * k ≤ Fintype.card A) :
    ∃ z : Word A, ∀ x ∈ P, Fintype.card A / 4 < (univ.filter fun i => z i ≠ x i).card := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card A = n := ⟨_, rfl⟩
  rw [hn] at hk ⊢
  by_contra hno
  push Not at hno
  let ball : Word A → Finset (Word A) := fun x =>
    univ.filter fun z => (univ.filter fun i => z i ≠ x i).card ≤ n / 4
  have hcover : (univ : Finset (Word A)) ⊆ P.biUnion ball := by
    intro z _
    obtain ⟨x, hx, hd⟩ := hno z
    exact mem_biUnion.mpr ⟨x, hx, by simp [ball, hd]⟩
  have hball : ∀ x, (ball x).card * 3 ^ (n - n / 4) ≤ 4 ^ n := by
    intro x
    have hsum := sum_pow_agree x
    rw [hn] at hsum
    rw [← hsum, card_eq_sum_ones, sum_mul, one_mul]
    refine le_trans (sum_le_sum fun z hz => ?_)
      (sum_le_sum_of_subset (f := fun z => 3 ^ (univ.filter fun i => z i = x i).card)
        (subset_univ (ball x)))
    have hd := (mem_filter.mp hz).2
    have hs := card_filter_add_card_filter_not (s := (univ : Finset A)) (fun i => z i = x i)
    rw [card_univ, hn] at hs
    exact Nat.pow_le_pow_right (by norm_num) (by
      have : (univ.filter fun i => ¬ z i = x i).card =
          (univ.filter fun i => z i ≠ x i).card := rfl
      omega)
  have hcard : 2 ^ n * 3 ^ (n - n / 4) ≤ P.card * 4 ^ n := by
    have h1 : 2 ^ n ≤ ∑ x ∈ P, (ball x).card := by
      have := (card_le_card hcover).trans card_biUnion_le
      simp only [card_univ, Fintype.card_fun, Fintype.card_bool, hn] at this
      exact this
    calc 2 ^ n * 3 ^ (n - n / 4) ≤ (∑ x ∈ P, (ball x).card) * 3 ^ (n - n / 4) :=
          Nat.mul_le_mul_right _ h1
      _ = ∑ x ∈ P, (ball x).card * 3 ^ (n - n / 4) := sum_mul _ _ _
      _ ≤ ∑ _x ∈ P, 4 ^ n := sum_le_sum fun x _ => hball x
      _ = P.card * 4 ^ n := by rw [sum_const, smul_eq_mul]
  have h4 : (4 : ℕ) ^ n = 2 ^ n * 2 ^ n := by
    calc (4 : ℕ) ^ n = (2 * 2) ^ n := by norm_num
      _ = 2 ^ n * 2 ^ n := mul_pow 2 2 n
  rw [h4, mul_comm (P.card), mul_assoc] at hcard
  have h5 : 3 ^ (n - n / 4) ≤ 2 ^ n * P.card :=
    Nat.le_of_mul_le_mul_left hcard (by positivity)
  have h6 : 2 ^ n * P.card < 2 ^ (k + n) := by
    rw [pow_add, mul_comm (2 ^ k)]
    exact Nat.mul_lt_mul_of_pos_left hP (by positivity)
  have := two_pow_le_three_pow hk
  omega

def groupMajority {I A : Type} {c : ℕ} (u : A × Fin c → I) (y : Word I) : Word A :=
  fun l => decide (c ≤ 2 * (univ.filter fun μ : Fin c => y (u (l, μ)) = true).card)

theorem groupMajority_congr {I A : Type} {c : ℕ} {u : A × Fin c → I} {y y' : Word I}
    (h : ∀ p, y (u p) = y' (u p)) : groupMajority u y = groupMajority u y' := by
  funext l
  simp only [groupMajority]
  rw [filter_congr fun μ _ => by rw [h (l, μ)]]

theorem farFamily_of_labels {I Y A K : Type} [Fintype I] [DecidableEq I] [Fintype Y]
    [DecidableEq Y]
    [Fintype A] [DecidableEq A] {w c Q k kf : ℕ} (e : K → I × Word A → Y)
    (he : ∀ a, Function.Injective (e a)) (proj : Y → I × Word A)
    (hproj : ∀ a p, proj (e a p) = p) (u : A × Fin c → I) (hu : Function.Injective u)
    (B : Finset I) (huB : ∀ p, u p ∉ B) (D : Finset Y) (hD : ∀ y ∈ D, (proj y).1 ∈ B)
    (α : K → Word Y → Fin w ↪ Y)
    (hlabel : ∀ a x j, (proj (α a x j)).2 =
      groupMajority u (fun i => x (e a (i, fun _ => false))))
    (hQ : Q < 2 ^ k) (hk : 6 * k ≤ Fintype.card A)
    (hkf : kf ≤ (Fintype.card A / 4 + 1) * ((c + 1) / 2)) :
    FarFamily α (fun a => univ.image (e a)) D kf Q := by
  intro S hS
  obtain ⟨ζ, hζ⟩ := exists_far_word (S.image fun s => (proj s).2)
    (card_image_le.trans_lt (hS.trans_lt hQ)) hk
  let z : Word Y := fun y => if h : ∃ p, u p = (proj y).1 then ζ h.choose.1 else false
  refine ⟨z, fun a x j hj => ?_⟩
  set τ := groupMajority u (fun i => x (e a (i, fun _ => false))) with hτ
  have hτP : τ ∈ S.image fun s => (proj s).2 := mem_image.mpr ⟨_, hj, hlabel a x j⟩
  have hfar := hζ τ hτP
  let cell : A × Fin c → Y := fun p => e a (u p, fun _ => false)
  have hcell : Function.Injective cell := by
    intro p p' hpp
    exact hu (Prod.ext_iff.mp (he a hpp)).1
  have hzcell : ∀ p, z (cell p) = ζ p.1 := by
    intro p
    have hex : ∃ p', u p' = (proj (cell p)).1 := ⟨p, by simp [cell, hproj]⟩
    simp only [z]
    rw [dite_eq_left hex]
    have : hex.choose = p := hu (hex.choose_spec.trans (by simp [cell, hproj]))
    rw [this]
  let Λ := univ.filter fun l => ζ l ≠ τ l
  let W := (Λ ×ˢ (univ : Finset (Fin c))).filter fun p => x (cell p) ≠ ζ p.1
  have hWsub : W.image cell ⊆ ((univ.image (e a)) \ D).filter fun i => x i ≠ z i := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _), fun hD' => ?_⟩, ?_⟩
    · have := hD _ hD'
      simp only [cell, hproj] at this
      exact huB p this
    · rw [hzcell]
      exact (mem_filter.mp hp).2
  have hgroup : ∀ l ∈ Λ, (c + 1) / 2 ≤
      (univ.filter fun μ : Fin c => x (cell (l, μ)) ≠ ζ l).card := by
    intro l hl
    have hl' := (mem_filter.mp hl).2
    have hs := card_filter_add_card_filter_not (s := (univ : Finset (Fin c)))
      (fun μ => x (cell (l, μ)) = true)
    simp only [card_univ, Fintype.card_fin] at hs
    have hτl : τ l = decide (c ≤ 2 * (univ.filter fun μ : Fin c =>
        x (cell (l, μ)) = true).card) := rfl
    cases hζl : ζ l with
    | false =>
      rw [hζl] at hl'
      have ht : τ l = true := by simpa using hl'.symm
      rw [hτl, decide_eq_true_iff] at ht
      have e1 : (univ.filter fun μ : Fin c => x (cell (l, μ)) ≠ false) =
          univ.filter fun μ : Fin c => x (cell (l, μ)) = true := by
        simp
      rw [e1]
      omega
    | true =>
      rw [hζl] at hl'
      have ht : τ l = false := by simpa using hl'.symm
      rw [hτl, decide_eq_false_iff_not] at ht
      have e1 : (univ.filter fun μ : Fin c => x (cell (l, μ)) ≠ true) =
          univ.filter fun μ : Fin c => ¬ x (cell (l, μ)) = true := rfl
      rw [e1]
      omega
  have hWcard : W.card = ∑ l ∈ Λ, (univ.filter fun μ : Fin c => x (cell (l, μ)) ≠ ζ l).card := by
    simp only [W, card_filter, sum_product]
  have hΛ : Fintype.card A / 4 + 1 ≤ Λ.card := by
    have : (univ.filter fun i => ζ i ≠ τ i).card = Λ.card := rfl
    omega
  calc kf ≤ (Fintype.card A / 4 + 1) * ((c + 1) / 2) := hkf
    _ ≤ Λ.card * ((c + 1) / 2) := Nat.mul_le_mul_right _ hΛ
    _ = ∑ _l ∈ Λ, (c + 1) / 2 := by rw [sum_const, smul_eq_mul]
    _ ≤ W.card := by rw [hWcard]; exact sum_le_sum hgroup
    _ = (W.image cell).card := (card_image_of_injective _ hcell).symm
    _ ≤ _ := card_le_card hWsub

end B0113
