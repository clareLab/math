module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

namespace B0050

open Polynomial Finset

theorem choose_two_mul (x : ℕ) : (x + 1).choose 2 * 2 = x * (x + 1) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right, add_mul, ih]
    ring

theorem choose_three_mul (x : ℕ) : (x + 2).choose 3 * 6 = x * (x + 1) * (x + 2) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [show x + 1 + 2 = x + 2 + 1 by ring, Nat.choose_succ_succ', add_mul, ih]
    have h := choose_two_mul (x + 1)
    nlinarith [h]

theorem choose_two_add_le (a b : ℕ) :
    (a + 1).choose 2 + (b + 1).choose 2 ≤ (a + b + 1).choose 2 := by
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2 by norm_num)
  rw [add_mul, choose_two_mul, choose_two_mul, choose_two_mul]
  have : (a + b) * (a + b + 1) = a * (a + 1) + b * (b + 1) + 2 * a * b := by ring
  rw [this]
  exact Nat.le_add_right _ _

theorem choose_three_add_le (a b : ℕ) :
    (a + 2).choose 3 + (b + 2).choose 3 ≤ (a + b + 2).choose 3 := by
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 6 by norm_num)
  rw [add_mul, choose_three_mul, choose_three_mul, choose_three_mul]
  have : (a + b) * (a + b + 1) * (a + b + 2) =
      a * (a + 1) * (a + 2) + b * (b + 1) * (b + 2) + 3 * a * b * (a + b + 2) := by ring
  rw [this]
  exact Nat.le_add_right _ _

theorem sum_range_id_eq_choose (E : ℕ) : ∑ j ∈ range (E + 1), j = (E + 1).choose 2 := by
  rw [sum_range_id, Nat.choose_two_right]

theorem sum_range_mul_eq_choose (E : ℕ) :
    ∑ j ∈ range (E + 1), (E - j + 1) * j = (E + 2).choose 3 := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [sum_range_succ, Nat.sub_self, zero_add, one_mul]
    have h : ∑ j ∈ range (E + 1), (E + 1 - j + 1) * j =
        ∑ j ∈ range (E + 1), ((E - j + 1) * j + j) :=
      sum_congr rfl fun j hj => by
        rw [mem_range] at hj
        rw [show E + 1 - j + 1 = (E - j + 1) + 1 by omega, add_mul, one_mul]
    rw [h, sum_add_distrib, ih, sum_range_id_eq_choose,
      show E + 1 + 2 = E + 2 + 1 by ring, Nat.choose_succ_succ' (E + 2) 2,
      show E + 2 = E + 1 + 1 by ring, Nat.choose_succ_succ' (E + 1) 1, Nat.choose_one_right]
    ring

theorem mul_le_of_superadditive (g : ℕ → ℕ) (h0 : g 0 = 0) (hsup : ∀ a b, g a + g b ≤ g (a + b))
    (d E : ℕ) : d * g E ≤ g (d * E) := by
  induction d with
  | zero => simp [h0]
  | succ d ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (Nat.add_le_add_right ih _).trans (hsup _ _)

theorem sum_le_of_superadditive {α : Type*} (g : ℕ → ℕ) (h0 : g 0 = 0)
    (hsup : ∀ a b, g a + g b ≤ g (a + b)) (S : Finset α) (d E : α → ℕ) :
    ∑ a ∈ S, d a * g (E a) ≤ g (∑ a ∈ S, d a * E a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [h0]
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (Nat.add_le_add (mul_le_of_superadditive g h0 hsup _ _) ih).trans (hsup _ _)

variable {F : Type*} [Field F]

theorem isCoprime_of_monic_of_ne {p q : F[X]} (hp : p.Monic) (hpi : Irreducible p) (hq : q.Monic)
    (hqi : Irreducible q) (hne : p ≠ q) : IsCoprime p q :=
  hpi.coprime_iff_not_dvd.mpr fun hd =>
    hne (eq_of_monic_of_associated hp hq (hpi.associated_of_dvd hqi hd))

theorem sum_natDegree_mul_le (μ : F[X]) (hμ : μ ≠ 0) (S : Finset F[X])
    (hS : ∀ π ∈ S, π.Monic ∧ Irreducible π) (E : F[X] → ℕ) (hE : ∀ π ∈ S, π ^ E π ∣ μ) :
    ∑ π ∈ S, π.natDegree * E π ≤ μ.natDegree := by
  have hprod : (∏ π ∈ S, π ^ E π) ∣ μ := by
    refine Finset.prod_dvd_of_coprime (fun π hπ π' hπ' hne => ?_) hE
    exact (isCoprime_of_monic_of_ne (hS π hπ).1 (hS π hπ).2 (hS π' hπ').1 (hS π' hπ').2 hne).pow
  have h := natDegree_le_of_dvd hprod hμ
  rw [natDegree_prod_of_monic _ _ (fun π hπ => (hS π hπ).1.pow _)] at h
  simpa [natDegree_pow, mul_comm] using h

open Classical in
theorem sum_natDegree_le {ι : Type*} [Fintype ι] (p : ι → F[X]) (e : ι → ℕ)
    (hp : ∀ i, (p i).Monic ∧ Irreducible (p i)) (μ : F[X]) (hμ : μ ≠ 0)
    (hdvd : ∀ i, p i ^ e i ∣ μ) (g : ℕ → ℕ) (h0 : g 0 = 0)
    (hsup : ∀ a b, g a + g b ≤ g (a + b)) (hmono : Monotone g) (c : ℕ → ℕ → ℕ)
    (hc : ∀ E, ∑ j ∈ range (E + 1), c E j * j ≤ g E) (L : Finset ι)
    (hL : ∀ i, (L.filter (fun k => p k = p i ∧ e k = e i)).card ≤
      c ((univ.filter (fun k => p k = p i)).sup e) (e i)) :
    ∑ k ∈ L, (p k ^ e k).natDegree ≤ g μ.natDegree := by
  set τ : ι → F[X] × ℕ := fun k => (p k, e k)
  set Emax : F[X] → ℕ := fun π => (univ.filter (fun k => p k = π)).sup e
  set G : F[X] × ℕ → ℕ := fun t => c (Emax t.1) t.2 * (t.2 * t.1.natDegree)
  have hA : ∑ k ∈ L, (p k ^ e k).natDegree ≤ ∑ t ∈ univ.image τ, G t := by
    rw [← sum_fiberwise_of_maps_to (s := L) (t := univ.image τ) (g := τ)
      (fun k _ => mem_image_of_mem τ (mem_univ k))]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨i, -, rfl⟩ := mem_image.mp ht
    have hw : ∀ k ∈ L.filter (fun k => τ k = τ i),
        (p k ^ e k).natDegree = e i * (p i).natDegree := fun k hk => by
      have h := (mem_filter.mp hk).2
      simp only [τ, Prod.ext_iff] at h
      rw [natDegree_pow, h.1, h.2]
    have hf : L.filter (fun a => τ a = τ i) = L.filter (fun k => p k = p i ∧ e k = e i) :=
      filter_congr fun k _ => by simp [τ, Prod.ext_iff]
    rw [sum_congr rfl hw, sum_const, smul_eq_mul, hf]
    exact Nat.mul_le_mul_right _ (hL i)
  have hB : ∑ t ∈ univ.image τ, G t =
      ∑ π ∈ univ.image p, ∑ t ∈ (univ.image τ).filter (fun t => t.1 = π), G t :=
    (sum_fiberwise_of_maps_to (fun t ht => by
      obtain ⟨i, -, rfl⟩ := mem_image.mp ht
      exact mem_image_of_mem p (mem_univ i)) G).symm
  have hC : ∀ π ∈ univ.image p,
      ∑ t ∈ (univ.image τ).filter (fun t => t.1 = π), G t ≤ π.natDegree * g (Emax π) := by
    intro π _
    have hinj : Set.InjOn Prod.snd
        (↑((univ.image τ).filter (fun t => t.1 = π)) : Set (F[X] × ℕ)) := by
      intro t ht t' ht' h
      have h1 := (mem_filter.mp ht).2
      have h2 := (mem_filter.mp ht').2
      exact Prod.ext (h1.trans h2.symm) h
    have hG : ∀ t ∈ (univ.image τ).filter (fun t => t.1 = π),
        G t = π.natDegree * (c (Emax π) t.2 * t.2) := fun t ht => by
      have h1 := (mem_filter.mp ht).2
      simp only [G, h1]
      ring
    rw [sum_congr rfl hG, ← mul_sum, ← sum_image (f := fun j => c (Emax π) j * j) hinj]
    refine Nat.mul_le_mul_left _ ((sum_le_sum_of_subset ?_).trans (hc (Emax π)))
    intro j hj
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hj
    obtain ⟨htτ, htπ⟩ := mem_filter.mp ht
    obtain ⟨k, -, rfl⟩ := mem_image.mp htτ
    rw [mem_range, Nat.lt_succ_iff]
    exact le_sup (f := e) (mem_filter.mpr ⟨mem_univ k, htπ⟩)
  have hD : ∑ π ∈ univ.image p, π.natDegree * Emax π ≤ μ.natDegree := by
    refine sum_natDegree_mul_le μ hμ _ (fun π hπ => ?_) Emax (fun π hπ => ?_)
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hπ
      exact hp i
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hπ
      obtain ⟨k, hk, hke⟩ := exists_mem_eq_sup (univ.filter (fun k => p k = p i))
        ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩ e
      have hpk := (mem_filter.mp hk).2
      simp only [Emax]
      rw [hke, ← hpk]
      exact hdvd k
  calc ∑ k ∈ L, (p k ^ e k).natDegree ≤ ∑ t ∈ univ.image τ, G t := hA
    _ = _ := hB
    _ ≤ ∑ π ∈ univ.image p, π.natDegree * g (Emax π) := sum_le_sum hC
    _ ≤ g (∑ π ∈ univ.image p, π.natDegree * Emax π) :=
      sum_le_of_superadditive g h0 hsup _ _ _
    _ ≤ g μ.natDegree := hmono hD

end B0050
