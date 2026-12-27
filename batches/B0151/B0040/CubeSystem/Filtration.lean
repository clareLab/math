module

public import B0040.CubeSystem.Steinberg
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

namespace B0040

open scoped commutatorElement

section ListProd

variable {Q ι : Type*} [Group Q]

theorem list_prod_mul_comm (f : ι → Q) (hf : ∀ i j, Commute (f i) (f j)) (t s : ι → ℤ) :
    ∀ L : List ι, (L.map fun i => f i ^ t i).prod * (L.map fun i => f i ^ s i).prod =
      (L.map fun i => f i ^ (t i + s i)).prod
  | [] => by simp
  | i :: L => by
    simp only [List.map_cons, List.prod_cons]
    rw [← list_prod_mul_comm f hf t s L, zpow_add]
    have hc : Commute (L.map fun j => f j ^ t j).prod (f i ^ s i) :=
      Commute.list_prod_left _ _ fun x hx => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
        exact ((hf j i).zpow_left _).zpow_right _
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc, hc.eq, mul_assoc]

theorem list_prod_zpow_zero (f : ι → Q) (L : List ι) :
    (L.map fun i => f i ^ (0 : ℤ)).prod = 1 := by
  simp

theorem list_prod_single [DecidableEq ι] (f : ι → Q) (i₀ : ι) (k : ℤ) :
    ∀ L : List ι, L.Nodup → i₀ ∈ L →
      (L.map fun i => f i ^ (if i = i₀ then k else 0)).prod = f i₀ ^ k
  | [], _, h => absurd h List.not_mem_nil
  | i :: L, hn, h => by
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.prod_cons]
    by_cases hi : i = i₀
    · subst hi
      have hrest : (L.map fun j => f j ^ (if j = i then k else 0)).prod = 1 := by
        refine List.prod_eq_one fun x hx => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hji : j ≠ i := fun e => hn.1 (e ▸ hj)
        simp [hji]
      rw [hrest]
      simp
    · rw [list_prod_single f i₀ k L hn.2 ((List.mem_cons.mp h).resolve_left (Ne.symm hi))]
      simp [hi]

end ListProd

variable {p : ℕ}

def filtG (p m : ℕ) : Subgroup (G p) :=
  Subgroup.closure {g | ∃ a b : Co p, a.card < b.card ∧ a.card + m ≤ b.card ∧ g = Y a b}

theorem Y_mem_filtG {m : ℕ} {a b : Co p} (hab : a.card < b.card) (h : a.card + m ≤ b.card) :
    Y a b ∈ filtG p m :=
  Subgroup.subset_closure ⟨a, b, hab, h, rfl⟩

theorem filtG_top : filtG p 1 = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨e, rfl⟩
  have h := Y_mem_filtG (m := 1) (show e.1.1.card < e.1.2.card by have := e.2; omega)
    (by have := e.2; omega)
  rwa [Y_arr e.2] at h

theorem filtG_bot : filtG p (p + 1) = ⊥ := by
  rw [eq_bot_iff, filtG, Subgroup.closure_le]
  rintro _ ⟨a, b, -, h, rfl⟩
  have := card_le_p b
  omega

theorem conj_y_mem_filtG (hp : 3 ≤ p) {m : ℕ} (e : Arr p) {a b : Co p} (hab : a.card < b.card)
    (hm : a.card + m ≤ b.card) : y e * Y a b * (y e)⁻¹ ∈ filtG p m := by
  have he : e.1.1.card < e.1.2.card := by have := e.2; omega
  have hy : y e = Y e.1.1 e.1.2 := (Y_arr e.2).symm
  by_cases h1 : e.1.2 = a
  · have he' : e.1.1.card < a.card := h1 ▸ he
    rw [conj_eq_comm_mul, hy, h1, Y_mid hp he' hab]
    exact mul_mem (Y_mem_filtG (by omega) (by omega)) (Y_mem_filtG hab hm)
  · by_cases h2 : e.1.1 = b
    · have he' : b.card < e.1.2.card := h2 ▸ he
      rw [conj_eq_comm_mul, hy, h2, ← commutatorElement_inv, Y_mid hp hab he']
      exact mul_mem (inv_mem (Y_mem_filtG (by omega) (by omega))) (Y_mem_filtG hab hm)
    · rw [hy, (Y_commute hp he hab h1 h2).eq, mul_inv_cancel_right]
      exact Y_mem_filtG hab hm

theorem conj_mem_filtG (hp : 3 ≤ p) (m : ℕ) (g : G p) :
    ∀ x ∈ filtG p m, g * x * g⁻¹ ∈ filtG p m := by
  have step : ∀ e : Arr p, ∀ x ∈ filtG p m, y e * x * (y e)⁻¹ ∈ filtG p m := by
    intro e x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, b, hab, hm, rfl⟩ := hx
      exact conj_y_mem_filtG hp e hab hm
    | one => simp
    | mul x z _ _ hx hz =>
      have h : y e * (x * z) * (y e)⁻¹ = (y e * x * (y e)⁻¹) * (y e * z * (y e)⁻¹) := by group
      rw [h]
      exact mul_mem hx hz
    | inv x _ hx =>
      have h : y e * x⁻¹ * (y e)⁻¹ = (y e * x * (y e)⁻¹)⁻¹ := by group
      rw [h]
      exact inv_mem hx
  have stepPow : ∀ e : Arr p, ∀ n : ℕ, ∀ x ∈ filtG p m, y e ^ n * x * (y e ^ n)⁻¹ ∈ filtG p m := by
    intro e n
    induction n with
    | zero =>
      intro x hx
      simpa using hx
    | succ n ih =>
      intro x hx
      have h : y e ^ (n + 1) * x * (y e ^ (n + 1))⁻¹ =
          y e * (y e ^ n * x * (y e ^ n)⁻¹) * (y e)⁻¹ := by group
      rw [h]
      exact step e _ (ih x hx)
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of : Arr p → G p)) := by
    rw [PresentedGroup.closure_range_of]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction'' with
  | mem g hg =>
    obtain ⟨e, rfl⟩ := hg
    exact step e
  | inv_mem g hg =>
    obtain ⟨e, rfl⟩ := hg
    intro x hx
    have hinv : (y e)⁻¹ = y e ^ (p - 1) := (eq_inv_of_mul_eq_one_left (by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), y_pow])).symm
    show (y e)⁻¹ * x * ((y e)⁻¹)⁻¹ ∈ filtG p m
    rw [hinv]
    exact stepPow e (p - 1) x hx
  | one =>
    intro x hx
    simpa using hx
  | mul g h _ _ hg hh =>
    intro x hx
    have e : g * h * x * (g * h)⁻¹ = g * (h * x * h⁻¹) * g⁻¹ := by group
    rw [e]
    exact hg _ (hh x hx)

theorem filtG_normal (hp : 3 ≤ p) (m : ℕ) : (filtG p m).Normal :=
  ⟨fun x hx g => conj_mem_filtG hp m g x hx⟩

theorem comm_mem_filtG (hp : 3 ≤ p) {m : ℕ} (hm : 1 ≤ m) {a b c d : Co p}
    (hab : a.card + m ≤ b.card) (hcd : c.card + m ≤ d.card) :
    ⁅Y a b, Y c d⁆ ∈ filtG p (m + 1) := by
  by_cases h1 : b = c
  · subst h1
    rw [Y_mid hp (by omega) (by omega)]
    exact Y_mem_filtG (by omega) (by omega)
  · by_cases h2 : a = d
    · subst h2
      rw [← commutatorElement_inv, Y_mid hp (by omega) (by omega)]
      exact inv_mem (Y_mem_filtG (by omega) (by omega))
    · rw [commutatorElement_eq_one_iff_commute.mpr
        (Y_commute hp (by omega) (by omega) h1 h2)]
      exact one_mem _

abbrev PL (p m : ℕ) := {e : Co p × Co p // e.1.card + m = e.2.card}

noncomputable def prodY (m : ℕ) (t : PL p m → ℤ) : G p :=
  ((Finset.univ : Finset (PL p m)).toList.map fun e => Y e.1.1 e.1.2 ^ t e).prod

theorem filtG_rep (hp : 3 ≤ p) {m : ℕ} (hm : 1 ≤ m) {g : G p} (hg : g ∈ filtG p m) :
    ∃ t : PL p m → ℤ, g * (prodY m t)⁻¹ ∈ filtG p (m + 1) := by
  have := filtG_normal hp (m + 1)
  set π := QuotientGroup.mk' (filtG p (m + 1)) with hπ
  set L := (Finset.univ : Finset (PL p m)).toList with hL
  have hLn : L.Nodup := Finset.nodup_toList _
  have hLm : ∀ e, e ∈ L := fun e => Finset.mem_toList.mpr (Finset.mem_univ e)
  set f : PL p m → G p ⧸ filtG p (m + 1) := fun e => π (Y e.1.1 e.1.2) with hf
  have hcomm : ∀ i j, Commute (f i) (f j) := by
    intro i j
    rw [← commutatorElement_eq_one_iff_commute, hf, ← map_commutatorElement,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact comm_mem_filtG hp hm i.2.le j.2.le
  have hprod : ∀ t : PL p m → ℤ, π (prodY m t) = (L.map fun e => f e ^ t e).prod := by
    intro t
    rw [prodY, map_list_prod, List.map_map]
    rfl
  suffices h : ∃ t : PL p m → ℤ, π g = (L.map fun e => f e ^ t e).prod by
    obtain ⟨t, ht⟩ := h
    refine ⟨t, ?_⟩
    rw [← hprod, hπ, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_iff_div_mem, div_eq_mul_inv] at ht
    exact ht
  have gen : ∀ x ∈ {g | ∃ a b : Co p, a.card < b.card ∧ a.card + m ≤ b.card ∧ g = Y a b},
      ∀ k : ℤ, ∃ t : PL p m → ℤ, π x ^ k = (L.map fun e => f e ^ t e).prod := by
    rintro _ ⟨a, b, hab, hm', rfl⟩ k
    by_cases heq : a.card + m = b.card
    · refine ⟨fun e => if e = ⟨(a, b), heq⟩ then k else 0, ?_⟩
      rw [list_prod_single f _ k L hLn (hLm _)]
    · refine ⟨fun _ => 0, ?_⟩
      rw [list_prod_zpow_zero f L, hπ, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff _).mpr (Y_mem_filtG hab (by omega)), one_zpow]
  induction hg using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨t, ht⟩ := gen x hx 1
    exact ⟨t, by rwa [zpow_one] at ht⟩
  | inv_mem x hx =>
    obtain ⟨t, ht⟩ := gen x hx (-1)
    exact ⟨t, by rwa [zpow_neg_one, ← map_inv] at ht⟩
  | one => exact ⟨fun _ => 0, by rw [map_one, list_prod_zpow_zero]⟩
  | mul x z _ _ hx hz =>
    obtain ⟨t, ht⟩ := hx
    obtain ⟨s, hs⟩ := hz
    exact ⟨t + s, by rw [map_mul, ht, hs]; exact list_prod_mul_comm f hcomm t s L⟩

end B0040
