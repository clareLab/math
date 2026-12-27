module

public import B0163.Abelian.Box
public import B0163.Abelian.Operators
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.CharP.Defs

@[expose] public section

namespace B0163

open Finset

theorem exists_cast_ne_zero (k : Type*) [Field k] (N : ℕ) : ∃ M, N ≤ M ∧ (M : k) ≠ 0 := by
  by_cases h : ringChar k = 0
  · refine ⟨N + 1, by omega, fun h' => ?_⟩
    rw [ringChar.spec, h, zero_dvd_iff] at h'
    omega
  · refine ⟨ringChar k * (N + 1) + 1, ?_, fun h' => ?_⟩
    · have := Nat.pos_of_ne_zero h
      nlinarith
    · rw [ringChar.spec] at h'
      have h1 := (Nat.dvd_add_right (dvd_mul_right (ringChar k) (N + 1))).1 h'
      have h2 : ((1 : ℕ) : k) = 0 := (ringChar.spec k 1).2 h1
      simp at h2

variable {r : ℕ} {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]

variable (r F) in
def reduction (M : ℕ) : (Fin r → ℤ) × F →+ (Fin r → ZMod M) × F where
  toFun u := (fun i => (u.1 i : ZMod M), u.2)
  map_zero' := by
    refine Prod.ext (funext fun i => ?_) rfl
    simp
  map_add' u v := by
    refine Prod.ext (funext fun i => ?_) rfl
    simp

variable (r F) in
def symmetricLift (M : ℕ) (z : (Fin r → ZMod M) × F) : (Fin r → ℤ) × F :=
  (fun i => (z.1 i).valMinAbs, z.2)

omit [Fintype F] [DecidableEq F] in
theorem reduction_apply (M : ℕ) (u : (Fin r → ℤ) × F) :
    reduction r F M u = (fun i => (u.1 i : ZMod M), u.2) := rfl

omit [Fintype F] [DecidableEq F] in
theorem reduction_symmetricLift (M : ℕ) (z : (Fin r → ZMod M) × F) :
    reduction r F M (symmetricLift r F M z) = z := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp [reduction_apply, symmetricLift, ZMod.coe_valMinAbs]

omit [DecidableEq F] in
theorem reduction_injOn {M B : ℕ} (hM : 2 * B < M) {u v : (Fin r → ℤ) × F}
    (hu : u ∈ box r F B) (hv : v ∈ box r F B) (h : reduction r F M u = reduction r F M v) :
    u = v := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  refine Prod.ext (funext fun i => ?_) h2
  have hi := congrFun h1 i
  change ((u.1 i : ℤ) : ZMod M) = ((v.1 i : ℤ) : ZMod M) at hi
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
  have hu' := mem_box.1 hu i
  have hv' := mem_box.1 hv i
  rw [abs_le] at hu' hv'
  have := Int.eq_zero_of_abs_lt_dvd hi (abs_lt.2 ⟨by omega, by omega⟩)
  omega

theorem card_filter_valMinAbs_add_ne_le {M : ℕ} [NeZero M] (n : ℤ) :
    (univ.filter fun t : ZMod M => (t + (n : ZMod M)).valMinAbs ≠ t.valMinAbs + n).card ≤
      n.natAbs := by
  set c : ℤ := if 0 ≤ n then (M : ℤ) / 2 else (-(M : ℤ) - 2 * n) / 2 with hc
  have hsub : (univ.filter fun t : ZMod M => (t + (n : ZMod M)).valMinAbs ≠ t.valMinAbs + n).image
      ZMod.valMinAbs ⊆ Ioc (c - n.natAbs) c := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hv
    have ht' := (mem_filter.1 ht).2
    have h1 := t.valMinAbs_mem_Ioc
    have h2 : ¬ ((t.valMinAbs + n) * 2 ∈ Set.Ioc (-(M : ℤ)) M) := fun h3 =>
      ht' ((ZMod.valMinAbs_spec (t + (n : ZMod M)) (t.valMinAbs + n)).2 ⟨by simp, h3⟩)
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at h1 h2
    rw [mem_Ioc]
    rcases le_or_gt 0 n with hn | hn
    · rw [ite_eq_left hn] at hc
      omega
    · rw [ite_eq_right (not_le.2 hn)] at hc
      omega
  have hinj : Function.Injective (ZMod.valMinAbs : ZMod M → ℤ) := fun a b hab => by
    rw [← ZMod.coe_valMinAbs a, hab, ZMod.coe_valMinAbs]
  rw [← card_image_of_injective _ hinj]
  refine (card_le_card hsub).trans ?_
  rw [Int.card_Ioc]
  omega

theorem card_carrySet_le {M B : ℕ} [NeZero M] {u : (Fin r → ℤ) × F} (hu : u ∈ box r F B) :
    (carrySet (reduction r F M) (symmetricLift r F M) u).card ≤
      r * B * M ^ (r - 1) * Fintype.card F := by
  classical
  set T : Fin r → Finset (ZMod M) := fun i =>
    univ.filter fun t : ZMod M => (t + ((u.1 i : ℤ) : ZMod M)).valMinAbs ≠ t.valMinAbs + u.1 i
    with hT
  have hsub : carrySet (reduction r F M) (symmetricLift r F M) u ⊆ univ.biUnion fun i =>
      Fintype.piFinset (fun l => if l = i then T i else univ) ×ˢ (univ : Finset F) := by
    intro z hz
    rw [carrySet, mem_filter] at hz
    rw [mem_biUnion]
    by_contra hne
    push Not at hne
    refine hz.2 (Prod.ext (funext fun i => ?_) ?_)
    · have hi := hne i (mem_univ i)
      rw [mem_product, Fintype.mem_piFinset] at hi
      have : z.1 i ∉ T i := fun h => hi ⟨fun l => by
        by_cases hl : l = i
        · subst hl
          simpa using h
        · simp [hl], mem_univ _⟩
      rw [hT, mem_filter] at this
      push Not at this
      simpa [symmetricLift, reduction_apply] using this (mem_univ _)
    · simp [symmetricLift, reduction_apply]
  have hcard : ∀ i, (Fintype.piFinset (fun l => if l = i then T i else univ) ×ˢ
      (univ : Finset F)).card ≤ B * M ^ (r - 1) * Fintype.card F := by
    intro i
    rw [card_product, Fintype.card_piFinset, card_univ,
      prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i)]
    rw [ite_eq_left rfl]
    have hrest : ∏ x ∈ univ \ {i}, (if x = i then T i else (univ : Finset (ZMod M))).card =
        M ^ (r - 1) := by
      rw [prod_congr rfl fun x hx => by
        rw [ite_eq_right (by simpa using hx), card_univ, ZMod.card], prod_const,
        card_sdiff_of_subset (subset_univ _), card_singleton, card_univ, Fintype.card_fin]
    rw [hrest]
    have hTi : (T i).card ≤ B := by
      refine (card_filter_valMinAbs_add_ne_le (u.1 i)).trans ?_
      have := mem_box.1 hu i
      rw [abs_le] at this
      omega
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hTi)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun i _ => hcard i).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring_nf
  exact le_refl _

variable (r F) in
def reducedBox (M b : ℕ) : Finset (Multiplicative ((Fin r → ZMod M) × F)) :=
  (box r F b).image fun u => Multiplicative.ofAdd (reduction r F M u)

theorem card_reducedBox {M b : ℕ} (hM : 2 * b < M) :
    (reducedBox r F M b).card = (box r F b).card :=
  card_image_of_injOn fun _u hu _v hv h =>
    reduction_injOn hM hu hv (Multiplicative.ofAdd.injective h)

theorem card_image_reducedBox_sdiff_le {M b c : ℕ} (hM : 2 * (b + c) < M)
    (h : 129 * (r * (2 * c)) ≤ 2 * b + 1) {v : (Fin r → ℤ) × F} (hv : v ∈ box r F c) :
    ((((reducedBox r F M b).image (Multiplicative.ofAdd (reduction r F M v) * ·)) \
      reducedBox r F M b).card : ℝ) ≤ 1 / 128 * (reducedBox r F M b).card := by
  classical
  have hsub : ((reducedBox r F M b).image (Multiplicative.ofAdd (reduction r F M v) * ·)) \
      reducedBox r F M b ⊆ (((box r F b).image (v + ·)) \ box r F b).image
        fun u => Multiplicative.ofAdd (reduction r F M u) := by
    intro x hx
    rw [mem_sdiff] at hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx.1
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
    refine mem_image.2 ⟨v + u, mem_sdiff.2 ⟨mem_image.2 ⟨u, hu, rfl⟩, fun h' => hx.2 ?_⟩, ?_⟩
    · exact mem_image.2 ⟨v + u, h', by rw [map_add, ofAdd_add]⟩
    · rw [map_add, ofAdd_add]
  have h1 := (card_le_card hsub).trans card_image_le
  have h2 := card_image_add_sdiff_box_le b c hv
  have h3 := card_box_add_le (F := F) b c h
  have hmono := card_le_card (box_mono (r := r) (F := F) (Nat.le_add_right b c))
  have hb : 2 * b < M := by omega
  rw [card_reducedBox hb]
  have h4 : (((((reducedBox r F M b).image (Multiplicative.ofAdd (reduction r F M v) * ·)) \
      reducedBox r F M b).card : ℕ) : ℝ) ≤ ((box r F (b + c)).card : ℝ) - (box r F b).card := by
    rw [← Nat.cast_sub hmono]
    exact_mod_cast h1.trans h2
  linarith

end B0163
