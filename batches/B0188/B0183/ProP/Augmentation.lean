module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Quotient
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Subgroup.Center

@[expose] public section

noncomputable section

namespace B0183

open MonoidAlgebra

universe u v

variable {k : Type v} [CommRing k]

theorem single_commute_of_mem_center {C : Type u} [Group C] {z : C}
    (hz : z ∈ Subgroup.center C) (y : MonoidAlgebra k C) :
    Commute (single z (1 : k)) y := by
  rw [Subgroup.mem_center_iff] at hz
  ext h
  rw [coeff_single_mul_apply, coeff_mul_single_apply, one_mul, mul_one]
  congr 1
  rw [eq_mul_inv_iff_mul_eq, mul_assoc, hz h, inv_mul_cancel_left]

theorem exists_eq_mul_of_map_eq_zero {C : Type u} [Group C] [Finite C] (z : C)
    [(Subgroup.zpowers z).Normal] (x : MonoidAlgebra k C)
    (hx : mapDomainRingHom k (QuotientGroup.mk' (Subgroup.zpowers z)) x = 0) :
    ∃ y, x = y * (single z 1 - 1) := by
  classical
  let Z := Subgroup.zpowers z
  let s : C ⧸ Z → C := fun q => q.out
  have hs : ∀ g : C, ∃ j : ℕ, g = s (g : C ⧸ Z) * z ^ j := by
    intro g
    have hmem : (s (g : C ⧸ Z))⁻¹ * g ∈ Z :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' (g : C ⧸ Z))
    obtain ⟨j, hj⟩ := (mem_powers_iff_mem_zpowers.mpr hmem : _)
    exact ⟨j, by rw [show z ^ j = _ from hj, mul_inv_cancel_left]⟩
  have key : ∀ w : MonoidAlgebra k C, ∃ y, w - mapDomain s (mapDomain (QuotientGroup.mk' Z) w) =
      y * (single z 1 - 1) := by
    intro w
    induction w using induction_linear with
    | zero => exact ⟨0, by simp [mapDomain_zero]⟩
    | add a b ha hb =>
      obtain ⟨ya, hya⟩ := ha
      obtain ⟨yb, hyb⟩ := hb
      refine ⟨ya + yb, ?_⟩
      rw [mapDomain_add, mapDomain_add, add_mul, ← hya, ← hyb]
      abel
    | single g r =>
      obtain ⟨j, hj⟩ := hs g
      refine ⟨single (s (g : C ⧸ Z)) r * ∑ i ∈ Finset.range j, single z (1 : k) ^ i, ?_⟩
      rw [mapDomain_single, mapDomain_single, mul_assoc, geom_sum_mul, mul_sub, single_pow,
        one_pow, single_mul_single, mul_one, mul_one, ← hj]
      rfl
  obtain ⟨y, hy⟩ := key x
  have h0 : mapDomain (QuotientGroup.mk' Z) x = 0 := hx
  rw [h0, mapDomain_zero, sub_zero] at hy
  exact ⟨y, hy⟩

theorem map_single_sub_one {C : Type u} {Q : Type u} [Group C] [Group Q] (f : C →* Q) (g : C) :
    mapDomainRingHom k f (single g 1 - 1) = single (f g) (1 : k) - 1 := by
  rw [map_sub, map_one]
  simp [mapDomainRingHom_apply, mapDomain_single]

theorem prod_single_sub_one_eq_zero (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∀ (n : ℕ) (C : Type u) [Group C] [Finite C], Nat.card C = n → IsPGroup p C →
      ∀ l : List C, n ≤ l.length → (l.map fun g => single g (1 : k) - 1).prod = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C _ _ hn hC l hl
  rcases hC.card_eq_or_dvd with h1 | hp
  · obtain ⟨g, t, rfl⟩ : ∃ g t, l = g :: t := by
      cases l with
      | nil => simp at hl; omega
      | cons g t => exact ⟨g, t, rfl⟩
    have hg : g = 1 := by
      have : Subsingleton C := Finite.card_le_one_iff_subsingleton.mp h1.le
      exact Subsingleton.elim _ _
    simp [hg, ← one_def]
  have hpos : 0 < Nat.card C := Nat.card_pos
  have hpp := (Fact.out : p.Prime)
  have hnt : Nontrivial C := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    exact lt_of_lt_of_le hpp.one_lt (Nat.le_of_dvd hpos hp)
  have hcn := hC.center_nontrivial
  have hcp : p ∣ Nat.card (Subgroup.center C) := by
    rcases (hC.to_subgroup (Subgroup.center C)).card_eq_or_dvd with h | h
    · exact absurd h (Finite.one_lt_card_iff_nontrivial.mpr hcn).ne'
    · exact h
  obtain ⟨z', hz'⟩ := exists_prime_orderOf_dvd_card' p hcp
  let z : C := z'
  have hzc : z ∈ Subgroup.center C := z'.2
  have hzo : orderOf z = p := by rw [Subgroup.orderOf_coe]; exact hz'
  have : (Subgroup.zpowers z).Normal :=
    Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hzc)
  let Q := C ⧸ Subgroup.zpowers z
  have hcard : Nat.card C = Nat.card Q * p := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers z), Nat.card_zpowers,
      hzo]
  have hQpos : 0 < Nat.card Q := Nat.card_pos
  have hlt : Nat.card Q < n := by
    rw [← hn, hcard]
    exact lt_mul_of_one_lt_right hQpos hpp.one_lt
  have hQ := ih (Nat.card Q) hlt Q rfl (hC.to_quotient _)
  let e : C → MonoidAlgebra k C := fun g => single g 1 - 1
  let ze : MonoidAlgebra k C := single z 1 - 1
  have blocks : ∀ j (l : List C), j * Nat.card Q ≤ l.length →
      ∃ y, (l.map e).prod = y * ze ^ j := by
    intro j
    induction j with
    | zero => exact fun l _ => ⟨(l.map e).prod, by rw [pow_zero, mul_one]⟩
    | succ j ihj =>
      intro l hl
      have ht : (l.take (Nat.card Q)).length = Nat.card Q := by
        rw [List.length_take]; apply min_eq_left; nlinarith
      have hd : j * Nat.card Q ≤ (l.drop (Nat.card Q)).length := by
        rw [List.length_drop]; rw [Nat.succ_mul] at hl; omega
      obtain ⟨y2, hy2⟩ := ihj _ hd
      have hz0 : mapDomainRingHom k (QuotientGroup.mk' (Subgroup.zpowers z))
          ((l.take (Nat.card Q)).map e).prod = 0 := by
        have hfun : (⇑(mapDomainRingHom k (QuotientGroup.mk' (Subgroup.zpowers z))) ∘ e) =
            (fun g : Q => single g (1 : k) - 1) ∘ ⇑(QuotientGroup.mk' (Subgroup.zpowers z)) :=
          funext fun g => map_single_sub_one _ g
        rw [map_list_prod, List.map_map, hfun, ← List.map_map]
        exact hQ _ (by rw [List.length_map, ht])
      obtain ⟨y1, hy1⟩ := exists_eq_mul_of_map_eq_zero z _ hz0
      have hcomm : Commute ze y2 :=
        (single_commute_of_mem_center hzc y2).sub_left (Commute.one_left y2)
      refine ⟨y1 * y2, ?_⟩
      rw [← List.take_append_drop (Nat.card Q) l, List.map_append, List.prod_append, hy1, hy2]
      calc y1 * ze * (y2 * ze ^ j) = y1 * (ze * y2) * ze ^ j := by simp only [mul_assoc]
        _ = y1 * (y2 * ze) * ze ^ j := by rw [hcomm.eq]
        _ = y1 * y2 * ze ^ (j + 1) := by rw [pow_succ']; simp only [mul_assoc]
  have hl' : p * Nat.card Q ≤ l.length := by rw [← hn, hcard, mul_comm] at hl; exact hl
  obtain ⟨y, hy⟩ := blocks p l hl'
  have hinj : Function.Injective (algebraMap k (MonoidAlgebra k C)) := by
    intro a b h
    have := congrArg (fun x : MonoidAlgebra k C => x.coeff 1) h
    simpa [coe_algebraMap] using this
  have : CharP (MonoidAlgebra k C) p := charP_of_injective_algebraMap hinj p
  have hze : ze ^ p = 0 := by
    change (single z (1 : k) - 1) ^ p = 0
    rw [sub_pow_char_of_commute (p := p) (h := Commute.one_right (single z (1 : k))), single_pow,
      one_pow, ← hzo, pow_orderOf_eq_one, one_pow, ← one_def, sub_self]
  change (l.map e).prod = 0
  rw [hy, hze, mul_zero]

theorem coeff_mul_mem_span_pow {C : Type u} [Group C] (c : k) {i j : ℕ}
    {x y : MonoidAlgebra k C} (hx : ∀ g, x.coeff g ∈ Ideal.span {c ^ i})
    (hy : ∀ g, y.coeff g ∈ Ideal.span {c ^ j}) (g : C) :
    (x * y).coeff g ∈ Ideal.span {c ^ (i + j)} := by
  rw [coeff_mul_apply_left, Finsupp.sum]
  refine Submodule.sum_mem _ fun h _ => ?_
  rw [pow_add, ← Ideal.span_singleton_mul_span_singleton]
  exact Ideal.mul_mem_mul (hx h) (hy _)

theorem prod_single_sub_one_eq_zero_of_pow (p : ℕ) [Fact p.Prime] {h : ℕ}
    (hk : (p : k) ^ h = 0) (C : Type u) [Group C] [Finite C] (hC : IsPGroup p C)
    (l : List C) (hl : h * Nat.card C ≤ l.length) :
    (l.map fun g => single g (1 : k) - 1).prod = 0 := by
  classical
  by_cases hu : IsUnit (p : k)
  · have : Subsingleton k := by
      have h0 : IsUnit ((p : k) ^ h) := hu.pow h
      rw [hk] at h0
      exact subsingleton_of_zero_eq_one (isUnit_zero_iff.mp h0)
    ext g
    exact Subsingleton.elim _ _
  let I := Ideal.span {(p : k)}
  have : CharP (k ⧸ I) p := CharP.quotient k p hu
  let e : C → MonoidAlgebra k C := fun g => single g 1 - 1
  have block : ∀ l : List C, Nat.card C ≤ l.length →
      ∀ g, (l.map e).prod.coeff g ∈ Ideal.span {(p : k) ^ 1} := by
    intro l hl g
    have h0 := prod_single_sub_one_eq_zero (k := k ⧸ I) p (Nat.card C) C rfl hC l hl
    have hm : mapRingHom C (Ideal.Quotient.mk I) (l.map e).prod = 0 := by
      rw [map_list_prod, List.map_map, ← h0]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      show mapRingHom C (Ideal.Quotient.mk I) (single x 1 - 1) = single x 1 - 1
      rw [map_sub, map_one]
      congr 1
      ext y
      rw [coeff_mapRingHom, coeff_single, coeff_single, Finsupp.single_apply,
        Finsupp.single_apply]
      split_ifs <;> simp
    have := congrArg (fun w => w.coeff g) hm
    simp only [coeff_mapRingHom] at this
    rw [pow_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  have blocks : ∀ j (l : List C), j * Nat.card C ≤ l.length →
      ∀ g, (l.map e).prod.coeff g ∈ Ideal.span {(p : k) ^ j} := by
    intro j
    induction j with
    | zero => exact fun l _ g => by rw [pow_zero, Ideal.span_singleton_one]; trivial
    | succ j ihj =>
      intro l hl g
      have ht : Nat.card C ≤ (l.take (Nat.card C)).length := by
        rw [List.length_take]; apply le_min le_rfl; nlinarith
      have hd : j * Nat.card C ≤ (l.drop (Nat.card C)).length := by
        rw [List.length_drop]; rw [Nat.succ_mul] at hl; omega
      rw [← List.take_append_drop (Nat.card C) l, List.map_append, List.prod_append, add_comm]
      exact coeff_mul_mem_span_pow _ (block _ ht) (ihj _ hd) g
  ext g
  have := blocks h l hl g
  rw [hk, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at this
  exact this

end B0183
