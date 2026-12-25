module

public import B0113.Incidence
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0113

open Finset

theorem sparseFamily_map {Ω Y K : Type} [DecidableEq Ω] [DecidableEq Y] [DecidableEq K]
    {V : K → Finset Ω} {t L : ℕ} (ψ : Ω ↪ Y) (hV : SparseFamily V t L) :
    SparseFamily (fun a => (V a).map ψ) t L := by
  intro C hC
  have e : C.biUnion (fun a => (V a).map ψ) = (C.biUnion V).map ψ := by
    ext y
    simp only [mem_biUnion, mem_map]
    constructor
    · rintro ⟨a, ha, x, hx, rfl⟩
      exact ⟨x, ⟨a, ha, hx⟩, rfl⟩
    · rintro ⟨x, ⟨a, ha, hx⟩, rfl⟩
      exact ⟨a, ha, x, hx, rfl⟩
  simp only [card_map, e]
  exact hV C hC

variable {K Rw : Type} [Fintype K] [DecidableEq K] [Fintype Rw] [DecidableEq Rw] {M : ℕ}

def rowGraph (F : K × Rw → Fin M) (a : K) : Finset (Rw × Fin M) :=
  univ.image fun ρ => (ρ, F (a, ρ))

omit [Fintype K] [DecidableEq K] in
theorem card_rowGraph (F : K × Rw → Fin M) (a : K) : (rowGraph F a).card = Fintype.card Rw := by
  rw [rowGraph, card_image_of_injective _ (fun ρ ρ' h => (Prod.ext_iff.mp h).1), card_univ]

theorem card_constrained_mul_le {d : ℕ} (e : Fin d → K × Rw) (p : Fin d → K)
    (he : Function.Injective e) (hp : ∀ i, (p i, (e i).2) ∉ univ.image e) :
    (univ.filter fun F : K × Rw → Fin M => ∀ i, F (e i) = F (p i, (e i).2)).card * M ^ d ≤
      M ^ (Fintype.card K * Fintype.card Rw) := by
  set Rng := univ.image e with hRng
  have hR : Rng.card = d := by rw [card_image_of_injective _ he, card_univ, Fintype.card_fin]
  have hdN : d ≤ Fintype.card K * Fintype.card Rw := by
    rw [← hR, ← Fintype.card_prod]
    exact card_le_univ _
  let restrict : (K × Rw → Fin M) → ((univ \ Rng : Finset (K × Rw)) → Fin M) :=
    fun F q => F q.1
  have hinj : Set.InjOn restrict
      (univ.filter fun F : K × Rw → Fin M => ∀ i, F (e i) = F (p i, (e i).2) :) := by
    intro F hF F' hF' heq
    have hF1 := (mem_filter.mp (mem_coe.mp hF)).2
    have hF2 := (mem_filter.mp (mem_coe.mp hF')).2
    funext q
    by_cases hq : q ∈ Rng
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hq
      rw [hF1 i, hF2 i]
      exact congrFun heq ⟨_, mem_sdiff.mpr ⟨mem_univ _, hp i⟩⟩
    · exact congrFun heq ⟨q, mem_sdiff.mpr ⟨mem_univ _, hq⟩⟩
  have h1 := card_le_card_of_injOn restrict (t := univ) (by intro F _; exact mem_univ _) hinj
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_univ_sdiff,
    Fintype.card_prod, hR] at h1
  calc _ ≤ M ^ (Fintype.card K * Fintype.card Rw - d) * M ^ d := Nat.mul_le_mul_right _ h1
    _ = M ^ (Fintype.card K * Fintype.card Rw) := by rw [← pow_add, Nat.sub_add_cancel hdN]

omit [Fintype K] [DecidableEq K] in
theorem biUnion_rowGraph (F : K × Rw → Fin M) (C : Finset K) :
    C.biUnion (rowGraph F) = (C ×ˢ (univ : Finset Rw)).image fun q => (q.2, F q) := by
  ext v
  constructor
  · intro hv
    obtain ⟨a, ha, hv⟩ := mem_biUnion.mp hv
    obtain ⟨ρ, -, rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨(a, ρ), mem_product.mpr ⟨ha, mem_univ _⟩, rfl⟩
  · intro hv
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hv
    exact mem_biUnion.mpr ⟨q.1, (mem_product.mp hq).1, mem_image.mpr ⟨q.2, mem_univ _, rfl⟩⟩

omit [Fintype K] in
theorem exists_constraints (F : K × Rw → Fin M) (C : Finset K) {d : ℕ}
    (hC : (C.biUnion (rowGraph F)).card + d ≤ C.card * Fintype.card Rw) :
    ∃ (e : Fin d → K × Rw) (p : Fin d → K), (∀ i, (e i).1 ∈ C) ∧ (∀ i, p i ∈ C) ∧
      Function.Injective e ∧ (∀ i, (p i, (e i).2) ∉ univ.image e) ∧
        ∀ i, F (e i) = F (p i, (e i).2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩
  let π : K × Rw → Rw × Fin M := fun q => (q.2, F q)
  let D := C ×ˢ (univ : Finset Rw)
  have hDc : D.card = C.card * Fintype.card Rw := by rw [card_product, card_univ]
  rw [biUnion_rowGraph] at hC
  obtain ⟨q0, -⟩ : D.Nonempty := card_pos.mp (by omega)
  let rep : Rw × Fin M → K × Rw := fun v => if h : ∃ q ∈ D, π q = v then h.choose else q0
  have hrep : ∀ v ∈ D.image π, rep v ∈ D ∧ π (rep v) = v := by
    intro v hv
    have h := mem_image.mp hv
    simp only [rep, dite_eq_left h]
    exact h.choose_spec
  let Rep := (D.image π).image rep
  have hRepc : Rep.card = (D.image π).card := by
    refine card_image_of_injOn fun v hv v' hv' h => ?_
    have := congrArg π h
    rwa [(hrep v hv).2, (hrep v' hv').2] at this
  have hRepD : Rep ⊆ D := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hq
    exact (hrep v hv).1
  have hRest : d ≤ (D \ Rep).card := by
    rw [card_sdiff_of_subset hRepD, hRepc, hDc]
    have : (D.image π).card = ((C ×ˢ (univ : Finset Rw)).image fun q => (q.2, F q)).card := rfl
    omega
  obtain ⟨E, hE, hEc⟩ := exists_subset_card_eq hRest
  let e : Fin d → K × Rw := fun i => (E.equivFin.symm (Fin.cast hEc.symm i) : K × Rw)
  have heE : ∀ i, e i ∈ E := fun i => (E.equivFin.symm _).2
  have he : Function.Injective e := by
    intro i i' h
    have := E.equivFin.symm.injective (Subtype.ext h)
    exact Fin.cast_injective _ this
  have heD : ∀ i, e i ∈ D ∧ e i ∉ Rep := fun i => mem_sdiff.mp (hE (heE i))
  have hvi : ∀ i, π (e i) ∈ D.image π := fun i => mem_image_of_mem π (heD i).1
  let p : Fin d → K := fun i => (rep (π (e i))).1
  have hpe : ∀ i, (p i, (e i).2) = rep (π (e i)) := by
    intro i
    have h2 := congrArg Prod.fst (hrep _ (hvi i)).2
    exact Prod.ext rfl h2.symm
  refine ⟨e, p, fun i => (mem_product.mp (heD i).1).1, fun i => ?_, he, fun i hi => ?_,
    fun i => ?_⟩
  · exact (mem_product.mp (hrep _ (hvi i)).1).1
  · obtain ⟨i', -, hi'⟩ := mem_image.mp hi
    have hmem : rep (π (e i)) ∈ Rep := mem_image_of_mem rep (hvi i)
    rw [← hpe, ← hi'] at hmem
    exact (heD i').2 hmem
  · rw [hpe]
    exact (congrArg Prod.snd (hrep _ (hvi i)).2).symm

theorem choose_le_pow' (n j : ℕ) : n.choose j ≤ n ^ j := by
  calc n.choose j ≤ j.factorial * n.choose j := Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
    _ = n.descFactorial j := (Nat.descFactorial_eq_factorial_mul_choose n j).symm
    _ ≤ n ^ j := Nat.descFactorial_le_pow n j

omit [DecidableEq K] [DecidableEq Rw] in
theorem table_count_le {L t j : ℕ} (hj2 : 2 ≤ j) (hjL : j ≤ L)
    (hcount : Fintype.card K ^ 2 * (L + 1) * (L * Fintype.card Rw * L) ^ t ≤ M ^ t) :
    Fintype.card K ^ j * ((j * Fintype.card Rw) ^ (t * (j - 1)) * j ^ (t * (j - 1))) *
      (L + 1) ≤ M ^ (t * (j - 1)) := by
  set k := Fintype.card K
  set n := Fintype.card Rw
  have h1 : k ^ j ≤ (k ^ 2) ^ (j - 1) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, zero_pow (by omega)]
      exact Nat.zero_le _
    · rw [← pow_mul]
      exact Nat.pow_le_pow_right hk (by omega)
  have h2 : L + 1 ≤ (L + 1) ^ (j - 1) := by
    calc L + 1 = (L + 1) ^ 1 := (pow_one _).symm
      _ ≤ (L + 1) ^ (j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (j * n) ^ (t * (j - 1)) * j ^ (t * (j - 1)) ≤ ((L * n * L) ^ t) ^ (j - 1) := by
    calc (j * n) ^ (t * (j - 1)) * j ^ (t * (j - 1)) = (j * n * j) ^ (t * (j - 1)) :=
          (mul_pow _ _ _).symm
      _ ≤ (L * n * L) ^ (t * (j - 1)) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_right n hjL) hjL) _
      _ = ((L * n * L) ^ t) ^ (j - 1) := pow_mul _ _ _
  calc k ^ j * ((j * n) ^ (t * (j - 1)) * j ^ (t * (j - 1))) * (L + 1)
      ≤ (k ^ 2) ^ (j - 1) * ((L * n * L) ^ t) ^ (j - 1) * (L + 1) ^ (j - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 h3) h2
    _ = (k ^ 2 * (L + 1) * (L * n * L) ^ t) ^ (j - 1) := by
        rw [mul_pow (k ^ 2 * (L + 1)), mul_pow (k ^ 2) (L + 1)]
        ring
    _ ≤ (M ^ t) ^ (j - 1) := Nat.pow_le_pow_left hcount _
    _ = M ^ (t * (j - 1)) := (pow_mul _ _ _).symm

theorem exists_sparse_table {L t : ℕ} (hM : 0 < M)
    (hcount : Fintype.card K ^ 2 * (L + 1) * (L * Fintype.card Rw * L) ^ t ≤ M ^ t) :
    ∃ F : K × Rw → Fin M, SparseFamily (rowGraph F) t L := by
  classical
  by_contra hno
  push Not at hno
  let Idx : (j : ℕ) → Finset (Σ _C : Finset K,
      (Fin (t * (j - 1)) → K × Rw) × (Fin (t * (j - 1)) → K)) := fun j =>
    ((powersetCard j (univ : Finset K)).sigma fun C =>
      Fintype.piFinset (fun _ => C ×ˢ (univ : Finset Rw)) ×ˢ Fintype.piFinset (fun _ => C)).filter
      fun s => Function.Injective s.2.1 ∧ ∀ i, (s.2.2 i, (s.2.1 i).2) ∉ univ.image s.2.1
  let Good : (j : ℕ) → (Σ _C : Finset K,
      (Fin (t * (j - 1)) → K × Rw) × (Fin (t * (j - 1)) → K)) →
        Finset (K × Rw → Fin M) := fun j s =>
    univ.filter fun F => ∀ i, F (s.2.1 i) = F (s.2.2 i, (s.2.1 i).2)
  have hcover : (univ : Finset (K × Rw → Fin M)) ⊆
      (Icc 2 L).biUnion fun j => (Idx j).biUnion (Good j) := by
    intro F _
    have hF := hno F
    unfold SparseFamily at hF
    push Not at hF
    obtain ⟨C, hCL, hCbad⟩ := hF
    have hsum : ∑ a ∈ C, (rowGraph F a).card = C.card * Fintype.card Rw := by
      rw [sum_congr rfl fun a _ => card_rowGraph F a, sum_const, smul_eq_mul]
    rw [hsum] at hCbad
    have hC2 : 2 ≤ C.card := by
      by_contra h
      rcases Nat.lt_or_ge C.card 1 with h0 | h1
      · rw [Nat.lt_one_iff, card_eq_zero] at h0
        subst h0
        simp at hCbad
      · obtain ⟨a, rfl⟩ := card_eq_one.mp (by omega : C.card = 1)
        rw [singleton_biUnion, card_rowGraph, card_singleton, one_mul] at hCbad
        omega
    obtain ⟨e, p, heC, hpC, he, hp, hF⟩ :=
      exists_constraints F C (d := t * (C.card - 1)) hCbad.le
    refine mem_biUnion.mpr ⟨C.card, mem_Icc.mpr ⟨hC2, hCL⟩, mem_biUnion.mpr
      ⟨⟨C, (e, p)⟩, ?_, mem_filter.mpr ⟨mem_univ _, hF⟩⟩⟩
    refine mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, ?_⟩, he, hp⟩
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, Fintype.mem_piFinset.mpr hpC⟩
    exact mem_product.mpr ⟨heC i, mem_univ _⟩
  have hj : ∀ j ∈ Icc 2 L, (∑ s ∈ Idx j, (Good j s).card) * (L + 1) ≤
      M ^ (Fintype.card K * Fintype.card Rw) := by
    intro j hjm
    obtain ⟨hj2, hjL⟩ := mem_Icc.mp hjm
    have hIdx : (Idx j).card ≤ Fintype.card K ^ j *
        ((j * Fintype.card Rw) ^ (t * (j - 1)) * j ^ (t * (j - 1))) := by
      refine (card_filter_le _ _).trans ?_
      rw [card_sigma]
      have : ∀ C ∈ powersetCard j (univ : Finset K),
          (Fintype.piFinset (fun _ : Fin (t * (j - 1)) => C ×ˢ (univ : Finset Rw)) ×ˢ
            Fintype.piFinset (fun _ : Fin (t * (j - 1)) => C)).card =
              (j * Fintype.card Rw) ^ (t * (j - 1)) * j ^ (t * (j - 1)) := by
        intro C hC
        simp only [card_product, Fintype.card_piFinset, prod_const, card_univ,
          Fintype.card_fin, (mem_powersetCard.mp hC).2]
      rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (choose_le_pow' _ _)
    have hgood : ∀ s ∈ Idx j, (Good j s).card * M ^ (t * (j - 1)) ≤
        M ^ (Fintype.card K * Fintype.card Rw) := by
      intro s hs
      obtain ⟨-, he, hp⟩ := mem_filter.mp hs
      exact card_constrained_mul_le s.2.1 s.2.2 he hp
    have hMd : 0 < M ^ (t * (j - 1)) := by positivity
    have hkey := table_count_le (K := K) (Rw := Rw) hj2 hjL hcount
    refine Nat.le_of_mul_le_mul_right ?_ hMd
    calc (∑ s ∈ Idx j, (Good j s).card) * (L + 1) * M ^ (t * (j - 1))
        = (∑ s ∈ Idx j, (Good j s).card * M ^ (t * (j - 1))) * (L + 1) := by
          rw [← sum_mul]
          ring
      _ ≤ ((Idx j).card * M ^ (Fintype.card K * Fintype.card Rw)) * (L + 1) := by
          refine Nat.mul_le_mul_right _ ?_
          calc _ ≤ ∑ _s ∈ Idx j, M ^ (Fintype.card K * Fintype.card Rw) := sum_le_sum hgood
            _ = _ := by rw [sum_const, smul_eq_mul]
      _ ≤ (Fintype.card K ^ j * ((j * Fintype.card Rw) ^ (t * (j - 1)) *
            j ^ (t * (j - 1))) * M ^ (Fintype.card K * Fintype.card Rw)) * (L + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hIdx)
      _ = (Fintype.card K ^ j * ((j * Fintype.card Rw) ^ (t * (j - 1)) *
            j ^ (t * (j - 1))) * (L + 1)) * M ^ (Fintype.card K * Fintype.card Rw) := by ring
      _ ≤ M ^ (t * (j - 1)) * M ^ (Fintype.card K * Fintype.card Rw) :=
          Nat.mul_le_mul_right _ hkey
      _ = M ^ (Fintype.card K * Fintype.card Rw) * M ^ (t * (j - 1)) := mul_comm _ _
  have htotal := (card_le_card hcover).trans card_biUnion_le
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod] at htotal
  have h2 : (∑ j ∈ Icc 2 L, ((Idx j).biUnion (Good j)).card) * (L + 1) ≤
      (Icc 2 L).card * M ^ (Fintype.card K * Fintype.card Rw) := by
    rw [sum_mul]
    calc _ ≤ ∑ j ∈ Icc 2 L, (∑ s ∈ Idx j, (Good j s).card) * (L + 1) :=
          sum_le_sum fun j _ => Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ _j ∈ Icc 2 L, M ^ (Fintype.card K * Fintype.card Rw) := sum_le_sum hj
      _ = _ := by rw [sum_const, smul_eq_mul]
  rw [Nat.card_Icc] at h2
  have hpos : 0 < M ^ (Fintype.card K * Fintype.card Rw) := by positivity
  have h3 := Nat.mul_le_mul_right (L + 1) htotal
  have h4 : (L + 1) * M ^ (Fintype.card K * Fintype.card Rw) ≤
      (L + 1 - 2) * M ^ (Fintype.card K * Fintype.card Rw) := by
    rw [mul_comm (L + 1)]
    exact h3.trans h2
  have h5 := Nat.le_of_mul_le_mul_right h4 hpos
  omega

end B0113
