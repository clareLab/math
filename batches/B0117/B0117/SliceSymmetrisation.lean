module

public import B0055.Symmetrise
public import B0117.Basic

@[expose] public section

namespace B0117

open B0055

open Finset Function

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

def HasSymmetricBlock {ι : Type} (t : ι → Term K V d) (J : Finset (Fin d)) : Prop :=
  ∀ a, J ∈ (t a).P → IsSymmetricOn J ((t a).f J)

def HasSliceProperty (W : Set V) (I : Finset (Fin d)) (T : (Fin d → V) → K) (N : ℕ) : Prop :=
  ∀ y : Fin d → V, (∀ i, y i ∈ W) → ∃ s : (Fin d → V) → K, IsMultilinearOn I s ∧
    IsSymmetricOn I s ∧ DecompOn W I (fun x => T (I.piecewise x y) - s x) N

theorem card_bound_cube (n N r a b c e : ℕ) (hr : r ≤ n) (ha : a ≤ n * n) (hb : b ≤ n * n * n)
    (hc : c ≤ n * n * N) (he : e = r + a + b + c) : e + 1 + N ≤ (n + 1 + N) ^ 3 := by
  have h : (n + 1 + N) ^ 3 = n + n * n + n * n * n + n * n * N + 1 + N +
      (2 * (n * n) + 2 * (n * n * N) + 2 * n + 6 * (n * N) + 3 * (n * N * N) + 2 * N +
        3 * (N * N) + N * N * N) := by ring
  omega

theorem symmetrise_block_slice (W : Set V) {T : (Fin d → V) → K} (N w : ℕ)
    {I : Finset (Fin d)} (hI : I.Nonempty) (hSP : HasSliceProperty W I T N) {ι : Type}
    [Fintype ι] (t : ι → Term K V d) (ht : IsExpansion W T w t)
    (hsup : ∀ J, I ⊂ J → HasSymmetricBlock t J) :
    ∃ (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
      Fintype.card κ + 1 + N ≤ (Fintype.card ι + 1 + N) ^ 3 ∧ IsExpansion W T w t' ∧
      HasSymmetricBlock t' I ∧
      ∀ J, I.card ≤ J.card → J ≠ I → HasSymmetricBlock t J → HasSymmetricBlock t' J := by
  obtain ⟨hval, hsum⟩ := ht
  let gs := univ.filter fun a => I ∈ (t a).P
  let rs := univ.filter fun a => I ∉ (t a).P
  let s1 := univ.filter fun a => I ∉ (t a).P ∧ ∃ J ∈ (t a).P, I ⊆ J
  let s2 := univ.filter fun a => ∀ J ∈ (t a).P, ¬I ⊆ J
  let Y := {y : Fin d → V // ∀ i, y i ∈ W}
  let A : gs → (Fin d → V) → K := fun a => (t a.1).f I
  let Bf : gs → (Fin d → V) → K := fun a y => (t a.1).c * ∏ B ∈ (t a.1).P.erase I, (t a.1).f B y
  let u : Y → (Fin d → V) → K := fun y => ∑ a : gs, Bf a y.1 • A a
  have hu : ∀ y, u y ∈ Submodule.span K (Set.range A) := fun y =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨q, ys, φ, hq, hrep⟩ := exists_span_reps u A hu
  have hsp : ∀ l : Fin q, ∃ s : (Fin d → V) → K, IsMultilinearOn I s ∧ IsSymmetricOn I s ∧
      DecompOn W I (fun x => T (I.piecewise x (ys l).1) - s x) N := fun l => hSP _ (ys l).2
  choose sl hslm hsls hsld using hsp
  choose κl hκl rl hrlc hrlv hrle using hsld
  let σf : Fin q → (Fin d → V) → K := fun l x =>
    sl l x - ∑ a ∈ s1, (t a).eval (I.piecewise x (ys l).1)
  have hgs : ∀ a ∈ gs, I ∈ (t a).P := fun a ha => (mem_filter.1 ha).2
  have hs2 : ∀ a ∈ s2, ∀ J ∈ (t a).P, ¬I ⊆ J := fun a ha => (mem_filter.1 ha).2
  have hevG : ∀ (a : gs) (x y : Fin d → V),
      (t a.1).eval (I.piecewise x y) = Bf a y * A a x := by
    intro a x y
    rw [Term.eval_piecewise_of_subset (hval a.1).1 (hgs a.1 a.2) subset_rfl]
    congr 1
    refine ((hval a.1).1.form I (hgs a.1 a.2)).eq_of_eqOn _ _ fun i hi => ?_
    simp [Finset.piecewise, hi]
  have hevG' : ∀ (a : gs) (x : Fin d → V), (t a.1).eval x = Bf a x * A a x := by
    intro a x
    have := hevG a x x
    rwa [Finset.piecewise_same] at this
  have hf1 : (univ.filter fun a => I ∉ (t a).P).filter (fun a => ∃ J ∈ (t a).P, I ⊆ J) = s1 := by
    rw [filter_filter]
  have hf2 : (univ.filter fun a => I ∉ (t a).P).filter (fun a => ¬∃ J ∈ (t a).P, I ⊆ J) = s2 := by
    rw [filter_filter]
    ext a
    simp only [mem_filter, mem_univ, true_and, s2]
    constructor
    · rintro ⟨-, h⟩ J hJ hIJ; exact h ⟨J, hJ, hIJ⟩
    · intro h
      exact ⟨fun hI' => h I hI' subset_rfl, fun ⟨J, hJ, hIJ⟩ => h J hJ hIJ⟩
  have hsplit : ∀ x, ∑ a, (t a).eval x =
      ∑ a ∈ gs, (t a).eval x + (∑ a ∈ s1, (t a).eval x + ∑ a ∈ s2, (t a).eval x) := by
    intro x
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun a => I ∈ (t a).P)]
    rw [← Finset.sum_filter_add_sum_filter_not (univ.filter fun a => I ∉ (t a).P)
      (fun a => ∃ J ∈ (t a).P, I ⊆ J), hf1, hf2]
  have hu_eval : ∀ (y : Y) (x : Fin d → V), u y x = ∑ a : gs, Bf a y.1 * A a x := by
    intro y x
    simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hstep : ∀ (l : Fin q) (x : Fin d → V), (∀ i, x i ∈ W) →
      u (ys l) x = σf l x + ∑ b, (rl l b).eval x -
        ∑ ρ ∈ s2, (t ρ).eval (I.piecewise x (ys l).1) := by
    intro l x hx
    have hpw : ∀ i, I.piecewise x (ys l).1 i ∈ W := fun i => by
      by_cases hi : i ∈ I
      · simp only [Finset.piecewise, hi, ↓reduceIte]; exact hx i
      · simp only [Finset.piecewise, hi, ↓reduceIte]; exact (ys l).2 i
    have h1 := hsum _ hpw
    rw [hsplit] at h1
    have h2 : T (I.piecewise x (ys l).1) - sl l x = ∑ b, (rl l b).eval x := hrle l x hx
    simp only [σf, hu_eval]
    rw [← h2, h1, ← Finset.sum_coe_sort gs]
    simp only [hevG]
    ring
  have hmain : ∀ x, (∀ i, x i ∈ W) → ∑ a ∈ gs, (t a).eval x =
      ∑ l, ∑ a : gs, Bf a x * φ l (A a) * σf l x +
        ∑ l, ∑ a : gs, ∑ b, Bf a x * φ l (A a) * (rl l b).eval x -
        ∑ l, ∑ a : gs, ∑ ρ : s2, Bf a x * φ l (A a) *
          (t ρ.1).eval (I.piecewise x (ys l).1) := by
    intro x hx
    rw [← Finset.sum_coe_sort gs]
    simp only [hevG']
    have h1 := congrFun (hrep ⟨x, hx⟩) x
    rw [hu_eval] at h1
    rw [h1, Finset.sum_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hφ : φ l (u ⟨x, hx⟩) = ∑ a : gs, Bf a x * φ l (A a) := by
      simp only [u, map_sum, map_smul, smul_eq_mul]
    rw [Pi.smul_apply, smul_eq_mul, hstep l x hx, hφ, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_coe_sort s2]
  have hσ_mult : ∀ l, IsMultilinearOn I (σf l) := by
    intro l
    refine (hslm l).sub (IsMultilinearOn.sum _ fun a _ => ?_)
    refine ((hval a).1.slice (subset_univ I) (ys l).1).isMultilinearOn.congr fun x => ?_
    exact Term.eval_slice (hval a).1 I (ys l).1 x
  have hσ_symm : ∀ l, IsSymmetricOn I (σf l) := by
    intro l
    have hk : ∀ a ∈ s1, IsSymmetricOn I (fun x => (t a).eval (I.piecewise x (ys l).1)) := by
      intro a ha
      obtain ⟨hIa, J, hJ, hIJ⟩ := (mem_filter.1 ha).2
      have hne : I ≠ J := fun h => hIa (h ▸ hJ)
      have hJs := hsup J (ssubset_of_subset_of_ne hIJ hne) a hJ
      have e := Term.eval_piecewise_of_subset (hval a).1 hJ hIJ
      have hs := hJs.slice I (ys l).1
      rw [inter_eq_left.2 hIJ] at hs
      exact (hs.const_mul _).congr fun x => (e x (ys l).1).symm
    exact (hsls l).sub (IsSymmetricOn.sum _ fun a ha => hk a ha)
  let t1 : Fin q × gs → Term K V d := fun p =>
    (t p.2.1).replace I (Term.single I (σf p.1) (φ p.1 (A p.2)))
  let t2 : Fin q × gs × s2 → Term K V d := fun p =>
    (t p.2.1.1).replace I (((t p.2.2.1).slice I (ys p.1).1).withCoeff
      (-(φ p.1 (A p.2.1)) * ((t p.2.2.1).slice I (ys p.1).1).c))
  let t3 : (Σ p : Fin q × gs, κl p.1) → Term K V d := fun p =>
    (t p.1.2.1).replace I ((rl p.1.1 p.2).withCoeff (φ p.1.1 (A p.1.2) * (rl p.1.1 p.2).c))
  have hv1 : ∀ p : Fin q × gs, (Term.single I (σf p.1) (φ p.1 (A p.2))).IsValid I := fun p =>
    Term.isValid_single hI (hσ_mult p.1) _
  have hv2 : ∀ p : Fin q × gs × s2, (((t p.2.2.1).slice I (ys p.1).1).withCoeff
      (-(φ p.1 (A p.2.1)) * ((t p.2.2.1).slice I (ys p.1).1).c)).IsValid I := fun p =>
    ((hval p.2.2.1).1.slice (subset_univ I) _).withCoeff _
  have hv3 : ∀ p : (Σ p : Fin q × gs, κl p.1), ((rl p.1.1 p.2).withCoeff
      (φ p.1.1 (A p.1.2) * (rl p.1.1 p.2).c)).IsValid I := fun p =>
    (hrlv p.1.1 p.2).1.withCoeff _
  have hcard2 : ∀ p : Fin q × gs × s2, 2 ≤ ((t p.2.2.1).slice I (ys p.1).1).P.card := fun p =>
    Term.two_le_card_slice (hval p.2.2.1).1 (subset_univ I) hI (hs2 p.2.2.1 p.2.2.2) _
  have hcard3 : ∀ p : (Σ p : Fin q × gs, κl p.1), 2 ≤ ((rl p.1.1 p.2).withCoeff
      (φ p.1.1 (A p.1.2) * (rl p.1.1 p.2).c)).P.card := fun p => (hrlv p.1.1 p.2).2
  refine ⟨rs ⊕ (Fin q × gs) ⊕ (Fin q × gs × s2) ⊕ (Σ p : Fin q × gs, κl p.1), inferInstance,
    Sum.elim (fun a => t a.1) (Sum.elim t1 (Sum.elim t2 t3)), ?_, ⟨fun a => ?_, fun x hx => ?_⟩,
    ?_, ?_⟩
  · have hN : rs.card ≤ Fintype.card ι := card_le_univ _
    have hG : Fintype.card gs ≤ Fintype.card ι := by rw [Fintype.card_coe]; exact card_le_univ _
    have hS : Fintype.card s2 ≤ Fintype.card ι := by rw [Fintype.card_coe]; exact card_le_univ _
    have hq' : q ≤ Fintype.card ι := hq.trans (by rw [Fintype.card_coe]; exact card_le_univ _)
    have e1 := Nat.mul_le_mul hq' hG
    have e2 := Nat.mul_le_mul e1 hS
    have e3 : Fintype.card (Σ p : Fin q × gs, κl p.1) ≤
        Fintype.card ι * Fintype.card ι * N := by
      rw [Fintype.card_sigma]
      calc ∑ p : Fin q × gs, Fintype.card (κl p.1) ≤ ∑ _p : Fin q × gs, N :=
            Finset.sum_le_sum fun p _ => hrlc p.1
        _ = q * Fintype.card gs * N := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              smul_eq_mul]
        _ ≤ Fintype.card ι * Fintype.card ι * N := Nat.mul_le_mul_right _ e1
    refine card_bound_cube _ N rs.card _ _ _ _ hN e1 e2 e3 ?_
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    ring
  · rcases a with a | p | p | p
    · exact hval a.1
    · obtain ⟨hv, hc, hw⟩ := hval p.2.1
      refine ⟨hv.replace (hgs _ p.2.2) (hv1 p), ?_, ?_⟩
      · simp only [Sum.elim_inr, Sum.elim_inl, t1]
        rw [Term.replace_single_P (hgs _ p.2.2)]; exact hc
      · simp only [Sum.elim_inr, Sum.elim_inl, t1]
        rw [Term.replace_single_P (hgs _ p.2.2)]; exact hw
    · obtain ⟨hv, hc, hw⟩ := hval p.2.1.1
      refine ⟨hv.replace (hgs _ p.2.1.2) (hv2 p), ?_, ?_⟩
      · exact Term.card_replace_ge hv (hgs _ p.2.1.2) (hv2 p) (hcard2 p)
      · exact ((Term.weight_replace_lt hv (hgs _ p.2.1.2) (hv2 p) (hcard2 p)).le).trans hw
    · obtain ⟨hv, hc, hw⟩ := hval p.1.2.1
      refine ⟨hv.replace (hgs _ p.1.2.2) (hv3 p), ?_, ?_⟩
      · exact Term.card_replace_ge hv (hgs _ p.1.2.2) (hv3 p) (hcard3 p)
      · exact ((Term.weight_replace_lt hv (hgs _ p.1.2.2) (hv3 p) (hcard3 p)).le).trans hw
  · rw [hsum x hx, hsplit, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      hmain x hx]
    have hrs : ∑ a ∈ s1, (t a).eval x + ∑ a ∈ s2, (t a).eval x = ∑ a : rs, (t a.1).eval x := by
      have e : ∑ a : rs, (t a.1).eval x = ∑ a ∈ rs, (t a).eval x :=
        Finset.sum_coe_sort rs (fun a => (t a).eval x)
      rw [e, ← Finset.sum_filter_add_sum_filter_not rs
        (fun a => ∃ J ∈ (t a).P, I ⊆ J), hf1, hf2]
    rw [hrs]
    simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, Fintype.sum_sigma]
    have e1 : ∀ (l : Fin q) (a : gs), (t1 (l, a)).eval x = Bf a x * φ l (A a) * σf l x := by
      intro l a
      simp only [t1]
      rw [Term.eval_replace_eq (hval a.1).1 (hgs _ a.2) (hv1 (l, a)), Term.eval_single]
      simp only [Bf]; ring
    have e2 : ∀ (l : Fin q) (a : gs) (ρ : s2), (t2 (l, a, ρ)).eval x =
        -(Bf a x * φ l (A a) * (t ρ.1).eval (I.piecewise x (ys l).1)) := by
      intro l a ρ
      simp only [t2]
      rw [Term.eval_replace_eq (hval a.1).1 (hgs _ a.2) (hv2 (l, a, ρ)), Term.eval_withCoeff,
        ← Term.eval_slice (hval ρ.1).1 I (ys l).1 x, Term.eval]
      simp only [Bf]; ring
    have e3 : ∀ (l : Fin q) (a : gs) (b : κl l), (t3 ⟨(l, a), b⟩).eval x =
        Bf a x * φ l (A a) * (rl l b).eval x := by
      intro l a b
      simp only [t3]
      rw [Term.eval_replace_eq (hval a.1).1 (hgs _ a.2) (hv3 ⟨(l, a), b⟩), Term.eval_withCoeff,
        Term.eval]
      simp only [Bf]; ring
    simp only [e1, e2, e3, Finset.sum_neg_distrib]
    ring
  · intro p hp
    rcases p with a | p | p | p
    · exact absurd hp (mem_filter.1 a.2).2
    · simp only [Sum.elim_inr, Sum.elim_inl, t1, Term.replace, Term.single]
      have : I ∉ (t p.2.1).P.erase I := fun h => (ne_of_mem_erase h) rfl
      simp only [this, ↓reduceIte]
      exact hσ_symm p.1
    · exfalso
      simp only [Sum.elim_inr, Sum.elim_inl, Term.replace, t2] at hp
      rcases mem_union.1 hp with hp | hp
      · exact (ne_of_mem_erase hp) rfl
      · have hv := hv2 p
        have := hv.part.ssubset_of_two_le (hcard2 p) hp
        exact this.ne rfl
    · exfalso
      simp only [Sum.elim_inr, Term.replace, t3] at hp
      rcases mem_union.1 hp with hp | hp
      · exact (ne_of_mem_erase hp) rfl
      · have hv := hv3 p
        have := hv.part.ssubset_of_two_le (hcard3 p) hp
        exact this.ne rfl
  · intro J hJ hJI hset p hp
    rcases p with a | p | p | p
    · exact hset a.1 hp
    · simp only [Sum.elim_inr, Sum.elim_inl, t1, Term.replace, Term.single] at hp ⊢
      have hmem : J ∈ (t p.2.1).P.erase I := by
        rcases mem_union.1 hp with hp | hp
        · exact hp
        · exact absurd (mem_singleton.1 hp) hJI
      simp only [hmem, ↓reduceIte]
      exact hset p.2.1 (mem_of_mem_erase hmem)
    · simp only [Sum.elim_inr, Sum.elim_inl, t2, Term.replace] at hp ⊢
      rcases mem_union.1 hp with hp' | hp'
      · simp only [hp', ↓reduceIte]
        exact hset p.2.1.1 (mem_of_mem_erase hp')
      · exfalso
        have hv := hv2 p
        have := card_lt_card (hv.part.ssubset_of_two_le (hcard2 p) hp')
        omega
    · simp only [Sum.elim_inr, t3, Term.replace] at hp ⊢
      rcases mem_union.1 hp with hp' | hp'
      · simp only [hp', ↓reduceIte]
        exact hset p.1.2.1 (mem_of_mem_erase hp')
      · exfalso
        have hv := hv3 p
        have := card_lt_card (hv.part.ssubset_of_two_le (hcard3 p) hp')
        omega

theorem hasSymmetricBlock_empty {ι : Type} (t : ι → Term K V d)
    (hv : ∀ a, (t a).IsValid univ) : HasSymmetricBlock t ∅ :=
  fun a h => absurd h (hv a).part.empty_notMem

theorem hasSymmetricBlock_univ {ι : Type} (t : ι → Term K V d)
    (hv : ∀ a, (t a).IsValid univ ∧ 2 ≤ (t a).P.card) : HasSymmetricBlock t univ :=
  fun a h => absurd rfl ((hv a).1.part.ssubset_of_two_le (hv a).2 h).ne

theorem symmetrise_level_slice (W : Set V) {T : (Fin d → V) → K} (N w s : ℕ)
    (hSP : ∀ I : Finset (Fin d), I.Nonempty → I ≠ univ → HasSliceProperty W I T N)
    (F : Finset (Finset (Fin d))) (hF : ∀ I ∈ F, I.card = s) :
    ∀ {ι : Type} [Fintype ι] (t : ι → Term K V d), IsExpansion W T w t →
      (∀ J : Finset (Fin d), s < J.card → HasSymmetricBlock t J) →
      ∃ (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
        Fintype.card κ + 1 + N ≤ (Fintype.card ι + 1 + N) ^ (3 ^ F.card) ∧
        IsExpansion W T w t' ∧
        (∀ J : Finset (Fin d), s < J.card → HasSymmetricBlock t' J) ∧
        ∀ J ∈ F, HasSymmetricBlock t' J := by
  induction F using Finset.induction_on with
  | empty =>
    intro ι _ t ht hs
    exact ⟨ι, inferInstance, t, by simp, ht, hs, by simp⟩
  | insert I F hIF ih =>
    intro ι _ t ht hs
    obtain ⟨κ, _, t₁, hc₁, ht₁, hs₁, hF₁⟩ :=
      ih (fun J hJ => hF J (mem_insert_of_mem hJ)) t ht hs
    have hIs : I.card = s := hF I (mem_insert_self I F)
    have hbound : ∀ m : ℕ, m + 1 + N ≤ (Fintype.card κ + 1 + N) ^ 3 →
        m + 1 + N ≤ (Fintype.card ι + 1 + N) ^ (3 ^ (insert I F).card) := by
      intro m hm
      rw [card_insert_of_notMem hIF, pow_succ, pow_mul]
      exact hm.trans (Nat.pow_le_pow_left hc₁ 3)
    have hself : Fintype.card κ + 1 + N ≤ (Fintype.card κ + 1 + N) ^ 3 :=
      Nat.le_self_pow (by norm_num) _
    by_cases hI : I.Nonempty ∧ I ≠ univ
    · obtain ⟨κ₂, _, t₂, hc₂, ht₂, hsI, hpres⟩ := symmetrise_block_slice W N w hI.1
        (hSP I hI.1 hI.2) t₁ ht₁
        (fun J hJ => hs₁ J (by rw [← hIs]; exact card_lt_card hJ))
      refine ⟨κ₂, inferInstance, t₂, hbound _ hc₂, ht₂,
        fun J hJ => hpres J (by omega) (fun h => by rw [h] at hJ; omega) (hs₁ J hJ), ?_⟩
      intro J hJ
      rcases mem_insert.1 hJ with rfl | hJ
      · exact hsI
      · exact hpres J (by rw [hF J (mem_insert_of_mem hJ), hIs])
          (fun h => hIF (h ▸ hJ)) (hF₁ J hJ)
    · refine ⟨κ, inferInstance, t₁, hbound _ hself, ht₁, hs₁, ?_⟩
      intro J hJ
      rcases mem_insert.1 hJ with rfl | hJ
      · rcases not_and_or.1 hI with hI | hI
        · rw [not_nonempty_iff_eq_empty] at hI
          subst hI
          exact hasSymmetricBlock_empty t₁ fun a => (ht₁.1 a).1
        · rw [not_not] at hI
          subst hI
          exact hasSymmetricBlock_univ t₁ fun a => ⟨(ht₁.1 a).1, (ht₁.1 a).2.1⟩
      · exact hF₁ J hJ

theorem symmetrise_blocks_slice (W : Set V) {T : (Fin d → V) → K} (N w : ℕ)
    (hSP : ∀ I : Finset (Fin d), I.Nonempty → I ≠ univ → HasSliceProperty W I T N) :
    ∀ (n : ℕ) {ι : Type} [Fintype ι] (t : ι → Term K V d), IsExpansion W T w t →
      ∃ (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
        Fintype.card κ + 1 + N ≤ (Fintype.card ι + 1 + N) ^ ((3 ^ (2 ^ d)) ^ n) ∧
        IsExpansion W T w t' ∧
        ∀ J : Finset (Fin d), d + 1 - n ≤ J.card → HasSymmetricBlock t' J := by
  intro n
  induction n with
  | zero =>
    intro ι _ t ht
    refine ⟨ι, inferInstance, t, by simp, ht, fun J hJ => ?_⟩
    have := card_le_of_fin J
    omega
  | succ n ih =>
    intro ι _ t ht
    obtain ⟨κ, _, t₁, hc₁, ht₁, hs₁⟩ := ih t ht
    let F := (univ : Finset (Finset (Fin d))).filter fun J => J.card = d - n
    obtain ⟨κ₂, _, t₂, hc₂, ht₂, hs₂, hF₂⟩ := symmetrise_level_slice W N w (d - n) hSP F
      (fun I hI => (mem_filter.1 hI).2) t₁ ht₁ (fun J hJ => hs₁ J (by omega))
    have hF : F.card ≤ 2 ^ d := by
      have := card_le_univ F
      rwa [Fintype.card_finset, Fintype.card_fin] at this
    refine ⟨κ₂, inferInstance, t₂, ?_, ht₂, fun J hJ => ?_⟩
    · calc Fintype.card κ₂ + 1 + N ≤ (Fintype.card κ + 1 + N) ^ (3 ^ F.card) := hc₂
        _ ≤ ((Fintype.card ι + 1 + N) ^ ((3 ^ (2 ^ d)) ^ n)) ^ (3 ^ F.card) :=
            Nat.pow_le_pow_left hc₁ _
        _ ≤ ((Fintype.card ι + 1 + N) ^ ((3 ^ (2 ^ d)) ^ n)) ^ (3 ^ (2 ^ d)) :=
            Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by positivity))
              (Nat.pow_le_pow_right (by omega) hF)
        _ = (Fintype.card ι + 1 + N) ^ ((3 ^ (2 ^ d)) ^ (n + 1)) := by rw [← pow_mul, pow_succ]
    · by_cases hJs : J.card = d - n
      · exact hF₂ J (mem_filter.2 ⟨mem_univ _, hJs⟩)
      · exact hs₂ J (by omega)

end B0117
