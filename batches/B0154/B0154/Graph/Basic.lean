module

public import B0154.Statements.Main
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace B0154

open Finset Classical Function

noncomputable section

variable {L R L' R' : Type}

def IsInducedMatchingDecomposition (E : Finset (L × R)) (col : L × R → ℕ) : Prop :=
  (∀ e ∈ E, ∀ e' ∈ E, col e = col e' → e ≠ e' → e.1 ≠ e'.1 ∧ e.2 ≠ e'.2) ∧
    ∀ x x' y y', (x, y) ∈ E → (x, y') ∈ E → (x', y) ∈ E → col (x, y') = col (x', y) →
      col (x, y) = col (x, y')

def HasInducedMatchings (L R : Type) (k s : ℝ) : Prop :=
  ∃ (E : Finset (L × R)) (col : L × R → ℕ), IsInducedMatchingDecomposition E col ∧
    k ≤ ((E.image col).card : ℝ) ∧
      ∀ i ∈ E.image col, s ≤ ((E.filter fun e => col e = i).card : ℝ)

theorem HasInducedMatchings.mono {k s k' s' : ℝ} (H : HasInducedMatchings L R k s)
    (hk : k' ≤ k) (hs : s' ≤ s) : HasInducedMatchings L R k' s' := by
  obtain ⟨E, col, h, hkE, hsE⟩ := H
  exact ⟨E, col, h, hk.trans hkE, fun i hi => hs.trans (hsE i hi)⟩

theorem HasInducedMatchings.map {k s : ℝ} {g : L → L'} {h : R → R'} (hg : Injective g)
    (hh : Injective h) (H : HasInducedMatchings L R k s) : HasInducedMatchings L' R' k s := by
  obtain ⟨E, col, ⟨hm, hi⟩, hkE, hsE⟩ := H
  set f : L × R → L' × R' := Prod.map g h with hfdef
  have hf : Injective f := hg.prodMap hh
  set col' : L' × R' → ℕ := extend f col (fun _ => 0) with hcol'
  have hc : ∀ e, col' (f e) = col e := fun e => hf.extend_apply col _ e
  have hcomp : col' ∘ f = col := funext hc
  have him : (E.image f).image col' = E.image col := by rw [image_image, hcomp]
  refine ⟨E.image f, col', ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [mem_image]
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ hcol hne
    rw [hc, hc] at hcol
    have hne' : e ≠ e' := fun h' => hne (h' ▸ rfl)
    obtain ⟨h1, h2⟩ := hm e he e' he' hcol hne'
    exact ⟨fun h' => h1 (hg h'), fun h' => h2 (hh h')⟩
  · intro x x' y y' hxy hxy' hx'y hcol
    simp only [mem_image] at hxy hxy' hx'y
    obtain ⟨⟨a, b⟩, hab, he1⟩ := hxy
    obtain ⟨⟨a2, b2⟩, hab2, he2⟩ := hxy'
    obtain ⟨⟨a3, b3⟩, hab3, he3⟩ := hx'y
    simp only [hfdef, Prod.map_apply, Prod.mk.injEq] at he1 he2 he3
    obtain ⟨rfl, rfl⟩ := he1
    obtain ⟨he2a, rfl⟩ := he2
    obtain ⟨rfl, he3b⟩ := he3
    obtain rfl : a2 = a := hg he2a
    obtain rfl : b3 = b := hh he3b
    have e1 := hc (a2, b3)
    have e2 := hc (a2, b2)
    have e3 := hc (a3, b3)
    simp only [hfdef, Prod.map_apply] at e1 e2 e3
    rw [e2, e3] at hcol
    rw [e1, e2]
    exact hi a2 a3 b3 b2 hab hab2 hab3 hcol
  · rwa [him]
  · intro i hi
    rw [him] at hi
    rw [filter_image, card_image_of_injective _ hf]
    simp only [hc]
    exact hsE i hi

theorem ruzsaSzemerediGraph_of_hasInducedMatchings [Fintype L] [Fintype R] {N : ℕ} {k s : ℝ}
    (H : HasInducedMatchings L R k s) (hL : Fintype.card L ≤ N) (hR : Fintype.card R ≤ N) :
    RuzsaSzemerediGraph N k s := by
  have H' := H.map (g := fun a => Fin.castLE hL (Fintype.equivFin L a))
    (h := fun b => Fin.castLE hR (Fintype.equivFin R b))
    ((Fin.castLE_injective hL).comp (Fintype.equivFin L).injective)
    ((Fin.castLE_injective hR).comp (Fintype.equivFin R).injective)
  obtain ⟨E, col, h1, h2, h3⟩ := H'
  exact ⟨E, col, h1, h2, fun i hi => by convert h3 i hi⟩

theorem hasInducedMatchings_of_ruzsaSzemerediGraph {N : ℕ} {k s : ℝ}
    (H : RuzsaSzemerediGraph N k s) : HasInducedMatchings (Fin N) (Fin N) k s := by
  obtain ⟨E, col, h1, h2, h3⟩ := H
  exact ⟨E, col, h1, h2, fun i hi => by convert h3 i hi⟩

theorem HasInducedMatchings.prod {k s k' s' : ℝ} (H : HasInducedMatchings L R k s)
    (H' : HasInducedMatchings L' R' k' s') (hk' : 0 ≤ k') (hs' : 0 ≤ s') :
    HasInducedMatchings (L × L') (R × R') (k * k') (s * s') := by
  obtain ⟨E, col, ⟨hm, hi⟩, hkE, hsE⟩ := H
  obtain ⟨E', col', ⟨hm', hi'⟩, hkE', hsE'⟩ := H'
  set f : (L × R) × (L' × R') → (L × L') × (R × R') :=
    fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)) with hfdef
  have hf : Injective f := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ h
    simp only [hfdef, Prod.mk.injEq] at h
    simp only [h]
  set col₂ : (L × L') × (R × R') → ℕ :=
    fun q => Nat.pair (col (q.1.1, q.2.1)) (col' (q.1.2, q.2.2)) with hcol₂
  have hmem : ∀ q, q ∈ (E ×ˢ E').image f ↔ (q.1.1, q.2.1) ∈ E ∧ (q.1.2, q.2.2) ∈ E' := by
    rintro ⟨⟨a, c⟩, ⟨b, d⟩⟩
    simp only [mem_image, mem_product, hfdef, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨a', b'⟩, ⟨c', d'⟩⟩, ⟨h1, h2⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨(a, b), (c, d)⟩, ⟨h1, h2⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
  have hpair : Injective fun p : ℕ × ℕ => Nat.pair p.1 p.2 :=
    fun p q h => Prod.ext_iff.2 (Nat.pair_eq_pair.1 h)
  have him : ((E ×ˢ E').image f).image col₂ =
      (E.image col ×ˢ E'.image col').image fun p : ℕ × ℕ => Nat.pair p.1 p.2 := by
    ext n
    constructor
    · intro hn
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hn
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      rw [mem_product] at hp
      exact mem_image.2 ⟨(col p.1, col' p.2),
        mem_product.2 ⟨mem_image_of_mem _ hp.1, mem_image_of_mem _ hp.2⟩, rfl⟩
    · intro hn
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 hn
      rw [mem_product] at hab
      obtain ⟨e, he, rfl⟩ := mem_image.1 hab.1
      obtain ⟨e', he', rfl⟩ := mem_image.1 hab.2
      exact mem_image.2 ⟨f (e, e'), mem_image_of_mem _ (mem_product.2 ⟨he, he'⟩), rfl⟩
  refine ⟨(E ×ˢ E').image f, col₂, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro q hq q' hq' hc hne
    rw [hmem] at hq hq'
    simp only [hcol₂, Nat.pair_eq_pair] at hc
    by_cases h : (q.1.1, q.2.1) = (q'.1.1, q'.2.1)
    · have h' : (q.1.2, q.2.2) ≠ (q'.1.2, q'.2.2) := by
        intro h'
        simp only [Prod.mk.injEq] at h h'
        exact hne (Prod.ext (Prod.ext h.1 h'.1) (Prod.ext h.2 h'.2))
      obtain ⟨h1, h2⟩ := hm' _ hq.2 _ hq'.2 hc.2 h'
      exact ⟨fun e => h1 (show q.1.2 = q'.1.2 from congrArg Prod.snd e),
        fun e => h2 (show q.2.2 = q'.2.2 from congrArg Prod.snd e)⟩
    · obtain ⟨h1, h2⟩ := hm _ hq.1 _ hq'.1 hc.1 h
      exact ⟨fun e => h1 (show q.1.1 = q'.1.1 from congrArg Prod.fst e),
        fun e => h2 (show q.2.1 = q'.2.1 from congrArg Prod.fst e)⟩
  · intro x x' y y' hxy hxy' hx'y hc
    rw [hmem] at hxy hxy' hx'y
    simp only [hcol₂, Nat.pair_eq_pair] at hc ⊢
    exact ⟨hi _ _ _ _ hxy.1 hxy'.1 hx'y.1 hc.1, hi' _ _ _ _ hxy.2 hxy'.2 hx'y.2 hc.2⟩
  · rw [him, card_image_of_injective _ hpair, card_product, Nat.cast_mul]
    exact mul_le_mul hkE hkE' hk' (Nat.cast_nonneg _)
  · intro i hi
    rw [him, mem_image] at hi
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hi
    rw [mem_product] at hab
    rw [filter_image, card_image_of_injective _ hf]
    have e : ((E ×ˢ E').filter fun p => col₂ (f p) = Nat.pair a b) =
        (E.filter fun e => col e = a) ×ˢ (E'.filter fun e => col' e = b) := by
      rw [← filter_product]
      refine filter_congr fun p _ => ?_
      simp only [hcol₂, hfdef, Nat.pair_eq_pair]
    rw [e, card_product, Nat.cast_mul]
    exact mul_le_mul (hsE a hab.1) (hsE' b hab.2) hs' (Nat.cast_nonneg _)

theorem hasInducedMatchings_unit : HasInducedMatchings Unit Unit 1 1 := by
  refine ⟨{((), ())}, fun _ => 0, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro e _ e' _ _ hne
    exact absurd (Subsingleton.elim e e') hne
  · intros
    rfl
  · simp
  · intro i hi
    rw [image_singleton, mem_singleton] at hi
    subst hi
    simp

theorem HasInducedMatchings.pow [Fintype L] [Fintype R] {k s : ℝ}
    (H : HasInducedMatchings L R k s) (hk : 0 ≤ k) (hs : 0 ≤ s) (r : ℕ) :
    ∃ (L' R' : Type) (_ : Fintype L') (_ : Fintype R'),
      Fintype.card L' = Fintype.card L ^ r ∧ Fintype.card R' = Fintype.card R ^ r ∧
        HasInducedMatchings L' R' (k ^ r) (s ^ r) := by
  induction r with
  | zero => exact ⟨Unit, Unit, inferInstance, inferInstance, by simp, by simp,
      by simpa using hasInducedMatchings_unit⟩
  | succ r ih =>
    obtain ⟨L', R', iL, iR, hL, hR, H'⟩ := ih
    refine ⟨L' × L, R' × R, inferInstance, inferInstance, ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, hL, pow_succ]
    · rw [Fintype.card_prod, hR, pow_succ]
    · rw [pow_succ, pow_succ]
      exact H'.prod H hk hs

theorem HasInducedMatchings.copies {k s : ℝ} (H : HasInducedMatchings L R k s) {t : ℕ}
    (ht : 0 < t) : HasInducedMatchings (Fin t × L) (Fin t × R) k (t * s) := by
  obtain ⟨E, col, ⟨hm, hi⟩, hkE, hsE⟩ := H
  set f : Fin t × (L × R) → (Fin t × L) × (Fin t × R) :=
    fun p => ((p.1, p.2.1), (p.1, p.2.2)) with hfdef
  have hf : Injective f := by
    rintro ⟨i, a, b⟩ ⟨i', a', b'⟩ h
    simp only [hfdef, Prod.mk.injEq] at h
    simp only [h]
  set colt : (Fin t × L) × (Fin t × R) → ℕ := fun q => col (q.1.2, q.2.2) with hcolt
  have hmem : ∀ q, q ∈ ((univ : Finset (Fin t)) ×ˢ E).image f ↔
      q.1.1 = q.2.1 ∧ (q.1.2, q.2.2) ∈ E := by
    rintro ⟨⟨i, a⟩, ⟨j, b⟩⟩
    simp only [mem_image, mem_product, mem_univ, true_and, hfdef, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨i', a', b'⟩, h1, ⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨rfl, h1⟩
    · rintro ⟨rfl, h1⟩
      exact ⟨⟨i, a, b⟩, h1, ⟨rfl, rfl⟩, rfl, rfl⟩
  have him : (((univ : Finset (Fin t)) ×ˢ E).image f).image colt = E.image col := by
    rw [image_image]
    ext c
    simp only [mem_image, mem_product, mem_univ, true_and, comp_apply, hcolt, hfdef]
    constructor
    · rintro ⟨⟨i, e⟩, he, rfl⟩
      exact ⟨e, he, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨⟨0, ht⟩, e⟩, he, rfl⟩
  refine ⟨((univ : Finset (Fin t)) ×ˢ E).image f, colt, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro q hq q' hq' hc hne
    rw [hmem] at hq hq'
    by_cases h : q.1.1 = q'.1.1
    · have h' : (q.1.2, q.2.2) ≠ (q'.1.2, q'.2.2) := by
        intro h'
        simp only [Prod.mk.injEq] at h'
        exact hne (Prod.ext (Prod.ext h h'.1) (Prod.ext (hq.1.symm.trans (h.trans hq'.1)) h'.2))
      obtain ⟨h1, h2⟩ := hm _ hq.2 _ hq'.2 hc h'
      exact ⟨fun e => h1 (show q.1.2 = q'.1.2 from congrArg Prod.snd e),
        fun e => h2 (show q.2.2 = q'.2.2 from congrArg Prod.snd e)⟩
    · refine ⟨fun e => h (congrArg Prod.fst e), fun e => h ?_⟩
      rw [hq.1, hq'.1]
      exact congrArg Prod.fst e
  · intro x x' y y' hxy hxy' hx'y hc
    rw [hmem] at hxy hxy' hx'y
    exact hi _ _ _ _ hxy.2 hxy'.2 hx'y.2 hc
  · rwa [him]
  · intro i hi
    rw [him] at hi
    rw [filter_image, card_image_of_injective _ hf]
    have e : (((univ : Finset (Fin t)) ×ˢ E).filter fun p => colt (f p) = i) =
        (univ : Finset (Fin t)) ×ˢ (E.filter fun e => col e = i) := by
      rw [← filter_product_right]
    rw [e, card_product, card_univ, Fintype.card_fin, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (hsE i hi) (Nat.cast_nonneg _)

theorem IsInducedMatchingDecomposition.filter {E : Finset (L × R)} {col : L × R → ℕ}
    (h : IsInducedMatchingDecomposition E col) (T : Finset ℕ) :
    IsInducedMatchingDecomposition (E.filter fun e => col e ∈ T) col := by
  refine ⟨fun e he e' he' hc hne => h.1 e (mem_filter.1 he).1 e' (mem_filter.1 he').1 hc hne,
    fun x x' y y' hxy hxy' hx'y hc => h.2 x x' y y' (mem_filter.1 hxy).1 (mem_filter.1 hxy').1
      (mem_filter.1 hx'y).1 hc⟩

theorem hasInducedMatchings_of_subset {E : Finset (L × R)} {col : L × R → ℕ}
    (h : IsInducedMatchingDecomposition E col) {T : Finset ℕ} (hT : T ⊆ E.image col) {s : ℝ}
    (hs : ∀ i ∈ T, s ≤ ((E.filter fun e => col e = i).card : ℝ)) :
    HasInducedMatchings L R T.card s := by
  have him : (E.filter fun e => col e ∈ T).image col = T := by
    ext i
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨e, ⟨_, he⟩, rfl⟩
      exact he
    · intro hi
      obtain ⟨e, he, rfl⟩ := mem_image.1 (hT hi)
      exact ⟨e, ⟨he, hi⟩, rfl⟩
  refine ⟨E.filter fun e => col e ∈ T, col, h.filter T, by rw [him], fun i hi => ?_⟩
  rw [him] at hi
  rw [filter_filter]
  have e : (E.filter fun e => col e ∈ T ∧ col e = i) = E.filter fun e => col e = i :=
    filter_congr fun e _ => ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hi, h⟩⟩
  rw [e]
  exact hs i hi

theorem palette_inter {E : Finset (L × R)} {col : L × R → ℕ}
    (h : IsInducedMatchingDecomposition E col) {x : L} {y : R} (hxy : (x, y) ∈ E) :
    (E.filter fun e => e.1 = x).image col ∩ (E.filter fun e => e.2 = y).image col =
      {col (x, y)} := by
  ext i
  simp only [mem_inter, mem_image, mem_filter, mem_singleton]
  constructor
  · rintro ⟨⟨⟨x1, y'⟩, ⟨h1, rfl⟩, rfl⟩, ⟨⟨x', y2⟩, ⟨h2, rfl⟩, he⟩⟩
    exact (h.2 x1 x' y2 y' hxy h1 h2 he.symm).symm
  · rintro rfl
    exact ⟨⟨(x, y), ⟨hxy, rfl⟩, rfl⟩, ⟨(x, y), ⟨hxy, rfl⟩, rfl⟩⟩

theorem eq_of_fst_eq_of_col_eq {E : Finset (L × R)} {col : L × R → ℕ}
    (h : IsInducedMatchingDecomposition E col) {e e' : L × R} (he : e ∈ E) (he' : e' ∈ E)
    (h1 : e.1 = e'.1) (hc : col e = col e') : e = e' := by
  by_contra hne
  exact (h.1 e he e' he' hc hne).1 h1

theorem eq_of_snd_eq_of_col_eq {E : Finset (L × R)} {col : L × R → ℕ}
    (h : IsInducedMatchingDecomposition E col) {e e' : L × R} (he : e ∈ E) (he' : e' ∈ E)
    (h2 : e.2 = e'.2) (hc : col e = col e') : e = e' := by
  by_contra hne
  exact (h.1 e he e' he' hc hne).2 h2

end

end B0154
