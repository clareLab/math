module

public import B0075.Rank.Generators
public import B0075.Rank.Labelled
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

namespace B0075

open Finset Function

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

open Labelling

noncomputable def restrictFormLinear (s : ℕ) (B : Finset (Fin d)) :
    ((Fin d → V) → K) →ₗ[K] ((Fin s → V) → K) :=
  if hB : B.card = s then
    { toFun := restrictForm (B.orderEmbOfFin hB)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  else 0

omit [Module K V] in
theorem restrictFormLinear_of_card {s : ℕ} {B : Finset (Fin d)} (hB : B.card = s)
    (f : (Fin d → V) → K) : restrictFormLinear s B f = restrictForm (B.orderEmbOfFin hB) f := by
  simp only [restrictFormLinear, hB, ↓reduceDIte]; rfl

omit [Module K V] in
theorem restrictFormLinear_of_card_ne {s : ℕ} {B : Finset (Fin d)} (hB : B.card ≠ s)
    (f : (Fin d → V) → K) : restrictFormLinear s B f = 0 := by
  simp [restrictFormLinear, hB]

omit [Field K] [Module K V] in
theorem restrictForm_comp_perm {s : ℕ} {e : Fin s → Fin d} (he : Injective e)
    (σ : Equiv.Perm (Fin d)) (f : (Fin d → V) → K) :
    restrictForm e (fun h => f (h ∘ σ)) = restrictForm (fun j => σ.symm (e j)) f := by
  have he' : Injective fun j => σ.symm (e j) := σ.symm.injective.comp he
  funext z
  simp only [restrictForm]
  congr 1
  funext i
  simp only [comp_apply]
  by_cases hi : ∃ j, σ.symm (e j) = i
  · obtain ⟨j, rfl⟩ := hi
    rw [Equiv.apply_symm_apply, he.extend_apply, he'.extend_apply (f := fun j => σ.symm (e j))]
  · have hi' : ¬∃ j, e j = σ i := fun ⟨j, hj⟩ => hi ⟨j, by rw [hj, Equiv.symm_apply_apply]⟩
    rw [extend_apply' _ _ _ hi', extend_apply' _ _ _ hi]; rfl

omit [Module K V] in
theorem restrictFormLinear_perm {s : ℕ} {B : Finset (Fin d)} {f : (Fin d → V) → K}
    (hf : IsSymmetricOn B f) (σ : Equiv.Perm (Fin d)) :
    restrictFormLinear s (B.map σ.toEmbedding) (fun h => f (h ∘ σ)) = restrictFormLinear s B f := by
  by_cases hB : B.card = s
  · have hB' : (B.map σ.toEmbedding).card = s := by rw [card_map, hB]
    rw [restrictFormLinear_of_card hB', restrictFormLinear_of_card hB,
      restrictForm_comp_perm ((B.map σ.toEmbedding).orderEmbOfFin hB').injective]
    refine restrictForm_eq_of_symmetric (B.orderEmbOfFin hB).injective
      (σ.symm.injective.comp ((B.map σ.toEmbedding).orderEmbOfFin hB').injective)
      (mem_iff_orderEmbOfFin hB) (fun i => ?_) hf
    rw [show i ∈ B ↔ σ i ∈ B.map σ.toEmbedding by simp,
      mem_iff_orderEmbOfFin hB']
    exact ⟨fun ⟨j, hj⟩ => ⟨j, by simp only [comp_apply]; rw [hj, Equiv.symm_apply_apply]⟩,
      fun ⟨j, hj⟩ => ⟨j, by simp only [comp_apply] at hj; rw [← hj, Equiv.apply_symm_apply]⟩⟩
  · have hB' : (B.map σ.toEmbedding).card ≠ s := by rw [card_map]; exact hB
    rw [restrictFormLinear_of_card_ne hB', restrictFormLinear_of_card_ne hB]

omit [AddCommGroup V] [Module K V] in
theorem blockEval_linear {s : ℕ} {ι : Type} (u : Finset ι) (c : ι → K) (S₀ : (Fin s → V) → K)
    (S : ι → (Fin s → V) → K) (B : Finset (Fin d)) (h : Fin d → V) :
    blockEval (S₀ - ∑ l ∈ u, c l • S l) B h =
      blockEval S₀ B h - ∑ l ∈ u, c l * blockEval (S l) B h := by
  unfold blockEval
  split_ifs
  · simp [Finset.sum_apply]
  · simp

omit [AddCommGroup V] [Module K V] in
theorem blockEval_sum_smul {s : ℕ} {ι : Type} (u : Finset ι) (c : ι → K)
    (S : ι → (Fin s → V) → K) (B : Finset (Fin d)) (h : Fin d → V) :
    blockEval (∑ l ∈ u, c l • S l) B h = ∑ l ∈ u, c l * blockEval (S l) B h := by
  unfold blockEval
  split_ifs
  · simp [Finset.sum_apply]
  · simp

theorem decompOn_blockEval_restrictForm {W : Set V} {B' B : Finset (Fin d)} {s : ℕ} {M : ℕ}
    {u : (Fin d → V) → K} (hu : IsMultilinearOn B' u) (hd : DecompOn W B' u M)
    (hB : B.card = s) : DecompOn W B (blockEval (restrictFormLinear s B' u) B) M := by
  by_cases hB' : B'.card = s
  · obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin d),
        ∀ j, σ (B'.orderEmbOfFin hB' j) = B.orderEmbOfFin hB j := by
      have he := (B'.orderEmbOfFin hB').injective
      let e₀ : {x // x ∈ Set.range (B'.orderEmbOfFin hB')} ≃
          {x // x ∈ Set.range (B.orderEmbOfFin hB)} :=
        (Equiv.ofInjective _ he).symm.trans (Equiv.ofInjective _ (B.orderEmbOfFin hB).injective)
      refine ⟨e₀.extendSubtype, fun j => ?_⟩
      rw [Equiv.extendSubtype_apply_of_mem e₀ (B'.orderEmbOfFin hB' j) ⟨j, rfl⟩]
      have : (Equiv.ofInjective _ he).symm ⟨B'.orderEmbOfFin hB' j, ⟨j, rfl⟩⟩ = j :=
        (Equiv.ofInjective _ he).symm_apply_eq.2 (Subtype.ext rfl)
      simp [e₀, this]
    have hmap : B'.map σ.toEmbedding = B := by
      ext i
      rw [mem_map_equiv, mem_iff_orderEmbOfFin hB', mem_iff_orderEmbOfFin hB]
      constructor
      · rintro ⟨j, hj⟩; exact ⟨j, by rw [← hσ, hj, Equiv.apply_symm_apply]⟩
      · rintro ⟨j, hj⟩; exact ⟨j, by rw [← hj, ← hσ, Equiv.symm_apply_apply]⟩
    have := hd.perm σ
    rw [hmap] at this
    refine this.congr fun h _ => ?_
    rw [restrictFormLinear_of_card hB']
    simp only [blockEval, hB, ↓reduceDIte, restrictForm]
    refine hu.eq_of_eqOn _ _ fun i hi => ?_
    obtain ⟨j, rfl⟩ := (mem_iff_orderEmbOfFin hB' i).1 hi
    rw [(B'.orderEmbOfFin hB').injective.extend_apply, comp_apply, hσ]
  · rw [restrictFormLinear_of_card_ne hB']
    refine (DecompOn.zero.mono (Nat.zero_le M)).congr fun h _ => ?_
    simp [blockEval]

omit [AddCommGroup V] [Module K V] in
theorem prod_ite_mem {P S : Finset (Finset (Fin d))} (hS : S ⊆ P)
    (u v : Finset (Fin d) → K) :
    ∏ B ∈ P, (if B ∈ S then u B else v B) = (∏ B ∈ S, u B) * ∏ B ∈ P \ S, v B := by
  rw [Finset.prod_ite]
  congr 2
  · ext B; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  · ext B; simp [mem_sdiff]

omit [Field K] [AddCommGroup V] [Module K V] in
theorem image_map_image_map_symm (P : Finset (Finset (Fin d))) (σ : Equiv.Perm (Fin d)) :
    (P.image fun B => B.map σ.toEmbedding).image (fun B => B.map σ.symm.toEmbedding) = P := by
  rw [image_image]
  convert image_id (s := P)
  funext B
  exact Term.map_map_symm B σ

theorem exists_top_weight_reduction (o : Option ℕ) (W : Set V) (hW : (0 : V) ∈ W)
    {T : (Fin d → V) → K}
    (hTs : IsSymmetricOn univ T) (w : ℕ) {ι : Type} [Fintype ι]
    (t : ι → Term K V d) (ht : IsExpansion W T (w + 1) t)
    (hf : ∀ a, ∀ B ∈ (t a).P,
      IsSymmetricOn B ((t a).f B) ∧ IsClassicalOnChar o B ((t a).f B) ∧ 2 ≤ B.card) :
    ∃ (Λ : Type) (_ : Fintype Λ) (g : Λ → Form K V) (c : (Λ → ℕ) → K)
      (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
      Fintype.card Λ ≤ (d + 1) * (Fintype.card ι * 2 ^ d) ∧
      Fintype.card κ ≤ Fintype.card ι + Fintype.card ι * 2 ^ d *
        (Nat.factorial d * 2 ^ (2 ^ d) * (2 * Fintype.card ι + 1) ^ d *
          (2 * Fintype.card ι)) ∧
      (∀ x, 2 ≤ (g x).1 ∧ (g x).1 < d ∧ IsMultilinearOn univ (g x).2 ∧
        IsSymmetricOn univ (g x).2 ∧ IsClassicalOnChar o univ (g x).2) ∧
      IsExpansion W (fun h => T h - ∑ μ ∈ Fintype.piFinset (fun _ : Λ => range (d + 1)),
        c μ * symmetrisedProduct g μ h) w t' := by
  obtain ⟨hval, hsum⟩ := ht
  set N := Fintype.card ι with hN
  let rel : Equiv.Perm (Fin d) → ι ⊕ ι → Term K V d := fun σ =>
    Sum.elim t fun a => ((t a).perm σ).withCoeff (-(t a).c)
  have hrel_eval : ∀ σ a h, (rel σ (Sum.inr a)).eval h = -(t a).eval (h ∘ σ) := by
    intro σ a h
    simp only [rel, Sum.elim_inr, Term.eval_withCoeff]
    rw [← Term.eval_perm σ (t a) h, Term.eval]
    simp only [Term.perm]; ring
  have hrel_zero : ∀ σ (h : Fin d → V), (∀ i, h i ∈ W) → ∑ a, (rel σ a).eval h = 0 := by
    intro σ h hh
    rw [Fintype.sum_sum_type]
    simp only [hrel_eval, Finset.sum_neg_distrib]
    have h1 := hsum h hh
    have h2 := hsum (h ∘ σ) fun i => hh (σ i)
    rw [hTs σ (fun _ hi => absurd (mem_univ _) hi)] at h2
    simp only [rel, Sum.elim_inl]
    rw [← h1, ← h2, add_neg_cancel]
  have hrel_valid : ∀ σ a, (rel σ a).IsPartitionProduct univ := by
    intro σ a
    cases a with
    | inl a => exact (hval a).1
    | inr a => exact ((hval a).1.perm_univ σ).withCoeff _
  have hrel_w : ∀ σ a, weight (rel σ a).P ≤ w + 1 := by
    intro σ a
    cases a with
    | inl a => exact (hval a).2.2
    | inr a =>
      show weight ((t a).perm σ).P ≤ w + 1
      rw [Term.weight_perm]; exact (hval a).2.2
  have hgen : ∀ (σ : Equiv.Perm (Fin d)) (π : Finset (Finset (Fin d))), ∃ (κ : Type) (_ : Fintype κ)
      (g : κ → Finset (Fin d) × ((Fin d → V) → K)),
      Fintype.card κ + 1 ≤ (2 * N + 1) ^ d ∧
      (∀ j, IsMultilinearOn (g j).1 (g j).2 ∧ DecompOn W (g j).1 (g j).2 (2 * N)) ∧
      (IsPartition univ π → weight π = w + 1 →
        ∀ ψ : Finset (Fin d) → Module.Dual K ((Fin d → V) → K), (∀ j, ψ (g j).1 (g j).2 = 0) →
        ∑ a ∈ univ.filter (fun a => (rel σ a).P = π),
          (rel σ a).c * ∏ B ∈ π, ψ B ((rel σ a).f B) = 0) := by
    intro σ π
    by_cases hπ : IsPartition univ π ∧ weight π = w + 1
    · obtain ⟨κ, _, g, hc, hg, hψ⟩ :=
        exists_generators W hW d univ (by simp) (rel σ) π (hrel_valid σ)
        hπ.1 (fun a => (hrel_w σ a).trans hπ.2.ge) (hrel_zero σ)
      have hcard : Fintype.card (ι ⊕ ι) = 2 * N := by rw [Fintype.card_sum]; ring
      refine ⟨κ, inferInstance, g, by rw [hcard] at hc; exact hc, fun j => ?_, fun _ _ => hψ⟩
      obtain ⟨h1, h2⟩ := hg j
      exact ⟨h1, h2.mono hcard.le⟩
    · exact ⟨Empty, inferInstance, Empty.elim, by simpa using Nat.one_le_pow _ _ (by omega),
        fun j => j.elim, fun h1 h2 => absurd ⟨h1, h2⟩ hπ⟩
  choose κg hκg gens hgc hgv hgψ using hgen
  let Γ := Σ p : Equiv.Perm (Fin d) × Finset (Finset (Fin d)), κg p.1 p.2
  let gen : Γ → Finset (Fin d) × ((Fin d → V) → K) := fun j => gens j.1.1 j.1.2 j.2
  have hgenv : ∀ j, IsMultilinearOn (gen j).1 (gen j).2 ∧ DecompOn W (gen j).1 (gen j).2 (2 * N) :=
    fun j => hgv _ _ j.2
  have hΓ : Fintype.card Γ ≤ Nat.factorial d * 2 ^ (2 ^ d) * (2 * N + 1) ^ d := by
    rw [Fintype.card_sigma]
    calc ∑ p, Fintype.card (κg p.1 p.2) ≤
          ∑ _p : Equiv.Perm (Fin d) × Finset (Finset (Fin d)), (2 * N + 1) ^ d :=
          Finset.sum_le_sum fun p _ => by have := hgc p.1 p.2; omega
      _ = Nat.factorial d * 2 ^ (2 ^ d) * (2 * N + 1) ^ d := by
          simp [Fintype.card_prod, Fintype.card_perm, Fintype.card_finset, Fintype.card_fin]
  let 𝒩 : ∀ s : ℕ, Submodule K ((Fin s → V) → K) := fun s =>
    Submodule.span K (Set.range fun j : Γ => restrictFormLinear s (gen j).1 (gen j).2)
  let τ : ℕ → Type := fun s => {p : ι × Finset (Fin d) //
    weight (t p.1).P = w + 1 ∧ p.2 ∈ (t p.1).P ∧ p.2.card = s}
  let fac : ∀ s, τ s → (Fin s → V) → K := fun s p =>
    restrictFormLinear s p.1.2 ((t p.1.1).f p.1.2)
  have hreps : ∀ s, ∃ (q : ℕ) (y : Fin q → τ s) (φ : Fin q → Module.Dual K ((Fin s → V) → K)),
      q ≤ Fintype.card (τ s) ∧ (∀ l, ∀ z ∈ 𝒩 s, φ l z = 0) ∧
      ∀ p, fac s p - ∑ l, φ l (fac s p) • fac s (y l) ∈ 𝒩 s := by
    intro s
    let u : τ s → ((Fin s → V) → K) ⧸ 𝒩 s := fun p => (𝒩 s).mkQ (fac s p)
    obtain ⟨q, y, φq, hq, hrep⟩ :=
      exists_span_reps (K := K) u u fun p => Submodule.subset_span ⟨p, rfl⟩
    refine ⟨q, y, fun l => (φq l).comp (𝒩 s).mkQ, hq, fun l z hz => ?_, fun p => ?_⟩
    · simp only [LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).2 hz, map_zero]
    · rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum]
      simp only [map_smul, LinearMap.comp_apply]
      exact sub_eq_zero.2 (hrep p)
  choose q ys φs hq hφ0 hφrep using hreps
  let Λ := Σ s : Fin (d + 1), Fin (q s)
  let g : Λ → Form K V := fun x => ⟨x.1, fac x.1 (ys x.1 x.2)⟩
  let ψ : Λ → Finset (Fin d) → Module.Dual K ((Fin d → V) → K) := fun x B =>
    (φs x.1 x.2).comp (restrictFormLinear x.1 B)
  have hg : ∀ x, 2 ≤ (g x).1 ∧ (g x).1 < d ∧ IsMultilinearOn univ (g x).2 ∧
      IsSymmetricOn univ (g x).2 ∧ IsClassicalOnChar o univ (g x).2 := by
    intro x
    rcases hy : ys x.1 x.2 with ⟨⟨a, B⟩, hw, hB, hcard⟩
    have e : (g x).2 = restrictForm (B.orderEmbOfFin hcard) ((t a).f B) := by
      show fac x.1 (ys x.1 x.2) = _
      rw [hy]; exact restrictFormLinear_of_card hcard _
    have hmem := mem_iff_orderEmbOfFin hcard
    have hinj := (B.orderEmbOfFin hcard).injective
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show 2 ≤ (x.1 : ℕ)
      rw [← hcard]; exact (hf a B hB).2.2
    · show (x.1 : ℕ) < d
      rw [← hcard]
      have := card_lt_card ((hval a).1.part.ssubset_of_two_le (hval a).2.1 hB)
      simpa using this
    · rw [e]; exact restrictForm_isMultilinearOn hinj hmem ((hval a).1.form B hB)
    · rw [e]; exact restrictForm_isSymmetricOn hinj hmem (hf a B hB).1
    · rw [e]; exact fun q hq => restrictForm_isClassicalOn hinj hmem ((hf a B hB).2.1 q hq)
  let C : Labelling Λ d → K := fun L =>
    ∑ a ∈ univ.filter (fun a => (t a).P = L.supp ∧ weight (t a).P = w + 1),
      (t a).c * ∏ B ∈ L.supp, (L B).elim 0 (fun x => ψ x B) ((t a).f B)
  have hzero : ∀ L : Labelling Λ d, (¬IsPartition univ L.supp ∨ weight L.supp ≠ w + 1) →
      C L = 0 := by
    intro L hL
    refine Finset.sum_eq_zero fun a ha => ?_
    obtain ⟨h1, h2⟩ := (mem_filter.1 ha).2
    exfalso
    rcases hL with hL | hL
    · exact hL (h1 ▸ (hval a).1.part)
    · exact hL (h1 ▸ h2)
  have hψgen : ∀ (L : Labelling Λ d) (j : Γ),
      (L (gen j).1).elim 0 (fun x => ψ x (gen j).1) (gen j).2 = 0 := by
    intro L j
    cases L (gen j).1 with
    | none => rfl
    | some x => exact hφ0 x.1 x.2 _ (Submodule.subset_span ⟨j, rfl⟩)
  have hrelP : ∀ σ a, (rel σ (Sum.inr a)).P = (t a).P.image (fun B => B.map σ.toEmbedding) :=
    fun _ _ => rfl
  have hinv : ∀ L : Labelling Λ d, IsPartition univ L.supp → ∀ σ : Equiv.Perm (Fin d),
      C (L.permLabel σ) = C L := by
    intro L hL σ
    by_cases hwL : weight L.supp = w + 1
    · have hc := hgψ σ.symm L.supp hL hwL (fun B => (L B).elim 0 (fun x => ψ x B))
        (fun j => hψgen L ⟨(σ.symm, L.supp), j⟩)
      rw [Finset.sum_filter, Fintype.sum_sum_type, ← Finset.sum_filter,
        ← Finset.sum_filter] at hc
      have h1 : ∑ a ∈ univ.filter (fun a => (rel σ.symm (Sum.inl a)).P = L.supp),
          (rel σ.symm (Sum.inl a)).c * ∏ B ∈ L.supp,
            (L B).elim 0 (fun x => ψ x B) ((rel σ.symm (Sum.inl a)).f B) = C L := by
        refine Finset.sum_congr ?_ fun a _ => rfl
        ext a
        simp only [mem_filter, mem_univ, true_and]
        show (t a).P = L.supp ↔ (t a).P = L.supp ∧ weight (t a).P = w + 1
        exact ⟨fun h => ⟨h, h ▸ hwL⟩, fun h => h.1⟩
      have h2 : ∑ a ∈ univ.filter (fun a => (rel σ.symm (Sum.inr a)).P = L.supp),
          (rel σ.symm (Sum.inr a)).c * ∏ B ∈ L.supp,
            (L B).elim 0 (fun x => ψ x B) ((rel σ.symm (Sum.inr a)).f B) =
            -C (L.permLabel σ) := by
        simp only [C]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr ?_ fun a ha => ?_
        · ext a
          simp only [mem_filter, mem_univ, true_and]
          rw [hrelP, supp_permLabel]
          constructor
          · intro h
            refine ⟨?_, ?_⟩
            · rw [← h]
              have := image_map_image_map_symm (t a).P σ.symm
              rw [Equiv.symm_symm] at this
              exact this.symm
            · rw [← weight_image_map (t a).P σ.symm, h, hwL]
          · rintro ⟨h, -⟩
            rw [h]
            exact image_map_image_map_symm L.supp σ
        · have hP' : (L.permLabel σ).supp = (t a).P := (mem_filter.1 ha).2.1.symm
          have hP : (t a).P.image (fun B => B.map σ.symm.toEmbedding) = L.supp := by
            rw [← hP', supp_permLabel]; exact image_map_image_map_symm L.supp σ
          simp only [rel, Sum.elim_inr, Term.withCoeff, Term.perm]
          rw [hP', neg_mul]
          congr 2
          conv_lhs => rw [← hP]
          rw [Finset.prod_image fun B _ B' _ hBB' => Finset.map_injective _ hBB']
          refine Finset.prod_congr rfl fun B₀ hB₀ => ?_
          have e : (B₀.map σ.symm.toEmbedding).map σ.toEmbedding = B₀ := by
            have := Term.map_map_symm B₀ σ.symm
            rwa [Equiv.symm_symm] at this
          simp only [Equiv.symm_symm, e, permLabel]
          cases L (B₀.map σ.symm.toEmbedding) with
          | none => rfl
          | some x =>
            simp only [Option.elim, ψ, LinearMap.comp_apply]
            rw [restrictFormLinear_perm (hf a B₀ hB₀).1 σ.symm]
      rw [h1, h2] at hc
      exact (add_neg_eq_zero.1 hc).symm
    · rw [hzero L (Or.inr hwL), hzero _ (Or.inr (by rwa [weight_supp_permLabel]))]
  obtain ⟨c, hcoef⟩ := sum_coeff_eq_sum_symmetrisedProduct g (w + 1) C hinv hzero
  let pr : ι → Finset (Fin d) → (Fin d → V) → K := fun a B h =>
    ∑ x, ψ x B ((t a).f B) * blockEval (g x).2 B h
  let nr : ι → Finset (Fin d) → (Fin d → V) → K := fun a B h => (t a).f B h - pr a B h
  have hpr_mult : ∀ a B, IsMultilinearOn B (pr a B) := fun a B =>
    IsMultilinearOn.sum _ fun x _ => (blockEval_isMultilinearOn (hg x).2.2.1 B).const_mul _
  have hnr_mult : ∀ a, ∀ B ∈ (t a).P, IsMultilinearOn B (nr a B) := fun a B hB =>
    ((hval a).1.form B hB).sub (hpr_mult a B)
  have hnr_dec : ∀ a, weight (t a).P = w + 1 → ∀ B ∈ (t a).P,
      DecompOn W B (nr a B) (Fintype.card Γ * (2 * N)) := by
    intro a ha B hB
    have hsd : B.card < d + 1 := Nat.lt_succ_of_le (card_finset_fin_le B)
    let pp : τ B.card := ⟨(a, B), ha, hB, rfl⟩
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hφrep B.card pp)
    have hfac : ∀ h, blockEval (fac B.card pp) B h = (t a).f B h := fun h => by
      show blockEval (restrictFormLinear B.card B ((t a).f B)) B h = _
      rw [restrictFormLinear_of_card rfl]
      exact blockEval_restrictForm rfl ((hval a).1.form B hB) h
    have hpr : ∀ h, pr a B h = ∑ l, φs B.card l (fac B.card pp) *
        blockEval (fac B.card (ys B.card l)) B h := by
      intro h
      simp only [pr]
      rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨B.card, hsd⟩]
      · rfl
      · intro s _ hs
        refine Finset.sum_eq_zero fun l _ => ?_
        have hne : B.card ≠ (s : ℕ) := fun h => hs (Fin.ext h.symm)
        simp only [ψ, LinearMap.comp_apply, restrictFormLinear_of_card_ne hne, map_zero, zero_mul]
      · intro h; exact absurd (mem_univ _) h
    refine ((DecompOn.sum univ fun j _ => (decompOn_blockEval_restrictForm (hgenv j).1
      (hgenv j).2 rfl).const_mul (α j)).mono (by rw [card_univ])).congr fun h _ => ?_
    calc ∑ j ∈ univ, α j * blockEval (restrictFormLinear B.card (gen j).1 (gen j).2) B h
        = blockEval (∑ j ∈ univ, α j • restrictFormLinear B.card (gen j).1 (gen j).2) B h :=
          (blockEval_sum_smul _ _ _ _ _).symm
      _ = blockEval (fac B.card pp - ∑ l ∈ univ, φs B.card l (fac B.card pp) •
          fac B.card (ys B.card l)) B h := by rw [hα]
      _ = blockEval (fac B.card pp) B h - ∑ l ∈ univ, φs B.card l (fac B.card pp) *
          blockEval (fac B.card (ys B.card l)) B h := blockEval_linear _ _ _ _ _ _
      _ = nr a B h := by rw [hfac, ← hpr]
  have hexpand : ∀ a (h : Fin d → V), (t a).eval h = (t a).c * ∏ B ∈ (t a).P, pr a B h +
      ∑ S ∈ (t a).P.powerset.erase (t a).P,
        (t a).c * ((∏ B ∈ S, pr a B h) * ∏ B ∈ (t a).P \ S, nr a B h) := by
    intro a h
    have e : ∀ B, (t a).f B h = pr a B h + nr a B h := fun B => by simp only [nr]; ring
    rw [Term.eval, Finset.prod_congr rfl fun B _ => e B, Finset.prod_add,
      ← Finset.add_sum_erase _ _ (mem_powerset_self _), sdiff_self, bot_eq_empty, prod_empty,
      mul_one,
      mul_add, Finset.mul_sum]
  have hmainpart : ∀ h, ∑ a ∈ univ.filter (fun a => weight (t a).P = w + 1),
      (t a).c * ∏ B ∈ (t a).P, pr a B h = ∑ L, C L * labelEval g L h := by
    intro h
    have e1 : ∀ a, (t a).c * ∏ B ∈ (t a).P, pr a B h =
        ∑ L ∈ univ.filter (fun L : Labelling Λ d => L.supp = (t a).P),
          (t a).c * (∏ B ∈ L.supp, (L B).elim 0 (fun x => ψ x B) ((t a).f B)) *
            labelEval g L h := by
      intro a
      simp only [pr]
      rw [prod_sum_eq_sum_labelling, Finset.mul_sum]
      refine Finset.sum_congr rfl fun L hL => ?_
      have hsL := (mem_filter.1 hL).2
      rw [labelEval_eq, hsL, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun B hB => ?_
      rw [← hsL] at hB
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB)
      rw [hx]; rfl
    rw [Finset.sum_congr rfl fun a _ => e1 a]
    rw [Finset.sum_comm' (t' := univ) (s' := fun L => univ.filter
      (fun a => (t a).P = L.supp ∧ weight (t a).P = w + 1))]
    · refine Finset.sum_congr rfl fun L _ => ?_
      simp only [C]
      rw [Finset.sum_mul]
    · intro a L
      simp only [mem_filter, mem_univ, true_and, and_true]
      exact ⟨fun h => ⟨h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm⟩⟩
  have hdec : ∀ (a : ι) (B : Finset (Fin d)), ∃ (κ : Type) (_ : Fintype κ)
      (r : κ → Term K V d), Fintype.card κ ≤ Fintype.card Γ * (2 * N) ∧
      (∀ k, (r k).IsPartitionProduct B ∧ 2 ≤ (r k).P.card) ∧
      (weight (t a).P = w + 1 → B ∈ (t a).P → ∀ h, (∀ i, h i ∈ W) →
        nr a B h = ∑ k, (r k).eval h) := by
    intro a B
    by_cases hab : weight (t a).P = w + 1 ∧ B ∈ (t a).P
    · obtain ⟨κ, _, r, hc, hr, he⟩ := hnr_dec a hab.1 B hab.2
      exact ⟨κ, inferInstance, r, hc, hr, fun _ _ => he⟩
    · exact ⟨Empty, inferInstance, Empty.elim, by simp, fun k => k.elim,
        fun h1 h2 => absurd ⟨h1, h2⟩ hab⟩
  choose κd hκd rd hrdc hrdv hrde using hdec
  let B0 : ι → Finset (Finset (Fin d)) → Finset (Fin d) := fun a S =>
    if h : ((t a).P \ S).Nonempty then h.choose else ∅
  have hB0 : ∀ a, ∀ S ∈ (t a).P.powerset.erase (t a).P, B0 a S ∈ (t a).P ∧ B0 a S ∉ S := by
    intro a S hS
    obtain ⟨hne, hsub⟩ := mem_erase.1 hS
    have hsub' := mem_powerset.1 hsub
    have hn : ((t a).P \ S).Nonempty := by
      rw [sdiff_nonempty]; exact fun h => hne (subset_antisymm hsub' h)
    simp only [B0, hn, ↓reduceDIte]
    exact mem_sdiff.1 hn.choose_spec
  let base : ι → Finset (Finset (Fin d)) → Term K V d := fun a S =>
    ⟨(t a).P, fun B => if B ∈ S then pr a B else nr a B, (t a).c⟩
  have hbase : ∀ a S, (base a S).IsPartitionProduct univ := by
    intro a S
    refine ⟨(hval a).1.part, fun B hB => ?_⟩
    show IsMultilinearOn B (if B ∈ S then pr a B else nr a B)
    split_ifs
    · exact hpr_mult a B
    · exact hnr_mult a B hB
  let top := {a : ι // weight (t a).P = w + 1}
  let non := {a : ι // ¬weight (t a).P = w + 1}
  let Rem := Σ a : top, Σ S : {S // S ∈ (t a.1).P.powerset.erase (t a.1).P},
    κd a.1 (B0 a.1 S.1)
  let rem : Rem → Term K V d := fun r =>
    (base r.1.1 r.2.1.1).replace (B0 r.1.1 r.2.1.1) (rd r.1.1 (B0 r.1.1 r.2.1.1) r.2.2)
  refine ⟨Λ, inferInstance, g, c, non ⊕ Rem, inferInstance, Sum.elim (fun a => t a.1) rem,
    ?_, ?_, hg, ⟨fun k => ?_, fun h hh => ?_⟩⟩
  · rw [Fintype.card_sigma]
    calc ∑ s : Fin (d + 1), Fintype.card (Fin (q s)) ≤ ∑ _s : Fin (d + 1), N * 2 ^ d :=
          Finset.sum_le_sum fun s _ => by
            rw [Fintype.card_fin]
            refine (hq s).trans ((Fintype.card_subtype_le _).trans ?_)
            simp [Fintype.card_prod, Fintype.card_finset, hN]
      _ = (d + 1) * (N * 2 ^ d) := by simp
  · rw [Fintype.card_sum]
    have h1 : Fintype.card non ≤ N := Fintype.card_subtype_le _
    have h2 : Fintype.card Rem ≤ N * 2 ^ d * (Fintype.card Γ * (2 * N)) := by
      rw [Fintype.card_sigma]
      calc ∑ a : top, Fintype.card (Σ S : {S // S ∈ (t a.1).P.powerset.erase (t a.1).P},
            κd a.1 (B0 a.1 S.1)) ≤ ∑ _a : top, 2 ^ d * (Fintype.card Γ * (2 * N)) :=
            Finset.sum_le_sum fun a _ => by
              rw [Fintype.card_sigma]
              calc ∑ S : {S // S ∈ (t a.1).P.powerset.erase (t a.1).P},
                    Fintype.card (κd a.1 (B0 a.1 S.1)) ≤
                    ∑ _S : {S // S ∈ (t a.1).P.powerset.erase (t a.1).P},
                      Fintype.card Γ * (2 * N) := Finset.sum_le_sum fun S _ => hrdc _ _
                _ = Fintype.card {S // S ∈ (t a.1).P.powerset.erase (t a.1).P} *
                      (Fintype.card Γ * (2 * N)) := by
                    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
                _ ≤ 2 ^ d * (Fintype.card Γ * (2 * N)) := by
                    refine Nat.mul_le_mul_right _ ?_
                    rw [Fintype.card_coe]
                    calc ((t a.1).P.powerset.erase (t a.1).P).card ≤ (t a.1).P.powerset.card :=
                          card_erase_le
                      _ = 2 ^ (t a.1).P.card := card_powerset _
                      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (hval a.1).1.part.card_le_dim
        _ = Fintype.card top * (2 ^ d * (Fintype.card Γ * (2 * N))) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ N * (2 ^ d * (Fintype.card Γ * (2 * N))) :=
            Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
        _ = N * 2 ^ d * (Fintype.card Γ * (2 * N)) := by ring
    have h3 : N * 2 ^ d * (Fintype.card Γ * (2 * N)) ≤ N * 2 ^ d *
        (Nat.factorial d * 2 ^ (2 ^ d) * (2 * N + 1) ^ d * (2 * N)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hΓ)
    omega
  · rcases k with a | r
    · obtain ⟨h1, h2, h3⟩ := hval a.1
      refine ⟨h1, h2, ?_⟩
      show weight (t a.1).P ≤ w
      have := a.2; omega
    · obtain ⟨hB0P, -⟩ := hB0 r.1.1 r.2.1.1 r.2.1.2
      have hr := hrdv r.1.1 (B0 r.1.1 r.2.1.1) r.2.2
      refine ⟨(hbase r.1.1 r.2.1.1).replace hB0P hr.1,
        Term.card_replace_ge (hbase r.1.1 r.2.1.1) hB0P hr.1 hr.2, ?_⟩
      have := Term.weight_replace_lt (hbase r.1.1 r.2.1.1) hB0P hr.1 hr.2
      have hw := r.1.2
      show weight ((base _ _).replace _ _).P ≤ w
      change weight _ < weight (t r.1.1).P at this
      omega
  · have hT := hsum h hh
    rw [← Fintype.sum_subtype_add_sum_subtype (fun a => weight (t a).P = w + 1)] at hT
    have htop : ∑ a : top, (t a.1).eval h =
        ∑ L, C L * labelEval g L h +
          ∑ r : Rem, (rem r).eval h := by
      simp only [hexpand, Finset.sum_add_distrib]
      congr 1
      · rw [← hmainpart h]
        exact (Finset.sum_subtype (univ.filter fun a => weight (t a).P = w + 1)
          (fun a => ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩)
          (fun a => (t a).c * ∏ B ∈ (t a).P, pr a B h)).symm
      · rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_sigma, ← Finset.sum_coe_sort ((t a.1).P.powerset.erase (t a.1).P)]
        refine Finset.sum_congr rfl fun S _ => ?_
        obtain ⟨hB0P, hB0S⟩ := hB0 a.1 S.1 S.2
        have hr := hrde a.1 (B0 a.1 S.1) a.2 hB0P h hh
        simp only [rem]
        rw [Finset.sum_congr rfl fun k _ =>
          Term.eval_replace_eq (hbase a.1 S.1) hB0P (hrdv _ _ k).1 h, ← Finset.mul_sum, ← hr]
        show _ = (t a.1).c * (∏ B ∈ (t a.1).P.erase (B0 a.1 S.1),
          (if B ∈ S.1 then pr a.1 B else nr a.1 B) h) * nr a.1 (B0 a.1 S.1) h
        simp only [ite_apply]
        rw [mul_assoc, ← prod_ite_mem (mem_powerset.1 (mem_of_mem_erase S.2)),
          ← Finset.mul_prod_erase _ _ hB0P]
        simp only [hB0S, ↓reduceIte]
        ring
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← hcoef h, hT, htop]
    ring

end B0075
