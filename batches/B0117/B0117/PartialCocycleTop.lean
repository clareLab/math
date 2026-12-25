module

public import B0117.PartialSliceSymmetrisation
public import B0117.PartialTransport

@[expose] public section

namespace B0117

open B0055

open Finset Function B0055.Labelling

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

theorem exists_partial_top_coefficients {S : Finset (Fin d)} (hS : IsUpperSet (S : Set (Fin d)))
    {T : (Fin d → V) → K} (w : ℕ) {R : Type} [Fintype R]
    (ε : R → Fin 3 → K) (σ : R → Fin 3 → Equiv.Perm (Fin d))
    (hσS : ∀ r k, ∀ x, x ∉ S → σ r k x = x)
    (hrel : ∀ r h, ∑ k, ε r k * T (h ∘ (σ r k).symm) = 0)
    {ι : Type} [Fintype ι] (t : ι → Term K V d) (ht : IsExpansion Set.univ T (w + 1) t)
    (hf : ∀ a, ∀ B ∈ (t a).P, IsSymmetricOn (B ∩ S) ((t a).f B))
    (hno : ∀ a, ∀ B ∈ (t a).P, ¬S ⊆ B) :
    ∃ (Λ : Type) (_ : Fintype Λ) (g : Λ → Form K V) (π : Λ → ℕ) (C : Labelling Λ d → K)
      (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
      Fintype.card Λ ≤ (d + 1) * (d + 1) * (Fintype.card ι * 2 ^ d) ∧
      Fintype.card κ ≤ Fintype.card ι + Fintype.card ι * 2 ^ d *
        (Fintype.card R * 2 ^ (2 ^ d) * (3 * Fintype.card ι + 1) ^ d *
          (3 * Fintype.card ι)) ∧
      (∀ x, IsMultilinearOn univ (g x).2 ∧
        IsSymmetricOn (univ.filter fun j : Fin (g x).1 => π x ≤ j.val) (g x).2) ∧
      (∀ r (L : Labelling Λ d), ∑ k, ε r k * C (L.permLabel (σ r k)) = 0) ∧
      (∀ L, (¬IsPartition univ L.supp ∨ weight L.supp ≠ w + 1) → C L = 0) ∧
      (∀ L, L.supp.card < 2 → C L = 0) ∧ (∀ L, (∃ B ∈ L.supp, S ⊆ B) → C L = 0) ∧
      (∀ k J, J ∈ (t' k).P → ¬S ⊆ J) ∧
      IsExpansion Set.univ (fun h => T h - ∑ L, C L * labelEvalSdiff S g π L h) w t' := by
  obtain ⟨hval, hsum⟩ := ht
  set N := Fintype.card ι with hN
  set M := 3 * N with hM
  let rel : R → Fin 3 × ι → Term K V d := fun r p =>
    ((t p.2).perm (σ r p.1).symm).withCoeff (ε r p.1 * (t p.2).c)
  have hrel_eval : ∀ r p h, (rel r p).eval h = ε r p.1 * (t p.2).eval (h ∘ (σ r p.1).symm) := by
    intro r p h
    simp only [rel, Term.eval_withCoeff]
    rw [← Term.eval_perm, Term.eval]
    simp only [Term.perm]; ring
  have hrel_zero : ∀ r (h : Fin d → V), (∀ i, h i ∈ Set.univ) → ∑ p, (rel r p).eval h = 0 := by
    intro r h _
    have e : ∀ k, ∑ a, ε r k * (t a).eval (h ∘ (σ r k).symm) = ε r k * T (h ∘ (σ r k).symm) :=
      fun k => by rw [← Finset.mul_sum, hsum _ fun _ => Set.mem_univ _]
    rw [Fintype.sum_prod_type]
    simp only [hrel_eval, e]
    exact hrel r h
  have hrel_valid : ∀ r p, (rel r p).IsValid univ := fun r p =>
    ((hval p.2).1.perm_univ _).withCoeff _
  have hrel_w : ∀ r p, weight (rel r p).P ≤ w + 1 := by
    intro r p
    show weight ((t p.2).perm _).P ≤ w + 1
    rw [Term.weight_perm]; exact (hval p.2).2.2
  have hrel_card : Fintype.card (Fin 3 × ι) = M := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hgen : ∀ (r : R) (π : Finset (Finset (Fin d))), ∃ (κ : Type) (_ : Fintype κ)
      (g : κ → Finset (Fin d) × ((Fin d → V) → K)),
      Fintype.card κ + 1 ≤ (M + 1) ^ d ∧
      (∀ j, IsMultilinearOn (g j).1 (g j).2 ∧ DecompOn Set.univ (g j).1 (g j).2 M) ∧
      (IsPartition univ π → weight π = w + 1 →
        ∀ ψ : Finset (Fin d) → Module.Dual K ((Fin d → V) → K), (∀ j, ψ (g j).1 (g j).2 = 0) →
        ∑ p ∈ univ.filter (fun p => (rel r p).P = π),
          (rel r p).c * ∏ B ∈ π, ψ B ((rel r p).f B) = 0) := by
    intro r π
    by_cases hπ : IsPartition univ π ∧ weight π = w + 1
    · obtain ⟨κ, _, g, hc, hg, hψ⟩ :=
        exists_generators Set.univ (Set.mem_univ 0) d univ (by simp) (rel r) π (hrel_valid r)
        hπ.1 (fun p => (hrel_w r p).trans hπ.2.ge) (hrel_zero r)
      refine ⟨κ, inferInstance, g, hc.trans (Nat.pow_le_pow_left
        (Nat.add_le_add_right (le_of_eq hrel_card) 1) d), fun j => ?_, fun _ _ => hψ⟩
      obtain ⟨h1, h2⟩ := hg j
      exact ⟨h1, h2.mono (le_of_eq hrel_card)⟩
    · exact ⟨Empty, inferInstance, Empty.elim, by simpa using Nat.one_le_pow _ _ (by omega),
        fun j => j.elim, fun h1 h2 => absurd ⟨h1, h2⟩ hπ⟩
  choose κg hκg gens hgc hgv hgψ using hgen
  let Γ := Σ p : R × Finset (Finset (Fin d)), κg p.1 p.2
  let gen : Γ → Finset (Fin d) × ((Fin d → V) → K) := fun j => gens j.1.1 j.1.2 j.2
  have hgenv : ∀ j, IsMultilinearOn (gen j).1 (gen j).2 ∧
      DecompOn Set.univ (gen j).1 (gen j).2 M := fun j => hgv _ _ j.2
  have hΓ : Fintype.card Γ ≤ Fintype.card R * 2 ^ (2 ^ d) * (M + 1) ^ d := by
    rw [Fintype.card_sigma]
    calc ∑ p, Fintype.card (κg p.1 p.2) ≤
          ∑ _p : R × Finset (Finset (Fin d)), (M + 1) ^ d :=
          Finset.sum_le_sum fun p _ => by have := hgc p.1 p.2; omega
      _ = Fintype.card R * 2 ^ (2 ^ d) * (M + 1) ^ d := by
          simp [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
  let 𝒩 : ∀ s : ℕ, ℕ → Submodule K ((Fin s → V) → K) := fun s p =>
    Submodule.span K (Set.range fun j : Γ => transportLinearSdiff S s p (gen j).1 (gen j).2)
  let τ : ℕ → ℕ → Type := fun s p => {u : ι × Finset (Fin d) //
    weight (t u.1).P = w + 1 ∧ u.2 ∈ (t u.1).P ∧ u.2.card = s ∧ (u.2 \ S).card = p}
  let fac : ∀ s p, τ s p → (Fin s → V) → K := fun s _ u =>
    transportLinear s u.1.2 ((t u.1.1).f u.1.2)
  have hreps : ∀ s p, ∃ (q : ℕ) (y : Fin q → τ s p)
      (φ : Fin q → Module.Dual K ((Fin s → V) → K)),
      q ≤ Fintype.card (τ s p) ∧ (∀ l, ∀ z ∈ 𝒩 s p, φ l z = 0) ∧
      ∀ u, fac s p u - ∑ l, φ l (fac s p u) • fac s p (y l) ∈ 𝒩 s p := by
    intro s p
    let u : τ s p → ((Fin s → V) → K) ⧸ 𝒩 s p := fun u => (𝒩 s p).mkQ (fac s p u)
    obtain ⟨q, y, φq, hq, hrep⟩ :=
      exists_span_reps (K := K) u u fun v => Submodule.subset_span ⟨v, rfl⟩
    refine ⟨q, y, fun l => (φq l).comp (𝒩 s p).mkQ, hq, fun l z hz => ?_, fun v => ?_⟩
    · simp only [LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).2 hz, map_zero]
    · rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum]
      simp only [map_smul, LinearMap.comp_apply]
      exact sub_eq_zero.2 (hrep v)
  choose q ys φs hq hφ0 hφrep using hreps
  let Λ := Σ sp : Fin (d + 1) × Fin (d + 1), Fin (q sp.1 sp.2)
  let g : Λ → Form K V := fun x => ⟨x.1.1, fac x.1.1 x.1.2 (ys x.1.1 x.1.2 x.2)⟩
  let π : Λ → ℕ := fun x => x.1.2
  let ψ : Λ → Finset (Fin d) → Module.Dual K ((Fin d → V) → K) := fun x B =>
    (φs x.1.1 x.1.2 x.2).comp (transportLinearSdiff S x.1.1 x.1.2 B)
  have hg : ∀ x, IsMultilinearOn univ (g x).2 ∧
      IsSymmetricOn (univ.filter fun j : Fin (g x).1 => π x ≤ j.val) (g x).2 := by
    intro x
    rcases hy : ys x.1.1 x.1.2 x.2 with ⟨⟨a, B⟩, hw, hB, hcard, hp⟩
    have e : (g x).2 = transport (B.orderEmbOfFin hcard) ((t a).f B) := by
      show fac x.1.1 x.1.2 (ys x.1.1 x.1.2 x.2) = _
      rw [hy]; exact transportLinear_of_card hcard _
    have hmem := mem_iff_orderEmbOfFin hcard
    have hinj := (B.orderEmbOfFin hcard).injective
    refine ⟨?_, ?_⟩
    · rw [e]; exact transport_isMultilinearOn hinj hmem ((hval a).1.form B hB)
    · rw [e]
      have := transport_orderEmbOfFin_isSymmetricOn hS hcard (hf a B hB)
      rw [hp] at this
      exact this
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
    | some x => exact hφ0 x.1.1 x.1.2 x.2 _ (Submodule.subset_span ⟨j, rfl⟩)
  have hcoef : ∀ (ρ : Equiv.Perm (Fin d)), (∀ x, x ∉ S → ρ x = x) → ∀ (L : Labelling Λ d),
      IsPartition univ L.supp →
      weight L.supp = w + 1 →
      ∑ a ∈ univ.filter (fun a => ((t a).perm ρ.symm).P = L.supp),
        (t a).c * ∏ B ∈ L.supp, (L B).elim 0 (fun x => ψ x B) (((t a).perm ρ.symm).f B) =
        C (L.permLabel ρ) := by
    intro ρ hρ L hL hwL
    simp only [C]
    refine Finset.sum_congr ?_ fun a ha => ?_
    · ext a
      simp only [mem_filter, mem_univ, true_and]
      rw [supp_permLabel]
      show (t a).P.image (fun B => B.map ρ.symm.toEmbedding) = L.supp ↔ _
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · rw [← h]
          have := image_map_image_map_symm (t a).P ρ.symm
          rw [Equiv.symm_symm] at this
          exact this.symm
        · rw [← weight_image_map (t a).P ρ.symm, h, hwL]
      · rintro ⟨h, -⟩
        rw [h]
        exact image_map_image_map_symm L.supp ρ
    · have hP' : (L.permLabel ρ).supp = (t a).P := (mem_filter.1 ha).2.1.symm
      have hP : (t a).P.image (fun B => B.map ρ.symm.toEmbedding) = L.supp := by
        rw [← hP', supp_permLabel]; exact image_map_image_map_symm L.supp ρ
      simp only [Term.perm]
      rw [hP']
      congr 1
      conv_lhs => rw [← hP]
      rw [Finset.prod_image fun B _ B' _ hBB' => Finset.map_injective _ hBB']
      refine Finset.prod_congr rfl fun B₀ hB₀ => ?_
      have e : (B₀.map ρ.symm.toEmbedding).map ρ.toEmbedding = B₀ := by
        have := Term.map_map_symm B₀ ρ.symm
        rwa [Equiv.symm_symm] at this
      simp only [Equiv.symm_symm, e, permLabel]
      cases L (B₀.map ρ.symm.toEmbedding) with
      | none => rfl
      | some x =>
        simp only [Option.elim, ψ, LinearMap.comp_apply]
        rw [transportLinearSdiff_perm hS (hf a B₀ hB₀) (σ := ρ.symm) fun x hx => by
          rw [Equiv.symm_apply_eq]; exact (hρ x hx).symm]
  have hrelC : ∀ r (L : Labelling Λ d), ∑ k, ε r k * C (L.permLabel (σ r k)) = 0 := by
    intro r L
    by_cases hL : IsPartition univ L.supp ∧ weight L.supp = w + 1
    · have hc := hgψ r L.supp hL.1 hL.2 (fun B => (L B).elim 0 (fun x => ψ x B))
        (fun j => hψgen L ⟨(r, L.supp), j⟩)
      refine Eq.trans ?_ hc
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hcoef (σ r k) (hσS r k) L hL.1 hL.2, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [rel, Term.withCoeff]
      by_cases hP : ((t a).perm (σ r k).symm).P = L.supp <;> simp only [hP, ↓reduceIte]; ring
    · have hz : ∀ k, C (L.permLabel (σ r k)) = 0 := fun k => hzero _ (by
        rcases not_and_or.1 hL with h | h
        · left
          intro h'
          have := isPartition_permLabel h' (σ r k).symm
          rw [permLabel_symm] at this
          exact h this
        · right; rwa [weight_supp_permLabel])
      simp [hz]
  let pr : ι → Finset (Fin d) → (Fin d → V) → K := fun a B h =>
    ∑ x, ψ x B ((t a).f B) * blockEvalSdiff S (π x) (g x).2 B h
  let nr : ι → Finset (Fin d) → (Fin d → V) → K := fun a B h => (t a).f B h - pr a B h
  have hpr_mult : ∀ a B, IsMultilinearOn B (pr a B) := fun a B =>
    IsMultilinearOn.sum _ fun x _ => (blockEvalSdiff_isMultilinearOn S (π x) (hg x).1 B).const_mul _
  have hnr_mult : ∀ a, ∀ B ∈ (t a).P, IsMultilinearOn B (nr a B) := fun a B hB =>
    ((hval a).1.form B hB).sub (hpr_mult a B)
  have hnr_dec : ∀ a, weight (t a).P = w + 1 → ∀ B ∈ (t a).P,
      DecompOn Set.univ B (nr a B) (Fintype.card Γ * M) := by
    intro a ha B hB
    have hsd : B.card < d + 1 := Nat.lt_succ_of_le (card_le_of_fin B)
    have hpd : (B \ S).card < d + 1 :=
      Nat.lt_succ_of_le ((card_le_card sdiff_subset).trans (card_le_of_fin B))
    let pp : τ B.card (B \ S).card := ⟨(a, B), ha, hB, rfl, rfl⟩
    let F₀ := fac B.card (B \ S).card pp
    let Fl : Fin (q B.card (B \ S).card) → (Fin B.card → V) → K := fun l =>
      fac B.card (B \ S).card (ys B.card (B \ S).card l)
    let cl : Fin (q B.card (B \ S).card) → K := fun l => φs B.card (B \ S).card l F₀
    let G : Γ → (Fin B.card → V) → K := fun j =>
      transportLinearSdiff S B.card (B \ S).card (gen j).1 (gen j).2
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
      (hφrep B.card (B \ S).card pp)
    have hfac : ∀ h, blockEval F₀ B h = (t a).f B h := fun h => by
      show blockEval (transportLinear B.card B ((t a).f B)) B h = _
      rw [transportLinear_of_card rfl]
      exact blockEval_transport rfl ((hval a).1.form B hB) h
    have hpr : ∀ h, pr a B h = ∑ l, cl l * blockEval (Fl l) B h := by
      intro h
      simp only [pr]
      rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨B.card, hsd⟩, ⟨(B \ S).card, hpd⟩)]
      · refine Finset.sum_congr rfl fun l _ => ?_
        have e1 : ψ ⟨(⟨B.card, hsd⟩, ⟨(B \ S).card, hpd⟩), l⟩ B ((t a).f B) = cl l := by
          show φs B.card (B \ S).card l
            (transportLinearSdiff S B.card (B \ S).card B ((t a).f B)) = _
          rw [transportLinearSdiff_of_eq rfl]
        have e2 : blockEvalSdiff S (π ⟨(⟨B.card, hsd⟩, ⟨(B \ S).card, hpd⟩), l⟩)
            (g ⟨(⟨B.card, hsd⟩, ⟨(B \ S).card, hpd⟩), l⟩).2 B h = blockEval (Fl l) B h := by
          show blockEvalSdiff S (B \ S).card (Fl l) B h = _
          rw [blockEvalSdiff, ite_eq_left rfl]
        rw [e1, e2]
      · intro sp _ hsp
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hp : (B \ S).card = (sp.2 : ℕ)
        · have hs : B.card ≠ (sp.1 : ℕ) := fun h =>
            hsp (Prod.ext (Fin.ext h.symm) (Fin.ext hp.symm))
          simp only [ψ, LinearMap.comp_apply, transportLinearSdiff_of_eq hp,
            transportLinear_of_card_ne hs, map_zero, zero_mul]
        · simp only [ψ, LinearMap.comp_apply, transportLinearSdiff_of_ne hp, map_zero, zero_mul]
      · intro h; exact absurd (mem_univ _) h
    refine ((DecompOn.sum univ fun j _ => (decompOn_blockEval_transportSdiff (S := S)
      (p := (B \ S).card) (hgenv j).1 (hgenv j).2 rfl).const_mul (α j)).mono
        (by rw [card_univ])).congr fun h _ => ?_
    calc ∑ j ∈ univ, α j * blockEval (G j) B h
        = blockEval (∑ j ∈ univ, α j • G j) B h := (blockEval_sum_smul _ _ _ _ _).symm
      _ = blockEval (F₀ - ∑ l ∈ univ, cl l • Fl l) B h := by rw [hα]
      _ = blockEval F₀ B h - ∑ l ∈ univ, cl l * blockEval (Fl l) B h :=
          blockEval_linear _ _ _ _ _ _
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
      (t a).c * ∏ B ∈ (t a).P, pr a B h = ∑ L, C L * labelEvalSdiff S g π L h := by
    intro h
    have e1 : ∀ a, (t a).c * ∏ B ∈ (t a).P, pr a B h =
        ∑ L ∈ univ.filter (fun L : Labelling Λ d => L.supp = (t a).P),
          (t a).c * (∏ B ∈ L.supp, (L B).elim 0 (fun x => ψ x B) ((t a).f B)) *
            labelEvalSdiff S g π L h := by
      intro a
      simp only [pr]
      rw [prod_sum_eq_sum_labelling, Finset.mul_sum]
      refine Finset.sum_congr rfl fun L hL => ?_
      have hsL := (mem_filter.1 hL).2
      rw [labelEvalSdiff_eq, hsL, mul_assoc, ← Finset.prod_mul_distrib]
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
      (r : κ → Term K V d), Fintype.card κ ≤ Fintype.card Γ * M ∧
      (∀ k, (r k).IsValid B ∧ 2 ≤ (r k).P.card) ∧
      (weight (t a).P = w + 1 → B ∈ (t a).P → ∀ h, (∀ i, h i ∈ Set.univ) →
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
  have hbase : ∀ a S, (base a S).IsValid univ := by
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
  refine ⟨Λ, inferInstance, g, π, C, non ⊕ Rem, inferInstance, Sum.elim (fun a => t a.1) rem,
    ?_, ?_, hg, hrelC, fun L hL => hzero L hL, fun L hL => Finset.sum_eq_zero fun a ha => by
      have h1 := (mem_filter.1 ha).2.1
      have h2 := (hval a).2.1
      rw [h1] at h2
      omega, fun L ⟨B, hB, hSB⟩ => Finset.sum_eq_zero fun a ha =>
        absurd hSB (hno a B (by rw [(mem_filter.1 ha).2.1]; exact hB)),
      ?_, ⟨fun k => ?_, fun h hh => ?_⟩⟩
  · rw [Fintype.card_sigma]
    calc ∑ sp : Fin (d + 1) × Fin (d + 1), Fintype.card (Fin (q sp.1 sp.2)) ≤
          ∑ _sp : Fin (d + 1) × Fin (d + 1), N * 2 ^ d :=
          Finset.sum_le_sum fun sp _ => by
            rw [Fintype.card_fin]
            refine (hq sp.1 sp.2).trans ((Fintype.card_subtype_le _).trans ?_)
            simp [Fintype.card_prod, Fintype.card_finset, hN]
      _ = (d + 1) * (d + 1) * (N * 2 ^ d) := by simp [Fintype.card_prod]
  · rw [Fintype.card_sum]
    have h1 : Fintype.card non ≤ N := Fintype.card_subtype_le _
    have h2 : Fintype.card Rem ≤ N * 2 ^ d * (Fintype.card Γ * M) := by
      rw [Fintype.card_sigma]
      calc ∑ a : top, Fintype.card (Σ S : {S // S ∈ (t a.1).P.powerset.erase (t a.1).P},
            κd a.1 (B0 a.1 S.1)) ≤ ∑ _a : top, 2 ^ d * (Fintype.card Γ * M) :=
            Finset.sum_le_sum fun a _ => by
              rw [Fintype.card_sigma]
              calc ∑ S : {S // S ∈ (t a.1).P.powerset.erase (t a.1).P},
                    Fintype.card (κd a.1 (B0 a.1 S.1)) ≤
                    ∑ _S : {S // S ∈ (t a.1).P.powerset.erase (t a.1).P},
                      Fintype.card Γ * M := Finset.sum_le_sum fun S _ => hrdc _ _
                _ = Fintype.card {S // S ∈ (t a.1).P.powerset.erase (t a.1).P} *
                      (Fintype.card Γ * M) := by
                    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
                _ ≤ 2 ^ d * (Fintype.card Γ * M) := by
                    refine Nat.mul_le_mul_right _ ?_
                    rw [Fintype.card_coe]
                    calc ((t a.1).P.powerset.erase (t a.1).P).card ≤ (t a.1).P.powerset.card :=
                          card_erase_le
                      _ = 2 ^ (t a.1).P.card := card_powerset _
                      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (hval a.1).1.part.card_le_d
        _ = Fintype.card top * (2 ^ d * (Fintype.card Γ * M)) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ N * (2 ^ d * (Fintype.card Γ * M)) :=
            Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
        _ = N * 2 ^ d * (Fintype.card Γ * M) := by ring
    have h3 : N * 2 ^ d * (Fintype.card Γ * M) ≤ N * 2 ^ d *
        (Fintype.card R * 2 ^ (2 ^ d) * (M + 1) ^ d * M) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hΓ)
    omega
  · intro k J hJ hSJ
    rcases k with a | r
    · exact hno a.1 J hJ hSJ
    · obtain ⟨hB0P, -⟩ := hB0 r.1.1 r.2.1.1 r.2.1.2
      have hr := hrdv r.1.1 (B0 r.1.1 r.2.1.1) r.2.2
      rcases Term.subset_or_mem_of_mem_replace hr.1 hJ with h | h
      · exact hno r.1.1 _ hB0P (hSJ.trans h)
      · exact hno r.1.1 J h hSJ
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
        ∑ L, C L * labelEvalSdiff S g π L h +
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
    rw [hT, htop]
    ring

end B0117
