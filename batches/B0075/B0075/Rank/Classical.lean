module

public import B0075.Rank.SymProd
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

namespace B0075

open Finset Function

open scoped Classical

theorem sum_eq_sum_fixed {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R] (p : ℕ)
    [Fact p.Prime]
    [CharP R p] (e : α → α) (he : e^[p] = id) (X : Finset α) (hX : ∀ x ∈ X, e x ∈ X)
    (f : α → R) (hf : ∀ x ∈ X, f (e x) = f x) :
    ∑ x ∈ X, f x = ∑ x ∈ X.filter (fun x => e x = x), f x := by
  have hfib : ∀ v, ((X.filter fun x => f x = v).card : R) =
      ((X.filter fun x => f x = v ∧ e x = x).card : R) := by
    intro v
    let F := X.filter fun x => f x = v
    have hF : ∀ x ∈ F, e x ∈ F := fun x hx => by
      obtain ⟨hxX, hxv⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨hX x hxX, (hf x hxX).trans hxv⟩
    let e' : F → F := fun x => ⟨e x, hF x x.2⟩
    have hit : ∀ n (x : F), ((e'^[n]) x).1 = e^[n] x.1 := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih => intro x; rw [iterate_succ_apply', iterate_succ_apply', ← ih]
    have he' : e'^[p ^ 1] = id := by
      funext x; apply Subtype.ext; rw [pow_one, hit, he]; rfl
    have hmod := Equiv.Perm.card_fixedPoints_modEq (p := p) (n := 1) he'
    have h1 : Fintype.card F = (X.filter fun x => f x = v).card := Fintype.card_coe _
    have h2 : Fintype.card (Function.fixedPoints e') =
        (X.filter fun x => f x = v ∧ e x = x).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun x => ⟨x.1.1, ?_⟩, fun y => ⟨⟨y.1, ?_⟩, ?_⟩, ?_, ?_⟩
      · have hx := x.1.2
        have hfx : e' x.1 = x.1 := x.2
        obtain ⟨hxX, hxv⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨hxX, hxv, congrArg Subtype.val hfx⟩
      · obtain ⟨hyX, hyv, -⟩ := mem_filter.1 y.2
        exact mem_filter.2 ⟨hyX, hyv⟩
      · apply Subtype.ext
        exact (mem_filter.1 y.2).2.2
      · intro x; rfl
      · intro y; rfl
    rw [← h1, ← h2]
    exact (CharP.natCast_eq_natCast R p).2 hmod
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := X.image f)
    (fun x hx => mem_image_of_mem f hx)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := X.image f)
    (fun x hx => mem_image_of_mem f (mem_filter.1 hx).1)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl (fun x hx => (mem_filter.1 hx).2 :
    ∀ x ∈ X.filter (fun x => f x = v), f x = v)]
  rw [Finset.sum_congr rfl (fun x hx => (mem_filter.1 hx).2 :
    ∀ x ∈ (X.filter fun x => e x = x).filter (fun x => f x = v), f x = v)]
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hfib v, filter_filter]
  rw [filter_congr fun x _ => and_comm]

theorem exists_cycle {d : ℕ} (A : Finset (Fin d)) {p : ℕ} (hA : A.card = p) (hp : 2 ≤ p) :
    ∃ c : Equiv.Perm (Fin d), c ^ p = 1 ∧ (∀ i, i ∉ A → c i = i) ∧
      ∀ i ∈ A, ∀ j ∈ A, ∃ m : ℕ, (c ^ m) i = j := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
  let f : Fin (n + 2) ≃ {x // x ∈ A} := (A.orderIsoOfFin hA).toEquiv
  let c : Equiv.Perm (Fin d) := (finRotate (n + 2)).extendDomain f
  have hcyc : c.IsCycle := Equiv.Perm.IsCycle.extendDomain f isCycle_finRotate
  have hord : finRotate (n + 2) ^ (n + 2) = 1 := by
    have := Equiv.Perm.IsCycle.orderOf (isCycle_finRotate (n := n))
    rw [support_finRotate, card_univ, Fintype.card_fin] at this
    have h := pow_orderOf_eq_one (finRotate (n + 2))
    rwa [this] at h
  have hmove : ∀ i ∈ A, c i ≠ i := by
    intro i hi
    have hfi : f (f.symm ⟨i, hi⟩) = ⟨i, hi⟩ := f.apply_symm_apply _
    have h1 : c i = (f (finRotate (n + 2) (f.symm ⟨i, hi⟩))).1 := by
      have := Equiv.Perm.extendDomain_apply_image (finRotate (n + 2)) f (f.symm ⟨i, hi⟩)
      rw [hfi] at this
      exact this
    rw [h1]
    intro heq
    have hmem : f.symm ⟨i, hi⟩ ∈ (finRotate (n + 2)).support := by
      rw [support_finRotate]; exact mem_univ _
    apply Equiv.Perm.mem_support.1 hmem
    apply f.injective
    apply Subtype.ext
    rw [heq, hfi]
  refine ⟨c, ?_, fun i hi => ?_, fun i hi j hj => hcyc.exists_pow_eq (hmove i hi) (hmove j hj)⟩
  · show (Equiv.Perm.extendDomainHom f) (finRotate (n + 2)) ^ (n + 2) = 1
    rw [← map_pow, hord, map_one]
  · exact Equiv.Perm.extendDomain_apply_not_subtype _ f hi

theorem map_perm_pow_zero {d : ℕ} (B : Finset (Fin d)) (c : Equiv.Perm (Fin d)) :
    B.map (c ^ 0).toEmbedding = B := by
  rw [pow_zero]; exact Finset.map_refl

theorem map_perm_pow_succ {d : ℕ} (B : Finset (Fin d)) (c : Equiv.Perm (Fin d)) (m : ℕ) :
    B.map (c ^ (m + 1)).toEmbedding = (B.map (c ^ m).toEmbedding).map c.toEmbedding := by
  rw [Finset.map_map]; congr 1; ext i; simp [pow_succ', Equiv.Perm.mul_apply]

namespace Labelling

variable {Λ : Type} {d : ℕ}

theorem permLabel_one (L : Labelling Λ d) : L.permLabel 1 = L := by
  funext B; exact congrArg L Finset.map_refl

theorem permLabel_mul (σ τ : Equiv.Perm (Fin d)) (L : Labelling Λ d) :
    (L.permLabel τ).permLabel σ = L.permLabel (σ * τ) := by
  funext B
  simp only [permLabel, Finset.map_map]
  congr 1

theorem iterate_permLabel (σ : Equiv.Perm (Fin d)) (n : ℕ) (L : Labelling Λ d) :
    (permLabel σ)^[n] L = L.permLabel (σ ^ n) := by
  induction n with
  | zero => rw [pow_zero, permLabel_one]; rfl
  | succ n ih => rw [iterate_succ_apply', ih, permLabel_mul, pow_succ']
theorem exists_superset_of_fixed {L : Labelling Λ d} (hL : IsPartition univ L.supp)
    (h2 : ∀ B ∈ L.supp, 2 ≤ B.card) {A : Finset (Fin d)} {p : ℕ} (hp : p.Prime)
    (hA : A.card = p) {c : Equiv.Perm (Fin d)} (hcp : c ^ p = 1) (hcA : ∀ i, i ∉ A → c i = i)
    (htr : ∀ i ∈ A, ∀ j ∈ A, ∃ m : ℕ, (c ^ m) i = j) (hfix : L.permLabel c = L) :
    ∃ B ∈ L.supp, A ⊆ B := by
  have hcA' : ∀ i ∈ A, c i ∈ A := by
    intro i hi
    by_contra hn
    have h2' : c i = i := c.injective (hcA (c i) hn)
    rw [h2'] at hn
    exact hn hi
  have hpowA : ∀ m : ℕ, ∀ i ∈ A, (c ^ m) i ∈ A := by
    intro m
    induction m with
    | zero => intro i hi; simpa using hi
    | succ m ih => intro i hi; rw [pow_succ', Equiv.Perm.mul_apply]; exact hcA' _ (ih i hi)
  have hinv : ∀ B, L (B.map c.toEmbedding) = L B := by
    intro B
    have := congrFun hfix (B.map c.toEmbedding)
    simp only [permLabel, Term.map_map_symm] at this
    exact this.symm
  have hinvm : ∀ (m : ℕ) B, L (B.map (c ^ m).toEmbedding) = L B := by
    intro m
    induction m with
    | zero => intro B; rw [map_perm_pow_zero]
    | succ m ih => intro B; rw [map_perm_pow_succ, hinv, ih]
  have hpne : A.Nonempty := by
    rw [← card_pos, hA]; exact hp.pos
  obtain ⟨i₀, hi₀⟩ := hpne
  obtain ⟨B₀, hB₀, hiB₀⟩ := (hL.mem_iff i₀).1 (mem_univ i₀)
  have hBm : ∀ m : ℕ, B₀.map (c ^ m).toEmbedding ∈ L.supp := fun m => by
    rw [mem_supp, hinvm]; exact mem_supp.1 hB₀
  have hmod : ∀ m : ℕ, c ^ m = c ^ (m % p) := by
    intro m
    conv_lhs => rw [← Nat.mod_add_div m p, pow_add, pow_mul, hcp, one_pow, mul_one]
  by_cases hfixB : B₀.map c.toEmbedding = B₀
  · refine ⟨B₀, hB₀, fun j hj => ?_⟩
    obtain ⟨m, rfl⟩ := htr i₀ hi₀ j hj
    have hm : ∀ m : ℕ, B₀.map (c ^ m).toEmbedding = B₀ := by
      intro m
      induction m with
      | zero => exact map_perm_pow_zero B₀ c
      | succ m ih => rw [map_perm_pow_succ, ih, hfixB]
    rw [← hm m]
    exact mem_map_of_mem _ hiB₀
  · exfalso
    have hsub : B₀ ⊆ A := by
      intro j hj
      by_contra hjA
      have h1 : j ∈ B₀.map c.toEmbedding := by
        rw [mem_map_equiv]
        have : c.symm j = j := by
          rw [Equiv.symm_apply_eq]; exact (hcA j hjA).symm
        rw [this]; exact hj
      have hBc : B₀.map c.toEmbedding ∈ L.supp := by rw [mem_supp, hinv]; exact mem_supp.1 hB₀
      exact hfixB (hL.eq_of_mem hBc hB₀ h1 hj)
    let O := (range p).image fun m => B₀.map (c ^ m).toEmbedding
    have hOsub : ∀ X ∈ O, X ⊆ A := by
      intro X hX
      obtain ⟨m, -, rfl⟩ := mem_image.1 hX
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hj
      exact hpowA m i (hsub hi)
    have hOcard : ∀ X ∈ O, X.card = B₀.card := by
      intro X hX
      obtain ⟨m, -, rfl⟩ := mem_image.1 hX
      exact card_map _
    have hU : A = O.biUnion id := by
      ext j
      simp only [mem_biUnion, id]
      constructor
      · intro hj
        obtain ⟨m, rfl⟩ := htr i₀ hi₀ j hj
        refine ⟨B₀.map (c ^ (m % p)).toEmbedding,
          mem_image.2 ⟨m % p, mem_range.2 (Nat.mod_lt _ hp.pos), rfl⟩, ?_⟩
        rw [← hmod m]
        exact mem_map_of_mem _ hiB₀
      · rintro ⟨X, hX, hjX⟩
        exact hOsub X hX hjX
    have hcardA : A.card = O.card * B₀.card := by
      rw [hU, card_biUnion]
      · simp only [id]; rw [sum_congr rfl hOcard, sum_const, smul_eq_mul]
      · intro X hX Y hY hXY
        obtain ⟨m, -, rfl⟩ := mem_image.1 hX
        obtain ⟨m', -, rfl⟩ := mem_image.1 hY
        exact hL.disjoint _ (hBm m) _ (hBm m') hXY
    have hdvd : B₀.card ∣ p := ⟨O.card, by rw [← hA, hcardA, mul_comm]⟩
    rcases (Nat.dvd_prime hp).1 hdvd with h1 | h1
    · have := h2 B₀ hB₀; omega
    · have hBA : B₀ = A := eq_of_subset_of_card_le hsub (by rw [hA, h1])
      apply hfixB
      rw [hBA]
      refine eq_of_subset_of_card_le (fun j hj => ?_) (by rw [card_map])
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hj
      exact hcA' i hi

end Labelling

open Labelling

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ} {Λ : Type} [Fintype Λ]

omit [AddCommGroup V] [Module K V] in
theorem symmetrisedProduct_isClassicalOn {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    {g : Λ → Form K V}
    (hg : ∀ x, IsSymmetricOn univ (g x).2 ∧ IsClassicalOn p univ (g x).2 ∧ 2 ≤ (g x).1)
    (μ : Λ → ℕ) : IsClassicalOn p univ (symmetrisedProduct (d := d) g μ) := by
  intro A _ hA h hconst
  obtain ⟨c, hcp, hcA, htr⟩ := exists_cycle A hA hp.out.two_le
  have hcA' : ∀ i ∈ A, c i ∈ A := by
    intro i hi
    by_contra hn
    have h2' : c i = i := c.injective (hcA (c i) hn)
    rw [h2'] at hn
    exact hn hi
  have hhc : h ∘ c = h := by
    funext i
    by_cases hi : i ∈ A
    · exact hconst (c i) (hcA' i hi) i hi
    · simp [hcA i hi]
  have hsymm : ∀ x, IsSymmetricOn univ (g x).2 := fun x => (hg x).1
  unfold symmetrisedProduct
  rw [sum_eq_sum_fixed p (permLabel c)
    (by funext L; rw [iterate_permLabel, hcp, permLabel_one]; rfl)]
  · refine Finset.sum_eq_zero fun L hL => ?_
    obtain ⟨hLX, hLfix⟩ := mem_filter.1 hL
    obtain ⟨hP, -⟩ := (mem_filter.1 hLX).2
    by_contra hne
    rw [labelEval_eq] at hne
    have hfac := Finset.prod_ne_zero_iff.1 hne
    have hsize : ∀ B ∈ L.supp, 2 ≤ B.card := by
      intro B hB
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB)
      have := hfac B hB
      rw [hx] at this
      simp only [Option.elim, blockEval] at this
      by_cases hc : B.card = (g x).1
      · rw [hc]; exact (hg x).2.2
      · simp [hc] at this
    obtain ⟨B, hB, hAB⟩ := exists_superset_of_fixed hP hsize hp.out hA hcp hcA htr hLfix
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB)
    apply hfac B hB
    rw [hx]
    simp only [Option.elim, blockEval]
    split_ifs with hc
    · let e := B.orderEmbOfFin hc
      have hAe : A = (univ.filter fun j => e j ∈ A).map e.toEmbedding := by
        ext i
        simp only [mem_map, mem_filter, mem_univ, true_and]
        constructor
        · intro hi
          obtain ⟨j, hj⟩ := (mem_iff_orderEmbOfFin hc i).1 (hAB hi)
          exact ⟨j, by rw [← hj] at hi; exact hi, hj⟩
        · rintro ⟨j, hj, rfl⟩; exact hj
      refine (hg x).2.1 (univ.filter fun j => e j ∈ A) (subset_univ _) ?_ _ ?_
      · rw [hAe, card_map] at hA; exact hA
      · intro j hj j' hj'
        exact hconst _ (mem_filter.1 hj).2 _ (mem_filter.1 hj').2
    · rfl
  · intro L hL
    obtain ⟨hP, hcnt⟩ := (mem_filter.1 hL).2
    exact mem_filter.2 ⟨mem_univ _, isPartition_permLabel hP c, by rw [count_permLabel, hcnt]⟩
  · intro L _
    rw [labelEval_permLabel hsymm, hhc]

end B0075
