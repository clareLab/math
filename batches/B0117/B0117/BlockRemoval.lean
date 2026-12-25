module

public import B0117.PartialCocycle
public import B0117.SliceBasis

@[expose] public section

namespace B0117

open B0055

open Finset Function

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

theorem exists_slice_basis_block (W : Set V) {T : (Fin d → V) → K} (w : ℕ)
    {I : Finset (Fin d)} (hI : I.Nonempty) {ι : Type} [Fintype ι] (t : ι → Term K V d)
    (ht : IsExpansion W T w t) (hsup : ∀ a J, J ∈ (t a).P → ¬I ⊂ J) :
    ∃ (q : ℕ) (ys : Fin q → Fin d → V) (bl : Fin q → (Fin d → V) → K),
      q ≤ Fintype.card ι ∧ (∀ l i, ys l i ∈ W) ∧ (∀ l, IsMultilinearOn Iᶜ (bl l)) ∧
      ∃ (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
        Fintype.card κ ≤ Fintype.card ι + Fintype.card ι * Fintype.card ι * Fintype.card ι ∧
        IsExpansion W (fun x => T x - ∑ l, T (I.piecewise x (ys l)) * bl l x) w t' ∧
        ∀ k J, J ∈ (t' k).P → J ≠ I ∧ ((∃ k', J ∈ (t k').P) ∨ J ⊂ I) := by
  obtain ⟨hval, hsum⟩ := ht
  let gs := univ.filter fun a => I ∈ (t a).P
  let rs := univ.filter fun a => I ∉ (t a).P
  let Y := {y : Fin d → V // ∀ i, y i ∈ W}
  let A : gs → (Fin d → V) → K := fun a => (t a.1).f I
  let u : Y → (Fin d → V) → K := fun y => ∑ a : gs, (t a.1).cofactor I y.1 • A a
  have hu : ∀ y, u y ∈ Submodule.span K (Set.range A) := fun y =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨q, ys, φ, hq, hrep⟩ := exists_span_reps u A hu
  have hgs : ∀ a ∈ gs, I ∈ (t a).P := fun a ha => (mem_filter.1 ha).2
  have hrs : ∀ a ∈ rs, ∀ J ∈ (t a).P, ¬I ⊆ J := by
    intro a ha J hJ hIJ
    refine hsup a J hJ (ssubset_of_subset_of_ne hIJ fun h => (mem_filter.1 ha).2 ?_)
    rw [h]; exact hJ
  let bl : Fin q → (Fin d → V) → K := fun l x => ∑ a : gs, (t a.1).cofactor I x * φ l (A a)
  have hblm : ∀ l, IsMultilinearOn Iᶜ (bl l) := fun l =>
    IsMultilinearOn.sum _ fun a _ =>
      (((t a.1).cofactor_isMultilinearOn (hval a.1).1 (hgs a.1 a.2)).const_mul
        (φ l (A a))).congr fun x => by ring
  have hevG : ∀ (a : gs) (x y : Fin d → V),
      (t a.1).eval (I.piecewise x y) = (t a.1).cofactor I y * A a x := fun a x y =>
    Term.eval_piecewise_eq_cofactor (hval a.1).1 (hgs a.1 a.2) x y
  have hsplit : ∀ x, ∑ a, (t a).eval x = ∑ a ∈ gs, (t a).eval x + ∑ a ∈ rs, (t a).eval x :=
    fun x => (Finset.sum_filter_add_sum_filter_not univ (fun a => I ∈ (t a).P) _).symm
  have hu_eval : ∀ (y : Y) (x : Fin d → V),
      u y x = ∑ a : gs, (t a.1).cofactor I y.1 * A a x := by
    intro y x
    simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hpw : ∀ (l : Fin q) (x : Fin d → V), (∀ i, x i ∈ W) →
      ∀ i, I.piecewise x (ys l).1 i ∈ W := fun l x hx i => by
    by_cases hi : i ∈ I
    · simp only [Finset.piecewise, hi, ↓reduceIte]; exact hx i
    · simp only [Finset.piecewise, hi, ↓reduceIte]; exact (ys l).2 i
  have hstep : ∀ (l : Fin q) (x : Fin d → V), (∀ i, x i ∈ W) →
      u (ys l) x =
        T (I.piecewise x (ys l).1) - ∑ ρ ∈ rs, (t ρ).eval (I.piecewise x (ys l).1) := by
    intro l x hx
    rw [hsum _ (hpw l x hx), hsplit, hu_eval, ← Finset.sum_coe_sort gs]
    simp only [hevG]
    ring
  have hmain : ∀ x, (∀ i, x i ∈ W) → ∑ a ∈ gs, (t a).eval x =
      ∑ l, bl l x * T (I.piecewise x (ys l).1) -
        ∑ l, ∑ a : gs, ∑ ρ : rs, (t a.1).cofactor I x * φ l (A a) *
          (t ρ.1).eval (I.piecewise x (ys l).1) := by
    intro x hx
    have e0 : ∀ a : gs, (t a.1).eval x = (t a.1).cofactor I x * A a x := fun a => by
      have := hevG a x x
      rwa [Finset.piecewise_same] at this
    rw [← Finset.sum_coe_sort gs]
    simp only [e0]
    have h1 := congrFun (hrep ⟨x, hx⟩) x
    rw [hu_eval] at h1
    rw [h1, Finset.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hφ : φ l (u ⟨x, hx⟩) = bl l x := by
      simp only [u, bl, map_sum, map_smul, smul_eq_mul]
    rw [Pi.smul_apply, smul_eq_mul, hstep l x hx, hφ, mul_sub, Finset.mul_sum]
    congr 1
    simp only [bl, Finset.sum_mul, ← Finset.sum_coe_sort rs]
    exact Finset.sum_comm
  let t2 : Fin q × gs × rs → Term K V d := fun p =>
    (t p.2.1.1).replace I (((t p.2.2.1).slice I (ys p.1).1).withCoeff
      (-(φ p.1 (A p.2.1)) * ((t p.2.2.1).slice I (ys p.1).1).c))
  have hv2 : ∀ p : Fin q × gs × rs, (((t p.2.2.1).slice I (ys p.1).1).withCoeff
      (-(φ p.1 (A p.2.1)) * ((t p.2.2.1).slice I (ys p.1).1).c)).IsValid I := fun p =>
    ((hval p.2.2.1).1.slice (subset_univ I) _).withCoeff _
  have hcard2 : ∀ p : Fin q × gs × rs, 2 ≤ ((t p.2.2.1).slice I (ys p.1).1).P.card := fun p =>
    Term.two_le_card_slice (hval p.2.2.1).1 (subset_univ I) hI (hrs p.2.2.1 p.2.2.2) _
  refine ⟨q, fun l => (ys l).1, bl, hq.trans (by rw [Fintype.card_coe]; exact card_le_univ _),
    fun l => (ys l).2, hblm, rs ⊕ (Fin q × gs × rs), inferInstance,
    Sum.elim (fun a => t a.1) t2, ?_, ⟨fun a => ?_, fun x hx => ?_⟩, ?_⟩
  · have hN : Fintype.card rs ≤ Fintype.card ι := by
      rw [Fintype.card_coe]; exact card_le_univ _
    have hG : Fintype.card gs ≤ Fintype.card ι := by
      rw [Fintype.card_coe]; exact card_le_univ _
    have hq' : q ≤ Fintype.card ι := hq.trans hG
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add hN (Nat.mul_le_mul hq' (Nat.mul_le_mul hG hN) |>.trans_eq (by ring))
  · rcases a with a | p
    · exact hval a.1
    · obtain ⟨hv, hc, hw⟩ := hval p.2.1.1
      refine ⟨hv.replace (hgs _ p.2.1.2) (hv2 p), ?_, ?_⟩
      · exact Term.card_replace_ge hv (hgs _ p.2.1.2) (hv2 p) (hcard2 p)
      · exact ((Term.weight_replace_lt hv (hgs _ p.2.1.2) (hv2 p) (hcard2 p)).le).trans hw
  · beta_reduce
    rw [hsum x hx, hsplit, Fintype.sum_sum_type, hmain x hx, ← Finset.sum_coe_sort rs]
    simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
    have e2 : ∀ (l : Fin q) (a : gs) (ρ : rs), (t2 (l, a, ρ)).eval x =
        -((t a.1).cofactor I x * φ l (A a) * (t ρ.1).eval (I.piecewise x (ys l).1)) := by
      intro l a ρ
      simp only [t2]
      rw [Term.eval_replace_eq (hval a.1).1 (hgs _ a.2) (hv2 (l, a, ρ)), Term.eval_withCoeff,
        ← Term.eval_slice (hval ρ.1).1 I (ys l).1 x, Term.eval, Term.cofactor]
      ring
    simp only [e2, Finset.sum_neg_distrib]
    have e3 : ∀ l, T (I.piecewise x (ys l).1) * bl l x = bl l x * T (I.piecewise x (ys l).1) :=
      fun l => mul_comm _ _
    simp only [e3]
    ring
  · intro k J hJ
    rcases k with a | p
    · refine ⟨fun h => (mem_filter.1 a.2).2 (h ▸ hJ), Or.inl ⟨a.1, hJ⟩⟩
    · simp only [Sum.elim_inr, t2, Term.replace] at hJ
      rcases mem_union.1 hJ with hJ | hJ
      · exact ⟨ne_of_mem_erase hJ, Or.inl ⟨p.2.1.1, mem_of_mem_erase hJ⟩⟩
      · have hss := (hv2 p).part.ssubset_of_two_le (hcard2 p) hJ
        exact ⟨hss.ne, Or.inr hss⟩

theorem fix_of_fix_subset {S I : Finset (Fin d)} (hSI : S ⊆ I) {u : Equiv.Perm (Fin d)}
    (hu : ∀ x, x ∉ S → u x = x) : ∀ x, x ∉ I → u x = x := fun x hx => hu x fun h => hx (hSI h)

theorem exists_block_removal_step {S I : Finset (Fin d)} {a b : Fin d} (haS : a ∈ S)
    (hbS : b ∈ S) (hSI : S ⊆ I) (hIc : Iᶜ.Nonempty) {α : (Fin d → V) → K}
    (hαm : IsMultilinearOn univ α)
    (hαi : ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a →
      ∀ h, α (h ∘ u) = α h) {w : ℕ} {ι : Type} [Fintype ι] (t : ι → Term K V d)
    (ht : IsExpansion Set.univ (fun h => α h - α (h ∘ Equiv.swap a b)) w t)
    (hsup : ∀ k J, J ∈ (t k).P → ¬I ⊂ J) :
    ∃ C : (Fin d → V) → K, IsMultilinearOn univ C ∧
      (∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a → ∀ h, C (h ∘ u) = C h) ∧
      DecompOn Set.univ univ C (Fintype.card ι) ∧
      ∃ (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
        Fintype.card κ ≤ Fintype.card ι + Fintype.card ι * Fintype.card ι * Fintype.card ι ∧
        IsExpansion Set.univ
          (fun h => (α h - C h) - (α (h ∘ Equiv.swap a b) - C (h ∘ Equiv.swap a b))) w t' ∧
        ∀ k J, J ∈ (t' k).P → J ≠ I ∧ ((∃ k', J ∈ (t k').P) ∨ J ⊂ I) := by
  have hIne : I.Nonempty := ⟨a, hSI haS⟩
  obtain ⟨q, ys, bl, hq, -, hblm, κ, _, t', hκ, ht', hP⟩ :=
    exists_slice_basis_block Set.univ w hIne t ht hsup
  have hblI : ∀ l (x : Fin d → V) (u : Equiv.Perm (Fin d)), (∀ i, i ∉ I → u i = i) →
      bl l (x ∘ u) = bl l x := fun l x u hu =>
    (hblm l).eq_of_eqOn _ _ fun i hi => by
      show x (u i) = x i
      rw [hu i (mem_compl.1 hi)]
  have hαI : ∀ y : Fin d → V, IsMultilinearOn I (fun h => α (I.piecewise h y)) := fun y => by
    have := hαm.slice I y
    rwa [inter_univ] at this
  let C : (Fin d → V) → K := fun x => ∑ l, α (I.piecewise x (ys l)) * bl l x
  have hCm : IsMultilinearOn univ C := by
    refine IsMultilinearOn.sum univ fun l _ => ?_
    have := (hαI (ys l)).mul_of_disjoint hIne hIc disjoint_compl_right (hblm l)
    rwa [union_compl] at this
  have hCu : ∀ u : Equiv.Perm (Fin d), (∀ i, i ∉ I → u i = i) →
      ∀ x, C (x ∘ u) = ∑ l, α (I.piecewise x (ys l) ∘ u) * bl l x := fun u hu x =>
    Finset.sum_congr rfl fun l _ => by rw [piecewise_comp_perm u hu, hblI l x u hu]
  have fab := fix_of_fix_subset hSI (fix_swap haS hbS)
  refine ⟨C, hCm, fun u hu hua x => ?_, ?_, κ, inferInstance, t', hκ,
    ⟨ht'.1, fun x hx => ?_⟩, hP⟩
  · rw [hCu u (fix_of_fix_subset hSI hu)]
    exact Finset.sum_congr rfl fun l _ => by rw [hαi u hu hua]
  · have := DecompOn.sum (W := Set.univ) univ fun l _ =>
      decompOn_mul hIne hIc disjoint_compl_right (union_compl I) (hαI (ys l)) (hblm l)
    rw [card_univ, Fintype.card_fin, mul_one] at this
    exact this.mono hq
  · rw [← ht'.2 x hx]
    show α x - C x - (α (x ∘ Equiv.swap a b) - C (x ∘ Equiv.swap a b)) =
      (α x - α (x ∘ Equiv.swap a b)) - ∑ l, (α (I.piecewise x (ys l)) -
        α (I.piecewise x (ys l) ∘ Equiv.swap a b)) * bl l x
    rw [hCu _ fab]
    simp only [C, sub_mul, Finset.sum_sub_distrib]
    ring

theorem exists_block_removal_sets {S : Finset (Fin d)} {a b : Fin d} (haS : a ∈ S) (hbS : b ∈ S)
    (m w : ℕ) (F : Finset (Finset (Fin d)))
    (hF : ∀ I ∈ F, S ⊆ I ∧ I.card = m ∧ Iᶜ.Nonempty) :
    ∀ {α : (Fin d → V) → K}, IsMultilinearOn univ α →
      (∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a →
        ∀ h, α (h ∘ u) = α h) →
      ∀ {ι : Type} [Fintype ι] (t : ι → Term K V d),
      IsExpansion Set.univ (fun h => α h - α (h ∘ Equiv.swap a b)) w t →
      (∀ k J, J ∈ (t k).P → S ⊆ J → J.card ≤ m) →
      ∃ C : (Fin d → V) → K, IsMultilinearOn univ C ∧
        (∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a →
          ∀ h, C (h ∘ u) = C h) ∧
        DecompOn Set.univ univ C (F.card * (Fintype.card ι + 1) ^ (3 ^ F.card)) ∧
        ∃ (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
          Fintype.card κ + 1 ≤ (Fintype.card ι + 1) ^ (3 ^ F.card) ∧
          IsExpansion Set.univ
            (fun h => (α h - C h) - (α (h ∘ Equiv.swap a b) - C (h ∘ Equiv.swap a b))) w t' ∧
          (∀ k J, J ∈ (t' k).P → S ⊆ J → J.card ≤ m) ∧ ∀ k J, J ∈ (t' k).P → J ∉ F := by
  induction F using Finset.induction_on with
  | empty =>
    intro α _ _ ι _ t ht hm
    refine ⟨fun _ => 0, IsMultilinearOn.zero, fun _ _ _ _ => rfl,
      DecompOn.zero.mono (Nat.zero_le _), ι, inferInstance, t, by simp, ?_, hm,
      fun _ _ _ => notMem_empty _⟩
    exact ⟨ht.1, fun h hh => by rw [← ht.2 h hh]; beta_reduce; ring⟩
  | insert I F hIF ih =>
    intro α hαm hαi ι _ t ht hm
    obtain ⟨C₁, hC₁m, hC₁i, hC₁d, κ, _, t₁, hκ, ht₁, hm₁, hF₁⟩ :=
      ih (fun J hJ => hF J (mem_insert_of_mem hJ)) hαm hαi t ht hm
    obtain ⟨hSI, hIm, hIc⟩ := hF I (mem_insert_self I F)
    have hα₁m : IsMultilinearOn univ fun h => α h - C₁ h := hαm.sub hC₁m
    have hα₁i : ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a →
        ∀ h, α (h ∘ u) - C₁ (h ∘ u) = α h - C₁ h := fun u hu hua h => by
      rw [hαi u hu hua, hC₁i u hu hua]
    have hsup : ∀ k J, J ∈ (t₁ k).P → ¬I ⊂ J := fun k J hJ hIJ => by
      have h1 := hm₁ k J hJ (hSI.trans hIJ.subset)
      have h2 := card_lt_card hIJ
      omega
    obtain ⟨C₂, hC₂m, hC₂i, hC₂d, κ₂, _, t₂, hκ₂, ht₂, hP₂⟩ :=
      exists_block_removal_step haS hbS hSI hIc hα₁m hα₁i t₁ ht₁ hsup
    have hpow : (Fintype.card ι + 1) ^ (3 ^ F.card) ≤
        (Fintype.card ι + 1) ^ (3 ^ (insert I F).card) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num)
        (card_le_card (subset_insert I F)))
    refine ⟨fun h => C₁ h + C₂ h, hC₁m.add hC₂m, fun u hu hua h => ?_, ?_, κ₂, inferInstance,
      t₂, ?_, ⟨ht₂.1, fun h hh => ?_⟩, fun k J hJ hSJ => ?_, fun k J hJ => ?_⟩
    · show C₁ (h ∘ u) + C₂ (h ∘ u) = C₁ h + C₂ h
      rw [hC₁i u hu hua, hC₂i u hu hua]
    · refine (hC₁d.add (hC₂d.mono (Nat.le_of_succ_le hκ))).mono ?_
      rw [card_insert_of_notMem hIF, add_mul, one_mul]
      have e1 : (Fintype.card ι + 1) ^ (3 ^ F.card) ≤
          (Fintype.card ι + 1) ^ (3 ^ (F.card + 1)) := by
        rw [← card_insert_of_notMem hIF]; exact hpow
      have e2 := Nat.mul_le_mul_left F.card e1
      omega
    · rw [card_insert_of_notMem hIF, pow_succ, pow_mul]
      calc Fintype.card κ₂ + 1 ≤ (Fintype.card κ + 1) ^ 3 := by
            have e : (Fintype.card κ + 1) ^ 3 = Fintype.card κ + Fintype.card κ *
                Fintype.card κ * Fintype.card κ + 1 + (3 * (Fintype.card κ * Fintype.card κ) +
                2 * Fintype.card κ) := by ring
            omega
        _ ≤ ((Fintype.card ι + 1) ^ (3 ^ F.card)) ^ 3 := Nat.pow_le_pow_left hκ 3
    · rw [← ht₂.2 h hh]
      beta_reduce
      ring
    · rcases (hP₂ k J hJ).2 with ⟨k', hk'⟩ | hJI
      · exact hm₁ k' J hk' hSJ
      · have := card_lt_card hJI
        omega
    · obtain ⟨hJI, hJ'⟩ := hP₂ k J hJ
      rw [mem_insert, not_or]
      refine ⟨hJI, ?_⟩
      rcases hJ' with ⟨k', hk'⟩ | hJI'
      · exact hF₁ k' J hk'
      · intro hJF
        have h1 := (hF J (mem_insert_of_mem hJF)).2.1
        have h2 := card_lt_card hJI'
        omega

theorem exists_block_removal_levels {S : Finset (Fin d)} {a b : Fin d} (haS : a ∈ S)
    (hbS : b ∈ S) (w : ℕ) : ∀ n : ℕ, ∀ {α : (Fin d → V) → K}, IsMultilinearOn univ α →
      (∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a →
        ∀ h, α (h ∘ u) = α h) →
      ∀ {ι : Type} [Fintype ι] (t : ι → Term K V d),
      IsExpansion Set.univ (fun h => α h - α (h ∘ Equiv.swap a b)) w t →
      ∃ C : (Fin d → V) → K, IsMultilinearOn univ C ∧
        (∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a →
          ∀ h, C (h ∘ u) = C h) ∧
        DecompOn Set.univ univ C
          (2 ^ d * n * (Fintype.card ι + 1) ^ ((3 ^ (2 ^ d)) ^ n)) ∧
        ∃ (κ : Type) (_ : Fintype κ) (t' : κ → Term K V d),
          Fintype.card κ + 1 ≤ (Fintype.card ι + 1) ^ ((3 ^ (2 ^ d)) ^ n) ∧
          IsExpansion Set.univ
            (fun h => (α h - C h) - (α (h ∘ Equiv.swap a b) - C (h ∘ Equiv.swap a b))) w t' ∧
          ∀ k J, J ∈ (t' k).P → S ⊆ J → J.card ≤ d - 1 - n := by
  intro n
  induction n with
  | zero =>
    intro α _ _ ι _ t ht
    refine ⟨fun _ => 0, IsMultilinearOn.zero, fun _ _ _ _ => rfl,
      DecompOn.zero.mono (Nat.zero_le _), ι, inferInstance, t, by simp,
      ⟨ht.1, fun h hh => by rw [← ht.2 h hh]; beta_reduce; ring⟩, fun k J hJ _ => ?_⟩
    have hss := (ht.1 k).1.part.ssubset_of_two_le (ht.1 k).2.1 hJ
    have h1 := card_lt_card hss
    rw [card_univ, Fintype.card_fin] at h1
    omega
  | succ n ih =>
    intro α hαm hαi ι _ t ht
    obtain ⟨C₁, hC₁m, hC₁i, hC₁d, κ, _, t₁, hκ, ht₁, hm₁⟩ := ih hαm hαi t ht
    set E := 3 ^ (2 ^ d) with hE
    set X := (Fintype.card ι + 1) ^ (E ^ n) with hX
    let F := (univ : Finset (Finset (Fin d))).filter
      fun I => S ⊆ I ∧ I.card = d - 1 - n ∧ Iᶜ.Nonempty
    have hα₁m : IsMultilinearOn univ fun h => α h - C₁ h := hαm.sub hC₁m
    have hα₁i : ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a →
        ∀ h, α (h ∘ u) - C₁ (h ∘ u) = α h - C₁ h := fun u hu hua h => by
      rw [hαi u hu hua, hC₁i u hu hua]
    obtain ⟨C₂, hC₂m, hC₂i, hC₂d, κ₂, _, t₂, hκ₂, ht₂, hm₂, hF₂⟩ :=
      exists_block_removal_sets haS hbS (d - 1 - n) w F (fun I hI => (mem_filter.1 hI).2)
        hα₁m hα₁i t₁ ht₁ hm₁
    have hFc : F.card ≤ 2 ^ d := by
      have := card_le_univ F
      rwa [Fintype.card_finset, Fintype.card_fin] at this
    have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
    have hpow : (Fintype.card κ + 1) ^ (3 ^ F.card) ≤
        (Fintype.card ι + 1) ^ (E ^ (n + 1)) := by
      calc (Fintype.card κ + 1) ^ (3 ^ F.card) ≤ X ^ (3 ^ F.card) := Nat.pow_le_pow_left hκ _
        _ ≤ X ^ E := Nat.pow_le_pow_right hX1 (Nat.pow_le_pow_right (by norm_num) hFc)
        _ = (Fintype.card ι + 1) ^ (E ^ (n + 1)) := by rw [hX, ← pow_mul, pow_succ]
    have hXle : X ≤ (Fintype.card ι + 1) ^ (E ^ (n + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by rw [hE]; positivity) (by omega))
    refine ⟨fun h => C₁ h + C₂ h, hC₁m.add hC₂m, fun u hu hua h => ?_, ?_, κ₂, inferInstance,
      t₂, hκ₂.trans hpow, ⟨ht₂.1, fun h hh => ?_⟩, fun k J hJ hSJ => ?_⟩
    · show C₁ (h ∘ u) + C₂ (h ∘ u) = C₁ h + C₂ h
      rw [hC₁i u hu hua, hC₂i u hu hua]
    · refine (hC₁d.add hC₂d).mono ?_
      have e1 : F.card * (Fintype.card κ + 1) ^ (3 ^ F.card) ≤
          2 ^ d * (Fintype.card ι + 1) ^ (E ^ (n + 1)) := Nat.mul_le_mul hFc hpow
      have e2 : 2 ^ d * n * X ≤ 2 ^ d * n * (Fintype.card ι + 1) ^ (E ^ (n + 1)) :=
        Nat.mul_le_mul_left _ hXle
      have e3 : 2 ^ d * (n + 1) * (Fintype.card ι + 1) ^ (E ^ (n + 1)) =
          2 ^ d * n * (Fintype.card ι + 1) ^ (E ^ (n + 1)) +
            2 ^ d * (Fintype.card ι + 1) ^ (E ^ (n + 1)) := by ring
      omega
    · rw [← ht₂.2 h hh]
      beta_reduce
      ring
    · have h1 := hm₂ k J hJ hSJ
      have hJu : J ≠ univ := ((ht₂.1 k).1.part.ssubset_of_two_le (ht₂.1 k).2.1 hJ).ne
      by_contra hc
      have h2 : J.card = d - 1 - n := by omega
      refine hF₂ k J hJ (mem_filter.2 ⟨mem_univ _, hSJ, h2, ?_⟩)
      by_contra hne
      rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at hne
      exact hJu hne

end B0117
