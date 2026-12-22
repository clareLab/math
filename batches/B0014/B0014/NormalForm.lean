module

public import B0014.Anf

@[expose] public section

namespace B0014

open Finset Module Statements

variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

omit [Fintype ι] in
theorem linearIndependent_notInLowerSpan (key : ι → ℕ) (hkey : Function.Injective key) (v : ι → V) :
    LinearIndependent K (fun i : {i // NotInLowerSpan K key v i} => v i) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  classical
  obtain ⟨j, hj, hjmax⟩ := (s.filter fun j => g j ≠ 0).exists_max_image (fun j => key j.1)
    ⟨i, mem_filter.2 ⟨hi, hgi⟩⟩
  rw [mem_filter] at hj
  apply j.2
  have hsum := hg
  rw [← Finset.add_sum_erase s _ hj.1] at hsum
  have hmem : ∑ x ∈ s.erase j, g x • v x.1 ∈ Submodule.span K (v '' {l | key l < key j.1}) := by
    refine Submodule.sum_mem _ fun x hx => ?_
    by_cases hgx : g x = 0
    · rw [hgx, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, ?_, rfl⟩)
      have hle := hjmax x (mem_filter.2 ⟨mem_of_mem_erase hx, hgx⟩)
      have hne : key x.1 ≠ key j.1 := fun e => ne_of_mem_erase hx (Subtype.ext (hkey e))
      exact lt_of_le_of_ne hle hne
  have hj' : g j • v j.1 = -∑ x ∈ s.erase j, g x • v x.1 := eq_neg_of_add_eq_zero_left hsum
  have hv : v j.1 = (g j)⁻¹ • (g j • v j.1) := by
    rw [smul_smul, inv_mul_cancel₀ hj.2, one_smul]
  rw [hv, hj']
  exact Submodule.smul_mem _ _ (Submodule.neg_mem _ hmem)

omit [Fintype ι] in
theorem mem_span_notInLowerSpan (key : ι → ℕ) (v : ι → V) (i : ι) :
    v i ∈ Submodule.span K (v '' {j | NotInLowerSpan K key v j ∧ key j ≤ key i}) := by
  suffices h : ∀ N, ∀ i, key i = N →
      v i ∈ Submodule.span K (v '' {j | NotInLowerSpan K key v j ∧ key j ≤ key i}) from h _ i rfl
  intro N
  refine Nat.strong_induction_on N ?_
  intro N ih i hi
  by_cases hr : NotInLowerSpan K key v i
  · exact Submodule.subset_span ⟨i, ⟨hr, le_rfl⟩, rfl⟩
  · unfold NotInLowerSpan at hr
    rw [not_not] at hr
    refine Submodule.span_le.2 ?_ hr
    rintro _ ⟨j, hj, rfl⟩
    have hj' : key j < N := by
      rw [← hi]
      exact hj
    have hji : key j ≤ key i := le_of_lt hj
    refine Submodule.span_mono (Set.image_mono ?_) (ih (key j) hj' j rfl)
    intro l hl
    exact ⟨hl.1, hl.2.trans hji⟩

variable {n : ℕ}

theorem sum_range_two_pow_lt (N : ℕ) : ∑ i ∈ range N, 2 ^ i < 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, pow_succ]
    omega

theorem subset_range_of_notMem {A : Finset ℕ} {N : ℕ} (h : A ⊆ range (N + 1)) (hN : N ∉ A) :
    A ⊆ range N := by
  intro i hi
  have h1 := mem_range.1 (h hi)
  have h2 : i ≠ N := fun e => hN (e ▸ hi)
  rw [mem_range]
  omega

theorem eq_of_sum_two_pow_eq (N : ℕ) : ∀ {A B : Finset ℕ}, A ⊆ range N → B ⊆ range N →
    ∑ i ∈ A, 2 ^ i = ∑ i ∈ B, 2 ^ i → A = B := by
  induction N with
  | zero =>
    intro A B hA hB _
    rw [range_zero, subset_empty] at hA hB
    rw [hA, hB]
  | succ N ih =>
    intro A B hA hB h
    have hA' : A.erase N ⊆ range N :=
      subset_range_of_notMem ((erase_subset N A).trans hA) (notMem_erase N A)
    have hB' : B.erase N ⊆ range N :=
      subset_range_of_notMem ((erase_subset N B).trans hB) (notMem_erase N B)
    by_cases ha : N ∈ A <;> by_cases hb : N ∈ B
    · have hsA := add_sum_erase A (fun i => 2 ^ i) ha
      have hsB := add_sum_erase B (fun i => 2 ^ i) hb
      have he : A.erase N = B.erase N := ih hA' hB' (by omega)
      rw [← insert_erase ha, ← insert_erase hb, he]
    · have hsA := add_sum_erase A (fun i => 2 ^ i) ha
      have hlt := (sum_le_sum_of_subset (f := fun i => 2 ^ i)
        (subset_range_of_notMem hB hb)).trans_lt (sum_range_two_pow_lt N)
      omega
    · have hsB := add_sum_erase B (fun i => 2 ^ i) hb
      have hlt := (sum_le_sum_of_subset (f := fun i => 2 ^ i)
        (subset_range_of_notMem hA ha)).trans_lt (sum_range_two_pow_lt N)
      omega
    · exact ih (subset_range_of_notMem hA ha) (subset_range_of_notMem hB hb) h

theorem map_val_subset_range (A : Finset (Fin n)) : A.map Fin.valEmbedding ⊆ range n := by
  intro i hi
  obtain ⟨j, -, rfl⟩ := mem_map.1 hi
  exact mem_range.2 j.2

theorem sum_two_pow_eq_map (A : Finset (Fin n)) :
    ∑ i ∈ A, 2 ^ (i : ℕ) = ∑ i ∈ A.map Fin.valEmbedding, 2 ^ i := by
  rw [sum_map]
  rfl

theorem sum_two_pow_lt (A : Finset (Fin n)) : ∑ i ∈ A, 2 ^ (i : ℕ) < 2 ^ n := by
  rw [sum_two_pow_eq_map]
  exact (sum_le_sum_of_subset (f := fun i => 2 ^ i) (map_val_subset_range A)).trans_lt
    (sum_range_two_pow_lt n)

theorem monoKey_lt_of_card_lt {A B : Finset (Fin n)} (h : A.card < B.card) :
    monoKey n A < monoKey n B := by
  have hs := sum_two_pow_lt A
  have hm : (A.card + 1) * 2 ^ n ≤ B.card * 2 ^ n := Nat.mul_le_mul_right _ h
  rw [add_mul, one_mul] at hm
  unfold monoKey
  omega

theorem monoKey_injective (n : ℕ) : Function.Injective (monoKey n) := by
  intro A B h
  have hc : A.card = B.card := by
    rcases lt_trichotomy A.card B.card with hlt | heq | hgt
    · exact absurd h (monoKey_lt_of_card_lt hlt).ne
    · exact heq
    · exact absurd h (monoKey_lt_of_card_lt hgt).ne'
  have hs : ∑ i ∈ A, 2 ^ (i : ℕ) = ∑ i ∈ B, 2 ^ (i : ℕ) := by
    unfold monoKey at h
    rw [hc] at h
    exact Nat.add_left_cancel h
  rw [sum_two_pow_eq_map, sum_two_pow_eq_map] at hs
  exact map_injective Fin.valEmbedding
    (eq_of_sum_two_pow_eq n (map_val_subset_range A) (map_val_subset_range B) hs)

theorem monoKey_insert_lt {A B : Finset (Fin n)} {j : Fin n} (hA : j ∉ A) (hB : j ∉ B)
    (h : monoKey n A < monoKey n B) : monoKey n (insert j A) < monoKey n (insert j B) := by
  unfold monoKey at h ⊢
  rw [card_insert_of_notMem hA, card_insert_of_notMem hB, sum_insert hA, sum_insert hB,
    add_mul, add_mul, one_mul]
  omega

theorem restrict_eq_sum (X : Set (Point n)) (f : BoolFun n) :
    (fun x : X => f x) = ∑ A, anfCoeff f A • (fun x : X => mono A x) := by
  funext x
  have h := congrFun (eq_sum_anfCoeff f) x.1
  simp only [Finset.sum_apply, Pi.smul_apply] at h ⊢
  exact h

theorem exists_of_mem_span (X : Set (Point n)) (T : Set (Finset (Fin n))) (f : BoolFun n)
    (h : (fun x : X => f x) ∈
      Submodule.span (ZMod 2) ((fun B : Finset (Fin n) => fun x : X => mono B x) '' T)) :
    ∃ g : BoolFun n, (∀ A, anfCoeff g A ≠ 0 → A ∈ T) ∧ ∀ x ∈ X, g x = f x := by
  obtain ⟨l, hl, hlf⟩ := (Finsupp.mem_span_image_iff_linearCombination (R := ZMod 2)).1 h
  rw [Finsupp.mem_supported] at hl
  refine ⟨∑ A, l A • mono A, fun A hA => ?_, fun x hx => ?_⟩
  · rw [anfCoeff_sum_smul_mono] at hA
    exact hl (Finsupp.mem_support_iff.2 hA)
  · have hx' := congrFun hlf ⟨x, hx⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype l
      (fun i a => a • fun x : X => mono i x) fun i => zero_smul _ _] at hx'
    simp only [Finset.sum_apply, Pi.smul_apply] at hx' ⊢
    exact hx'

theorem restrict_mem_span (X : Set (Point n)) (f : BoolFun n) :
    (fun x : X => f x) ∈ Submodule.span (ZMod 2)
      ((fun B : Finset (Fin n) => fun x : X => mono B x) ''
        {A | StandardOn X A ∧ A.card ≤ degree f}) := by
  rw [restrict_eq_sum]
  refine Submodule.sum_mem _ fun A _ => ?_
  by_cases hA : anfCoeff f A = 0
  · rw [hA, zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    refine Submodule.span_mono ?_ (mem_span_notInLowerSpan (K := ZMod 2) (monoKey n)
      (fun B : Finset (Fin n) => fun x : X => mono B x) A)
    refine Set.image_mono fun B hB => ⟨hB.1, ?_⟩
    have h1 : B.card ≤ A.card := by
      by_contra hc
      exact absurd hB.2 (not_le.2 (monoKey_lt_of_card_lt (not_le.1 hc)))
    exact h1.trans (le_degree hA)

theorem exists_normal (X : Set (Point n)) (f : BoolFun n) :
    ∃ g : BoolFun n, (∀ A, anfCoeff g A ≠ 0 → StandardOn X A ∧ A.card ≤ degree f) ∧
      ∀ x ∈ X, g x = f x :=
  exists_of_mem_span X _ f (restrict_mem_span X f)

theorem eq_of_standardOn (X : Set (Point n)) (p q : BoolFun n)
    (hp : ∀ A, anfCoeff p A ≠ 0 → StandardOn X A)
    (hq : ∀ A, anfCoeff q A ≠ 0 → StandardOn X A) (h : ∀ x ∈ X, p x = q x) : p = q := by
  classical
  have hli : LinearIndependent (ZMod 2)
      (fun i : {A // StandardOn X A} => fun x : X => mono i.1 x) :=
    linearIndependent_notInLowerSpan (monoKey n) (monoKey_injective n)
      (fun B : Finset (Fin n) => fun x : X => mono B x)
  have hdr : ∀ A, anfCoeff (p + q) A ≠ 0 → StandardOn X A := by
    intro A hA
    rw [anfCoeff_add] at hA
    by_cases hpA : anfCoeff p A = 0
    · rw [hpA, zero_add] at hA
      exact hq A hA
    · exact hp A hpA
  have hdx : ∀ x ∈ X, (p + q) x = 0 := by
    intro x hx
    rw [Pi.add_apply, h x hx]
    exact zmod_two_add_self _
  have hs : ∑ i : {A // StandardOn X A}, anfCoeff (p + q) i.1 • (fun x : X => mono i.1 x) =
      0 := by
    refine (Finset.sum_subtype (univ.filter fun A => StandardOn X A) (fun A => by simp)
      (fun A => anfCoeff (p + q) A • (fun x : X => mono A x))).symm.trans ?_
    show ∑ A ∈ univ.filter (fun A => StandardOn X A),
      anfCoeff (p + q) A • (fun x : X => mono A x) = 0
    rw [Finset.sum_filter_of_ne fun A _ hA => hdr A fun hc => hA (by rw [hc, zero_smul]),
      ← restrict_eq_sum]
    funext x
    exact hdx x.1 x.2
  have hzero := Fintype.linearIndependent_iff.1 hli (fun i => anfCoeff (p + q) i.1) hs
  have hd0 : p + q = 0 := by
    refine ext_anfCoeff fun A => ?_
    rw [anfCoeff_zero]
    by_contra hA
    exact hA (hzero ⟨A, hdr A hA⟩)
  have key : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  funext x
  exact key _ _ (congrFun hd0 x)

theorem normalOn_spec (X : Set (Point n)) (f : BoolFun n) :
    (∀ A, anfCoeff (normalOn X f) A ≠ 0 → StandardOn X A) ∧
      ∀ x ∈ X, normalOn X f x = f x := by
  obtain ⟨g, hg, hgf⟩ := exists_normal X f
  have hex : ∃ g : BoolFun n, (∀ A, anfCoeff g A ≠ 0 → StandardOn X A) ∧
      ∀ x ∈ X, g x = f x :=
    ⟨g, fun A hA => (hg A hA).1, hgf⟩
  unfold normalOn
  rw [dite_eq_left hex]
  exact hex.choose_spec

theorem normalOn_unique (X : Set (Point n)) {f g : BoolFun n}
    (hg : ∀ A, anfCoeff g A ≠ 0 → StandardOn X A) (h : ∀ x ∈ X, g x = f x) :
    normalOn X f = g := by
  obtain ⟨h1, h2⟩ := normalOn_spec X f
  exact eq_of_standardOn X (normalOn X f) g h1 hg fun x hx => (h2 x hx).trans (h x hx).symm

theorem normalOn_add (X : Set (Point n)) (f g : BoolFun n) :
    normalOn X (f + g) = normalOn X f + normalOn X g := by
  obtain ⟨hf1, hf2⟩ := normalOn_spec X f
  obtain ⟨hg1, hg2⟩ := normalOn_spec X g
  refine normalOn_unique X (fun A hA => ?_) (fun x hx => ?_)
  · rw [anfCoeff_add] at hA
    by_cases h : anfCoeff (normalOn X f) A = 0
    · rw [h, zero_add] at hA
      exact hg1 A hA
    · exact hf1 A h
  · rw [Pi.add_apply, Pi.add_apply, hf2 x hx, hg2 x hx]

theorem normalOn_smul (X : Set (Point n)) (c : ZMod 2) (f : BoolFun n) :
    normalOn X (c • f) = c • normalOn X f := by
  obtain ⟨hf1, hf2⟩ := normalOn_spec X f
  refine normalOn_unique X (fun A hA => ?_) (fun x hx => ?_)
  · rw [anfCoeff_smul] at hA
    exact hf1 A (right_ne_zero_of_mul hA)
  · rw [Pi.smul_apply, Pi.smul_apply, hf2 x hx]

theorem degree_normalOn_le (X : Set (Point n)) (f : BoolFun n) :
    degree (normalOn X f) ≤ degree f := by
  obtain ⟨g, hg, hgf⟩ := exists_normal X f
  rw [normalOn_unique X (fun A hA => (hg A hA).1) hgf]
  exact degree_le_iff.2 fun A hA => (hg A hA).2

theorem normalOn_mono_of_standardOn {X : Set (Point n)} {A : Finset (Fin n)}
    (hA : StandardOn X A) : normalOn X (mono A) = mono A := by
  refine normalOn_unique X (fun B hB => ?_) (fun _ _ => rfl)
  rw [anfCoeff_mono] at hB
  by_cases h : A = B
  · rw [← h]
    exact hA
  · rw [ite_eq_right h] at hB
    exact absurd rfl hB

theorem standardOn_univ (A : Finset (Fin n)) : StandardOn Set.univ A := by
  unfold StandardOn NotInLowerSpan
  intro hA
  obtain ⟨g, hg, hgf⟩ := exists_of_mem_span Set.univ _ (mono A) hA
  have hgA : g = mono A := funext fun x => hgf x (Set.mem_univ x)
  have h1 : anfCoeff g A ≠ 0 := by
    rw [hgA, anfCoeff_mono, ite_eq_left rfl]
    exact one_ne_zero
  exact lt_irrefl _ (show monoKey n A < monoKey n A from hg A h1)

end B0014
