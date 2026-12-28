module

public import B0176.Valuation.HahnCounterexample
public import B0176.Valuation.SmallWitness
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section

noncomputable section

namespace B0176

open Matrix Cardinal

universe u v w

section Cardinal

variable {X : Type w}

def wordCode {m : ℕ} (p : List X × Fin m) : List (ℕ ⊕ X) := Sum.inl (p.2 : ℕ) :: p.1.map Sum.inr

theorem wordCode_injective {m : ℕ} : Function.Injective (wordCode (X := X) (m := m)) := by
  intro p q h
  simp only [wordCode, List.cons.injEq, Sum.inl.injEq] at h
  exact Prod.ext ((List.map_injective_iff.mpr Sum.inr_injective) h.2) (Fin.ext h.1)

def optionCode {n : ℕ} : Option (Fin n × List X) → List (ℕ ⊕ X)
  | none => []
  | some p => Sum.inl (p.1 : ℕ) :: p.2.map Sum.inr

theorem optionCode_injective {n : ℕ} : Function.Injective (optionCode (X := X) (n := n)) := by
  intro p q h
  rcases p with _ | ⟨k, w⟩ <;> rcases q with _ | ⟨k', w'⟩
  · rfl
  · simp [optionCode] at h
  · simp [optionCode] at h
  · simp only [optionCode, List.cons.injEq, Sum.inl.injEq] at h
    rw [Fin.ext h.1, (List.map_injective_iff.mpr Sum.inr_injective) h.2]

theorem exists_surjective_of_le {T : Type w} [Nonempty T] {S : Type w} (h : #T ≤ #S) :
    ∃ s : S → T, Function.Surjective s := by
  obtain ⟨e⟩ := (Cardinal.le_def T S).mp h
  exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩

theorem mk_finset_le {m : ℕ} : #(Finset (List X × Fin m)) ≤ #(ℕ ⊕ X) := by
  have h1 : #(Finset (List X × Fin m)) ≤ #(Finset (List (ℕ ⊕ X))) :=
    Cardinal.mk_le_of_injective (f := Finset.map ⟨wordCode, wordCode_injective⟩)
      (Finset.map_injective _)
  rw [Cardinal.mk_finset_of_infinite (List (ℕ ⊕ X)), Cardinal.mk_list_eq_mk (ℕ ⊕ X)] at h1
  exact h1

theorem mk_option_le {n : ℕ} : #(Option (Fin n × List X)) ≤ #(ℕ ⊕ X) := by
  have h1 := Cardinal.mk_le_of_injective (optionCode_injective (X := X) (n := n))
  rwa [Cardinal.mk_list_eq_mk (ℕ ⊕ X)] at h1

theorem InterpolationOver.alphabetInterpolation_sum {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (h : InterpolationOver Γ (ℕ ⊕ X)) : AlphabetInterpolation Γ X := by
  intro m n
  obtain ⟨sA, hA⟩ := exists_surjective_of_le (mk_finset_le (X := X) (m := m))
  obtain ⟨sB, hB⟩ := exists_surjective_of_le (mk_option_le (X := X) (n := n))
  exact h.interpolationBetween sA hA sB hB

theorem exists_embedding_sum_self [Infinite X] : Nonempty (X ⊕ X ↪ X) := by
  refine (Cardinal.le_def _ _).mp (le_of_eq ?_)
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_eq_self (Cardinal.aleph0_le_mk X)]

theorem exists_letters [Infinite X] :
    ∃ e : (ℕ ⊕ X) ⊕ (ℕ ⊕ X) → X, Function.Injective e := by
  obtain ⟨d⟩ := exists_embedding_sum_self (X := X)
  let n := Infinite.natEmbedding X
  let e₁ : ℕ ⊕ X → X := fun p => d (Sum.map n id p)
  have he₁ : Function.Injective e₁ := fun p q h =>
    Sum.map_injective.mpr ⟨n.injective, Function.injective_id⟩ (d.injective h)
  exact ⟨fun p => d (Sum.map e₁ e₁ p), fun p q h =>
    Sum.map_injective.mpr ⟨he₁, he₁⟩ (d.injective h)⟩

end Cardinal

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)}

theorem exists_failure_data (hsurj : ∀ γ : Γ, ∃ x, v x = γ) {I : Type w} [Nonempty I]
    (h : ¬ InterpolationOver Γ I) :
    ∃ (ℓ u : I → K) (a : K), a ≠ 0 ∧ a ∈ integer v ∧ (∀ j, u j ∈ integer v) ∧
      (∀ i j, ℓ i * u j ∈ integer v) ∧ (∀ i, a * ℓ i ∈ integer v) ∧
      ∀ b : K, b ≠ 0 → (∀ i, ℓ i * b ∈ integer v) → (∀ j, v b ≤ v (u j)) → False := by
  obtain ⟨α, β, hαβ, hno⟩ : ∃ α β : I → Γ, (∀ i j, α i ≤ β j) ∧
      ∀ γ : Γ, ¬ ((∀ i, α i ≤ γ) ∧ ∀ j, γ ≤ β j) := by
    by_contra hc
    apply h
    intro α β hαβ
    by_contra hγ
    exact hc ⟨α, β, hαβ, fun γ hγ' => hγ ⟨γ, hγ'⟩⟩
  obtain ⟨i₀⟩ := ‹Nonempty I›
  choose ℓ hℓ using fun i => hsurj (α i₀ - α i)
  choose u hu using fun j => hsurj (β j - α i₀)
  obtain ⟨a, ha⟩ := hsurj (β i₀ - α i₀)
  have hval : ∀ x y : K, ∀ γ δ : Γ, v x = γ → v y = δ → 0 ≤ γ + δ → x * y ∈ integer v := by
    intro x y γ δ hx hy h0
    show 0 ≤ v (x * y)
    rw [v.map_mul, hx, hy, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
    exact h0
  refine ⟨ℓ, u, a, ne_zero_of_val_eq ha, mem_integer_of_val_eq ha (sub_nonneg.mpr (hαβ i₀ i₀)),
    fun j => mem_integer_of_val_eq (hu j) (sub_nonneg.mpr (hαβ i₀ j)),
    fun i j => hval _ _ _ _ (hℓ i) (hu j) (by
      rw [show α i₀ - α i + (β j - α i₀) = β j - α i by abel]
      exact sub_nonneg.mpr (hαβ i j)),
    fun i => hval _ _ _ _ ha (hℓ i) (by
      rw [show β i₀ - α i₀ + (α i₀ - α i) = β i₀ - α i by abel]
      exact sub_nonneg.mpr (hαβ i i₀)),
    fun b hb hℓb hub => ?_⟩
  obtain ⟨γb, hγb⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hb)
  refine hno (γb + α i₀) ⟨fun i => ?_, fun j => ?_⟩
  · have h1 : 0 ≤ v (ℓ i * b) := hℓb i
    rw [v.map_mul, hℓ i, ← hγb, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe] at h1
    calc α i = 0 + α i := (zero_add _).symm
      _ ≤ (α i₀ - α i + γb) + α i := add_le_add h1 le_rfl
      _ = γb + α i₀ := by abel
  · have h1 := hub j
    rw [← hγb, hu j, WithTop.coe_le_coe] at h1
    calc γb + α i₀ ≤ (β j - α i₀) + α i₀ := add_le_add h1 le_rfl
      _ = β j := sub_add_cancel _ _

namespace Series

variable {X : Type w}

open scoped Classical in
def letterSeries {ι : Type w} (x : ι → X) (c : ι → K) : Series K X :=
  ⟨fun w => if h : ∃ i, w = [x i] then c h.choose else 0⟩

theorem coeff_letterSeries_letter {ι : Type w} {x : ι → X} (hx : Function.Injective x)
    (c : ι → K) (i : ι) : (letterSeries x c).coeff [x i] = c i := by
  classical
  have h : ∃ i', [x i] = [x i'] := ⟨i, rfl⟩
  show (if h : ∃ i', [x i] = [x i'] then c h.choose else 0) = c i
  rw [dite_eq_left h]
  have h2 := h.choose_spec
  rw [List.singleton_inj] at h2
  rw [← hx h2]

theorem coeff_letterSeries_nil {ι : Type w} (x : ι → X) (c : ι → K) :
    (letterSeries x c).coeff [] = 0 := by
  classical
  have h : ¬ ∃ i, ([] : List X) = [x i] := fun ⟨i, hi⟩ => List.cons_ne_nil _ _ hi.symm
  show (if h : ∃ i, ([] : List X) = [x i] then c h.choose else 0) = 0
  rw [dite_eq_right h]

theorem coeff_letterSeries_cases {ι : Type w} (x : ι → X) (c : ι → K) (w : List X) :
    (letterSeries x c).coeff w = 0 ∨ ∃ i, (letterSeries x c).coeff w = c i := by
  classical
  show (if h : ∃ i, w = [x i] then c h.choose else 0) = 0 ∨
    ∃ i, (if h : ∃ i, w = [x i] then c h.choose else 0) = c i
  by_cases h : ∃ i, w = [x i]
  · exact Or.inr ⟨h.choose, by rw [dite_eq_left h]⟩
  · exact Or.inl (by rw [dite_eq_right h])

theorem coeff_mul_nil' (p q : Series K X) : (p * q).coeff [] = p.coeff [] * q.coeff [] := by
  rw [coeff_mul]
  simp

theorem coeff_mul_singleton (p q : Series K X) (z : X) :
    (p * q).coeff [z] = p.coeff [] * q.coeff [z] + p.coeff [z] * q.coeff [] := by
  rw [coeff_mul]
  simp [Finset.sum_range_succ]

theorem coeff_C_nil (b : K) : (C b : Series K X).coeff [] = b := by
  rw [coeff_C]
  exact ite_eq_left List.length_nil

theorem map_val_zero :
    map (Subtype.val : integer v → K) (0 : Series (integer v) X) = 0 := by
  ext w
  rfl

theorem isIntegral_C {a : K} (ha : a ∈ integer v) : IsIntegral v (C a : Series K X) := by
  intro w
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact (integer v).zero_mem

theorem isIntegral_neg {f : Series K X} (hf : IsIntegral v f) : IsIntegral v (-f) := fun w => by
  rw [coeff_neg]
  exact (integer v).neg_mem (hf w)

variable [Nontrivial Γ]

theorem not_properties_of_letters (hsurj : ∀ γ : Γ, ∃ x, v x = γ) {I : Type w} [Nonempty I]
    (h : ¬ InterpolationOver Γ I) (e : I ⊕ I → X) (he : Function.Injective e) :
    ¬ WeakDimensionLETwo (Series (integer v) X) ∧ ¬ IsSylvesterDomain (Series (integer v) X) ∧
      ¬ InnerRanksPreserved v X := by
  obtain ⟨ℓ, u, a, ha0, haV, huV, hℓu, haℓ, hno⟩ := exists_failure_data hsurj h
  let x : I → X := fun i => e (Sum.inl i)
  let y : I → X := fun j => e (Sum.inr j)
  have hx : Function.Injective x := fun i i' hii => Sum.inl_injective (he hii)
  have hy : Function.Injective y := fun j j' hjj => Sum.inr_injective (he hjj)
  let f : Series K X := letterSeries x ℓ
  let g : Series K X := letterSeries y u
  have hf_nil : f.coeff [] = 0 := coeff_letterSeries_nil x ℓ
  have hg_nil : g.coeff [] = 0 := coeff_letterSeries_nil y u
  have hf_x : ∀ i, f.coeff [x i] = ℓ i := coeff_letterSeries_letter hx ℓ
  have hg_y : ∀ j, g.coeff [y j] = u j := coeff_letterSeries_letter hy u
  have hc : ∀ p : Series K X, C a * p = p * C a := C_mul_comm a
  have hcf : f * C a = C a * f := (hc f).symm
  have hcg : g * C a = C a * g := (hc g).symm
  have hfCg : f * (C a * g) = C a * (f * g) := by rw [← mul_assoc, hcf, mul_assoc]
  have hCa : IsIntegral v (C a : Series K X) := isIntegral_C haV
  have hg : IsIntegral v g := fun w => by
    rcases coeff_letterSeries_cases y u w with h0 | ⟨j, hj⟩
    · rw [show g.coeff w = 0 from h0]
      exact (integer v).zero_mem
    · rw [show g.coeff w = u j from hj]
      exact huV j
  have haf : IsIntegral v (C a * f) := fun w => by
    rw [coeff_C_mul]
    rcases coeff_letterSeries_cases x ℓ w with h0 | ⟨i, hi⟩
    · rw [show f.coeff w = 0 from h0, mul_zero]
      exact (integer v).zero_mem
    · rw [show f.coeff w = ℓ i from hi]
      exact haℓ i
  have hfg : IsIntegral v (f * g) := fun w => by
    rw [coeff_mul]
    refine Subring.sum_mem _ fun k _ => ?_
    rcases coeff_letterSeries_cases x ℓ (w.take k) with h0 | ⟨i, hi⟩
    · rw [show f.coeff (w.take k) = 0 from h0, zero_mul]
      exact (integer v).zero_mem
    · rcases coeff_letterSeries_cases y u (w.drop k) with h0 | ⟨j, hj⟩
      · rw [show g.coeff (w.drop k) = 0 from h0, mul_zero]
        exact (integer v).zero_mem
      · rw [show f.coeff (w.take k) = ℓ i from hi, show g.coeff (w.drop k) = u j from hj]
        exact hℓu i j
  let ZK : Mat (Series K X) 2 2 := !![C a, g; C a * f, f * g]
  have hZK : ∀ p q, IsIntegral v (ZK p q) := by
    intro p q
    fin_cases p <;> fin_cases q
    · exact hCa
    · exact hg
    · exact haf
    · exact hfg
  let Z := liftMatrix ZK hZK
  have hZmap : Z.map (map (Subtype.val : integer v → K)) = ZK := map_liftMatrix ZK hZK
  have hC0 : (C a : Series K X) ≠ 0 := by
    intro h0
    have h1 : (C a : Series K X).coeff [] = (0 : Series K X).coeff [] := by rw [h0]
    rw [coeff_C_nil, coeff_zero] at h1
    exact ha0 h1
  have hscalar : ∀ b : K, b ≠ 0 → (∀ i, ℓ i * b ∈ integer v) → (∀ j, v b ≤ v (u j)) → False :=
    hno
  have hrank : 2 ≤ innerRank Z := by
    refine le_innerRank fun s P Q hPQ => ?_
    by_contra hs
    push Not at hs
    interval_cases s
    · have h1 := eq_zero_of_eq_mul_width_zero P Q hPQ
      have h2 : ZK 0 0 = map (Subtype.val : integer v → K) (Z 0 0) := by rw [← hZmap]; rfl
      rw [h1] at h2
      exact hC0 (h2.trans map_val_zero)
    · have hK : ZK = P.map (map (Subtype.val : integer v → K)) *
          Q.map (map (Subtype.val : integer v → K)) := by
        rw [← hZmap, hPQ, matrix_map_val_mul]
      set PK := P.map (map (Subtype.val : integer v → K))
      set QK := Q.map (map (Subtype.val : integer v → K))
      have e : ∀ p q, ZK p q = PK p 0 * QK 0 q := fun p q => by
        rw [hK, Matrix.mul_apply, Fin.sum_univ_one]
      have hPint : ∀ p w, (PK p 0).coeff w ∈ integer v := fun p w => isIntegral_map (P p 0) w
      have hQint : ∀ q w, (QK 0 q).coeff w ∈ integer v := fun q w => isIntegral_map (Q 0 q) w
      have e00 : C a = PK 0 0 * QK 0 0 := e 0 0
      have e01 : g = PK 0 0 * QK 0 1 := e 0 1
      have e10 : C a * f = PK 1 0 * QK 0 0 := e 1 0
      have c00 : a = (PK 0 0).coeff [] * (QK 0 0).coeff [] := by
        rw [← coeff_mul_nil', ← e00, coeff_C_nil]
      have hp0 : (PK 0 0).coeff [] ≠ 0 := fun h0 => ha0 (by rw [c00, h0, zero_mul])
      have hq0 : (QK 0 0).coeff [] ≠ 0 := fun h0 => ha0 (by rw [c00, h0, mul_zero])
      have c01 : (0 : K) = (PK 0 0).coeff [] * (QK 0 1).coeff [] := by
        rw [← coeff_mul_nil', ← e01, hg_nil]
      have hq1 : (QK 0 1).coeff [] = 0 := (mul_eq_zero.mp c01.symm).resolve_left hp0
      have c10 : (0 : K) = (PK 1 0).coeff [] * (QK 0 0).coeff [] := by
        rw [← coeff_mul_nil', ← e10, coeff_mul_nil', hf_nil, mul_zero]
      have hp1 : (PK 1 0).coeff [] = 0 := (mul_eq_zero.mp c10.symm).resolve_right hq0
      refine hscalar ((PK 0 0).coeff []) hp0 (fun i => ?_) (fun j => ?_)
      · have d10 : (C a * f).coeff [x i] = (PK 1 0 * QK 0 0).coeff [x i] := by rw [e10]
        rw [coeff_C_mul, hf_x, coeff_mul_singleton, hp1, zero_mul, zero_add] at d10
        have h3 : (ℓ i * (PK 0 0).coeff []) * (QK 0 0).coeff [] =
            (PK 1 0).coeff [x i] * (QK 0 0).coeff [] := by
          rw [← d10, c00]
          ring
        rw [mul_right_cancel₀ hq0 h3]
        exact hPint 1 [x i]
      · have d01 : g.coeff [y j] = (PK 0 0 * QK 0 1).coeff [y j] := by rw [e01]
        rw [hg_y, coeff_mul_singleton, hq1, mul_zero, add_zero] at d01
        rw [d01, v.map_mul]
        exact le_add_of_nonneg_right (hQint 1 [y j])
  have hrankK : innerRank (Z.map (map (Subtype.val : integer v → K))) ≤ 1 := by
    rw [hZmap]
    refine innerRank_le_of_eq_mul (!![1; f] : Mat (Series K X) 2 1)
      (!![C a, g] : Mat (Series K X) 1 2) ?_
    refine Matrix.ext fun p q => ?_
    fin_cases p <;> fin_cases q <;> simp [ZK, Matrix.mul_apply, hc f]
  refine ⟨fun hW => ?_, fun hS => ?_, fun hR => ?_⟩
  · let TK : Mat (Series K X) 1 2 := !![C a * f, -C a]
    let RK : Mat (Series K X) 2 1 := !![-g; C a]
    have hTK : ∀ p q, IsIntegral v (TK p q) := by
      intro p q
      fin_cases p
      fin_cases q
      · exact haf
      · exact isIntegral_neg hCa
    have hRK : ∀ p q, IsIntegral v (RK p q) := by
      intro p q
      fin_cases p <;> fin_cases q
      · exact isIntegral_neg hg
      · exact hCa
    let T := liftMatrix TK hTK
    let R := liftMatrix RK hRK
    have hTmap : T.map (map (Subtype.val : integer v → K)) = TK := map_liftMatrix TK hTK
    have hRmap : R.map (map (Subtype.val : integer v → K)) = RK := map_liftMatrix RK hRK
    have hTZ : T * Z = 0 := by
      apply matrix_map_val_injective
      simp only
      rw [matrix_map_val_mul, hTmap, hZmap]
      refine Matrix.ext fun p q => ?_
      fin_cases p
      fin_cases q <;>
        simp [TK, ZK, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc, hcf, map_val_zero]
    have hZR : Z * R = 0 := by
      apply matrix_map_val_injective
      simp only
      rw [matrix_map_val_mul, hZmap, hRmap]
      refine Matrix.ext fun p q => ?_
      fin_cases p <;> fin_cases q <;>
        simp [ZK, RK, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc, hcg, hfCg, map_val_zero]
    obtain ⟨l, U, D, hTU, hZUD, hDR⟩ := hW T 2 1 Z R hTZ hZR
    set UK := U.map (map (Subtype.val : integer v → K))
    set DK := D.map (map (Subtype.val : integer v → K))
    have hTUK : TK * UK = 0 := by
      rw [← hTmap, ← matrix_map_val_mul, hTU]
      exact Matrix.map_zero _ (by ext w; rfl)
    have hZK' : ZK = UK * DK := by rw [← hZmap, hZUD, matrix_map_val_mul]
    have hDRK : DK * RK = 0 := by
      rw [← hRmap, ← matrix_map_val_mul, hDR]
      exact Matrix.map_zero _ (by ext w; rfl)
    have hUint : ∀ p k w, (UK p k).coeff w ∈ integer v := fun p k w => isIntegral_map (U p k) w
    have hDint : ∀ k q w, (DK k q).coeff w ∈ integer v := fun k q w => isIntegral_map (D k q) w
    have hsum : a = ∑ k, (UK 0 k).coeff [] * (DK k 0).coeff [] := by
      have h1 : (C a : Series K X).coeff [] = ((UK * DK) 0 0).coeff [] := by
        rw [← hZK']
        rfl
      rw [coeff_C_nil, Matrix.mul_apply, coeff_sum] at h1
      simp only [coeff_mul_nil'] at h1
      exact h1
    have hrow : ∀ i k, ℓ i * (UK 0 k).coeff [] ∈ integer v := by
      intro i k
      have h1 : ((TK * UK) 0 k).coeff [x i] = 0 := by
        rw [hTUK]
        rfl
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h1
      have h2 : (C a * f * UK 0 k + -C a * UK 1 k).coeff [x i] = 0 := h1
      rw [coeff_add, mul_assoc, coeff_C_mul, coeff_mul_singleton, hf_nil, hf_x, zero_mul,
        zero_add, neg_mul, coeff_neg, coeff_C_mul] at h2
      have h3 : a * (ℓ i * (UK 0 k).coeff []) = a * (UK 1 k).coeff [x i] :=
        add_neg_eq_zero.mp h2
      rw [mul_left_cancel₀ ha0 h3]
      exact hUint 1 k [x i]
    have hcol : ∀ j k, (DK k 0).coeff [] * u j = a * (DK k 1).coeff [y j] := by
      intro j k
      have h1 : ((DK * RK) k 0).coeff [y j] = 0 := by
        rw [hDRK]
        rfl
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h1
      have h2 : (DK k 0 * -g + DK k 1 * C a).coeff [y j] = 0 := h1
      rw [coeff_add, mul_neg, coeff_neg, coeff_mul_singleton, hg_nil, hg_y, mul_zero, add_zero,
        coeff_mul_C] at h2
      rw [neg_add_eq_zero.mp h2, mul_comm]
    have hex : ∃ k, (UK 0 k).coeff [] * (DK k 0).coeff [] ≠ 0 := by
      by_contra hall
      push Not at hall
      apply ha0
      rw [hsum]
      exact Finset.sum_eq_zero fun k _ => hall k
    obtain ⟨k₀, μ, hμ, hmin⟩ := exists_min_val (v := v)
      (fun k => (UK 0 k).coeff [] * (DK k 0).coeff []) hex
    have hle : v ((UK 0 k₀).coeff [] * (DK k₀ 0).coeff []) ≤ v a := by
      rw [hμ, hsum]
      exact v.map_le_sum fun k _ => hmin k
    have hne : (UK 0 k₀).coeff [] * (DK k₀ 0).coeff [] ≠ 0 := by
      intro h0
      rw [h0, v.map_zero] at hμ
      exact WithTop.top_ne_coe hμ
    have hb0 : (UK 0 k₀).coeff [] ≠ 0 := left_ne_zero_of_mul hne
    have hd0 : (DK k₀ 0).coeff [] ≠ 0 := right_ne_zero_of_mul hne
    refine hscalar ((UK 0 k₀).coeff []) hb0 (fun i => hrow i k₀) (fun j => ?_)
    have h1 : v a ≤ v ((DK k₀ 0).coeff [] * u j) := by
      rw [hcol j k₀, v.map_mul]
      exact le_add_of_nonneg_right (hDint k₀ 1 [y j])
    have h2 := hle.trans h1
    rw [v.map_mul, v.map_mul, add_comm] at h2
    exact (WithTop.add_le_add_iff_left ((v.ne_top_iff).mpr hd0)).mp h2
  · let CK : Mat (Series K X) 1 2 := !![-(C a * f), C a]
    have hCK : ∀ p q, IsIntegral v (CK p q) := by
      intro p q
      fin_cases p
      fin_cases q
      · exact isIntegral_neg haf
      · exact hCa
    let Cm := liftMatrix CK hCK
    have hCmap : Cm.map (map (Subtype.val : integer v → K)) = CK := map_liftMatrix CK hCK
    have hCZ : Cm * Z = 0 := by
      apply matrix_map_val_injective
      simp only
      rw [matrix_map_val_mul, hCmap, hZmap]
      refine Matrix.ext fun p q => ?_
      fin_cases p
      fin_cases q <;>
        simp [CK, ZK, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc, hcf, map_val_zero]
    have hC1 : 1 ≤ innerRank Cm := by
      refine one_le_innerRank (i := 0) (j := 1) fun h0 => hC0 ?_
      have := congrArg (map (Subtype.val : integer v → K)) h0
      have h2 : map (Subtype.val : integer v → K) (Cm 0 1) = CK 0 1 :=
        congrFun (congrFun hCmap 0) 1
      rw [h2] at this
      exact this.trans map_val_zero
    have := hS.2 Cm Z hCZ
    omega
  · have := hR Z
    omega

end Series

theorem sphericalCriterion : Statements.SphericalCriterion := by
  intro K _ Γ _ _ _ _ v hsurj hsph X _
  have hsuff : InterpolationOver Γ (ℕ ⊕ X) →
      HasWeakGlobalDimension (Series (integer v) X) 2 ∧
        IsSylvesterDomain (Series (integer v) X) ∧ InnerRanksPreserved v X := fun hP => by
    have hI := hP.alphabetInterpolation_sum
    exact ⟨Series.hasWeakGlobalDimension_integer hsph hsurj hI,
      Series.isSylvesterDomain_integer hsph hsurj hI, Series.innerRanksPreserved hsph hsurj hI⟩
  have hnec : ¬ InterpolationOver Γ (ℕ ⊕ X) →
      ¬ WeakDimensionLETwo (Series (integer v) X) ∧ ¬ IsSylvesterDomain (Series (integer v) X) ∧
        ¬ InnerRanksPreserved v X := by
    intro hP
    obtain ⟨x⟩ := ‹Nonempty X›
    by_cases hfin : Finite X
    · refine not_criterion_properties hsurj (fun h => hP ?_) X x
      obtain ⟨s, hs⟩ := exists_surjective_nat (ℕ ⊕ X)
      intro α β hαβ
      exact h.1.interpolationBetween s hs s hs α β hαβ
    · have hinf : Infinite X := not_finite_iff_infinite.mp hfin
      obtain ⟨e, he⟩ := exists_letters (X := X)
      exact Series.not_properties_of_letters hsurj hP e he
  have hdim : HasWeakGlobalDimension (Series (integer v) X) 2 →
      WeakDimensionLETwo (Series (integer v) X) := by
    rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact h
  refine ⟨⟨fun h => ?_, fun h => (hsuff h).1⟩, ⟨fun h => ?_, fun h => (hsuff h).2.1⟩,
    ⟨fun h => ?_, fun h => (hsuff h).2.2⟩, fun h => (hnec h).1⟩
  · by_contra hP
    exact (hnec hP).1 (hdim h)
  · by_contra hP
    exact (hnec hP).2.1 h
  · by_contra hP
    exact (hnec hP).2.2 h

end B0176
