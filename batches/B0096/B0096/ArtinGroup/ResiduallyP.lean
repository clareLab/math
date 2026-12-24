module

public import B0096.ArtinGroup.TruncatedAlgebra
public import Mathlib.GroupTheory.FreeGroup.Reduce

@[expose] public section

namespace B0096

noncomputable section

open MonoidAlgebra Pointwise

variable {W : Type*} (Gr : SimpleGraph W)

section Syllables

def syllableProduct : List (W × ℤ) → RightAngledArtinGroup Gr
  | [] => 1
  | x :: E => PresentedGroup.of x.1 ^ x.2 * syllableProduct E

theorem syllableProduct_append (E E' : List (W × ℤ)) :
    syllableProduct Gr (E ++ E') = syllableProduct Gr E * syllableProduct Gr E' := by
  induction E with
  | nil => simp [syllableProduct]
  | cons x E ih => simp [syllableProduct, ih, mul_assoc]

theorem syllableProduct_mk (L : List (W × Bool)) :
    syllableProduct Gr (L.map fun x => (x.1, if x.2 then 1 else -1)) =
      PresentedGroup.mk (commutatorRelators Gr) (FreeGroup.mk L) := by
  induction L with
  | nil => simp [syllableProduct, ← FreeGroup.one_eq_mk]
  | cons x L ih =>
    obtain ⟨a, b⟩ := x
    rw [List.map_cons, syllableProduct, ih,
      show FreeGroup.mk ((a, b) :: L) = FreeGroup.mk [(a, b)] * FreeGroup.mk L from
        (FreeGroup.mul_mk (L₁ := [(a, b)]) (L₂ := L)).symm, map_mul]
    congr 1
    cases b
    · simp [FreeGroup.mk_eq_inv_of, PresentedGroup.of]
    · simp [FreeGroup.mk_eq_of, PresentedGroup.of]

theorem exists_syllableProduct_eq (a : RightAngledArtinGroup Gr) :
    ∃ E : List (W × ℤ), (∀ x ∈ E, x.2 ≠ 0) ∧ syllableProduct Gr E = a := by
  classical
  obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective _ a
  refine ⟨(FreeGroup.toWord z).map fun x => (x.1, if x.2 then 1 else -1), ?_, ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    split_ifs <;> simp
  · rw [syllableProduct_mk, FreeGroup.mk_toWord]

theorem exists_minimal_syllableProduct (a : RightAngledArtinGroup Gr) :
    ∃ E : List (W × ℤ), (∀ x ∈ E, x.2 ≠ 0) ∧ syllableProduct Gr E = a ∧
      ∀ E' : List (W × ℤ), (∀ x ∈ E', x.2 ≠ 0) → syllableProduct Gr E' = a →
        E.length ≤ E'.length := by
  classical
  have h : ∃ n, ∃ E : List (W × ℤ), (∀ x ∈ E, x.2 ≠ 0) ∧ syllableProduct Gr E = a ∧
      E.length = n := by
    obtain ⟨E, hE, he⟩ := exists_syllableProduct_eq Gr a
    exact ⟨E.length, E, hE, he, rfl⟩
  obtain ⟨E, hE, he, hl⟩ := Nat.find_spec h
  refine ⟨E, hE, he, fun E' hE' he' => ?_⟩
  rw [hl]
  exact Nat.find_min' h ⟨E', hE', he', rfl⟩

theorem commute_zpow_syllableProduct {w : W} (e : ℤ) {E : List (W × ℤ)}
    (hE : ∀ z ∈ E, Gr.Adj w z.1) :
    Commute (PresentedGroup.of w ^ e : RightAngledArtinGroup Gr) (syllableProduct Gr E) := by
  induction E with
  | nil => exact Commute.one_right _
  | cons z E ih =>
    exact ((RightAngledArtinGroup.commute_of (hE z List.mem_cons_self)).zpow_zpow e z.2).mul_right
      (ih fun z' hz' => hE z' (List.mem_cons_of_mem _ hz'))

theorem exists_shorter_of_adj {E A B C : List (W × ℤ)} {x y : W × ℤ}
    (hS : E = A ++ x :: (B ++ y :: C)) (hxy : x.1 = y.1) (hB : ∀ z ∈ B, Gr.Adj x.1 z.1)
    (hE : ∀ z ∈ E, z.2 ≠ 0) :
    ∃ E' : List (W × ℤ), (∀ z ∈ E', z.2 ≠ 0) ∧ syllableProduct Gr E' = syllableProduct Gr E ∧
      E'.length < E.length := by
  classical
  refine ⟨A ++ ((if x.2 + y.2 = 0 then [] else [(x.1, x.2 + y.2)]) ++ (B ++ C)), ?_, ?_, ?_⟩
  · intro z hz
    simp only [List.mem_append] at hz
    rcases hz with hz | hz | hz | hz
    · exact hE z (by rw [hS]; simp [hz])
    · split_ifs at hz with h0
      · simp at hz
      · rw [List.mem_singleton] at hz
        subst hz
        exact h0
    · exact hE z (by rw [hS]; simp [hz])
    · exact hE z (by rw [hS]; simp [hz])
  · have key : syllableProduct Gr (if x.2 + y.2 = 0 then [] else [(x.1, x.2 + y.2)]) =
        PresentedGroup.of x.1 ^ (x.2 + y.2) := by
      split_ifs with h0
      · rw [h0, zpow_zero]
        rfl
      · simp [syllableProduct]
    have hc := commute_zpow_syllableProduct Gr y.2 hB
    rw [hS]
    simp only [syllableProduct_append, syllableProduct, key]
    rw [← hxy, ← mul_assoc (syllableProduct Gr B), ← hc.eq, mul_assoc, ← mul_assoc
      (PresentedGroup.of x.1 ^ x.2), ← zpow_add]
  · rw [hS]
    split_ifs <;> simp

theorem isSeparated_of_minimal {E : List (W × ℤ)} (hE : ∀ x ∈ E, x.2 ≠ 0)
    (hmin : ∀ E' : List (W × ℤ), (∀ x ∈ E', x.2 ≠ 0) →
      syllableProduct Gr E' = syllableProduct Gr E → E.length ≤ E'.length) :
    IsSeparated Gr E := by
  classical
  intro A x B y C hS hxy
  by_contra hne
  have hadj : ∀ z ∈ B, z.1 ≠ x.1 → Gr.Adj x.1 z.1 := by
    intro z hz hzx
    by_contra hna
    exact hne ⟨z, hz, hzx, hna⟩
  by_cases hB : ∃ z ∈ B, z.1 = x.1
  · obtain ⟨B₁, z₀, B₂, rfl, hz₀, hB₁⟩ := exists_split_first (fun z : W × ℤ => z.1 = x.1) hB
    obtain ⟨E', hE', he', hl⟩ := exists_shorter_of_adj Gr (A := A) (x := x) (B := B₁) (y := z₀)
      (C := B₂ ++ y :: C) (by rw [hS]; simp) hz₀.symm
      (fun z hz => hadj z (List.mem_append_left _ hz) (hB₁ z hz)) hE
    exact absurd (hmin E' hE' he') (by omega)
  · have hB' : ∀ z ∈ B, Gr.Adj x.1 z.1 := fun z hz => hadj z hz fun h => hB ⟨z, hz, h⟩
    obtain ⟨E', hE', he', hl⟩ := exists_shorter_of_adj Gr hS hxy hB' hE
    exact absurd (hmin E' hE' he') (by omega)

theorem IsSeparated.map {α β : Type*} {E : List (W × α)} (h : IsSeparated Gr E) (φ : α → β) :
    IsSeparated Gr (E.map fun x => (x.1, φ x.2)) := by
  intro A x B y C hS hxy
  obtain ⟨A', L, rfl, rfl, hL⟩ := List.map_eq_append_iff.1 hS
  obtain ⟨x', L', rfl, rfl, hL'⟩ := List.map_eq_cons_iff.1 hL
  obtain ⟨B', L'', rfl, rfl, hL''⟩ := List.map_eq_append_iff.1 hL'
  obtain ⟨y', C', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hL''
  obtain ⟨z, hz, hsep⟩ := h A' x' B' y' C' rfl hxy
  exact ⟨(z.1, φ z.2), List.mem_map_of_mem hz, hsep⟩

end Syllables

variable [DecidableEq W] [Fintype W] (p : ℕ) [hp : Fact p.Prime]

def factorProduct : List (W × ℕ × ℕ) → ProjectionAlgebra Gr p
  | [] => 1
  | t :: T => (1 + single (projectionLetter Gr t.1 ^ t.2.1) 1) ^ t.2.2 * factorProduct T

omit [DecidableEq W] [Fintype W] in
theorem one_add_single_pow (a : ProjectionMonoid Gr) (n : ℕ) :
    (1 + single a (1 : ZMod p) : ProjectionAlgebra Gr p) ^ n =
      ∑ k ∈ Finset.range (n + 1), single (a ^ k) (n.choose k : ZMod p) := by
  rw [add_comm, (Commute.one_right _).add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [MonoidAlgebra.single_pow, MonoidAlgebra.natCast_def, MonoidAlgebra.single_mul_single]

theorem support_factorProduct (T : List (W × ℕ × ℕ)) {m : ProjectionMonoid Gr}
    (hm : m ∈ (factorProduct Gr p T).coeff.support) :
    ∃ S : List (W × ℕ), List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2 ∣ y.2)
      (T.map fun t => (t.1, t.2.1)) S ∧ m = syllableWord Gr S := by
  classical
  induction T generalizing m with
  | nil =>
    refine ⟨[], List.Forall₂.nil, ?_⟩
    rw [factorProduct] at hm
    have := MonoidAlgebra.support_coeff_one_subset hm
    simpa [syllableWord] using this
  | cons t T ih =>
    rw [factorProduct] at hm
    have h1 := MonoidAlgebra.support_coeff_mul_subset _ _ hm
    rw [Finset.mem_mul] at h1
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := h1
    obtain ⟨S, hS, rfl⟩ := ih hm₂
    rw [one_add_single_pow, MonoidAlgebra.coeff_sum] at hm₁
    have h2 := Finsupp.support_finsetSum hm₁
    rw [Finset.mem_biUnion] at h2
    obtain ⟨k, -, hk⟩ := h2
    rw [MonoidAlgebra.coeff_single] at hk
    have hk' := Finsupp.support_single_subset hk
    rw [Finset.mem_singleton] at hk'
    subst hk'
    refine ⟨(t.1, t.2.1 * k) :: S, List.Forall₂.cons ⟨rfl, dvd_mul_right _ _⟩ hS, ?_⟩
    rw [syllableWord, pow_mul]

theorem coeff_factorProduct (T : List (W × ℕ × ℕ)) (hδ : ∀ t ∈ T, 0 < t.2.1)
    (hn : ∀ t ∈ T, 0 < t.2.2) (hsep : IsSeparated Gr (T.map fun t => (t.1, t.2.1))) :
    (factorProduct Gr p T).coeff (syllableWord Gr (T.map fun t => (t.1, t.2.1))) =
      (T.map fun t => (t.2.2 : ZMod p)).prod := by
  classical
  induction T with
  | nil => simp [factorProduct, syllableWord]
  | cons t T ih =>
    have ih' := ih (fun s hs => hδ s (List.mem_cons_of_mem _ hs))
      (fun s hs => hn s (List.mem_cons_of_mem _ hs)) (by simpa using hsep.tail)
    have hpos : ∀ x ∈ (t :: T).map (fun t => (t.1, t.2.1)), 0 < x.2 := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      exact hδ s hs
    rw [List.map_cons, List.map_cons, List.prod_cons, syllableWord, factorProduct,
      one_add_single_pow, Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single 1]
    · rw [pow_one, MonoidAlgebra.coeff_single_mul_eq_mul_coeff
        (syllableWord Gr (T.map fun t => (t.1, t.2.1))), ih', Nat.choose_one_right]
      intro m' _
      exact mul_right_inj _
    · intro k _ hk
      rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp),
        Finsupp.sum]
      refine Finset.sum_eq_zero fun m' hm' => ?_
      split_ifs with h
      · exfalso
        obtain ⟨S, hS, rfl⟩ := support_factorProduct Gr p T hm'
        have he := eq_of_syllableWord_eq Gr (S := (t.1, t.2.1) :: T.map fun t => (t.1, t.2.1))
          (S' := (t.1, t.2.1 * k) :: S) (List.Forall₂.cons ⟨rfl, dvd_mul_right _ _⟩ hS) hpos
          hsep (by simp only [syllableWord]; rw [pow_mul]; exact h)
        have h2 := congrArg Prod.snd (List.cons.inj he).1
        have hδ0 : 0 < t.2.1 := hδ t List.mem_cons_self
        exact hk (Nat.eq_of_mul_eq_mul_left hδ0 (by simpa using h2))
      · rfl
    · intro h
      exact absurd (Finset.mem_range.2 (by have := hn t List.mem_cons_self; omega)) h
def syllableExponents (N : ℕ) (x : W × ℤ) : W × ℕ × ℕ :=
  (x.1, p ^ x.2.natAbs.factorization p,
    if 0 < x.2 then x.2.natAbs / p ^ x.2.natAbs.factorization p
    else x.2.natAbs / p ^ x.2.natAbs.factorization p * (p ^ N - 1))

omit [DecidableEq W] [Fintype W] in
theorem one_add_single_pow_eq_frobenius (a : ProjectionMonoid Gr) (n : ℕ) :
    (1 + single a (1 : ZMod p) : ProjectionAlgebra Gr p) ^ n =
      (1 + single (a ^ p ^ n.factorization p) 1) ^ (n / p ^ n.factorization p) := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p, pow_mul]
  rw [add_pow_char_pow_of_commute p _ (Commute.one_left _), one_pow, MonoidAlgebra.single_pow,
    one_pow]

theorem val_truncationHom_of_pow (N : ℕ) (u : W) (n : ℕ) :
    ((truncationHom Gr p N (PresentedGroup.of u ^ n) : (TruncatedAlgebra Gr p N)ˣ) :
      TruncatedAlgebra Gr p N) =
      (truncation Gr p N).mk' ((1 + single (projectionLetter Gr u ^ p ^ n.factorization p) 1) ^
        (n / p ^ n.factorization p)) := by
  have hlet : ((truncationHom Gr p N (PresentedGroup.of u) : (TruncatedAlgebra Gr p N)ˣ) :
      TruncatedAlgebra Gr p N) =
        (truncation Gr p N).mk' (1 + single (projectionLetter Gr u) 1) := by
    rw [truncationHom, RightAngledArtinGroup.lift_of]
    rfl
  rw [map_pow, Units.val_pow_eq_pow_val, hlet, ← map_pow, one_add_single_pow_eq_frobenius]

theorem val_truncationHom_zpow (N : ℕ) (u : W) {e : ℤ} (he : e ≠ 0) :
    ((truncationHom Gr p N (PresentedGroup.of u ^ e) : (TruncatedAlgebra Gr p N)ˣ) :
      TruncatedAlgebra Gr p N) =
      (truncation Gr p N).mk' ((1 + single (projectionLetter Gr u ^
        (syllableExponents p N (u, e)).2.1) 1) ^ (syllableExponents p N (u, e)).2.2) := by
  have hn : e.natAbs ≠ 0 := Int.natAbs_ne_zero.2 he
  rcases lt_or_gt_of_ne he with hneg | hpos
  · have he' : e = -(e.natAbs : ℤ) := by
      have h1 := Int.natAbs_of_nonneg (neg_nonneg.2 hneg.le)
      rw [Int.natAbs_neg] at h1
      omega
    have hδ : 0 < p ^ e.natAbs.factorization p := pow_pos hp.out.pos _
    have hY := coeff_one_single_projectionLetter_pow Gr p u hδ
    simp only [syllableExponents, show ¬ 0 < e by omega, ↓reduceIte]
    conv_lhs => rw [he', zpow_neg, zpow_natCast, map_inv]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [val_truncationHom_of_pow, ← map_mul, ← pow_add]
    obtain ⟨q, hq⟩ : ∃ q, p ^ N = q + 1 := ⟨p ^ N - 1, (Nat.sub_add_cancel
      (Nat.one_le_pow _ _ hp.out.pos)).symm⟩
    rw [hq, Nat.add_sub_cancel, show e.natAbs / p ^ e.natAbs.factorization p +
      e.natAbs / p ^ e.natAbs.factorization p * q =
        (q + 1) * (e.natAbs / p ^ e.natAbs.factorization p) by ring, pow_mul, map_pow, ← hq,
      mk'_one_add_pow Gr p hY N, one_pow]
  · have he' : e = (e.natAbs : ℤ) := (Int.natAbs_of_nonneg hpos.le).symm
    simp only [syllableExponents, hpos, ↓reduceIte]
    conv_lhs => rw [he', zpow_natCast]
    rw [val_truncationHom_of_pow]

theorem val_truncationHom_syllableProduct (N : ℕ) (E : List (W × ℤ)) (hE : ∀ x ∈ E, x.2 ≠ 0) :
    ((truncationHom Gr p N (syllableProduct Gr E) : (TruncatedAlgebra Gr p N)ˣ) :
      TruncatedAlgebra Gr p N) =
      (truncation Gr p N).mk' (factorProduct Gr p (E.map (syllableExponents p N))) := by
  induction E with
  | nil => simp [syllableProduct, factorProduct]
  | cons x E ih =>
    obtain ⟨u, e⟩ := x
    rw [syllableProduct, map_mul, Units.val_mul, val_truncationHom_zpow Gr p N u
      (hE (u, e) List.mem_cons_self), ih (fun y hy => hE y (List.mem_cons_of_mem _ hy)),
      List.map_cons, factorProduct, map_mul]
    rfl

theorem not_dvd_pow_sub_one {N : ℕ} (hN : N ≠ 0) : ¬ p ∣ p ^ N - 1 := by
  intro h
  have h1 : p ∣ p ^ N := dvd_pow_self p hN
  have h2 : p ∣ p ^ N - 1 + 1 := by
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)]
    exact h1
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h).1 h2))

theorem exists_normal_pPower_not_mem {a : RightAngledArtinGroup Gr} (ha : a ≠ 1) :
    ∃ H : Subgroup (RightAngledArtinGroup Gr), H.Normal ∧ (∃ e : ℕ, H.index = p ^ e) ∧
      a ∉ H := by
  classical
  obtain ⟨E, hE, rfl, hmin⟩ := exists_minimal_syllableProduct Gr a
  obtain ⟨S, hS⟩ : ∃ S : List (W × ℕ), S = E.map fun x => (x.1, p ^ x.2.natAbs.factorization p) :=
    ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = totalDegree Gr (syllableWord Gr S) + 1 := ⟨_, rfl⟩
  have : Finite (TruncatedAlgebra Gr p N)ˣ :=
    Finite.of_injective (fun u : (TruncatedAlgebra Gr p N)ˣ => (u : TruncatedAlgebra Gr p N))
      fun _ _ h => Units.ext h
  refine ⟨(truncationHom Gr p N).ker, inferInstance, ?_, ?_⟩
  · rw [Subgroup.index_ker]
    exact IsPGroup.iff_card.1
      ((isPGroup_augmentationSubgroup Gr p N).to_le (range_truncationHom_le Gr p N))
  · intro hmem
    rw [MonoidHom.mem_ker] at hmem
    have hv := congrArg (fun u : (TruncatedAlgebra Gr p N)ˣ => (u : TruncatedAlgebra Gr p N)) hmem
    simp only [Units.val_one] at hv
    rw [val_truncationHom_syllableProduct Gr p N E hE, ← map_one (truncation Gr p N).mk',
      mk'_eq_mk'_iff] at hv
    have hc := hv (syllableWord Gr S) (by omega)
    have hT : (E.map (syllableExponents p N)).map (fun t => (t.1, t.2.1)) = S := by
      rw [hS, List.map_map]
      rfl
    have hsep : IsSeparated Gr S := by
      rw [hS]
      exact (isSeparated_of_minimal Gr hE hmin).map Gr (fun e => p ^ e.natAbs.factorization p)
    have hδ : ∀ t ∈ E.map (syllableExponents p N), 0 < t.2.1 := by
      intro t ht
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ht
      exact pow_pos hp.out.pos _
    have hpos : ∀ t ∈ E.map (syllableExponents p N), 0 < t.2.2 := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
      have h0 : 0 < x.2.natAbs / p ^ x.2.natAbs.factorization p :=
        Nat.ordCompl_pos p (Int.natAbs_ne_zero.2 (hE x hx))
      have h1 : 0 < p ^ N - 1 := by
        have : p ≤ p ^ N := Nat.le_self_pow (by omega) p
        have := hp.out.two_le
        omega
      simp only [syllableExponents]
      split_ifs
      · exact h0
      · exact Nat.mul_pos h0 h1
    rw [← hT, coeff_factorProduct Gr p _ hδ hpos (hT ▸ hsep)] at hc
    have hne1 : syllableWord Gr S ≠ 1 := by
      intro h1
      have hl := totalLength_syllableWord Gr S
      rw [h1] at hl
      have h0 : totalLength Gr (1 : ProjectionMonoid Gr) = 0 := by
        simp [totalLength, letterCount]
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil E (by
        rintro rfl
        exact ha rfl)
      have hmem : p ^ x.2.natAbs.factorization p ∈ S.map Prod.snd := by
        rw [hS, List.map_map]
        exact List.mem_map_of_mem hx
      have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
      have := pow_pos hp.out.pos (x.2.natAbs.factorization p)
      omega
    rw [hT] at hc
    have hz : (1 : ProjectionAlgebra Gr p).coeff (syllableWord Gr S) = 0 := by
      simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
        Ne.symm hne1]
    rw [hz] at hc
    refine List.prod_ne_zero ?_ hc
    intro h0
    obtain ⟨t, ht, ht0⟩ := List.mem_map.1 h0
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
    rw [ZMod.natCast_eq_zero_iff] at ht0
    have hn : x.2.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (hE x hx)
    have hf := Nat.not_dvd_ordCompl hp.out hn
    simp only [syllableExponents] at ht0
    split_ifs at ht0
    · exact hf ht0
    · rcases (Nat.Prime.dvd_mul hp.out).1 ht0 with h | h
      · exact hf h
      · exact not_dvd_pow_sub_one p (by omega) h

end

end B0096
