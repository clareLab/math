module

public import B0195.Expansion.Basic
public import B0135.Coinduction.Orbits

@[expose] public section

namespace B0195

open Finset B0135
open scoped Pointwise symmDiff

variable {K H : Type*} [Group K] [Group H]

noncomputable def transferElement (P : Subgroup K) (q : K) (C : K ⧸ P) : K :=
  C.out⁻¹ * q * (q⁻¹ • C).out

theorem transferElement_mem (P : Subgroup K) (q : K) (C : K ⧸ P) :
    transferElement P q C ∈ P := by
  have h1 : ((q * (q⁻¹ • C).out : K) : K ⧸ P) = C := by
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq', smul_inv_smul]
  have h2 : ((C.out : K) : K ⧸ P) = ((q * (q⁻¹ • C).out : K) : K ⧸ P) := by
    rw [h1, QuotientGroup.out_eq']
  have := QuotientGroup.eq.1 h2
  unfold transferElement
  rwa [mul_assoc]

open Classical in
noncomputable def rangePreimage (ι : H →* K) (z : K) : H :=
  if h : z ∈ ι.range then Classical.choose h else 1

theorem map_rangePreimage (ι : H →* K) {z : K} (hz : z ∈ ι.range) :
    ι (rangePreimage ι z) = z := by
  unfold rangePreimage
  split_ifs
  exact Classical.choose_spec hz

open Classical in
noncomputable def transferSet (ι : H →* K) (P : Subgroup K) [Fintype (K ⧸ P)] (Q : Finset K) :
    Finset H :=
  ((univ : Finset (K ⧸ P)) ×ˢ Q).image fun p => rangePreimage ι (transferElement P p.2 p.1)

theorem transfer_expansion {D X : Type*} [MulAction K X] [MulAction H D] [Finite X] [Finite D]
    [Nonempty D] (P : Subgroup K) [Fintype (K ⧸ P)] (ι : H →* K) (hι : ι.range = P)
    (π : X → K ⧸ P) (hπ : ∀ (k : K) (x : X), π (k • x) = k • π x) (e : D → X)
    (he : Function.Injective e)
    (hrange : ∀ x, π x = ((1 : K) : K ⧸ P) ↔ x ∈ Set.range e)
    (heq : ∀ (h : H) (d : D), e (h • d) = ι h • e d) (Q : Finset K) {κ : ℝ}
    (hexp : ∀ B : Set X, κ * (B.ncard : ℝ) * (Bᶜ.ncard : ℝ) ≤
      (Nat.card X : ℝ) * ∑ q ∈ Q, (((q • B) ∆ B).ncard : ℝ)) (A : Set D) :
    κ * (A.ncard : ℝ) * (Aᶜ.ncard : ℝ) ≤
      Q.card * (Nat.card D : ℝ) * ∑ s ∈ transferSet ι P Q, (((s • A) ∆ A).ncard : ℝ) := by
  classical
  cases nonempty_fintype D
  set m : ℕ := Fintype.card (K ⧸ P) with hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Fintype.card_pos
  have hπe : ∀ d, π (e d) = ((1 : K) : K ⧸ P) := fun d => (hrange _).2 ⟨d, rfl⟩
  have hπC : ∀ (C : K ⧸ P) (d : D), π (C.out • e d) = C := by
    intro C d
    rw [hπ, hπe, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.out_eq']
  let F : (K ⧸ P) × D → X := fun p => p.1.out • e p.2
  have hFinj : Function.Injective F := by
    rintro ⟨C, d⟩ ⟨C', d'⟩ h
    have hC : C = C' := by
      have := congrArg π h
      simp only [F, hπC] at this
      exact this
    subst hC
    simp only [F, smul_left_cancel_iff] at h
    rw [he h]
  have hFsurj : Function.Surjective F := by
    intro x
    have hx : π ((π x).out⁻¹ • x) = ((1 : K) : K ⧸ P) := by
      have key : ∀ (a : K) (C : K ⧸ P), ((a : K) : K ⧸ P) = C →
          a⁻¹ • C = ((1 : K) : K ⧸ P) := by
        intro a C h
        rw [← h, MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel]
      rw [hπ]
      exact key _ _ (QuotientGroup.out_eq' (π x))
    obtain ⟨d, hd⟩ := (hrange _).1 hx
    refine ⟨(π x, d), ?_⟩
    simp only [F, hd, smul_inv_smul]
  have hcount : ∀ S : Set X, (S.ncard : ℝ) = ∑ C : K ⧸ P, ({d | C.out • e d ∈ S}.ncard : ℝ) := by
    intro S
    have e1 : S.ncard = {p : (K ⧸ P) × D |
        p.2 ∈ (fun C : K ⧸ P => {d : D | C.out • e d ∈ S}) p.1}.ncard := by
      rw [← Set.ncard_image_of_injective _ hFinj]
      congr 1
      ext x
      constructor
      · intro hx
        obtain ⟨p, rfl⟩ := hFsurj x
        exact ⟨p, hx, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact hp
    rw [e1]
    exact_mod_cast ncard_setOf_prod (fun C : K ⧸ P => {d : D | C.out • e d ∈ S})
  let B : Set X := {x | Function.invFun e ((π x).out⁻¹ • x) ∈ A}
  have hdec : ∀ (C : K ⧸ P) (d : D), Function.invFun e ((π (C.out • e d)).out⁻¹ •
      (C.out • e d)) = d := by
    intro C d
    rw [hπC, inv_smul_smul]
    exact Function.leftInverse_invFun he d
  have hB : ∀ C : K ⧸ P, {d | C.out • e d ∈ B} = A := by
    intro C
    ext d
    show Function.invFun e ((π (C.out • e d)).out⁻¹ • (C.out • e d)) ∈ A ↔ d ∈ A
    rw [hdec]
  have hBc : ∀ C : K ⧸ P, {d | C.out • e d ∈ Bᶜ} = Aᶜ := by
    intro C
    ext d
    show ¬ (C.out • e d ∈ B) ↔ d ∉ A
    rw [← Set.mem_ofPred (p := fun d => C.out • e d ∈ B), hB]
  have hqB : ∀ (q : K) (C : K ⧸ P), {d | C.out • e d ∈ (q • B) ∆ B} =
      (rangePreimage ι (transferElement P q C) • A) ∆ A := by
    intro q C
    set s := rangePreimage ι (transferElement P q C)
    have hs : ι s = transferElement P q C :=
      map_rangePreimage ι (by rw [hι]; exact transferElement_mem P q C)
    have key : ∀ d : D, C.out • e d ∈ q • B ↔ d ∈ s • A := by
      intro d
      rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem]
      show Function.invFun e ((π (q⁻¹ • C.out • e d)).out⁻¹ • (q⁻¹ • C.out • e d)) ∈ A ↔ _
      have h1 : π (q⁻¹ • C.out • e d) = q⁻¹ • C := by rw [hπ, hπC]
      have h2 : (q⁻¹ • C).out⁻¹ • (q⁻¹ • C.out • e d) = e (s⁻¹ • d) := by
        rw [heq, map_inv, hs, transferElement, ← mul_smul, ← mul_smul]
        congr 1
        group
      rw [h1, h2, Function.leftInverse_invFun he]
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_symmDiff, key]
    rw [← Set.mem_ofPred (p := fun d => C.out • e d ∈ B), hB]
  have hX := hcount Set.univ
  simp only [Set.mem_univ, Set.ofPred_true, Set.ncard_univ, sum_const, card_univ,
    nsmul_eq_mul] at hX
  have h1 := hexp B
  rw [hX] at h1
  simp only [hcount, hB, hBc, hqB, sum_const, card_univ, nsmul_eq_mul] at h1
  have hbound : ∑ q ∈ Q, ∑ C : K ⧸ P,
      (((rangePreimage ι (transferElement P q C) • A) ∆ A).ncard : ℝ) ≤
      Q.card * (m * ∑ s ∈ transferSet ι P Q, (((s • A) ∆ A).ncard : ℝ)) := by
    have hle : ∀ q ∈ Q, ∀ C : K ⧸ P,
        (((rangePreimage ι (transferElement P q C) • A) ∆ A).ncard : ℝ) ≤
          ∑ s ∈ transferSet ι P Q, (((s • A) ∆ A).ncard : ℝ) := by
      intro q hq C
      refine single_le_sum (f := fun s => (((s • A) ∆ A).ncard : ℝ))
        (fun _ _ => Nat.cast_nonneg _) ?_
      exact mem_image.2 ⟨(C, q), mem_product.2 ⟨mem_univ _, hq⟩, rfl⟩
    calc _ ≤ ∑ _q ∈ Q, ∑ _C : K ⧸ P, ∑ s ∈ transferSet ι P Q, (((s • A) ∆ A).ncard : ℝ) :=
          sum_le_sum fun q hq => sum_le_sum fun C _ => hle q hq C
      _ = _ := by rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
  have hD : (0 : ℝ) ≤ Nat.card D := Nat.cast_nonneg _
  have h2 : κ * (A.ncard : ℝ) * (Aᶜ.ncard : ℝ) * (m * m) ≤
      (Q.card * (Nat.card D : ℝ) * ∑ s ∈ transferSet ι P Q, (((s • A) ∆ A).ncard : ℝ)) *
        (m * m) := by
    have h3 := mul_le_mul_of_nonneg_left hbound (mul_nonneg hm0.le hD)
    rw [← hm] at h1
    nlinarith
  exact le_of_mul_le_mul_right h2 (by positivity)

end B0195
