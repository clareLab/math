module

public import B0066.Decomposition
public import B0066.Diagonal
public import B0066.Factorization
public import B0066.Multilinear

@[expose] public section

namespace B0066

open Finset Function B0055 B0055.Statements

theorem cubeDiff_quadratic_product {V : Type} [AddCommGroup V] [Module (ZMod 3) V] {t : ℕ}
    (B : Fin t → LinearMap.BilinForm (ZMod 3) V) (c : Matrix (Fin t) (Fin t) (ZMod 3))
    (hB : ∀ i x y, B i x y = B i y x) (hc : c.IsSymm) (h : Fin 4 → V) (x : V) :
    cubeDiff (fun y => 2 * ∑ i, ∑ j, c i j * (B i y y * B j y y)) h x =
      ∑ i, ∑ j, c i j * (B i (h 0) (h 1) * B j (h 2) (h 3) +
        B i (h 0) (h 2) * B j (h 1) (h 3) + B i (h 0) (h 3) * B j (h 1) (h 2)) := by
  have hBB : ∀ i j, cubeDiff (fun y => B i y y * B j y y) h x =
      4 * (B i (h 0) (h 1) * B j (h 2) (h 3) + B i (h 2) (h 3) * B j (h 0) (h 1) +
        B i (h 0) (h 2) * B j (h 1) (h 3) + B i (h 1) (h 3) * B j (h 0) (h 2) +
        B i (h 0) (h 3) * B j (h 1) (h 2) + B i (h 1) (h 2) * B j (h 0) (h 3)) :=
    fun i j => cubeDiff_bilinForm_mul (B i) (B j) (hB i) (hB j) h x
  simp only [cubeDiff_mul_left, cubeDiff_sum, hBB]
  have hprime : ∑ i, ∑ j, c i j * (B i (h 2) (h 3) * B j (h 0) (h 1) +
      B i (h 1) (h 3) * B j (h 0) (h 2) + B i (h 1) (h 2) * B j (h 0) (h 3)) =
      ∑ i, ∑ j, c i j * (B i (h 0) (h 1) * B j (h 2) (h 3) +
        B i (h 0) (h 2) * B j (h 1) (h 3) + B i (h 0) (h 3) * B j (h 1) (h 2)) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hc.apply i j]
    ring
  have h16 : (8 : ZMod 3) + 8 = 1 := by decide
  calc _ = 8 * ∑ i, ∑ j, c i j * (B i (h 0) (h 1) * B j (h 2) (h 3) +
          B i (h 0) (h 2) * B j (h 1) (h 3) + B i (h 0) (h 3) * B j (h 1) (h 2)) +
        8 * ∑ i, ∑ j, c i j * (B i (h 2) (h 3) * B j (h 0) (h 1) +
          B i (h 1) (h 3) * B j (h 0) (h 2) + B i (h 1) (h 2) * B j (h 0) (h 3)) := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        ring
    _ = _ := by
        rw [hprime]
        linear_combination (∑ i, ∑ j, c i j * (B i (h 0) (h 1) * B j (h 2) (h 3) +
          B i (h 0) (h 2) * B j (h 1) (h 3) + B i (h 0) (h 3) * B j (h 1) (h 2))) * h16

theorem partialSum_last {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) :
    Fin.partialSum f (Fin.last n) = ∑ i, f i := by
  rw [Fin.partialSum, Fin.val_last, List.take_of_length_le (List.length_ofFn (f := f)).le,
    Fin.sum_ofFn]

theorem exists_factors_char_three (n R : ℕ) (P : (Fin n → ZMod 3) → UnitAddCircle)
    (T : (Fin 4 → Fin n → ZMod 3) → ZMod 3) (hP : IsNonclassicalPoly 4 P)
    (hT : PartitionRankLE T R) (hPT : ∀ h x, cubeDiff P h x = ZMod.toAddCircle (T h)) :
    ∃ (m : ℕ) (Q : Fin m → (Fin n → ZMod 3) → UnitAddCircle)
      (F : (Fin m → UnitAddCircle) → UnitAddCircle),
      3 * m ≤ 31 * R + 3 ∧ (∀ i, IsNonclassicalPoly 3 (Q i)) ∧ ∀ x, P x = F fun i => Q i x := by
  classical
  obtain ⟨A, a, b, hAne, hTdec⟩ := hT
  obtain ⟨M, rfl, hM⟩ := exists_multilinearMap_of_cubeDiff hPT
  obtain ⟨k, t, ℓ, B, c, hk, ht, hB, hc, -, hdec⟩ :=
    quarticSymmetricDecomposition (ZMod 3) (Fin n → ZMod 3) M R A a b hM hAne hTdec
  have hR : (univ.filter fun j => (A j).card ≠ 2).card +
      (univ.filter fun j => (A j).card = 2).card = R := by
    rw [add_comm]
    have := card_filter_add_card_filter_not (s := univ) (fun j => (A j).card = 2)
    simpa using this
  obtain ⟨π, u, hπk, hπdec⟩ := exists_projection ℓ
  let L : Fin (k + 1) → (Fin n → ZMod 3) →ₗ[ZMod 3] (Fin n → ZMod 3) := fun i =>
    π + Fin.partialSum (fun j => (ℓ j).smulRight (u j)) i
  have hL0 : ∀ x, L 0 x = π x := fun x => by simp [L]
  have hLs : ∀ (j : Fin k) x, L j.succ x = L j.castSucc x + ℓ j x • u j := fun j x => by
    simp [L, Fin.partialSum_succ, add_assoc]
  have hLk : ∀ x, L (Fin.last k) x = x := fun x => by
    simp only [L, LinearMap.add_apply, partialSum_last, LinearMap.sum_apply,
      LinearMap.smulRight_apply]
    exact (hπdec x).symm
  let F₀ : (Fin n → ZMod 3) → ZMod 3 := fun y => 2 * ∑ i, ∑ j, c i j * (B i y y * B j y y)
  let G : (Fin n → ZMod 3) → UnitAddCircle := fun x =>
    P (π x) - ZMod.toAddCircle (F₀ (π x))
  have hG : IsNonclassicalPoly 3 G := by
    intro h x
    have e1 : cubeDiff (fun y => P (π y)) h x = ZMod.toAddCircle (M fun i => π (h i)) :=
      (cubeDiff_comp_hom π.toAddMonoidHom P h x).trans (hPT _ _)
    have e2 : cubeDiff (fun y => ZMod.toAddCircle (F₀ (π y))) h x =
        ZMod.toAddCircle (cubeDiff F₀ (fun i => π (h i)) (π x)) :=
      (cubeDiff_comp_addMonoidHom ZMod.toAddCircle (fun y => F₀ (π y)) h x).trans
        (congrArg ZMod.toAddCircle (cubeDiff_comp_hom π.toAddMonoidHom F₀ h x))
    have e3 : cubeDiff F₀ (fun i => π (h i)) (π x) = M fun i => π (h i) :=
      (cubeDiff_quadratic_product B c hB hc _ _).trans (hdec _ fun j s => hπk s (h j)).symm
    show cubeDiff (fun y => P (π y) - ZMod.toAddCircle (F₀ (π y))) h x = 0
    rw [cubeDiff_sub, e1, e2, e3, sub_self]
  let Q : Unit ⊕ Fin t ⊕ Fin k ⊕ Fin k ⊕ Fin k →
      (Fin n → ZMod 3) → UnitAddCircle :=
    Sum.elim (fun _ => G) (Sum.elim (fun i y => ZMod.toAddCircle (B i (π y) (π y)))
      (Sum.elim (fun j y => ZMod.toAddCircle (ℓ j y)) (Sum.elim
        (fun j y => fwdDiff (u j) P (L j.castSucc y))
        (fun j y => fwdDiff (u j) P (L j.castSucc y + u j)))))
  have hdeg : ∀ i, IsNonclassicalPoly 3 (Q i) := by
    rintro (_ | i | j | j | j)
    · exact hG
    · exact (isNonclassicalPoly_bilinForm ((B i).compl₁₂ π π) ZMod.toAddCircle).mono
        (by norm_num)
    · exact (isNonclassicalPoly_diagonal (MultilinearMap.ofSubsingleton (RingHom.id (ZMod 3))
        (Fin n → ZMod 3) (ZMod 3) (0 : Fin 1) (ℓ j)) ZMod.toAddCircle).mono (by norm_num)
    · exact isNonclassicalPoly_comp_hom (hP.fwdDiff (u j)) (L j.castSucc).toAddMonoidHom
    · exact isNonclassicalPoly_comp_add (hP.fwdDiff (u j)) (L j.castSucc).toAddMonoidHom (u j)
  have h3 : ∀ e : ZMod 3, e = 0 ∨ e = 1 ∨ e = 2 := by decide
  have hfwd : ∀ (v z : Fin n → ZMod 3), P (z + v) = P z + fwdDiff v P z := fun v z => by
    simp [fwdDiff]
  have hdet : ∀ x x', (∀ i, Q i x = Q i x') → P x = P x' := by
    intro x x' hxx
    have hGx : G x = G x' := hxx (Sum.inl ())
    have hBx : ∀ i, B i (π x) (π x) = B i (π x') (π x') := fun i =>
      ZMod.toAddCircle_injective 3 (hxx (Sum.inr (Sum.inl i)))
    have hπx : P (π x) = P (π x') := by
      have e : ∀ y, P (π y) = G y + ZMod.toAddCircle (F₀ (π y)) := fun y =>
        (sub_add_cancel _ _).symm
      rw [e x, e x', hGx]
      simp only [F₀, hBx]
    have hstep : ∀ i : Fin (k + 1), P (L i x) = P (L i x') := by
      intro i
      induction i using Fin.induction with
      | zero =>
        rw [hL0, hL0]
        exact hπx
      | succ j ih =>
        have hl : ℓ j x = ℓ j x' :=
          ZMod.toAddCircle_injective 3 (hxx (Sum.inr (Sum.inr (Sum.inl j))))
        have hd0 : fwdDiff (u j) P (L j.castSucc x) = fwdDiff (u j) P (L j.castSucc x') :=
          hxx (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
        have hd1 : fwdDiff (u j) P (L j.castSucc x + u j) =
            fwdDiff (u j) P (L j.castSucc x' + u j) :=
          hxx (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))
        rw [hLs, hLs, ← hl]
        rcases h3 (ℓ j x) with he | he | he
        · rw [he, zero_smul, add_zero, add_zero]
          exact ih
        · rw [he, one_smul, hfwd, hfwd (u j) (L j.castSucc x'), ih, hd0]
        · rw [he, two_smul, ← add_assoc, ← add_assoc, hfwd (u j) (L j.castSucc x + u j),
            hfwd (u j) (L j.castSucc x' + u j), hfwd (u j) (L j.castSucc x),
            hfwd (u j) (L j.castSucc x'), ih, hd0, hd1]
    have := hstep (Fin.last k)
    rwa [hLk, hLk] at this
  obtain ⟨Q', Fc, hQ', hPF⟩ := exists_function_of_factors Q P hdet
  refine ⟨_, Q', Fc, ?_, fun i => ?_, hPF⟩
  · have hcard : Fintype.card (Unit ⊕ Fin t ⊕ Fin k ⊕ Fin k ⊕ Fin k) =
        1 + (t + (k + (k + k))) := by
      simp [Fintype.card_sum]
    rw [hcard]
    omega
  · obtain ⟨j, hj⟩ := hQ' i
    rw [hj]
    exact hdeg j

end B0066
