module

public import B0139.Minors.DirectSum
public import B0139.Statements.Main
public import Mathlib.LinearAlgebra.Matrix.Transvection

@[expose] public section

namespace B0139

open Finset Matrix B0034.Statements

section Small

variable {K : Type*} [Field K]

theorem minorCount_eq_card_of_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (T : Finset (Finset (Fin n) × Finset (Fin n))) (h : ∀ p, minor A p.1 p.2 ≠ 0 ↔ p ∈ T) :
    minorCount A = T.card := by
  unfold minorCount
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card, Fintype.card_coe]

theorem minor_singleton {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (a b : Fin n) :
    minor A {a} {b} = A a b := by
  rw [B0034.minor_eq_det A (card_singleton a) (card_singleton b), Matrix.det_unique]
  simp [Finset.orderEmbOfFin_singleton]

theorem minor_univ {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : minor A univ univ = A.det := by
  have h : (univ : Finset (Fin n)).card = n := by rw [card_univ, Fintype.card_fin]
  have hid : ⇑((univ : Finset (Fin n)).orderEmbOfFin h) = id :=
    (Finset.orderEmbOfFin_unique h (fun x => mem_univ x) strictMono_id).symm
  rw [B0034.minor_eq_det A h h, hid]
  rfl

theorem minor_empty_left {n : ℕ} (A : Matrix (Fin n) (Fin n) K) {J : Finset (Fin n)}
    (hJ : J.Nonempty) : minor A ∅ J = 0 :=
  B0034.minor_eq_zero_of_card_ne _ (by rw [card_empty]; exact hJ.card_pos.ne')

theorem minor_empty_right {n : ℕ} (A : Matrix (Fin n) (Fin n) K) {I : Finset (Fin n)}
    (hI : I.Nonempty) : minor A I ∅ = 0 :=
  B0034.minor_eq_zero_of_card_ne _ (by rw [card_empty]; exact hI.card_pos.ne)

theorem minor_singleton_univ_two (A : Matrix (Fin 2) (Fin 2) K) (a : Fin 2) :
    minor A {a} univ = 0 :=
  B0034.minor_eq_zero_of_card_ne _ (by rw [card_univ, Fintype.card_fin, card_singleton]; decide)

theorem minor_univ_singleton_two (A : Matrix (Fin 2) (Fin 2) K) (a : Fin 2) :
    minor A univ {a} = 0 :=
  B0034.minor_eq_zero_of_card_ne _ (by rw [card_univ, Fintype.card_fin, card_singleton]; decide)

theorem finset_fin_one (I : Finset (Fin 1)) : I = ∅ ∨ I = {0} := by
  revert I
  decide

theorem finset_fin_two (I : Finset (Fin 2)) : I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = univ := by
  revert I
  decide

theorem minorCount_one_fin_one : minorCount (1 : Matrix (Fin 1) (Fin 1) K) = 2 := by
  rw [minorCount_eq_card_of_iff _ {(∅, ∅), ({0}, {0})}]
  · decide
  · rintro ⟨I, J⟩
    rcases finset_fin_one I with rfl | rfl <;> rcases finset_fin_one J with rfl | rfl <;>
      simp [minor_singleton, B0034.minor_empty, minor_empty_left, minor_empty_right]

theorem minor_one_fin_one_eq_one_or (I J : Finset (Fin 1))
    (h : minor (1 : Matrix (Fin 1) (Fin 1) K) I J ≠ 0) :
    minor (1 : Matrix (Fin 1) (Fin 1) K) I J = 1 ∨
      minor (1 : Matrix (Fin 1) (Fin 1) K) I J = -1 := by
  rcases finset_fin_one I with rfl | rfl <;> rcases finset_fin_one J with rfl | rfl <;>
    simp_all [minor_singleton, B0034.minor_empty, minor_empty_left, minor_empty_right]

theorem one_fin_two_eq_matrixDirectSum :
    (1 : Matrix (Fin 2) (Fin 2) K) =
      matrixDirectSum (1 : Matrix (Fin 1) (Fin 1) K) (1 : Matrix (Fin 1) (Fin 1) K) := by
  unfold matrixDirectSum
  rw [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

theorem minorCount_one_fin_two : minorCount (1 : Matrix (Fin 2) (Fin 2) K) = 4 := by
  rw [one_fin_two_eq_matrixDirectSum, minorCount_matrixDirectSum, minorCount_one_fin_one]

theorem minor_one_fin_two_eq_one_or (I J : Finset (Fin 2))
    (h : minor (1 : Matrix (Fin 2) (Fin 2) K) I J ≠ 0) :
    minor (1 : Matrix (Fin 2) (Fin 2) K) I J = 1 ∨
      minor (1 : Matrix (Fin 2) (Fin 2) K) I J = -1 := by
  rw [one_fin_two_eq_matrixDirectSum] at h ⊢
  exact minor_matrixDirectSum_eq_one_or _ _ minor_one_fin_one_eq_one_or
    minor_one_fin_one_eq_one_or I J h

theorem minorCount_transvection (ε : K) (hε : ε = 1 ∨ ε = -1) :
    minorCount (Matrix.transvection (0 : Fin 2) 1 ε) = 5 := by
  rw [minorCount_eq_card_of_iff _ {(∅, ∅), ({0}, {0}), ({0}, {1}), ({1}, {1}), (univ, univ)}]
  · decide
  · rintro ⟨I, J⟩
    rcases hε with rfl | rfl <;>
    rcases finset_fin_two I with rfl | rfl | rfl | rfl <;>
      rcases finset_fin_two J with rfl | rfl | rfl | rfl <;>
      simp [minor_singleton, minor_univ, B0034.minor_empty, minor_empty_left, minor_empty_right,
        minor_singleton_univ_two, minor_univ_singleton_two, Matrix.det_fin_two,
        Matrix.transvection] <;>
      decide

theorem minor_transvection_eq_one_or (ε : K) (hε : ε = 1 ∨ ε = -1) (I J : Finset (Fin 2))
    (h : minor (Matrix.transvection (0 : Fin 2) 1 ε) I J ≠ 0) :
    minor (Matrix.transvection (0 : Fin 2) 1 ε) I J = 1 ∨
      minor (Matrix.transvection (0 : Fin 2) 1 ε) I J = -1 := by
  rcases hε with rfl | rfl <;>
  rcases finset_fin_two I with rfl | rfl | rfl | rfl <;>
    rcases finset_fin_two J with rfl | rfl | rfl | rfl <;>
    simp_all [minor_singleton, minor_univ, B0034.minor_empty, minor_empty_left, minor_empty_right,
      minor_singleton_univ_two, minor_univ_singleton_two, Matrix.det_fin_two,
      Matrix.transvection]

theorem minorCount_blockDiagonal {d : ℕ} (M : Matrix (Fin d) (Fin d) K) (m : ℕ) :
    ∀ (N : ℕ) (Y : Matrix (Fin N) (Fin N) K) (e : Fin N ≃ Fin m × Fin d),
      (∀ a b, Y a b = if (e a).1 = (e b).1 then M (e a).2 (e b).2 else 0) →
      minorCount Y = minorCount M ^ m ∧
        ((∀ I J, minor M I J ≠ 0 → minor M I J = 1 ∨ minor M I J = -1) →
          ∀ I J, minor Y I J ≠ 0 → minor Y I J = 1 ∨ minor Y I J = -1) := by
  induction m with
  | zero =>
    intro N Y e _
    have hN : N = 0 := by simpa using Fintype.card_congr e
    subst hN
    refine ⟨?_, fun _ I J _ => ?_⟩
    · rw [pow_zero]
      exact le_antisymm (by simpa using B0061.minorCount_le_four_pow Y)
        (B0034.one_le_minorCount Y)
    · left
      rw [Finset.eq_empty_of_isEmpty I, Finset.eq_empty_of_isEmpty J, B0034.minor_empty]
  | succ m ih =>
    intro N Y e hY
    set Y' : Matrix (Fin (m * d)) (Fin (m * d)) K := Matrix.of fun a b =>
      if (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 then
        M (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 else 0 with hY'
    obtain ⟨h1, h2⟩ := ih (m * d) Y' finProdFinEquiv.symm (fun a b => rfl)
    let τ : Fin (m + 1) × Fin d ≃ (Fin m × Fin d) ⊕ Fin d :=
      (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl _)).trans
        ((Equiv.sumProdDistrib _ _ _).trans
          (Equiv.sumCongr (Equiv.refl _) (Equiv.uniqueProd _ _)))
    let σ : Fin N ≃ Fin (m * d + d) :=
      e.trans (τ.trans ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv))
    have key : ∀ p q : Fin (m + 1) × Fin d, (if p.1 = q.1 then M p.2 q.2 else 0) =
        Matrix.fromBlocks Y' 0 0 M (Equiv.sumCongr finProdFinEquiv (Equiv.refl _) (τ p))
          (Equiv.sumCongr finProdFinEquiv (Equiv.refl _) (τ q)) := by
      rintro ⟨p1, p2⟩ ⟨q1, q2⟩
      obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective p1
      obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective q1
      rcases u with y | z <;> rcases v with y' | z' <;>
        simp [τ, hY', Equiv.sumProdDistrib_apply_left, Equiv.sumProdDistrib_apply_right,
          -finProdFinEquiv_symm_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
      exact fun h => absurd (Subsingleton.elim _ _) h
    have hYσ : Y = (matrixDirectSum Y' M).submatrix σ σ := by
      ext a b
      rw [Matrix.submatrix_apply, hY, key]
      simp only [σ, Equiv.trans_apply, matrixDirectSum_apply]
    refine ⟨?_, fun hM I J hIJ => ?_⟩
    · rw [hYσ, minorCount_submatrix_equiv, minorCount_matrixDirectSum, h1, pow_succ]
    · rw [hYσ] at hIJ ⊢
      exact minor_submatrix_equiv_eq_one_or _ σ σ
        (minor_matrixDirectSum_eq_one_or Y' M (h2 hM) hM) I J hIJ

end Small

section Elementary

open B0062.Statements

theorem exists_perm_apply_eq {N : ℕ} {i j x y : Fin N} (hij : i ≠ j) (hxy : x ≠ y) :
    ∃ π : Equiv.Perm (Fin N), π i = x ∧ π j = y := by
  refine ⟨Equiv.swap (Equiv.swap i x j) y * Equiv.swap i x, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne ?_ hxy
    intro h
    have h2 := congrArg (Equiv.swap i x) h
    rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at h2
    exact hij h2
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

theorem neg_monoidAlgebra_single {R G : Type*} [Ring R] [Monoid G] (u : G) (c : R) :
    -MonoidAlgebra.single u c = MonoidAlgebra.single u (-c) :=
  MonoidAlgebra.coeff_injective (by simp [MonoidAlgebra.coeff_single])

theorem blockSubstitution_apply (k : Type*) [Field k] {m : ℕ} (σ : V → Equiv.Perm (Fin m))
    (hσ : σ 1 = 1) (i j : Fin 4) (hij : i ≠ j) (u : V) (ε : ℤ) (a b : Fin 4) (x y : Fin m) :
    B0139.Statements.blockSubstitution k σ
        (1 + Matrix.single i j (MonoidAlgebra.single u ε))
        (finProdFinEquiv (a, x)) (finProdFinEquiv (b, y)) =
      (if a = b then (if y = x then 1 else 0) else 0) +
        (if i = a ∧ j = b then (ε : k) * (if σ u y = x then 1 else 0) else 0) := by
  set F : V → ℤ → k := fun w c => (c : k) * if σ w y = x then 1 else 0 with hF
  have hadd : ∀ r s : MonoidAlgebra ℤ V, (r + s).coeff.sum F = r.coeff.sum F + s.coeff.sum F := by
    intro r s
    rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro w
      simp [hF]
    · intro w c1 c2
      simp only [hF]
      push_cast
      ring
  have h0 : (0 : MonoidAlgebra ℤ V).coeff.sum F = 0 := by simp
  have h1 : (1 : MonoidAlgebra ℤ V).coeff.sum F = if y = x then 1 else 0 := by
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
    · simp [hF, hσ]
    · simp [hF]
  have hs : (MonoidAlgebra.single u ε).coeff.sum F = (ε : k) * if σ u y = x then 1 else 0 := by
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index]
    simp [hF]
  have he : B0139.Statements.blockSubstitution k σ
      (1 + Matrix.single i j (MonoidAlgebra.single u ε))
      (finProdFinEquiv (a, x)) (finProdFinEquiv (b, y)) =
      ((1 + Matrix.single i j (MonoidAlgebra.single u ε)) a b).coeff.sum F := by
    simp [B0139.Statements.blockSubstitution, hF]
  rw [he, Matrix.add_apply, hadd, Matrix.one_apply, Matrix.single_apply]
  by_cases hab : a = b
  · rw [ite_eq_left hab, ite_eq_left hab, h1]
    by_cases h2 : i = a ∧ j = b
    · exact absurd (h2.1.trans (hab.trans h2.2.symm)) hij
    · rw [ite_eq_right h2, ite_eq_right h2, h0]
  · rw [ite_eq_right hab, ite_eq_right hab, h0]
    by_cases h2 : i = a ∧ j = b
    · rw [ite_eq_left h2, ite_eq_left h2, hs]
    · rw [ite_eq_right h2, ite_eq_right h2, h0]

noncomputable def transvectionSum {k : Type*} [Field k] (ε : k) :
    Matrix (Fin (2 + 2)) (Fin (2 + 2)) k :=
  matrixDirectSum (Matrix.transvection (0 : Fin 2) 1 ε) 1

theorem transvectionSum_apply {k : Type*} [Field k] (ε : k) (c c' : Fin (2 + 2)) :
    transvectionSum ε c c' = (if c = c' then 1 else 0) +
      (if c = finSumFinEquiv (Sum.inl 0) ∧ c' = finSumFinEquiv (Sum.inl 1) then ε else 0) := by
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective c
  obtain ⟨s', rfl⟩ := finSumFinEquiv.surjective c'
  rw [transvectionSum, matrixDirectSum_apply]
  rcases s with u | u <;> rcases s' with v | v <;> fin_cases u <;> fin_cases v <;>
    simp [Matrix.transvection]

theorem minorCount_transvectionSum {k : Type*} [Field k] (ε : k) (hε : ε = 1 ∨ ε = -1) :
    minorCount (transvectionSum ε) = 20 := by
  rw [transvectionSum, minorCount_matrixDirectSum, minorCount_transvection ε hε,
    minorCount_one_fin_two]

theorem minor_transvectionSum_eq_one_or {k : Type*} [Field k] (ε : k) (hε : ε = 1 ∨ ε = -1)
    (I J : Finset (Fin (2 + 2))) (h : minor (transvectionSum ε) I J ≠ 0) :
    minor (transvectionSum ε) I J = 1 ∨ minor (transvectionSum ε) I J = -1 :=
  minor_matrixDirectSum_eq_one_or _ _ (minor_transvection_eq_one_or ε hε)
    minor_one_fin_two_eq_one_or I J h

theorem minorCount_blockSubstitution_single (k : Type*) [Field k] {m : ℕ}
    (σ : V → Equiv.Perm (Fin m)) (hσ : σ 1 = 1) (i j : Fin 4) (hij : i ≠ j) (u : V) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) :
    minorCount (B0139.Statements.blockSubstitution k σ
        (1 + Matrix.single i j (MonoidAlgebra.single u ε))) = 20 ^ m ∧
      ∀ I J, minor (B0139.Statements.blockSubstitution k σ
          (1 + Matrix.single i j (MonoidAlgebra.single u ε))) I J ≠ 0 →
        minor (B0139.Statements.blockSubstitution k σ
            (1 + Matrix.single i j (MonoidAlgebra.single u ε))) I J = 1 ∨
          minor (B0139.Statements.blockSubstitution k σ
            (1 + Matrix.single i j (MonoidAlgebra.single u ε))) I J = -1 := by
  classical
  have hεk : (ε : k) = 1 ∨ (ε : k) = -1 := by
    rcases hε with rfl | rfl <;> simp
  have hc : (finSumFinEquiv (Sum.inl 0) : Fin (2 + 2)) ≠ finSumFinEquiv (Sum.inl 1) := by
    simp
  obtain ⟨π, hπi, hπj⟩ := exists_perm_apply_eq (N := 4) hij hc
  let f : Fin 4 → Equiv.Perm (Fin m) := fun a => if a = i then (σ u)⁻¹ else 1
  let e : Fin (4 * m) ≃ Fin m × Fin (2 + 2) :=
    finProdFinEquiv.symm.trans ((Equiv.prodShear π f).trans (Equiv.prodComm _ _))
  have hY : ∀ a b, B0139.Statements.blockSubstitution k σ
      (1 + Matrix.single i j (MonoidAlgebra.single u ε)) a b =
      if (e a).1 = (e b).1 then transvectionSum (ε : k) (e a).2 (e b).2 else 0 := by
    intro a b
    obtain ⟨⟨a1, x⟩, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨b1, y⟩, rfl⟩ := finProdFinEquiv.surjective b
    have hea : e (finProdFinEquiv (a1, x)) = (f a1 x, π a1) := by
      simp [e, Equiv.prodShear]
    have heb : e (finProdFinEquiv (b1, y)) = (f b1 y, π b1) := by
      simp [e, Equiv.prodShear]
    rw [blockSubstitution_apply k σ hσ i j hij u ε a1 b1 x y, hea, heb, transvectionSum_apply,
      ← hπi, ← hπj]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    by_cases hab : a1 = b1
    · subst hab
      have h2 : ¬ (i = a1 ∧ j = a1) := fun h => hij (h.1.trans h.2.symm)
      have h3 : ¬ (a1 = i ∧ a1 = j) := fun h => hij (h.1.symm.trans h.2)
      rw [ite_eq_left rfl, ite_eq_right h2, ite_eq_left rfl, ite_eq_right h3, add_zero, add_zero]
      by_cases hxy : x = y
      · rw [ite_eq_left hxy.symm, ite_eq_left (congrArg (f a1) hxy)]
      · rw [ite_eq_right (Ne.symm hxy), ite_eq_right fun h => hxy ((f a1).injective h)]
    · by_cases h2 : a1 = i ∧ b1 = j
      · obtain ⟨ha, hb⟩ := h2
        have hfi : f a1 = (σ u)⁻¹ := ite_eq_left ha
        have hfj : f b1 = 1 := ite_eq_right (by rw [hb]; exact Ne.symm hij)
        rw [ite_eq_right hab, ite_eq_left (⟨ha.symm, hb.symm⟩ : i = a1 ∧ j = b1), ite_eq_right hab,
          ite_eq_left (⟨ha, hb⟩ : a1 = i ∧ b1 = j),
          zero_add, zero_add, hfi, hfj, Equiv.Perm.one_apply]
        by_cases hxy : σ u y = x
        · have hx : (σ u)⁻¹ x = y := by rw [← hxy, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          rw [ite_eq_left hxy, mul_one, ite_eq_left hx]
        · have hx : ¬ (σ u)⁻¹ x = y := fun h => hxy (by
            rw [← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply])
          rw [ite_eq_right hxy, mul_zero, ite_eq_right hx]
      · have h3 : ¬ (i = a1 ∧ j = b1) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
        rw [ite_eq_right hab, ite_eq_right h3, ite_eq_right hab, ite_eq_right h2, add_zero]
        split_ifs <;> rfl
  have := minorCount_blockDiagonal (transvectionSum (ε : k)) m (4 * m) _ e hY
  refine ⟨by rw [this.1, minorCount_transvectionSum _ hεk], ?_⟩
  exact this.2 (minor_transvectionSum_eq_one_or _ hεk)

theorem elementaryGenerators_minors (k : Type*) [Field k] (m : ℕ) (σ : V → Equiv.Perm (Fin m))
    (hσ : σ 1 = 1) (g : EL 4 (MonoidAlgebra ℤ V))
    (hg : g ∈ B0139.Statements.elementaryGenerators ℤ) :
    minorCount (B0139.Statements.blockSubstitution k σ
        ((g : GL (Fin 4) (MonoidAlgebra ℤ V)) : Matrix (Fin 4) (Fin 4) (MonoidAlgebra ℤ V))) =
        20 ^ m ∧
      ∀ I J, minor (B0139.Statements.blockSubstitution k σ
          ((g : GL (Fin 4) (MonoidAlgebra ℤ V)) :
            Matrix (Fin 4) (Fin 4) (MonoidAlgebra ℤ V))) I J ≠ 0 →
        minor (B0139.Statements.blockSubstitution k σ
            ((g : GL (Fin 4) (MonoidAlgebra ℤ V)) :
              Matrix (Fin 4) (Fin 4) (MonoidAlgebra ℤ V))) I J = 1 ∨
          minor (B0139.Statements.blockSubstitution k σ
            ((g : GL (Fin 4) (MonoidAlgebra ℤ V)) :
              Matrix (Fin 4) (Fin 4) (MonoidAlgebra ℤ V))) I J = -1 := by
  obtain ⟨i, j, r, hij, hr, hgm⟩ := hg
  rw [hgm]
  obtain ⟨u, ε, hε, rfl⟩ : ∃ (u : V) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ r = MonoidAlgebra.single u ε := by
    rcases hr with rfl | rfl | ⟨w, -, rfl | rfl | rfl | rfl⟩
    · exact ⟨1, 1, Or.inl rfl, MonoidAlgebra.one_def⟩
    · exact ⟨1, -1, Or.inr rfl, by rw [MonoidAlgebra.one_def, neg_monoidAlgebra_single]⟩
    · exact ⟨w, 1, Or.inl rfl, by rw [MonoidAlgebra.of_apply]⟩
    · exact ⟨w, -1, Or.inr rfl, by rw [MonoidAlgebra.of_apply, neg_monoidAlgebra_single]⟩
    · exact ⟨w⁻¹, 1, Or.inl rfl, by rw [MonoidAlgebra.of_apply]⟩
    · exact ⟨w⁻¹, -1, Or.inr rfl, by rw [MonoidAlgebra.of_apply, neg_monoidAlgebra_single]⟩
  exact minorCount_blockSubstitution_single k σ hσ i j hij u ε hε

end Elementary

end B0139
