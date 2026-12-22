module

public import B0052.CrossProduct
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace B0052

open Matrix

theorem quadrangle_identity {R : Type*} [CommRing R] (a b c d : Fin 3 → R) :
    (a ⨯₃ b ⨯₃ (c ⨯₃ d)) ⬝ᵥ (a ⨯₃ c ⨯₃ (b ⨯₃ d)) ⨯₃ (a ⨯₃ d ⨯₃ (b ⨯₃ c)) =
      -2 * ((a ⬝ᵥ c ⨯₃ d) * (b ⬝ᵥ c ⨯₃ d) * (a ⬝ᵥ b ⨯₃ d) * (a ⬝ᵥ b ⨯₃ c)) := by
  rw [cross_cross_eq_smul_sub_smul a b, cross_cross_eq_smul_sub_smul a c,
    cross_cross_eq_smul_sub_smul a d]
  have h1 : b ⬝ᵥ c ⨯₃ a = a ⬝ᵥ b ⨯₃ c := (triple_product_permutation a b c).symm
  have h2 : b ⬝ᵥ a ⨯₃ d = -(a ⬝ᵥ b ⨯₃ d) := by
    rw [triple_product_permutation, ← cross_anticomm, dotProduct_neg]
  have h3 : c ⬝ᵥ b ⨯₃ d = -(b ⬝ᵥ c ⨯₃ d) := by
    rw [triple_product_permutation, ← cross_anticomm, dotProduct_neg]
  have h4 : d ⬝ᵥ b ⨯₃ c = b ⬝ᵥ c ⨯₃ d := by
    rw [triple_product_permutation]
  have h5 : a ⬝ᵥ c ⨯₃ a = 0 := dot_cross_self _ _
  have h6 : a ⬝ᵥ a ⨯₃ d = 0 := dot_self_cross _ _
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_dotProduct,
    smul_dotProduct, dotProduct_sub, dotProduct_smul, cross_self, smul_zero, sub_zero,
    smul_eq_mul, h1, h2, h3, h4, h5, h6]
  ring

variable {K : Type*} [Field K]

theorem diagonal_points_not_collinear (h2 : (2 : K) ≠ 0) {a b c d P C D : Fin 3 → K}
    (habc : a ⬝ᵥ b ⨯₃ c ≠ 0) (habd : a ⬝ᵥ b ⨯₃ d ≠ 0) (hacd : a ⬝ᵥ c ⨯₃ d ≠ 0)
    (hbcd : b ⬝ᵥ c ⨯₃ d ≠ 0) (hP : P ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (hPab : P ⬝ᵥ a ⨯₃ b = 0) (hPcd : P ⬝ᵥ c ⨯₃ d = 0) (hCac : C ⬝ᵥ a ⨯₃ c = 0)
    (hCbd : C ⬝ᵥ b ⨯₃ d = 0) (hDad : D ⬝ᵥ a ⨯₃ d = 0) (hDbc : D ⬝ᵥ b ⨯₃ c = 0) :
    P ⬝ᵥ C ⨯₃ D ≠ 0 := by
  have key : ∀ {x y z w Q : Fin 3 → K}, Q ≠ 0 → Q ⬝ᵥ x ⨯₃ y = 0 → Q ⬝ᵥ z ⨯₃ w = 0 →
      ∃ t : K, x ⨯₃ y ⨯₃ (z ⨯₃ w) = t • Q := by
    intro x y z w Q hQ h1 h2
    apply eq_smul_of_cross_eq_zero hQ
    rw [cross_cross_eq_smul_sub_smul', h2, dotProduct_comm, h1, zero_smul, zero_smul, sub_zero]
  obtain ⟨t1, e1⟩ := key hP hPab hPcd
  obtain ⟨t2, e2⟩ := key hC hCac hCbd
  obtain ⟨t3, e3⟩ := key hD hDad hDbc
  intro hcol
  have h := quadrangle_identity a b c d
  rw [e1, e2, e3, cross_smul_left, cross_smul_right, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, hcol, smul_zero, smul_zero, smul_zero] at h
  have hne : (-2 : K) * ((a ⬝ᵥ c ⨯₃ d) * (b ⬝ᵥ c ⨯₃ d) * (a ⬝ᵥ b ⨯₃ d) * (a ⬝ᵥ b ⨯₃ c)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h2) (mul_ne_zero (mul_ne_zero (mul_ne_zero hacd hbcd) habd) habc)
  exact hne h.symm

def IsRichLine (X : Finset (Fin 3 → K)) (P u : Fin 3 → K) : Prop :=
  u ≠ 0 ∧ P ⬝ᵥ u = 0 ∧
    ∃ M ∈ X, ∃ M' ∈ X, M ≠ P ∧ M' ≠ P ∧ M ≠ M' ∧ M ⬝ᵥ u = 0 ∧ M' ⬝ᵥ u = 0

variable {X : Finset (Fin 3 → K)}

theorem ne_of_lines (hind : ∀ N ∈ X, ∀ M ∈ X, N ≠ M → N ⨯₃ M ≠ 0) {P : Fin 3 → K} (hP : P ∈ X)
    ⦃x z y y' : Fin 3 → K⦄ (hx : x ∈ X) (hxP : x ≠ P) (hxy : x ⬝ᵥ y = 0) (hzy' : z ⬝ᵥ y' = 0)
    (hPy : P ⬝ᵥ y = 0) (hPy' : P ⬝ᵥ y' = 0) (hyy' : y ⨯₃ y' ≠ 0) : x ≠ z := by
  rintro rfl
  exact hyy' (cross_eq_zero_of_common hxy hPy hzy' hPy' (hind _ hx _ hP hxP))

theorem subset_of_three_rich_lines (hcard : X.card ≤ 7)
    (hind : ∀ N ∈ X, ∀ M ∈ X, N ≠ M → N ⨯₃ M ≠ 0)
    {P u v w a1 a2 b1 b2 c1 c2 : Fin 3 → K} (hP : P ∈ X) (ha1 : a1 ∈ X) (ha2 : a2 ∈ X)
    (hb1 : b1 ∈ X) (hb2 : b2 ∈ X) (hc1 : c1 ∈ X) (hc2 : c2 ∈ X)
    (hPu : P ⬝ᵥ u = 0) (hPv : P ⬝ᵥ v = 0) (hPw : P ⬝ᵥ w = 0)
    (ha1u : a1 ⬝ᵥ u = 0) (ha2u : a2 ⬝ᵥ u = 0) (hb1v : b1 ⬝ᵥ v = 0) (hb2v : b2 ⬝ᵥ v = 0)
    (hc1w : c1 ⬝ᵥ w = 0) (hc2w : c2 ⬝ᵥ w = 0) (ha1P : a1 ≠ P) (ha2P : a2 ≠ P)
    (hb1P : b1 ≠ P) (hb2P : b2 ≠ P) (hc1P : c1 ≠ P) (hc2P : c2 ≠ P)
    (ha : a1 ≠ a2) (hb : b1 ≠ b2) (hc : c1 ≠ c2)
    (huv : u ⨯₃ v ≠ 0) (huw : u ⨯₃ w ≠ 0) (hvw : v ⨯₃ w ≠ 0) :
    (X : Set (Fin 3 → K)) ⊆ {P, a1, a2, b1, b2, c1, c2} := by
  classical
  have sep := ne_of_lines hind hP
  have d11 : a1 ≠ b1 := sep ha1 ha1P ha1u hb1v hPu hPv huv
  have d12 : a1 ≠ b2 := sep ha1 ha1P ha1u hb2v hPu hPv huv
  have d21 : a2 ≠ b1 := sep ha2 ha2P ha2u hb1v hPu hPv huv
  have d22 : a2 ≠ b2 := sep ha2 ha2P ha2u hb2v hPu hPv huv
  have e11 : a1 ≠ c1 := sep ha1 ha1P ha1u hc1w hPu hPw huw
  have e12 : a1 ≠ c2 := sep ha1 ha1P ha1u hc2w hPu hPw huw
  have e21 : a2 ≠ c1 := sep ha2 ha2P ha2u hc1w hPu hPw huw
  have e22 : a2 ≠ c2 := sep ha2 ha2P ha2u hc2w hPu hPw huw
  have f11 : b1 ≠ c1 := sep hb1 hb1P hb1v hc1w hPv hPw hvw
  have f12 : b1 ≠ c2 := sep hb1 hb1P hb1v hc2w hPv hPw hvw
  have f21 : b2 ≠ c1 := sep hb2 hb2P hb2v hc1w hPv hPw hvw
  have f22 : b2 ≠ c2 := sep hb2 hb2P hb2v hc2w hPv hPw hvw
  have h7 : ({P, a1, a2, b1, b2, c1, c2} : Finset (Fin 3 → K)).card = 7 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair_eq_two_iff.mpr hc]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨f21, f22⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hb, f11, f12⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨d21, d22, e21, e22⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ha, d11, d12, e11, e12⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨ha1P.symm, ha2P.symm, hb1P.symm, hb2P.symm, hc1P.symm, hc2P.symm⟩
  have hs : ({P, a1, a2, b1, b2, c1, c2} : Finset (Fin 3 → K)) = X := by
    apply Finset.eq_of_subset_of_card_le
    · intro M hM
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [h7]
      exact hcard
  intro M hM
  rw [← hs] at hM
  simpa only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] using hM

theorem exists_collinear_of_rich_lines (hcard : X.card ≤ 7)
    (hind : ∀ N ∈ X, ∀ M ∈ X, N ≠ M → N ⨯₃ M ≠ 0) {P u v w : Fin 3 → K} (hP : P ∈ X)
    (hu : IsRichLine X P u) (hv : IsRichLine X P v) (hw : IsRichLine X P w)
    (huv : u ⨯₃ v ≠ 0) (huw : u ⨯₃ w ≠ 0) (hvw : v ⨯₃ w ≠ 0) :
    ∀ M ∈ X, M ≠ P → ∃ M' ∈ X, M' ≠ P ∧ M' ≠ M ∧
      ∃ z : Fin 3 → K, z ≠ 0 ∧ P ⬝ᵥ z = 0 ∧ M ⬝ᵥ z = 0 ∧ M' ⬝ᵥ z = 0 := by
  obtain ⟨hu0, hPu, a1, ha1, a2, ha2, ha1P, ha2P, ha, ha1u, ha2u⟩ := hu
  obtain ⟨hv0, hPv, b1, hb1, b2, hb2, hb1P, hb2P, hb, hb1v, hb2v⟩ := hv
  obtain ⟨hw0, hPw, c1, hc1, c2, hc2, hc1P, hc2P, hc, hc1w, hc2w⟩ := hw
  have cov := subset_of_three_rich_lines hcard hind hP ha1 ha2 hb1 hb2 hc1 hc2 hPu hPv hPw ha1u
    ha2u hb1v hb2v hc1w hc2w ha1P ha2P hb1P hb2P hc1P hc2P ha hb hc huv huw hvw
  intro M hM hMP
  have hMcov := cov hM
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hMcov
  rcases hMcov with h | h | h | h | h | h | h <;> rw [h] at hMP ⊢
  · exact absurd rfl hMP
  · exact ⟨a2, ha2, ha2P, ha.symm, u, hu0, hPu, ha1u, ha2u⟩
  · exact ⟨a1, ha1, ha1P, ha, u, hu0, hPu, ha2u, ha1u⟩
  · exact ⟨b2, hb2, hb2P, hb.symm, v, hv0, hPv, hb1v, hb2v⟩
  · exact ⟨b1, hb1, hb1P, hb, v, hv0, hPv, hb2v, hb1v⟩
  · exact ⟨c2, hc2, hc2P, hc.symm, w, hw0, hPw, hc1w, hc2w⟩
  · exact ⟨c1, hc1, hc1P, hc, w, hw0, hPw, hc2w, hc1w⟩

theorem diagonal_of_rich_lines (hind : ∀ N ∈ X, ∀ M ∈ X, N ≠ M → N ⨯₃ M ≠ 0)
    {P x x' y y' C1 C2 uA uB : Fin 3 → K}
    (hcov : (X : Set (Fin 3 → K)) ⊆ {P, x, x', y, y', C1, C2})
    (hpart : ∀ M ∈ X, M ≠ x → ∃ M' ∈ X, M' ≠ x ∧ M' ≠ M ∧
      ∃ z : Fin 3 → K, z ≠ 0 ∧ x ⬝ᵥ z = 0 ∧ M ⬝ᵥ z = 0 ∧ M' ⬝ᵥ z = 0)
    (hP : P ∈ X) (hx : x ∈ X) (hx' : x' ∈ X) (hy : y ∈ X) (hy' : y' ∈ X)
    (hxP : x ≠ P) (hyP : y ≠ P) (hxx' : x ≠ x') (hyy' : y ≠ y') (hyx : y ≠ x)
    (hPA : P ⬝ᵥ uA = 0) (hxA : x ⬝ᵥ uA = 0) (hx'A : x' ⬝ᵥ uA = 0)
    (hPB : P ⬝ᵥ uB = 0) (hyB : y ⬝ᵥ uB = 0) (hy'B : y' ⬝ᵥ uB = 0) (hAB : uA ⨯₃ uB ≠ 0) :
    ∃ C, (C = C1 ∨ C = C2) ∧
      ∃ z : Fin 3 → K, z ≠ 0 ∧ x ⬝ᵥ z = 0 ∧ y ⬝ᵥ z = 0 ∧ C ⬝ᵥ z = 0 := by
  obtain ⟨M', hM', hM'x, hM'y, z, hz, hxz, hyz, hM'z⟩ := hpart y hy hyx
  have hM'cov := hcov hM'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM'cov
  rcases hM'cov with h | h | h | h | h | h | h
  · rw [h] at hM'z
    exact absurd (cross_eq_zero_of_cross hz
      (cross_eq_zero_of_common hxz hM'z hxA hPA (hind x hx P hP hxP))
      (cross_eq_zero_of_common hyz hM'z hyB hPB (hind y hy P hP hyP))) hAB
  · exact absurd h hM'x
  · rw [h] at hM'z
    have hzA := cross_eq_zero_of_common hxz hM'z hxA hx'A (hind x hx x' hx' hxx')
    have hyA := dotProduct_eq_zero_of_cross hz hzA hyz
    exact absurd (cross_eq_zero_of_common hyA hPA hyB hPB (hind y hy P hP hyP)) hAB
  · exact absurd h hM'y
  · rw [h] at hM'z
    have hzB := cross_eq_zero_of_common hyz hM'z hyB hy'B (hind y hy y' hy' hyy')
    have hxB := dotProduct_eq_zero_of_cross hz hzB hxz
    exact absurd (cross_eq_zero_of_common hxA hPA hxB hPB (hind x hx P hP hxP)) hAB
  · exact ⟨M', Or.inl h, z, hz, hxz, hyz, hM'z⟩
  · exact ⟨M', Or.inr h, z, hz, hxz, hyz, hM'z⟩

theorem exists_point_on_at_most_two_rich_lines (h2 : (2 : K) ≠ 0) (hne : X.Nonempty)
    (hcard : X.card ≤ 7) (h0 : ∀ N ∈ X, N ≠ 0) (hind : ∀ N ∈ X, ∀ M ∈ X, N ≠ M → N ⨯₃ M ≠ 0) :
    ∃ P ∈ X, ∀ u v w : Fin 3 → K, IsRichLine X P u → IsRichLine X P v → IsRichLine X P w →
      u ⨯₃ v ≠ 0 → u ⨯₃ w ≠ 0 → v ⨯₃ w = 0 := by
  by_contra hall
  push Not at hall
  have hpart : ∀ P ∈ X, ∀ M ∈ X, M ≠ P → ∃ M' ∈ X, M' ≠ P ∧ M' ≠ M ∧
      ∃ z : Fin 3 → K, z ≠ 0 ∧ P ⬝ᵥ z = 0 ∧ M ⬝ᵥ z = 0 ∧ M' ⬝ᵥ z = 0 := by
    intro P hP
    obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := hall P hP
    exact exists_collinear_of_rich_lines hcard hind hP hu hv hw huv huw hvw
  obtain ⟨P, hP⟩ := hne
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := hall P hP
  obtain ⟨hu0, hPu, a1, ha1, a2, ha2, ha1P, ha2P, ha, ha1u, ha2u⟩ := hu
  obtain ⟨hv0, hPv, b1, hb1, b2, hb2, hb1P, hb2P, hb, hb1v, hb2v⟩ := hv
  obtain ⟨hw0, hPw, c1, hc1, c2, hc2, hc1P, hc2P, hc, hc1w, hc2w⟩ := hw
  have cov := subset_of_three_rich_lines hcard hind hP ha1 ha2 hb1 hb2 hc1 hc2 hPu hPv hPw ha1u
    ha2u hb1v hb2v hc1w hc2w ha1P ha2P hb1P hb2P hc1P hc2P ha hb hc huv huw hvw
  have sep := ne_of_lines hind hP
  have hCX : ∀ {D : Fin 3 → K}, (D = c1 ∨ D = c2) → D ∈ X := by
    rintro D (h | h) <;> rw [h] <;> assumption
  have hCw : ∀ {D : Fin 3 → K}, (D = c1 ∨ D = c2) → D ⬝ᵥ w = 0 := by
    rintro D (h | h) <;> rw [h] <;> assumption
  obtain ⟨C, hC, z1, hz1, ha1z1, hb1z1, hCz1⟩ := diagonal_of_rich_lines hind cov
    (hpart a1 ha1) hP ha1 ha2 hb1 hb2 ha1P hb1P ha hb (sep ha1 ha1P ha1u hb1v hPu hPv huv).symm
    hPu ha1u ha2u hPv hb1v hb2v huv
  obtain ⟨C', hC', z2, hz2, ha2z2, hb2z2, hC'z2⟩ := diagonal_of_rich_lines hind
    (by rw [Set.insert_comm a2 a1, Set.insert_comm b2 b1]; exact cov)
    (hpart a2 ha2) hP ha2 ha1 hb2 hb1 ha2P hb2P ha.symm hb.symm
    (sep ha2 ha2P ha2u hb2v hPu hPv huv).symm hPu ha2u ha1u hPv hb2v hb1v huv
  obtain ⟨C'', hC'', z3, hz3, ha1z3, hb2z3, hC''z3⟩ := diagonal_of_rich_lines hind
    (by rw [Set.insert_comm b2 b1]; exact cov)
    (hpart a1 ha1) hP ha1 ha2 hb2 hb1 ha1P hb2P ha hb.symm
    (sep ha1 ha1P ha1u hb2v hPu hPv huv).symm hPu ha1u ha2u hPv hb2v hb1v huv
  obtain ⟨C''', hC''', z4, hz4, ha2z4, hb1z4, hC'''z4⟩ := diagonal_of_rich_lines hind
    (by rw [Set.insert_comm a2 a1]; exact cov)
    (hpart a2 ha2) hP ha2 ha1 hb1 hb2 ha2P hb1P ha.symm hb
    (sep ha2 ha2P ha2u hb1v hPu hPv huv).symm hPu ha2u ha1u hPv hb1v hb2v huv
  have n1 : C ≠ C'' := by
    intro h
    rw [← h] at hC''z3
    have hz31 := cross_eq_zero_of_common ha1z3 hC''z3 ha1z1 hCz1
      (hind a1 ha1 C (hCX hC) (sep ha1 ha1P ha1u (hCw hC) hPu hPw huw))
    have hb2z1 := dotProduct_eq_zero_of_cross hz3 hz31 hb2z3
    have hz1v := cross_eq_zero_of_common hb1z1 hb2z1 hb1v hb2v (hind b1 hb1 b2 hb2 hb)
    exact sep ha1 ha1P ha1u (dotProduct_eq_zero_of_cross hz1 hz1v ha1z1) hPu hPv huv rfl
  have n2 : C ≠ C''' := by
    intro h
    rw [← h] at hC'''z4
    have hz41 := cross_eq_zero_of_common hb1z4 hC'''z4 hb1z1 hCz1
      (hind b1 hb1 C (hCX hC) (sep hb1 hb1P hb1v (hCw hC) hPv hPw hvw))
    have ha2z1 := dotProduct_eq_zero_of_cross hz4 hz41 ha2z4
    have hz1u := cross_eq_zero_of_common ha1z1 ha2z1 ha1u ha2u (hind a1 ha1 a2 ha2 ha)
    exact sep hb1 hb1P (dotProduct_eq_zero_of_cross hz1 hz1u hb1z1) hb1v hPu hPv huv rfl
  have n3 : C' ≠ C''' := by
    intro h
    rw [← h] at hC'''z4
    have hz42 := cross_eq_zero_of_common ha2z4 hC'''z4 ha2z2 hC'z2
      (hind a2 ha2 C' (hCX hC') (sep ha2 ha2P ha2u (hCw hC') hPu hPw huw))
    have hb1z2 := dotProduct_eq_zero_of_cross hz4 hz42 hb1z4
    have hz2v := cross_eq_zero_of_common hb1z2 hb2z2 hb1v hb2v (hind b1 hb1 b2 hb2 hb)
    exact sep ha2 ha2P ha2u (dotProduct_eq_zero_of_cross hz2 hz2v ha2z2) hPu hPv huv rfl
  have eq_of_two_values : ∀ {x y z : Fin 3 → K}, (x = c1 ∨ x = c2) → (y = c1 ∨ y = c2) →
      (z = c1 ∨ z = c2) → x ≠ y → z ≠ y → z = x := by
    rintro x y z (hx | hx) (hy | hy) (hz | hz) h1 h2 <;> rw [hx, hy, hz] at * <;>
      first | exact (h1 rfl).elim | exact (h2 rfl).elim
  have e1 : C''' = C'' := eq_of_two_values hC'' hC hC''' n1.symm n2.symm
  have e2 : C' = C := eq_of_two_values hC hC''' hC' n2 n3
  rw [e2] at hC'z2
  rw [e1] at hC'''z4
  have habc : a1 ⬝ᵥ a2 ⨯₃ b1 ≠ 0 := by
    intro h
    rw [triple_product_permutation, triple_product_permutation] at h
    exact sep hb1 hb1P (dotProduct_eq_zero_of_triple (hind a1 ha1 a2 ha2 ha) ha1u ha2u h) hb1v
      hPu hPv huv rfl
  have habd : a1 ⬝ᵥ a2 ⨯₃ b2 ≠ 0 := by
    intro h
    rw [triple_product_permutation, triple_product_permutation] at h
    exact sep hb2 hb2P (dotProduct_eq_zero_of_triple (hind a1 ha1 a2 ha2 ha) ha1u ha2u h) hb2v
      hPu hPv huv rfl
  have hacd : a1 ⬝ᵥ b1 ⨯₃ b2 ≠ 0 := fun h => sep ha1 ha1P ha1u
    (dotProduct_eq_zero_of_triple (hind b1 hb1 b2 hb2 hb) hb1v hb2v h) hPu hPv huv rfl
  have hbcd : a2 ⬝ᵥ b1 ⨯₃ b2 ≠ 0 := fun h => sep ha2 ha2P ha2u
    (dotProduct_eq_zero_of_triple (hind b1 hb1 b2 hb2 hb) hb1v hb2v h) hPu hPv huv rfl
  exact diagonal_points_not_collinear h2 habc habd hacd hbcd (h0 P hP) (h0 C (hCX hC))
    (h0 C'' (hCX hC'')) (triple_eq_zero_of_orthogonal hu0 hPu ha1u ha2u)
    (triple_eq_zero_of_orthogonal hv0 hPv hb1v hb2v)
    (triple_eq_zero_of_orthogonal hz1 hCz1 ha1z1 hb1z1)
    (triple_eq_zero_of_orthogonal hz2 hC'z2 ha2z2 hb2z2)
    (triple_eq_zero_of_orthogonal hz3 hC''z3 ha1z3 hb2z3)
    (triple_eq_zero_of_orthogonal hz4 hC'''z4 ha2z4 hb1z4)
    (triple_eq_zero_of_orthogonal hw0 hPw (hCw hC) (hCw hC''))

end B0052
