module

public import B0160.Main
public import B0074.NearAdditive.Main
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

@[expose] public section

namespace B0160

open Module B0074 B0074.Statements

universe u v w w'

theorem rank_le_rank_map {k K : Type*} [Field k] [Field K] {α β : Type*} [Fintype α]
    [Fintype β] (φ : k →+* K) (P : Matrix α β k) : P.rank ≤ (P.map φ).rank := by
  obtain ⟨S, T, hST⟩ := exists_mul_mul_eq_one P
  have h : S.map φ * P.map φ * T.map φ = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hST, Matrix.map_one φ φ.map_zero φ.map_one]
  calc P.rank = (1 : Matrix (Fin P.rank) (Fin P.rank) K).rank := by
        rw [Matrix.rank_one, Fintype.card_fin]
    _ = (S.map φ * P.map φ * T.map φ).rank := by rw [h]
    _ ≤ (S.map φ * P.map φ).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (P.map φ).rank := Matrix.rank_mul_le_right _ _

theorem rank_le_of_defect_le {k : Type*} [Field k] {G : Type*} [Group G] [Fintype G]
    (hG : (Fintype.card G : k) ≠ 0) {a b : ℕ} (B : G → Matrix (Fin a) (Fin b) k) (r : ℝ)
    (hB1 : B 1 = 0) (hB : ∀ g h, ((B (g * h) - B g - B h).rank : ℝ) ≤ r) (h : G) :
    ((B h).rank : ℝ) ≤ 36 * r := by
  have hm : 0 < orderOf h := orderOf_pos h
  have : NeZero (orderOf h) := ⟨hm.ne'⟩
  have hmk : ((orderOf h : ℕ) : k) ≠ 0 := by
    obtain ⟨t, ht⟩ := orderOf_dvd_card (x := h)
    rw [ht, Nat.cast_mul] at hG
    exact left_ne_zero_of_mul hG
  have : NeZero ((orderOf h : ℕ) : k) := ⟨hmk⟩
  have hζ := IsCyclotomicExtension.zeta_spec (orderOf h) k (CyclotomicField (orderOf h) k)
  set ζ := IsCyclotomicExtension.zeta (orderOf h) k (CyclotomicField (orderOf h) k)
  set φ := algebraMap k (CyclotomicField (orderOf h) k)
  have hr0 : 0 ≤ r := (Nat.cast_nonneg _).trans (hB 1 1)
  let Fm : ZMod (orderOf h) → Matrix (Fin a) (Fin b) (CyclotomicField (orderOf h) k) :=
    fun j => (B (h ^ j.val)).map φ
  have hF : ∀ i j, (Fm (i + j) - Fm i - Fm j).rank ≤ ⌊r⌋₊ := by
    intro i j
    have e : Fm (i + j) - Fm i - Fm j =
        (B (h ^ i.val * h ^ j.val) - B (h ^ i.val) - B (h ^ j.val)).map φ := by
      ext i j
      simp [Fm, pow_val_add (pow_orderOf_eq_one h)]
    rw [e]
    exact Nat.le_floor ((Nat.cast_le.2 (rank_map_le φ _)).trans (hB _ _))
  let bv : Fin (6 + 6) → ℤ := fun v => if v = 0 then 1 else 0
  obtain ⟨D, _, _, _, X, hX⟩ := exists_prism_permutation_solution (m := orderOf h)
    ⟨k33Tail, k33Head, k33_isSimple, k33_triangleFree, k33_three_le_degree⟩ (fun _ => false) bv
  rw [prismIncidence_false] at hX
  have hU := hX.centralizer_shift.map
    (monomialHom (K := CyclotomicField (orderOf h) k) hζ.pow_eq_one).toHomUnits
  have hl := prism_loopless (t := k33Tail) (h := k33Head) k33_isSimple.1
  have key := rank_sum_le_of_solution hζ Fm hF (prismTail k33Tail) (prismHead k33Head) hl
    k33_prism_head_surjective _ (fun v => (bv v : ZMod (orderOf h))) hU.pow_x
    (fun v j l hj hl' => hU.comm v j l (incidence_ne_zero hl hj) (incidence_ne_zero hl hl'))
    (fun v => by
      rw [hU.row v, ← map_zpow, MonoidHom.coe_toHomUnits, monomialHom_apply, Subgroup.coe_zpow]
      change monomialMatrix ζ (shift D (orderOf h) ^ bv v) = _
      rw [shift_zpow, monomialMatrix_shiftHom, toAdd_ofAdd])
  rw [k33_prism_sum_degree] at key
  have hsum : ∑ v, Fm (bv v : ZMod (orderOf h)) = (B h).map φ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    have e : ∀ v ∈ Finset.univ.erase (0 : Fin (6 + 6)), Fm (bv v : ZMod (orderOf h)) = 0 :=
      fun v hv => by simp [bv, Fm, Finset.ne_of_mem_erase hv, hB1]
    rw [Finset.sum_congr rfl e, Finset.sum_const_zero, add_zero]
    simp [bv, Fm, pow_val_one (pow_orderOf_eq_one h)]
  rw [hsum] at key
  calc ((B h).rank : ℝ) ≤ ((B h).map φ).rank := Nat.cast_le.2 (rank_le_rank_map φ _)
    _ ≤ ((⌊r⌋₊ * 36 : ℕ) : ℝ) := Nat.cast_le.2 key
    _ ≤ 36 * r := by
        push_cast
        linarith [Nat.floor_le hr0]

theorem finrank_range_eq_rank_toMatrix {k : Type*} [Field k] {V W : Type*} [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (f : V →ₗ[k] W) :
    finrank k (LinearMap.range f) =
      (LinearMap.toMatrix (Module.finBasis k V) (Module.finBasis k W) f).rank := by
  rw [Matrix.rank_eq_finrank_range_toLin _ (Module.finBasis k W) (Module.finBasis k V),
    Matrix.toLin_toMatrix]

theorem average_rank_finite_groups : Statements.AverageRankFiniteGroups.{u, v, w, w'} := by
  intro G _ _ k _ hG V _ _ _ W _ _ _ F
  let F' : G → Matrix (Fin (finrank k W)) (Fin (finrank k V)) k := fun z =>
    LinearMap.toMatrix (Module.finBasis k V) (Module.finBasis k W) (F z)
  have key := card_mul_sum_le_of_uniform
    (fun M : Matrix (Fin (finrank k W)) (Fin (finrank k V)) k => (M.rank : ℝ))
    (fun x y => by exact_mod_cast B0074.rank_add_le x y) (fun x => by simp only [B0074.rank_neg])
    36 F'
    fun B r hB1 hB h => rank_le_of_defect_le hG B r hB1 hB h
  have e1 : ∀ x, finrank k (LinearMap.range (F x)) = (F' x).rank := fun x =>
    finrank_range_eq_rank_toMatrix _
  have e2 : ∀ x y, finrank k (LinearMap.range (F (x * y) - F x - F y)) =
      (F' (x * y) - F' x - F' y).rank := fun x y => by
    rw [finrank_range_eq_rank_toMatrix]
    simp only [F', map_sub]
  simp only [e1, e2]
  have h : (Fintype.card G : ℝ) * ∑ x, ((F' x).rank : ℝ) ≤
      219 * ∑ x, ∑ y, ((F' (x * y) - F' x - F' y).rank : ℝ) :=
    key.trans (le_of_eq (by norm_num))
  exact_mod_cast h

end B0160
