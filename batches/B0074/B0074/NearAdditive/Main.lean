module

public import B0074.NearAdditive.Periodic
public import B0074.NearAdditive.Reduction
public import B0074.Rank.SolutionBound
public import B0074.Solutions
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

@[expose] public section

namespace B0074

open Statements

universe u v w

def k33Tail : Fin 9 → Fin 6 := ![0, 1, 2, 4, 5, 3, 0, 1, 2]

def k33Head : Fin 9 → Fin 6 := ![3, 4, 5, 0, 1, 2, 5, 3, 4]

theorem k33_isSimple : IsSimple k33Tail k33Head := by
  unfold IsSimple
  decide

theorem k33_triangleFree : TriangleFree k33Tail k33Head := by
  unfold TriangleFree Adjacent
  decide

theorem k33_three_le_degree : ∀ v, 3 ≤ degree k33Tail k33Head v := by
  decide

theorem k33_prism_head_surjective : ∀ v, ∃ g, prismHead k33Head g = v := by
  decide

theorem k33_prism_sum_degree :
    ∑ v, (degree (prismTail k33Tail) (prismHead k33Head) v - 1) = 36 := by
  decide

theorem dim_le_of_periodic_model {k : Type u} [Field k] (r : ℕ) {N n : ℕ} (hN2 : 2 ≤ N)
    (hNk : (N : k) ≠ 0) (g : ℕ → Matrix (Fin n) (Fin n) k) (hg1 : g 1 = 0) (hgN : IsUnit (g N))
    (hg : ∀ a b, a ≤ N → b ≤ N → (g (a + b) - g a - g b).rank ≤ r) : n ≤ 73 * r := by
  have : NeZero (N : k) := ⟨hNk⟩
  have : NeZero N := ⟨by omega⟩
  have hζ := IsCyclotomicExtension.zeta_spec N k (CyclotomicField N k)
  set ζ := IsCyclotomicExtension.zeta N k (CyclotomicField N k)
  set φ := algebraMap k (CyclotomicField N k)
  set F := periodicExtension φ g N
  have hF : ∀ a c, (F (a + c) - F a - F c).rank ≤ 2 * r :=
    rank_periodicExtension_defect_le hNk φ g hg
  let b : Fin (6 + 6) → ℤ := fun v => if v = 0 then 1 else 0
  obtain ⟨D, _, _, _, X, hX⟩ := exists_prism_permutation_solution (m := N)
    ⟨k33Tail, k33Head, k33_isSimple, k33_triangleFree, k33_three_le_degree⟩ (fun _ => false) b
  rw [prismIncidence_false] at hX
  have hU := hX.centralizer_shift.map
    (monomialHom (K := CyclotomicField N k) hζ.pow_eq_one).toHomUnits
  have hl := prism_loopless (t := k33Tail) (h := k33Head) k33_isSimple.1
  have key := rank_sum_le_of_solution hζ F hF (prismTail k33Tail) (prismHead k33Head) hl
    k33_prism_head_surjective _ (fun v => (b v : ZMod N)) hU.pow_x
    (fun v j l hj hl' => hU.comm v j l (incidence_ne_zero hl hj) (incidence_ne_zero hl hl'))
    (fun v => by
      rw [hU.row v, ← map_zpow, MonoidHom.coe_toHomUnits, monomialHom_apply, Subgroup.coe_zpow]
      change monomialMatrix ζ (shift D N ^ b v) = _
      rw [shift_zpow, monomialMatrix_shiftHom, toAdd_ofAdd])
  rw [k33_prism_sum_degree] at key
  have hsum : ∑ v, F (b v : ZMod N) = F 1 + (11 : CyclotomicField N k) • F 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    have e : ∀ v ∈ Finset.univ.erase (0 : Fin (6 + 6)), F (b v : ZMod N) = F 0 := fun v hv => by
      simp [b, Finset.ne_of_mem_erase hv]
    rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul (CyclotomicField N k)]
    simp [b]
  have h1 : (F 1).rank = n := rank_periodicExtension_one hN2 hNk φ g hg1 hgN
  have h0 : (F 0).rank ≤ r := rank_periodicExtension_zero_le φ g hg
  have h2 : F 1 = ∑ v, F (b v : ZMod N) - (11 : CyclotomicField N k) • F 0 := by
    rw [hsum, add_sub_cancel_right]
  have h3 := (rank_sub_le (∑ v, F (b v : ZMod N)) ((11 : CyclotomicField N k) • F 0)).trans
    (add_le_add key ((rank_smul_le (11 : CyclotomicField N k) (F 0)).trans h0))
  rw [← h2, h1] at h3
  omega

theorem rank_natCast_le_74_mul {k : Type u} [Field k] {L : Type v} [AddCommGroup L] [Module k L]
    {M : Type w} [AddCommGroup M] [Module k M] {r : ℕ} {h : ℤ → L →ₗ[k] M} (h1 : h 1 = 0)
    (hd : ∀ a b, (h (a + b) - h a - h b).rank ≤ r) (N : ℕ) :
    (h N).rank ≤ ((74 * r : ℕ) : Cardinal) := by
  have h73 : ∀ N : ℕ, 2 ≤ N → (N : k) ≠ 0 → (h N).rank ≤ ((73 * r : ℕ) : Cardinal) := by
    intro N hN2 hNk
    have hfin : (h N).rank < Cardinal.aleph0 :=
      (rank_natCast_le h1 hd N).trans_lt Cardinal.natCast_lt_aleph0
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
    obtain ⟨g, g1, gN, gd⟩ := exists_matrix_model h h1 hd N hn
    rw [hn]
    exact_mod_cast dim_le_of_periodic_model r hN2 hNk g g1 gN gd
  rcases Nat.lt_or_ge N 2 with hN | hN
  · interval_cases N
    · simpa using (rank_at_zero_le hd).trans (by exact_mod_cast (by omega : r ≤ 74 * r))
    · simp [h1]
  · by_cases hNk : (N : k) = 0
    · have hN1 : ((N + 1 : ℕ) : k) ≠ 0 := by
        rw [Nat.cast_add_one, hNk, zero_add]
        exact one_ne_zero
      have h74 := h73 (N + 1) (by omega) hN1
      rw [Nat.cast_add_one] at h74
      calc (h N).rank ≤ (h ((N : ℤ) + 1)).rank + r := rank_le_rank_succ_add h1 hd N
        _ ≤ ((73 * r : ℕ) : Cardinal) + r := add_le_add h74 le_rfl
        _ = ((74 * r : ℕ) : Cardinal) := by
          push_cast
          ring
    · exact (h73 N hN hNk).trans (by exact_mod_cast (by omega : 73 * r ≤ 74 * r))

theorem near_additive_integers : NearAdditiveIntegers.{u, v, w} := by
  intro k _ L _ _ M _ _ r f hf j
  let h : ℤ → L →ₗ[k] M := fun a => f a - a • f 1
  have h1 : h 1 = 0 := by simp [h]
  have hd : ∀ a b, (h (a + b) - h a - h b).rank ≤ r := fun a b => by
    show ((f (a + b) - (a + b) • f 1) - (f a - a • f 1) - (f b - b • f 1)).rank ≤ r
    rw [defect_sub_smul_eq]
    exact hf a b
  obtain ⟨N, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · exact (rank_natCast_le_74_mul h1 hd N).trans (by exact_mod_cast (by omega : 74 * r ≤ 76 * r))
  · calc (f (-(N : ℤ)) - (-(N : ℤ)) • f 1).rank = (h (-(N : ℤ))).rank := rfl
      _ ≤ (h (-(-(N : ℤ)))).rank + ((2 * r : ℕ) : Cardinal) := rank_le_rank_neg_add hd _
      _ = (h N).rank + ((2 * r : ℕ) : Cardinal) := by rw [neg_neg]
      _ ≤ ((74 * r : ℕ) : Cardinal) + ((2 * r : ℕ) : Cardinal) :=
          add_le_add (rank_natCast_le_74_mul h1 hd N) le_rfl
      _ = ((76 * r : ℕ) : Cardinal) := by
          push_cast
          ring

end B0074
