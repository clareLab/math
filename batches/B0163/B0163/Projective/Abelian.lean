module

public import B0163.Projective.Extension
public import B0163.Abelian.Main
public import B0163.VirtuallyAbelian.Induced

@[expose] public section

namespace B0163

open Matrix Statements

theorem isAdmissible_mono {H : Type*} [Group H] [Fintype H] {β : NormalisedCocycle H} {C C' : ℝ}
    (h : IsAdmissible H β C) (hC : C ≤ C') : IsAdmissible H β C' := by
  intro n f
  obtain ⟨N, ρ, J, hρ, hJ⟩ := h n f
  refine ⟨N, ρ, J, hρ, hJ.trans (mul_le_mul_of_nonneg_right hC ?_)⟩
  unfold averageDefect
  positivity

theorem isAdmissible_of_subsingleton {H : Type*} [Group H] [Fintype H] [Subsingleton H]
    (β : NormalisedCocycle H) : IsAdmissible H β 1 := by
  intro n f
  refine ⟨n, fun _ => 1, 1, fun g h => ?_, ?_⟩
  · rw [Subsingleton.elim g 1, Subsingleton.elim h 1, β.one_left]
    simp
  · have hc : Fintype.card H = 1 := Fintype.card_eq_one_iff.2 ⟨1, fun x => Subsingleton.elim x 1⟩
    have h0 : nullityAddCorank (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
      unfold nullityAddCorank
      rw [Matrix.rank_one, Fintype.card_fin, Nat.sub_self, add_zero]
    unfold averageDefect
    rw [h0, hc, Fintype.sum_subsingleton _ 1, Fintype.sum_subsingleton _ 1,
      Fintype.sum_subsingleton _ 1, β.one_left, mul_one]
    simp only [Units.val_one, one_smul, Units.val_one,
      Nat.cast_one, div_one, one_pow, Nat.cast_zero, zero_add, one_mul]
    have e : (f 1 : Matrix (Fin n) (Fin n) ℂ) * f 1 - f 1 = ((f 1 : Matrix (Fin n) (Fin n) ℂ) - 1) *
        f 1 := by
      rw [Matrix.sub_mul, Matrix.one_mul]
    rw [e, rank_mul_units, rank_sub_comm]

variable {G : Type*} [CommGroup G] (α : NormalisedCocycle G)

theorem conjugateScalar_mul_cocycle_comm (g n : G) :
    conjugateScalar α g n * α.α n g = α.α g n := by
  have h := conjugateScalar_mul_cocycle α g n
  rwa [mul_inv_cancel_comm] at h

theorem conjugateScalar_mul_right (g n m : G) :
    conjugateScalar α g (n * m) = conjugateScalar α g n * conjugateScalar α g m := by
  have h := conjugateScalar_mul α g n m
  rw [mul_inv_cancel_comm, mul_inv_cancel_comm, mul_comm (α.α n m)] at h
  exact (mul_right_cancel h).symm

theorem conjugateScalar_mul_left_comm (g l n : G) :
    conjugateScalar α (g * l) n = conjugateScalar α g n * conjugateScalar α l n := by
  rw [conjugateScalar_mul_left, mul_inv_cancel_comm]

theorem conjugateScalar_self (g : G) : conjugateScalar α g g = 1 := by
  have h := conjugateScalar_mul_cocycle_comm α g g
  exact mul_eq_right.1 h

theorem conjugateScalar_swap (g n : G) :
    conjugateScalar α n g = (conjugateScalar α g n)⁻¹ := by
  have h1 := conjugateScalar_mul_cocycle_comm α g n
  have h2 := conjugateScalar_mul_cocycle_comm α n g
  rw [eq_inv_iff_mul_eq_one]
  have : conjugateScalar α n g * conjugateScalar α g n * (α.α g n * α.α n g) =
      1 * (α.α g n * α.α n g) := by
    calc _ = (conjugateScalar α n g * α.α g n) * (conjugateScalar α g n * α.α n g) := by ac_rfl
      _ = α.α n g * α.α g n := by rw [h1, h2]
      _ = _ := by rw [one_mul, mul_comm]
  exact mul_right_cancel this

def conjugateScalarLeft (n : G) : G →* ℂˣ where
  toFun g := conjugateScalar α g n
  map_one' := conjugateScalar_one_left α n
  map_mul' g l := conjugateScalar_mul_left_comm α g l n

def conjugateScalarRight (g : G) : G →* ℂˣ where
  toFun n := conjugateScalar α g n
  map_one' := conjugateScalar_one_right α g
  map_mul' n m := conjugateScalar_mul_right α g n m

theorem isIsotropic_iff (N : Subgroup G) :
    IsIsotropic N α ↔ ∀ n ∈ N, ∀ m ∈ N, conjugateScalar α n m = 1 := by
  constructor
  · intro h n hn m hm
    have h1 := conjugateScalar_mul_cocycle_comm α n m
    rw [(h n hn m hm).2] at h1
    exact mul_eq_right.1 h1
  · intro h n hn m hm
    refine ⟨mul_comm n m, ?_⟩
    have h1 := conjugateScalar_mul_cocycle_comm α n m
    rw [h n hn m hm, one_mul] at h1
    exact h1.symm

theorem isIsotropic_sup_zpowers {N : Subgroup G} (hN : IsIsotropic N α) {g : G}
    (hg : ∀ n ∈ N, conjugateScalar α g n = 1) : IsIsotropic (N ⊔ Subgroup.zpowers g) α := by
  rw [isIsotropic_iff] at hN ⊢
  have hgg := conjugateScalar_self α g
  have hng : ∀ n ∈ N, conjugateScalar α n g = 1 := fun n hn => by
    rw [conjugateScalar_swap, hg n hn, inv_one]
  intro x hx y hy
  obtain ⟨n, hn, z, hz, rfl⟩ := Subgroup.mem_sup.1 hx
  obtain ⟨n', hn', z', hz', rfl⟩ := Subgroup.mem_sup.1 hy
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz'
  have e : ∀ a b : G, conjugateScalar α a b = conjugateScalarRight α a b := fun _ _ => rfl
  rw [e, map_mul, map_zpow, ← e, ← e, conjugateScalar_mul_left_comm,
    conjugateScalar_mul_left_comm]
  have e2 : ∀ a b : G, conjugateScalar α a b = conjugateScalarLeft α b a := fun _ _ => rfl
  rw [e2 (g ^ k) n', e2 (g ^ k) g, map_zpow, map_zpow, ← e2, ← e2, hN n hn n' hn', hng n hn,
    hg n' hn', hgg]
  simp

theorem isIsotropic_bot : IsIsotropic (⊥ : Subgroup G) α := by
  intro n hn m hm
  rw [Subgroup.mem_bot] at hn hm
  subst hn
  subst hm
  exact ⟨rfl, rfl⟩

theorem exists_maximal_isotropic [Fintype G] :
    ∃ N : Subgroup G, IsIsotropic N α ∧ ∀ g : G, (∀ n ∈ N, conjugateScalar α g n = 1) → g ∈ N := by
  classical
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  have : Fintype (Subgroup G) := Fintype.ofFinite _
  obtain ⟨N, hNmem, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun N : Subgroup G => IsIsotropic N α) (fun N => Nat.card N)
    ⟨⊥, Finset.mem_filter.2 ⟨Finset.mem_univ _, isIsotropic_bot α⟩⟩
  have hN := (Finset.mem_filter.1 hNmem).2
  refine ⟨N, hN, fun g hg => ?_⟩
  have hiso := isIsotropic_sup_zpowers α hN hg
  have hle : N ≤ N ⊔ Subgroup.zpowers g := le_sup_left
  have heq := Subgroup.eq_of_le_of_card_ge hle
    (hmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hiso⟩))
  rw [heq]
  exact Subgroup.mem_sup_right (Subgroup.mem_zpowers g)

end B0163
