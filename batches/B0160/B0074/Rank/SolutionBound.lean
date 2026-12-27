module

public import B0074.Graph.Incidence
public import B0074.Rank.Basic
public import B0074.Rank.Projection

@[expose] public section

namespace B0074

open Matrix Statements
open scoped Kronecker

variable {K : Type*} [Field K] {m : ℕ} [NeZero m] {ζ : K} {D α β : Type*} [Fintype D]
  [DecidableEq D] [Fintype α] [Fintype β] [DecidableEq β]

def eigenKroneckerSum (ζ : K) (F : ZMod m → Matrix α β K) (X : Matrix D D K) :
    Matrix (D × α) (D × β) K :=
  ∑ j, eigenprojection ζ X j ⊗ₖ F j

omit [Fintype α] [Fintype β] [DecidableEq β] in
theorem eigenKroneckerSum_smul_one (hζ : IsPrimitiveRoot ζ m) (F : ZMod m → Matrix α β K)
    (c : ZMod m) : eigenKroneckerSum ζ F (ζ ^ c.val • (1 : Matrix D D K)) = 1 ⊗ₖ F c := by
  unfold eigenKroneckerSum
  simp_rw [eigenprojection_smul_one hζ]
  rw [Finset.sum_eq_single c]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    rw [ite_eq_right hj, zero_kronecker]
  · intro h
    exact absurd (Finset.mem_univ c) h

variable (hζ : IsPrimitiveRoot ζ m) (F : ZMod m → Matrix α β K) {ρ : ℕ}
  (hF : ∀ a c, (F (a + c) - F a - F c).rank ≤ ρ)
include hζ hF

theorem rank_eigenKroneckerSum_mul_le {X Y : Matrix D D K} (hXY : Commute X Y) (hX : X ^ m = 1)
    (hY : Y ^ m = 1) :
    (eigenKroneckerSum ζ F (X * Y) - eigenKroneckerSum ζ F X - eigenKroneckerSum ζ F Y).rank ≤
      Fintype.card D * ρ := by
  have h1 : eigenKroneckerSum ζ F (X * Y) = ∑ p : ZMod m × ZMod m,
      (eigenprojection ζ X p.1 * eigenprojection ζ Y p.2) ⊗ₖ F (p.1 + p.2) := by
    unfold eigenKroneckerSum
    simp_rw [eigenprojection_mul_eq hζ hXY hX hY, sum_kronecker]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (p.1 + p.2)]
    · rw [ite_eq_left rfl]
    · intro s _ hs
      rw [ite_eq_right (fun h => hs h.symm), zero_kronecker]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h2 : eigenKroneckerSum ζ F X = ∑ p : ZMod m × ZMod m,
      (eigenprojection ζ X p.1 * eigenprojection ζ Y p.2) ⊗ₖ F p.1 := by
    unfold eigenKroneckerSum
    rw [Fintype.sum_prod_type]
    dsimp only
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sum_kronecker, ← Finset.mul_sum, sum_eigenprojection hζ, mul_one]
  have h3 : eigenKroneckerSum ζ F Y = ∑ p : ZMod m × ZMod m,
      (eigenprojection ζ X p.1 * eigenprojection ζ Y p.2) ⊗ₖ F p.2 := by
    unfold eigenKroneckerSum
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    dsimp only
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← sum_kronecker, ← Finset.sum_mul, sum_eigenprojection hζ, one_mul]
  rw [h1, h2, h3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun p _ => (by rw [kronecker_sub, kronecker_sub] :
    (eigenprojection ζ X p.1 * eigenprojection ζ Y p.2) ⊗ₖ F (p.1 + p.2) -
      (eigenprojection ζ X p.1 * eigenprojection ζ Y p.2) ⊗ₖ F p.1 -
      (eigenprojection ζ X p.1 * eigenprojection ζ Y p.2) ⊗ₖ F p.2 =
    (eigenprojection ζ X p.1 * eigenprojection ζ Y p.2) ⊗ₖ (F (p.1 + p.2) - F p.1 - F p.2))]
  refine rank_sum_kronecker_le _ _ (fun p q => ?_) (fun p => hF p.1 p.2)
  rw [(commute_eigenprojection hXY.symm p.2 q.1).mul_mul_mul_comm, eigenprojection_mul hζ hX,
    eigenprojection_mul hζ hY]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2, Prod.ext_iff]

theorem rank_eigenKroneckerSum_mul_inv_le {X Y : (Matrix D D K)ˣ} (hXY : Commute X Y)
    (hX : X ^ m = 1) (hY : Y ^ m = 1) :
    (eigenKroneckerSum ζ F ((X * Y⁻¹ : (Matrix D D K)ˣ) : Matrix D D K) -
        eigenKroneckerSum ζ F (X : Matrix D D K) + eigenKroneckerSum ζ F (Y : Matrix D D K)).rank ≤
      Fintype.card D * ρ := by
  have hZY : Commute (X * Y⁻¹) Y := (hXY.mul_left (Commute.inv_left (Commute.refl Y)))
  have hZ : (X * Y⁻¹) ^ m = 1 := by
    rw [hXY.inv_right.mul_pow, hX, inv_pow, hY, inv_one, one_mul]
  have h := rank_eigenKroneckerSum_mul_le hζ F hF (hZY.map (Units.coeHom (Matrix D D K)))
    (by simpa using congrArg Units.val hZ)
    (by simpa using congrArg Units.val hY)
  simp only [Units.coeHom_apply] at h
  rw [← Units.val_mul, inv_mul_cancel_right] at h
  rw [← rank_neg]
  convert h using 2
  abel

theorem rank_eigenKroneckerSum_chain_le {ι : Type*} (Y : ι → (Matrix D D K)ˣ) (ε : ι → ℤ)
    (hε : ∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) (hY : ∀ i, Y i ^ m = 1)
    (hYY : ∀ i j, Commute (Y i) (Y j)) :
    ∀ (l : List ι) (U : (Matrix D D K)ˣ), U ^ m = 1 → (∀ i, Commute U (Y i)) →
      (eigenKroneckerSum ζ F ((U * (l.map fun i => Y i ^ ε i).prod : (Matrix D D K)ˣ) :
          Matrix D D K) - eigenKroneckerSum ζ F (U : Matrix D D K) -
          (l.map fun i => (ε i : K) • eigenKroneckerSum ζ F (Y i : Matrix D D K)).sum).rank ≤
        (l.map fun i => if ε i = 0 then 0 else Fintype.card D * ρ).sum
  | [], U, _, _ => by simp
  | i :: l, U, hU, hUY => by
    have hU' : (U * Y i ^ ε i) ^ m = 1 := by
      rw [((hUY i).zpow_right _).mul_pow, hU, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm,
        zpow_mul, zpow_natCast, hY, one_zpow]
    have hUY' : ∀ j, Commute (U * Y i ^ ε i) (Y j) := fun j =>
      (hUY j).mul_left ((hYY i j).zpow_left _)
    have ih := rank_eigenKroneckerSum_chain_le Y ε hε hY hYY l (U * Y i ^ ε i) hU' hUY'
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [← mul_assoc]
    have e : ∀ (P Q R S : Matrix (D × α) (D × β) K) (T : Matrix (D × α) (D × β) K),
        P - S - (T + Q) = (P - R - Q) + (R - S - T) := fun P Q R S T => by abel
    rw [e _ _ (eigenKroneckerSum ζ F ((U * Y i ^ ε i : (Matrix D D K)ˣ) : Matrix D D K))]
    refine (rank_add_le _ _).trans ((add_comm _ _).le.trans (add_le_add ?_ ih))
    rcases hε i with h | h | h
    · rw [h, ite_eq_right (by norm_num), zpow_neg, zpow_one]
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, sub_neg_eq_add]
      exact rank_eigenKroneckerSum_mul_inv_le hζ F hF (hUY i) hU (hY i)
    · rw [h, ite_eq_left rfl, zpow_zero, mul_one]
      simp
    · rw [h, ite_eq_right (by norm_num), zpow_one]
      simp only [Int.cast_one, one_smul, Units.val_mul]
      exact rank_eigenKroneckerSum_mul_le hζ F hF ((hUY i).map (Units.coeHom (Matrix D D K)))
        (by simpa using congrArg Units.val hU)
        (by simpa using congrArg Units.val (hY i))

theorem rank_sum_le_of_solution {p q : ℕ} (t h : Fin q → Fin p) (hl : ∀ g, t g ≠ h g)
    (hin : ∀ v, ∃ g, h g = v) [Nonempty D] (X : Fin q → (Matrix D D K)ˣ) (b : Fin p → ZMod m)
    (hXm : ∀ g, X g ^ m = 1)
    (hXc : ∀ v g g', IsIncident t h v g → IsIncident t h v g' → Commute (X g) (X g'))
    (hrow : ∀ v, ((((List.finRange q).map fun g => X g ^ incidence t h v g).prod :
      (Matrix D D K)ˣ) : Matrix D D K) = ζ ^ (b v).val • 1) :
    (∑ v, F (b v)).rank ≤ ρ * ∑ v, (degree t h v - 1) := by
  have hZ : ∀ v, ((1 : Matrix D D K) ⊗ₖ F (b v) -
      ∑ g, (incidence t h v g : K) • eigenKroneckerSum ζ F (X g : Matrix D D K)).rank ≤
        (degree t h v - 1) * (Fintype.card D * ρ) := by
    intro v
    obtain ⟨g₀, hg₀⟩ := hin v
    have hg₀at : IsIncident t h v g₀ := Or.inr hg₀
    have hI₀ : incidence t h v g₀ = 1 := by
      have ht : t g₀ ≠ v := fun e => hl g₀ (e.trans hg₀.symm)
      simp [incidence, hg₀, ht]
    have hε : ∀ g, incidence t h v g = -1 ∨ incidence t h v g = 0 ∨ incidence t h v g = 1 :=
      fun g => by
        simp only [incidence, Matrix.of_apply]
        split_ifs <;> simp
    have hXX : ∀ g g', Commute (X g ^ incidence t h v g) (X g' ^ incidence t h v g') := by
      intro g g'
      by_cases hI : incidence t h v g = 0
      · rw [hI, zpow_zero]
        exact Commute.one_left _
      by_cases hI' : incidence t h v g' = 0
      · rw [hI', zpow_zero]
        exact Commute.one_right _
      exact (hXc v g g' (isIncident_of_incidence_ne_zero hI)
        (isIncident_of_incidence_ne_zero hI')).zpow_zpow _ _
    let Y : Fin q → (Matrix D D K)ˣ := fun g => if incidence t h v g = 0 then 1 else X g
    have hYe : ∀ g, Y g ^ incidence t h v g = X g ^ incidence t h v g := fun g => by
      by_cases hI : incidence t h v g = 0 <;> simp [Y, hI]
    have hYs : ∀ g, (incidence t h v g : K) • eigenKroneckerSum ζ F (Y g : Matrix D D K) =
        (incidence t h v g : K) • eigenKroneckerSum ζ F (X g : Matrix D D K) := fun g => by
      by_cases hI : incidence t h v g = 0 <;> simp [Y, hI]
    have hYm : ∀ g, Y g ^ m = 1 := fun g => by
      by_cases hI : incidence t h v g = 0 <;> simp [Y, hI, hXm]
    have hYY : ∀ g g', Commute (Y g) (Y g') := by
      intro g g'
      by_cases hI : incidence t h v g = 0
      · simp only [Y, hI, ↓reduceIte]
        exact Commute.one_left _
      by_cases hI' : incidence t h v g' = 0
      · simp only [Y, hI', ↓reduceIte]
        exact Commute.one_right _
      simp only [Y, hI, hI', ↓reduceIte]
      exact hXc v g g' (isIncident_of_incidence_ne_zero hI) (isIncident_of_incidence_ne_zero hI')
    have hUY : ∀ g, Commute (X g₀) (Y g) := by
      intro g
      by_cases hI : incidence t h v g = 0
      · simp only [Y, hI, ↓reduceIte]
        exact Commute.one_right _
      simp only [Y, hI, ↓reduceIte]
      exact hXc v g₀ g hg₀at (isIncident_of_incidence_ne_zero hI)
    have hperm : List.Perm (List.finRange q) (g₀ :: (List.finRange q).erase g₀) :=
      List.perm_cons_erase (List.mem_finRange g₀)
    have hprod : ((List.finRange q).map fun g => X g ^ incidence t h v g).prod =
        X g₀ * (((List.finRange q).erase g₀).map fun g => Y g ^ incidence t h v g).prod := by
      rw [(hperm.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall hXX)),
        List.map_cons, List.prod_cons, hI₀, zpow_one]
      rw [List.map_congr_left fun g _ => (hYe g).symm]
    have hsum : ∑ g, (incidence t h v g : K) • eigenKroneckerSum ζ F (X g : Matrix D D K) =
        eigenKroneckerSum ζ F (X g₀ : Matrix D D K) + (((List.finRange q).erase g₀).map
          fun g => (incidence t h v g : K) • eigenKroneckerSum ζ F (Y g : Matrix D D K)).sum := by
      rw [← List.sum_ofFn, List.ofFn_eq_map, (hperm.map _).sum_eq, List.map_cons,
        List.sum_cons, hI₀, Int.cast_one, one_smul]
      rw [List.map_congr_left fun g _ => (hYs g).symm]
    have hdeg : ((List.finRange q).map fun g =>
        if incidence t h v g = 0 then 0 else Fintype.card D * ρ).sum =
          degree t h v * (Fintype.card D * ρ) := by
      rw [← List.ofFn_eq_map, List.sum_ofFn, degree, Finset.card_eq_sum_ones, Finset.sum_mul,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hg : t g = v ∨ h g = v
      · rw [ite_eq_right (incidence_ne_zero hl hg), ite_eq_left hg, one_mul]
      · rw [ite_eq_left (incidence_eq_zero hg), ite_eq_right hg]
    have hcount : (((List.finRange q).erase g₀).map fun g =>
        if incidence t h v g = 0 then 0 else Fintype.card D * ρ).sum =
          (degree t h v - 1) * (Fintype.card D * ρ) := by
      have e := (hperm.map (fun g => if incidence t h v g = 0 then 0 else
        Fintype.card D * ρ)).sum_eq
      rw [hdeg, List.map_cons, List.sum_cons, hI₀, ite_eq_right one_ne_zero] at e
      rw [Nat.sub_one_mul]
      omega
    have hchain := rank_eigenKroneckerSum_chain_le hζ F hF Y (incidence t h v) hε hYm hYY
      ((List.finRange q).erase g₀) (X g₀) (hXm g₀) hUY
    rw [← hprod, hrow v, eigenKroneckerSum_smul_one hζ, hcount] at hchain
    rw [hsum, ← sub_sub]
    exact hchain
  have hsumZ : ∑ v, ((1 : Matrix D D K) ⊗ₖ F (b v) -
      ∑ g, (incidence t h v g : K) • eigenKroneckerSum ζ F (X g : Matrix D D K)) =
        (1 : Matrix D D K) ⊗ₖ ∑ v, F (b v) := by
    rw [Finset.sum_sub_distrib, ← kronecker_sum, Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Int.cast_sum, sum_incidence, Int.cast_zero, zero_smul,
      Finset.sum_const_zero, sub_zero]
  have h1 := card_mul_rank_le_rank_one_kronecker (D := D) (∑ v, F (b v))
  rw [← hsumZ] at h1
  have h2 : (∑ v, ((1 : Matrix D D K) ⊗ₖ F (b v) -
      ∑ g, (incidence t h v g : K) • eigenKroneckerSum ζ F (X g : Matrix D D K))).rank ≤
        ∑ v, (degree t h v - 1) * (Fintype.card D * ρ) :=
    (rank_sum_le _ _).trans (Finset.sum_le_sum fun v _ => hZ v)
  have h3 : Fintype.card D * (∑ v, F (b v)).rank ≤
      Fintype.card D * (ρ * ∑ v, (degree t h v - 1)) := by
    refine h1.trans (h2.trans (le_of_eq ?_))
    rw [← Finset.sum_mul]
    ring
  exact Nat.le_of_mul_le_mul_left h3 Fintype.card_pos

end B0074
