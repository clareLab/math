module

public import B0206.Dual.Blocks

@[expose] public section

namespace B0206.Dual

open B0206 NormedForest

variable (T : NormedForest)

theorem transfer_self (v : T.Node) : T.transfer v v = ContinuousLinearMap.id ℝ (T.X v) := by
  rw [NormedForest.transfer, dite_eq_left rfl]

theorem transfer_of_parent_eq_none {u v : T.Node} (h : u ≠ v) (hp : T.parent v = none) :
    T.transfer v u = 0 := by
  rw [NormedForest.transfer, dite_eq_right h]
  split <;> simp_all

theorem transfer_of_parent_eq_some {u v w : T.Node} (h : u ≠ v) (hp : T.parent v = some w) :
    T.transfer v u = (T.edge v w hp).comp (T.transfer w u) := by
  rw [NormedForest.transfer, dite_eq_right h]
  split
  · simp_all
  · rename_i w' hw'
    have : w' = w := by
      rw [hp] at hw'
      exact (Option.some.inj hw').symm
    subst this
    rfl

theorem transfer_eq_zero_of_not_isAncestor (u v : T.Node) (h : ¬ T.IsAncestor u v) :
    T.transfer v u = 0 := by
  have hne : u ≠ v := by
    rintro rfl
    exact h (isAncestor_refl _ u)
  cases hp : T.parent v with
  | none => exact transfer_of_parent_eq_none T hne hp
  | some w =>
    rw [transfer_of_parent_eq_some T hne hp, transfer_eq_zero_of_not_isAncestor u w
      fun hw => h (isAncestor_trans _ hw (isAncestor_of_parent _ hp))]
    exact ContinuousLinearMap.comp_zero _
termination_by T.rank v
decreasing_by exact T.rank_lt v w hp

theorem transfer_comp (u w v : T.Node) (h1 : T.IsAncestor u w) (h2 : T.IsAncestor w v) :
    T.transfer v u = (T.transfer v w).comp (T.transfer w u) := by
  by_cases hwv : w = v
  · subst hwv
    rw [transfer_self]
    rfl
  · obtain ⟨p, hp, hwp⟩ := exists_parent_of_isAncestor _ h2 hwv
    have huv : u ≠ v := by
      rintro rfl
      exact hwv (isAncestor_antisymm _ h2 h1)
    rw [transfer_of_parent_eq_some T huv hp, transfer_of_parent_eq_some T hwv hp,
      transfer_comp u w p h1 hwp]
    rfl
termination_by T.rank v
decreasing_by exact T.rank_lt v p hp

theorem increment_of_parent_eq_none (f : T.Family) {v : T.Node} (hp : T.parent v = none) :
    T.increment f v = f v := by
  rw [NormedForest.increment]
  split <;> simp_all

theorem increment_of_parent_eq_some (f : T.Family) {v w : T.Node} (hp : T.parent v = some w) :
    T.increment f v = f v - T.edge v w hp (f w) := by
  rw [NormedForest.increment]
  split
  · simp_all
  · rename_i w' hw'
    have : w' = w := by
      rw [hp] at hw'
      exact (Option.some.inj hw').symm
    subst this
    rfl

theorem increment_add (f g : T.Family) : T.increment (f + g) = T.increment f + T.increment g := by
  funext v
  cases hp : T.parent v with
  | none => simp [increment_of_parent_eq_none T _ hp]
  | some w =>
    simp only [increment_of_parent_eq_some T _ hp, Pi.add_apply, map_add]
    abel

theorem increment_smul (c : ℝ) (f : T.Family) : T.increment (c • f) = c • T.increment f := by
  funext v
  cases hp : T.parent v with
  | none => simp [increment_of_parent_eq_none T _ hp]
  | some w => simp [increment_of_parent_eq_some T _ hp, smul_sub]

theorem sum_transfer_of_parent_eq_none (g : T.Family) {v : T.Node} (hp : T.parent v = none) :
    ∑ u, T.transfer v u (g u) = g v := by
  rw [Finset.sum_eq_single v (fun u _ hu => by rw [transfer_of_parent_eq_none T hu hp]; rfl)
    (by simp), transfer_self]
  rfl

theorem sum_transfer_of_parent_eq_some (g : T.Family) {v w : T.Node} (hp : T.parent v = some w) :
    ∑ u, T.transfer v u (g u) = g v + T.edge v w hp (∑ u, T.transfer w u (g u)) := by
  have hwv : T.transfer w v = 0 := by
    refine transfer_eq_zero_of_not_isAncestor T v w fun h => ?_
    have h1 := rank_le_of_isAncestor _ h
    have h2 := T.rank_lt v w hp
    omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase _ (fun u => T.transfer w u (g u)) (Finset.mem_univ v), hwv,
    transfer_self, ContinuousLinearMap.id_apply,
    show (0 : T.X v →L[ℝ] T.X w) (g v) = 0 from rfl, zero_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [transfer_of_parent_eq_some T (Finset.ne_of_mem_erase hu) hp]
  rfl

theorem sum_transfer_increment (f : T.Family) (v : T.Node) :
    ∑ u, T.transfer v u (T.increment f u) = f v := by
  cases hp : T.parent v with
  | none => rw [sum_transfer_of_parent_eq_none T _ hp, increment_of_parent_eq_none T f hp]
  | some w =>
    rw [sum_transfer_of_parent_eq_some T _ hp, sum_transfer_increment f w,
      increment_of_parent_eq_some T f hp, sub_add_cancel]
termination_by T.rank v
decreasing_by exact T.rank_lt v w hp

def synthesis (g : T.Family) : T.Family := fun v => ∑ u, T.transfer v u (g u)

theorem increment_synthesis (g : T.Family) : T.increment (synthesis T g) = g := by
  funext v
  cases hp : T.parent v with
  | none =>
    rw [increment_of_parent_eq_none T _ hp]
    exact sum_transfer_of_parent_eq_none T g hp
  | some w =>
    rw [increment_of_parent_eq_some T _ hp]
    simp only [synthesis]
    rw [sum_transfer_of_parent_eq_some T g hp, add_sub_cancel_right]

theorem increment_surjective : Function.Surjective T.increment := fun g =>
  ⟨synthesis T g, increment_synthesis T g⟩

theorem increment_injective : Function.Injective T.increment := by
  intro f g h
  funext v
  rw [← sum_transfer_increment T f v, ← sum_transfer_increment T g v, h]

theorem sum_segment_of_parent_eq_some (f : T.Family) {u v p : T.Node} (huv : T.IsAncestor u v)
    (hp : T.parent u = some p) :
    ∑ x ∈ T.segment u v, T.transfer v x (T.increment f x) = f v - T.transfer v p (f p) := by
  have hpu : T.IsAncestor p u := isAncestor_of_parent _ hp
  have hpv : T.IsAncestor p v := isAncestor_trans _ hpu huv
  have hnot : ∀ x, T.IsAncestor u x → ¬ T.IsAncestor x p := by
    intro x hux hxp
    have := isAncestor_antisymm _ (isAncestor_trans _ hux hxp) hpu
    subst this
    have := T.rank_lt _ _ hp
    omega
  symm
  calc f v - T.transfer v p (f p)
      = ∑ x, (T.transfer v x (T.increment f x) -
          T.transfer v p (T.transfer p x (T.increment f x))) := by
        rw [Finset.sum_sub_distrib, ← map_sum, sum_transfer_increment, sum_transfer_increment]
    _ = ∑ x ∈ T.segment u v, (T.transfer v x (T.increment f x) -
          T.transfer v p (T.transfer p x (T.increment f x))) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
        rw [mem_segment] at hx
        by_cases hxv : T.IsAncestor x v
        · have hux : ¬ T.IsAncestor u x := fun h => hx ⟨h, hxv⟩
          have hxu : T.IsAncestor x u := (isAncestor_total _ hxv huv).resolve_right hux
          have hxne : x ≠ u := by
            rintro rfl
            exact hux (isAncestor_refl _ x)
          have hxp := isAncestor_of_isAncestor_parent _ hp hxu hxne
          rw [transfer_comp T x p v hxp hpv]
          exact sub_self _
        · rw [transfer_eq_zero_of_not_isAncestor T x v hxv,
            transfer_eq_zero_of_not_isAncestor T x p fun h => hxv (isAncestor_trans _ h hpv)]
          simp
    _ = ∑ x ∈ T.segment u v, T.transfer v x (T.increment f x) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [transfer_eq_zero_of_not_isAncestor T x p (hnot x ((mem_segment _).1 hx).1)]
        simp

theorem sum_segment_of_parent_eq_none (f : T.Family) {u v : T.Node} (huv : T.IsAncestor u v)
    (hp : T.parent u = none) :
    ∑ x ∈ T.segment u v, T.transfer v x (T.increment f x) = f v := by
  rw [← sum_transfer_increment T f v]
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  rw [mem_segment] at hx
  have hxv : ¬ T.IsAncestor x v := by
    intro hxv
    rcases isAncestor_total _ hxv huv with h | h
    · exact hx ⟨(eq_of_isAncestor_of_parent_eq_none _ hp h) ▸ isAncestor_refl _ x, hxv⟩
    · exact hx ⟨h, hxv⟩
  rw [transfer_eq_zero_of_not_isAncestor T x v hxv]
  rfl

theorem pair_apply_single (μ : T.DualFamily) (v : T.Node) (x : T.X v) :
    T.pair μ (Pi.single v x) = μ v x := by
  unfold NormedForest.pair
  rw [Finset.sum_eq_single v (fun w _ hw => by rw [Pi.single_eq_of_ne hw, map_zero]) (by simp),
    Pi.single_eq_same]

theorem pair_eq_sum_phi (μ : T.DualFamily) (f : T.Family) :
    T.pair μ f = ∑ u, T.phi μ u (T.increment f u) := by
  unfold NormedForest.pair NormedForest.phi
  simp only [sum_apply, ContinuousLinearMap.comp_apply]
  conv_lhs => arg 2; ext v; rw [← sum_transfer_increment T f v, map_sum]
  exact Finset.sum_comm

theorem phi_add (μ ν : T.DualFamily) : T.phi (μ + ν) = T.phi μ + T.phi ν := by
  funext u
  simp [NormedForest.phi, ContinuousLinearMap.add_comp, Finset.sum_add_distrib]

theorem phi_smul (c : ℝ) (μ : T.DualFamily) : T.phi (c • μ) = c • T.phi μ := by
  funext u
  simp [NormedForest.phi, ContinuousLinearMap.smul_comp, Finset.smul_sum]

def phiMap : T.DualFamily →ₗ[ℝ] T.DualFamily where
  toFun := T.phi
  map_add' := phi_add T
  map_smul' := phi_smul T

theorem phi_injective : Function.Injective T.phi := by
  intro μ ν h
  funext v
  ext x
  have hμ := pair_eq_sum_phi T μ (Pi.single v x)
  have hν := pair_eq_sum_phi T ν (Pi.single v x)
  rw [pair_apply_single] at hμ hν
  rw [hμ, hν, h]

theorem phi_surjective : Function.Surjective T.phi := by
  have h : Function.Injective (phiMap T) := phi_injective T
  exact LinearMap.injective_iff_surjective.1 h

end B0206.Dual
