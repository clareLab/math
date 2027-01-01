module

public import B0206.Dual.Pairing
public import B0206.Dual.Holder

@[expose] public section

namespace B0206.Dual

open B0206 NormedForest

noncomputable section

theorem holderConjugate_conj {s : ℝ} (hs : 1 < s) : s.HolderConjugate (conj s) :=
  Real.HolderConjugate.conjExponent hs

theorem one_lt_conj {s : ℝ} (hs : 1 < s) : 1 < conj s :=
  (holderConjugate_conj hs).symm.lt

theorem conj_conj {s : ℝ} (hs : 1 < s) : conj (conj s) = s :=
  ((holderConjugate_conj hs).symm.conjugate_eq).symm

variable (T : NormedForest)

theorem dualOf_normB (μ : T.DualFamily) : dualOf T.normB (pairForm T μ) = T.dualA μ :=
  sSup_image_eq_sum (Y := T.X) (fun f => f) (fun z => ⟨z, rfl⟩) (fun v z => μ v z)
    (fun _ z => ‖z‖) (fun v => ‖μ v‖)
    (fun v z => (Real.le_norm_self _).trans ((μ v).le_opNorm z)) (fun _ => norm_nonneg _)
    (fun v => exists_apply_eq_norm (μ v)) _ _ (fun _ => rfl) (fun _ => rfl)

theorem dualOf_normA (μ : T.DualFamily) : dualOf T.normA (pairForm T μ) = T.dualB μ :=
  sSup_image_eq_iSup (Y := T.X) T.increment (increment_surjective T) (fun u z => T.phi μ u z)
    (fun _ z => ‖z‖) (fun u => ‖T.phi μ u‖)
    (fun u z => (Real.le_norm_self _).trans ((T.phi μ u).le_opNorm z)) (fun _ => norm_nonneg _)
    (fun u => exists_apply_eq_norm (T.phi μ u)) (fun _ => map_zero _) (fun _ => norm_zero)
    (fun _ _ => norm_nonneg _) _ _ (fun f => pair_eq_sum_phi T μ f) (fun _ => rfl)

theorem dualOf_dualB (f : T.Family) : dualOf T.dualB ((pairForm T).flip f) = T.normA f :=
  sSup_image_eq_sum (Y := fun u => StrongDual ℝ (T.X u)) T.phi (phi_surjective T)
    (fun u ψ => ψ (T.increment f u)) (fun _ ψ => ‖ψ‖) (fun u => ‖T.increment f u‖)
    (fun u ψ => (Real.le_norm_self _).trans ((ψ.le_opNorm _).trans_eq (mul_comm _ _)))
    (fun _ => norm_nonneg _)
    (fun u => by
      obtain ⟨g, hg1, hg⟩ := exists_dual_vector'' ℝ (T.increment f u)
      exact ⟨g, hg1, hg⟩) _ _ (fun μ => pair_eq_sum_phi T μ f) (fun _ => rfl)

theorem dualOf_dualA (f : T.Family) : dualOf T.dualA ((pairForm T).flip f) = T.normB f :=
  sSup_image_eq_iSup (Y := fun v => StrongDual ℝ (T.X v)) (fun μ => μ) (fun z => ⟨z, rfl⟩)
    (fun v ψ => ψ (f v)) (fun _ ψ => ‖ψ‖) (fun v => ‖f v‖)
    (fun v ψ => (Real.le_norm_self _).trans ((ψ.le_opNorm _).trans_eq (mul_comm _ _)))
    (fun _ => norm_nonneg _)
    (fun v => by
      obtain ⟨g, hg1, hg⟩ := exists_dual_vector'' ℝ (f v)
      exact ⟨g, hg1, hg⟩) (fun _ => rfl) (fun _ => norm_zero) (fun _ _ => norm_nonneg _) _ _
    (fun _ => rfl) (fun _ => rfl)

variable {s : ℝ} (hs : 1 < s) (n : ℕ)
include hs

theorem dualOf_tensorB (M : Fin n → T.DualFamily) :
    dualOf (T.tensorB s n) (tensorForm T n M) = T.dualTensorA (conj s) n M :=
  sSup_image_eq_sum (Y := fun v => Fin n → T.X v) (fun F v i => F i v)
    (fun z => ⟨fun i v => z v i, rfl⟩) (fun v z => ∑ i, M i v (z i))
    (fun _ z => (∑ i, ‖z i‖ ^ s) ^ (1 / s)) (fun v => (∑ i, ‖M i v‖ ^ conj s) ^ (1 / conj s))
    (fun _ _ => sum_apply_le_holder (holderConjugate_conj hs) _ _) (fun _ => lp_nonneg _ _)
    (fun _ => exists_sum_apply_eq_holder (holderConjugate_conj hs) _) _ _
    (fun F => by rw [tensorForm_apply]; unfold NormedForest.pair; exact Finset.sum_comm)
    (fun _ => rfl)

theorem dualOf_tensorA (M : Fin n → T.DualFamily) :
    dualOf (T.tensorA s n) (tensorForm T n M) = T.dualTensorB (conj s) n M :=
  sSup_image_eq_iSup (Y := fun u => Fin n → T.X u) (fun F u i => T.increment (F i) u)
    (fun z => ⟨fun i => synthesis T fun u => z u i, by
      funext u i
      exact congrFun (increment_synthesis T fun u => z u i) u⟩)
    (fun u z => ∑ i, T.phi (M i) u (z i)) (fun _ z => (∑ i, ‖z i‖ ^ s) ^ (1 / s))
    (fun u => (∑ i, ‖T.phi (M i) u‖ ^ conj s) ^ (1 / conj s))
    (fun _ _ => sum_apply_le_holder (holderConjugate_conj hs) _ _) (fun _ => lp_nonneg _ _)
    (fun _ => exists_sum_apply_eq_holder (holderConjugate_conj hs) _) (fun _ => by simp)
    (fun _ => lp_zero (zero_lt_one.trans hs)) (fun _ _ => lp_nonneg _ _) _ _
    (fun F => by
      rw [tensorForm_apply]
      simp_rw [pair_eq_sum_phi]
      exact Finset.sum_comm)
    (fun _ => rfl)

theorem dualOf_dualTensorB (F : Fin n → T.Family) :
    dualOf (T.dualTensorB s n) ((tensorForm T n).flip F) = T.tensorA (conj s) n F := by
  have hsurj : Function.Surjective fun (M : Fin n → T.DualFamily) u i => T.phi (M i) u := by
    intro z
    choose M hM using fun i => phi_surjective T fun u => z u i
    exact ⟨M, by funext u i; show T.phi (M i) u = z u i; rw [hM i]⟩
  refine sSup_image_eq_sum (Y := fun u => Fin n → StrongDual ℝ (T.X u))
    (fun M u i => T.phi (M i) u) hsurj (fun u ψ => ∑ i, ψ i (T.increment (F i) u))
    (fun _ ψ => (∑ i, ‖ψ i‖ ^ s) ^ (1 / s))
    (fun u => (∑ i, ‖T.increment (F i) u‖ ^ conj s) ^ (1 / conj s))
    ?_ ?_ ?_ (fun M => (tensorForm T n).flip F M) (T.dualTensorB s n) ?_ ?_
  · exact fun _ _ => sum_apply_le_holder' (holderConjugate_conj hs) _ _
  · exact fun _ => lp_nonneg _ _
  · intro u
    obtain ⟨ψ, h1, h2⟩ := exists_sum_apply_eq_holder' (holderConjugate_conj hs)
      (fun i => T.increment (F i) u)
    exact ⟨ψ, h1, h2⟩
  · intro M
    show ∑ i, T.pair (M i) (F i) = ∑ u, ∑ i, T.phi (M i) u (T.increment (F i) u)
    simp_rw [pair_eq_sum_phi]
    exact Finset.sum_comm
  · exact fun _ => rfl

theorem dualOf_dualTensorA (F : Fin n → T.Family) :
    dualOf (T.dualTensorA s n) ((tensorForm T n).flip F) = T.tensorB (conj s) n F :=
  sSup_image_eq_iSup (Y := fun v => Fin n → StrongDual ℝ (T.X v)) (fun M v i => M i v)
    (fun z => ⟨fun i v => z v i, rfl⟩) (fun v ψ => ∑ i, ψ i (F i v))
    (fun _ ψ => (∑ i, ‖ψ i‖ ^ s) ^ (1 / s)) (fun v => (∑ i, ‖F i v‖ ^ conj s) ^ (1 / conj s))
    (fun _ _ => sum_apply_le_holder' (holderConjugate_conj hs) _ _) (fun _ => lp_nonneg _ _)
    (fun _ => exists_sum_apply_eq_holder' (holderConjugate_conj hs) _) (fun _ => by simp)
    (fun _ => lp_zero (zero_lt_one.trans hs)) (fun _ _ => lp_nonneg _ _) _ _
    (fun M => by
      rw [LinearMap.flip_apply, tensorForm_apply]
      unfold NormedForest.pair
      exact Finset.sum_comm)
    (fun _ => rfl)

end

end B0206.Dual
