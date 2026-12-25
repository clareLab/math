module

public import B0079.Rank.Basic

@[expose] public section

namespace B0079

open Module

variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [FiniteDimensional K X] [FiniteDimensional K Y]

omit [FiniteDimensional K Y] in
theorem codim_inf_le (U U' : Submodule K X) :
    finrank K X - finrank K ↥(U ⊓ U') ≤
      (finrank K X - finrank K U) + (finrank K X - finrank K U') := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U U'
  have h2 := Submodule.finrank_le (U ⊔ U')
  have h3 := Submodule.finrank_le U
  have h4 := Submodule.finrank_le U'
  omega

omit [FiniteDimensional K Y] in
theorem codim_finset_inf_le {κ : Type*} (U : κ → Submodule K X) (s : Finset κ) :
    finrank K X - finrank K ↥(s.inf U) ≤ ∑ c ∈ s, (finrank K X - finrank K (U c)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, finrank_top, Nat.sub_self]
    exact Nat.zero_le _
  | insert a s ha ih =>
    rw [Finset.inf_insert, Finset.sum_insert ha]
    exact (codim_inf_le _ _).trans (Nat.add_le_add_left ih _)

theorem ncRank_le_sum_fiber {ι κ : Type*} [Fintype κ] (M : ι → X →ₗ[K] Y) (f : ι → κ) :
    ncRank M ≤ ∑ c, ncRank (fun a : {a // f a = c} => M a) := by
  choose U hU using fun c => exists_ncRank_eq (fun a : {a // f a = c} => M a)
  have hmaps : ∀ a, ∀ x ∈ Finset.univ.inf U,
      M a x ∈ ⨆ c, imageSum (fun a : {a // f a = c} => M a) (U c) := by
    intro a x hx
    have hx' : x ∈ U (f a) := Finset.inf_le (f := U) (Finset.mem_univ (f a)) hx
    exact le_iSup (fun c => imageSum (fun a : {a // f a = c} => M a) (U c)) (f a)
      (apply_mem_imageSum (fun a' : {a' // f a' = f a} => M a') ⟨a, rfl⟩ hx')
  refine (ncRank_le_of_mapsTo M _ _ hmaps).trans ?_
  calc _ ≤ ∑ c, (finrank K X - finrank K (U c)) +
        ∑ c, finrank K (imageSum (fun a : {a // f a = c} => M a) (U c)) :=
        add_le_add (codim_finset_inf_le U _) (finrank_iSup_le_sum _)
    _ = _ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => hU c

omit [FiniteDimensional K X] in
theorem ncRank_le_of_eq_neg_sum {ι ι' κ : Type*} [Fintype κ] {M : ι → X →ₗ[K] Y}
    {M' : ι' → X →ₗ[K] Y} (k : ι' → κ → ι) (h : ∀ b, M' b = -∑ c, M (k b c)) :
    ncRank M' ≤ ncRank M :=
  ncRank_mono fun U => imageSum_le_iff.2 fun b x hx => by
    rw [h b, LinearMap.neg_apply, LinearMap.sum_apply]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun c _ => apply_mem_imageSum M (k b c) hx)

end B0079
