module

public import B0188.ProP.CosetImage

@[expose] public section

open B0176 B0183

namespace B0188

open Matrix MonoidAlgebra

universe u v w z t

variable {k : Type u} [Field k] {C : Type v} [Group C] [Fintype C]
  {D : Type w} [Group D] [Fintype D] {q a b : ℕ} (f : D →* C) (r : Fin q → C)
  (he : Function.Bijective (cosetMap f r)) {p : ℕ} [Fact p.Prime] [CharP k p]
  {C' : Type z} [Group C'] [Fintype C'] {D' : Type t} [Group D'] [Fintype D']

omit [Fintype C] [Fintype C'] [CharP k p] in
theorem augmentation_mapDomain (π : C →* C') (A : Mat (MonoidAlgebra k C) a b) :
    (A.map (mapDomainAlgHom k k π)).map (mapDomainAlgHom k k (1 : C' →* Unit)) =
      A.map (mapDomainAlgHom k k (1 : C →* Unit)) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply]
  rw [← sum_coeff_single (A i j), Finsupp.sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun g _ => by simp [mapDomainAlgHom_apply, mapDomain_single]

omit [Fintype C'] in
theorem eq_zero_of_map_innerInverse (hc : IsPGroup p C) (π : C →* C')
    (A : Mat (MonoidAlgebra k C) a b) (J : Mat (MonoidAlgebra k C) b a)
    (hj : A * J * A = A) (ha : A.map (mapDomainAlgHom k k π) = 0) : A = 0 := by
  have hr := rank_eq_of_innerInverse hc A J hj
  have hz : augmentationRank A = 0 := by
    unfold augmentationRank
    rw [← augmentation_mapDomain π, ha, Matrix.map_zero _ (map_zero _), regularMatrix_zero,
      rank_zero]
  rw [hz, zero_mul] at hr
  have he : LinearMap.range (regularMatrix A).mulVecLin = ⊥ := by
    refine (Submodule.eq_of_le_of_finrank_le bot_le ?_).symm
    exact hr.le.trans (Nat.zero_le _)
  obtain ⟨X, hx⟩ := exists_mul_of_regularImage_le (0 : Mat (MonoidAlgebra k C) a b) A
    (by rw [he]; exact bot_le)
  exact hx.symm.trans (Matrix.zero_mul _)

variable (f' : D' →* C') (r' : Fin q → C') (he' : Function.Bijective (cosetMap f' r'))
  (π : C →* C') (τ : D →* D') (hf : ∀ h, π (f h) = f' (τ h)) (hr : ∀ i, π (r i) = r' i)

include he he' hf hr in
omit [Fintype C] [Fintype C'] [CharP k p] in
theorem cosetMatrix_mapDomain (A : Mat (MonoidAlgebra k C) a b) :
    (cosetMatrix f r A).map (mapDomainAlgHom k k τ) =
      cosetMatrix f' r' (A.map (mapDomainAlgHom k k π)) :=
  Matrix.ext fun _ _ => cosetProjection_map _ _ _ _ π τ he he' hf hr _ _ _

include he he' hf hr in
omit [Fintype C] [Fintype C'] in
theorem eq_zero_of_quotientRestriction (hd : IsPGroup p D)
    (h : ∀ T : Mat (MonoidAlgebra k C') a b,
      T.map (mapDomainAlgHom k k (1 : C' →* Unit)) = 0 →
      ∀ J : Mat (MonoidAlgebra k D') (b * q) (a * q),
        cosetMatrix f' r' T * J * cosetMatrix f' r' T = cosetMatrix f' r' T → T = 0)
    (A : Mat (MonoidAlgebra k C) a b) (ha : A.map (mapDomainAlgHom k k (1 : C →* Unit)) = 0)
    (J : Mat (MonoidAlgebra k D) (b * q) (a * q))
    (hj : cosetMatrix f r A * J * cosetMatrix f r A = cosetMatrix f r A) : A = 0 := by
  have heq := cosetMatrix_mapDomain f r he f' r' he' π τ hf hr A
  have hm := congrArg (fun M => M.map (mapDomainAlgHom k k τ)) hj
  rw [Matrix.map_mul, Matrix.map_mul, heq] at hm
  have hz := h _ (by rw [augmentation_mapDomain, ha]) _ hm
  apply cosetMatrix_injective f r he
  rw [eq_zero_of_map_innerInverse hd τ _ _ hj (by rw [heq, hz]; ext; rfl)]
  ext
  rfl

end B0188
