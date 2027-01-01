module

public import B0198.RamifiedCharacters.Descent.Transfer

public section

namespace B0198.RamifiedCharacters

theorem orbit_representatives {G I : Type} [Group G] [MulAction G I] (K : Subgroup G) :
    ∃ (a : I → I) (u : I → G), (∀ i, u i ∈ K) ∧ (∀ i, u i • a i = i) ∧
      ∀ k ∈ K, ∀ i, a (k • i) = a i := by
  let O : I → {S : Set I // S.Nonempty} := fun i =>
    ⟨{j | ∃ g ∈ K, g • j = i}, i, 1, K.one_mem, one_smul G i⟩
  let p : {S : Set I // S.Nonempty} → I := fun S => S.property.choose
  have hex (i : I) : ∃ g ∈ K, g • p (O i) = i := (O i).property.choose_spec
  choose u hu he using hex
  refine ⟨fun i => p (O i), u, hu, he, ?_⟩
  intro k hk i
  apply congrArg p
  apply Subtype.ext
  ext j
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨k⁻¹ * g, K.mul_mem (K.inv_mem hk) hg, by rw [mul_smul, h, inv_smul_smul]⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨k * g, K.mul_mem hk hg, by rw [mul_smul, h]⟩

theorem transfer_restriction : Statements.TransferRestriction := by
  intro G I M _ _ _ _ _ H K r z hr hz hK
  obtain ⟨a, u, hu, he, ha⟩ := orbit_representatives (I := I) K
  let b := fun i => inducedCochain r z (u i) (a i)
  refine ⟨-(∑ i, b i), ?_⟩
  intro k hk
  have hi (i : I) : inducedCochain r z k i = b (k • i) - k • b i := by
    let d := (u (k • i))⁻¹ * (k * u i)
    have hd : d ∈ K := K.mul_mem (K.inv_mem (hu _)) (K.mul_mem hk (hu i))
    have hfix : d • a i = a i := by
      unfold d
      rw [mul_smul, mul_smul, he, ← ha k hk i]
      exact inv_smul_eq_iff.mpr (he _).symm
    have hzero : inducedCochain r z d (a i) = 0 := by
      simp [inducedCochain, transition, hfix, hK d hd _ hfix]
    have h := induced_mul hr hz (u (k • i)) d (a i)
    have hd' : u (k • i) * d = k * u i := mul_inv_cancel_left _ _
    rw [hd', induced_mul hr hz, he, hfix, hzero, smul_zero, add_zero] at h
    apply eq_sub_iff_add_eq.mpr
    unfold b
    rw [ha k hk]
    exact h
  unfold transfer
  simp only [hi, Finset.sum_sub_distrib, sum_action, smul_neg, Finset.smul_sum]
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_neg, add_comm]

end B0198.RamifiedCharacters
