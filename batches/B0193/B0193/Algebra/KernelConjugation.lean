module

public import B0193.Algebra.CoinvariantRank

public section

namespace B0193

theorem kernel_conjugation : Statements.KernelConjugation := by
  intro p hp G Q X _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π hπ hs e he
  let : CompactSpace (Multiplicative X) := ‹CompactSpace X›
  have hi : Continuous e.symm := by
    apply (he.isClosedMap.isQuotientMap he e.surjective).continuous_iff.mpr
    simp only [Function.comp_def, e.symm_apply_apply]
    exact continuous_id
  let j := π.ker.subtype.comp e.toMonoidHom
  have hj : Function.Injective j := Subtype.val_injective.comp e.injective
  have cj : Continuous j := continuous_subtype_val.comp he
  let a (g : G) : Multiplicative X →* π.ker :=
    ((MulAut.conj g).toMonoidHom.comp j).codRestrict π.ker (by
      intro x
      change π (g * (e x).val * g⁻¹) = 1
      rw [map_mul, map_mul, show π (e x).val = 1 from (e x).property, map_inv,
        mul_one, mul_inv_cancel])
  have ca : Continuous fun z : G × Multiplicative X => a z.1 z.2 := by
    apply Continuous.subtype_mk
    exact (continuous_fst.mul (cj.comp continuous_snd)).mul continuous_fst.inv
  have hl (g : G) := linear_of_continuous p (e.symm.toMonoidHom.comp (a g))
    (hi.comp (ca.comp (continuous_const.prodMk continuous_id)))
  choose b hb using hl
  have h (g : G) (x : X) : j (.ofAdd (b g x)) = g * j (.ofAdd x) * g⁻¹ := by
    rw [(hb g).2]
    change (e (e.symm (a g (.ofAdd x)))).val = _
    rw [e.apply_symm_apply]
    rfl
  have inj (x y : X) (hxy : j (.ofAdd x) = j (.ofAdd y)) : x = y :=
    Multiplicative.ofAdd.injective (hj hxy)
  have heq (g k : G) (hk : π g = π k) : b g = b k := by
    let u : π.ker := ⟨k⁻¹ * g, by simp [MonoidHom.mem_ker, hk]⟩
    obtain ⟨v, hv⟩ := e.surjective u
    have hv' : k * j v = g := by
      change k * (e v).val = g
      rw [hv]
      exact mul_inv_cancel_left _ _
    ext x
    apply inj
    rw [h, h, ← hv', mul_assoc k (j v), ← map_mul, mul_comm v, map_mul,
      mul_inv_rev, mul_assoc k, mul_assoc, mul_assoc, mul_inv_cancel_left]
  choose s ht using hs
  have hs' (g : G) : b (s (π g)) = b g := heq _ _ (ht _)
  let ρ : Q →* Module.End (PadicInt p) X :=
    { toFun := fun q => b (s q)
      map_one' := by
        rw [← map_one π, hs']
        ext x
        apply inj
        rw [h, one_mul, inv_one, mul_one]
        rfl
      map_mul' := by
        intro q r
        rw [heq (s (q * r)) (s q * s r) (by rw [ht, map_mul, ht, ht])]
        ext x
        apply inj
        change _ = j (.ofAdd (b (s q) (b (s r) x)))
        rw [h, h, h, mul_inv_rev]
        simp only [mul_assoc] }
  have hr (g : G) : ρ (π g) = b g := hs' g
  refine ⟨ρ, ⟨?_, fun g x => by rw [hr]; exact h g x⟩, ?_⟩
  · let f := fun z : G × X => (π z.1, z.2)
    have cf : Continuous f := (hπ.comp continuous_fst).prodMk continuous_snd
    have sf : Function.Surjective f := fun z =>
      ⟨(s z.1, z.2), Prod.ext (ht _) rfl⟩
    apply (cf.isClosedMap.isQuotientMap cf sf).continuous_iff.mpr
    simp only [Function.comp_def, f, hr]
    exact (continuous_toAdd.comp (hi.comp (ca.comp
      (continuous_fst.prodMk (continuous_ofAdd.comp continuous_snd))))).congr
        (fun z => ((hb z.1).2 z.2).symm)
  · rintro τ ⟨_, hτ⟩
    ext q x
    obtain ⟨g, rfl⟩ : ∃ g, π g = q := ⟨s q, ht q⟩
    apply inj
    rw [hr, h]
    exact hτ g x

end B0193
