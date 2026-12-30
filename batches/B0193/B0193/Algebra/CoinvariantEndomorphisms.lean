module

public import B0193.Algebra.CoinvariantRank
public import B0193.Algebra.CokernelComparison
public import B0193.Algebra.DerivedAction

public section

namespace B0193

private theorem linear_descent {p : ℕ} [Fact p.Prime] {G M : Type}
    [Group G] [TopologicalSpace G] [CompactSpace G]
    [AddCommGroup M] [Module (PadicInt p) M] [TopologicalSpace M] [T2Space M]
    [ContinuousSMul (PadicInt p) M] (q u : G →* Multiplicative M)
    (cq : Continuous q) (sq : Function.Surjective q) (cu : Continuous u)
    (h : q.ker ≤ u.ker) :
    ∃ F : Module.End (PadicInt p) M, Continuous F ∧ ∀ x, F (q x).toAdd = (u x).toAdd := by
  let : T2Space (Multiplicative M) := ‹T2Space M›
  let b := q.liftOfSurjective sq ⟨u, h⟩
  have hb (x : G) : b (q x) = u x :=
    q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv sq) _ x
  have cb : Continuous b := by
    apply (cq.isClosedMap.isQuotientMap cq sq).continuous_iff.mpr
    simp only [Function.comp_def, hb]
    exact cu
  obtain ⟨F, cf, hf⟩ := linear_of_continuous p b cb
  exact ⟨F, cf, fun x => (hf _).trans (congrArg Multiplicative.toAdd (hb x))⟩

theorem coinvariant_endomorphisms : Statements.CoinvariantEndomorphisms := by
  intro p hp G V X W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ρ cρ sρ e ce w cw r hr f cf hf D M R k b
  obtain ⟨_, a, ca, ha, fg, _, ⟨eqv⟩, _⟩ := coinvariant_rank p G V X W ρ cρ sρ e ce w cw
  obtain ⟨ht, q, hq, cq, sq, hker⟩ := closed_coinvariants p G X ρ.ker e ce
  let : CompactSpace ρ.ker := isCompact_iff_compactSpace.mp (closed_kernel ρ cρ).isCompact
  let C := (commutator G).topologicalClosure
  let v := w.toMonoidHom.comp (QuotientGroup.mk' C)
  have cv : Continuous v := cw.comp QuotientGroup.continuous_mk
  have sv : Function.Surjective v := w.surjective.comp (QuotientGroup.mk'_surjective C)
  have hv (x : G) : x ∈ v.ker ↔ x ∈ C := by
    change w (QuotientGroup.mk x) = 1 ↔ _
    rw [map_eq_one_iff w w.injective, QuotientGroup.eq_one_iff]
  have hq' (x : ρ.ker) : (q x).toAdd = k x := by
    obtain ⟨y, rfl⟩ := e.surjective x
    unfold k
    rw [e.symm_apply_apply]
    exact congrArg Multiplicative.toAdd (hq y.toAdd)
  have hak (x : ρ.ker) : a (k x) = b x.val := by
    unfold k
    rw [ha, ofAdd_toAdd, e.apply_symm_apply]
  have sk : Function.Surjective k := by
    intro x
    obtain ⟨y, hy⟩ := sq (.ofAdd x)
    exact ⟨y, (hq' y).symm.trans (congrArg Multiplicative.toAdd hy)⟩
  have sb : Function.Surjective b := Multiplicative.toAdd.surjective.comp sv
  have hdiff (i : ℕ) (x : G) : f i x * x⁻¹ ∈ ρ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hf, mul_inv_cancel]
  let u (i : ℕ) := ((f i).comp ρ.ker.subtype).codRestrict ρ.ker
    (fun x => (hf i x.val).trans x.property)
  have hd (i : ℕ) (x : ρ.ker) (hx : x.val ∈ C) : q (u i x) = q x := by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, hker]
    exact derived_action G ρ.ker (f i) (cf i) (hdiff i) x.val hx
  have hqle (i : ℕ) : q.ker ≤ (q.comp (u i)).ker := by
    intro x hx
    exact (hd i x (Subgroup.topologicalClosure_mono
      (Subgroup.commutator_mono le_rfl le_top) ((hker x).mp hx))).trans hx
  have hvle (i : ℕ) : v.ker ≤ (v.comp (f i)).ker := by
    let : T2Space (Multiplicative W) := ‹T2Space W›
    intro x hx
    apply Subgroup.topologicalClosure_minimal _
      (Group.Abelianization.commutator_le_ker (v.comp (f i)))
      (isClosed_eq (cv.comp (cf i)) (continuous_const (y := 1))) ((hv x).mp hx)
  choose F cF eF using fun i => linear_descent (p := p) q (q.comp (u i)) cq sq
    (cq.comp (((cf i).comp continuous_subtype_val).subtype_mk _)) (hqle i)
  choose H cH eH using fun i => linear_descent (p := p) v (v.comp (f i)) cv sv
    (cv.comp (cf i)) (hvle i)
  have Fk (i : ℕ) (x : ρ.ker) : F i (k x) = k (u i x) := by
    rw [← hq', ← hq']
    exact eF i x
  have Hb (i : ℕ) (x : G) : H i (b x) = b (f i x) := eH i x
  have comm (i : ℕ) (x : M) : a (F i x) = H i (a x) := by
    obtain ⟨z, rfl⟩ := sk x
    rw [Fk, hak, hak, Hb]
    rfl
  have fixed (i : ℕ) (x : M) (hx : x ∈ LinearMap.ker a) : F i x = x := by
    obtain ⟨z, rfl⟩ := sk x
    rw [LinearMap.mem_ker, hak] at hx
    rw [Fk, ← hq', ← hq']
    exact congrArg Multiplicative.toAdd (hd i z ((hv z.val).mp hx))
  have mod_range (i : ℕ) (y : W) : H i y - y ∈ LinearMap.range a := by
    obtain ⟨z, rfl⟩ := sb y
    refine ⟨k ⟨_, hdiff i z⟩, ?_⟩
    rw [hak, Hb]
    change (v (f i z * z⁻¹)).toAdd = (v (f i z)).toAdd - (v z).toAdd
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv, sub_eq_add_neg]
  refine ⟨a, F, H, ca, hak, fun i => ⟨cF i, cH i, ?_, Hb i, comm i, fixed i,
    mod_range i⟩, ?_⟩
  · intro x y he
    rw [Fk, show u i x = y from Subtype.ext he]
  have nz : (r : R) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  refine cokernel_comparison p M W a _ _ fg (Module.Finite.equiv eqv.symm) ?_
    ⟨r, nz, ?_⟩ ⟨1, r, one_ne_zero, nz, ?_⟩
  · intro x
    simp only [LinearMap.sum_apply, map_sum, comm]
  · intro x hx
    exact ⟨x, by simp only [LinearMap.sum_apply, fun i => fixed i x hx, Finset.sum_const,
      Finset.card_range, Nat.cast_smul_eq_nsmul]⟩
  · intro y
    have h := (LinearMap.range a).sum_mem
      (t := Finset.range r) (fun i _ => mod_range i y)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range] at h
    rw [one_smul, Nat.cast_smul_eq_nsmul, LinearMap.sum_apply]
    exact h

end B0193
