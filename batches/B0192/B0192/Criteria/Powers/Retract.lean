module

public import B0192.Complex.FundamentalGroup
public import B0192.GraphRing.FiniteFactors
public import B0192.Tree.PowerRelation

public section

namespace B0192

universe u

theorem PolygonalComplex.exists_retraction (X : PolygonalComplex.{u}) (x : X.V) :
    ∃ r : X.Presentation Set.univ →* X.FundamentalGroup x,
      ∀ a : X.FundamentalGroup x, r a.val = a := by
  obtain ⟨f, hf⟩ := PathClass.loop_evaluation X Set.univ x
  obtain ⟨e, he⟩ := PathClass.exists_equiv_loops X Set.univ x
  refine ⟨e.symm.toMonoidHom.comp f, ?_⟩
  rintro ⟨_, p, rfl⟩
  change e.symm (f (X.projection Set.univ p.word)) = _
  rw [hf, ← he, e.symm_apply_apply]

variable {A B C D G P : Type u} [Group A] [Group B] [Group C] [Group D] [Group P] [Group G]

theorem exists_coprod_retraction (i : A →* C) (j : B →* D) (r : C →* A) (s : D →* B)
    (hr : ∀ a, r (i a) = a) (hs : ∀ b, s (j b) = b) :
    ∀ x, coprodMap r s (coprodMap i j x) = x := by
  intro x
  induction x using Monoid.Coprod.induction_on with
  | inl a => exact congrArg Monoid.Coprod.inl (hr a)
  | inr b => exact congrArg Monoid.Coprod.inr (hs b)
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]

theorem exists_power_retraction (i : P →* G) (r : G →* P) (hr : ∀ x, r (i x) = x)
    (w : P) (n : ℕ) :
    let N := Subgroup.normalClosure {w ^ n}
    let M := Subgroup.normalClosure {i w ^ n}
    ∃ (a : (P ⧸ N) →* (G ⧸ M)) (b : (G ⧸ M) →* (P ⧸ N)), Function.Injective a ∧
      b (QuotientGroup.mk (i w)) = QuotientGroup.mk w := by
  intro N M
  let p := QuotientGroup.mk' N
  let q := QuotientGroup.mk' M
  have h₁ : N ≤ (q.comp i).ker := by
    apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply,
      map_pow i]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have h₂ : M ≤ (p.comp r).ker := by
    apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply,
      map_pow r, hr]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  let a := QuotientGroup.lift N (q.comp i) h₁
  let b := QuotientGroup.lift M (p.comp r) h₂
  have h : Function.LeftInverse b a := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    exact congrArg p (hr y)
  exact ⟨a, b, h.injective, congrArg p (hr w)⟩

end B0192
