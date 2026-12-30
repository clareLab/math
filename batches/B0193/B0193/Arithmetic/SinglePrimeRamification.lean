module

public import B0193.Arithmetic.InertiaAbelianization
public import B0193.Algebra.SubgroupAbelianization

public section

namespace B0193

theorem single_prime_ramification : Statements.SinglePrimeRamification := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ P _ G hP
  let D := Multiplicative (Fin d → PadicInt p)
  let : T2Space D := inferInstanceAs (T2Space (Fin d → PadicInt p))
  let I := P.inertia G
  let H := π.ker
  let S := ordinaryRelations K Ω
  let U := unramifiedKernel K Ω p H
  let X := unramifiedModule K Ω p H
  let N := U.map H.subtype
  have hi : (I : Set G) ⊆ S := fun _ hx => .inl ((absolute_inertia K Ω P).2.2.2 hx)
  constructor
  · intro h
    have ht : I.map π = ⊤ := by
      apply top_unique
      intro a _
      obtain ⟨x, rfl⟩ := sπ a
      exact inertia_abelianization π cπ sπ P hP h π cπ (fun y _ => y.property) x
    refine ⟨ht, ?_⟩
    obtain ⟨h₁, h₂, h₃, μ, cμ, _⟩ := unramified_module p K Ω H (closed_kernel π cπ)
    let : CompactSpace X := h₁
    let : T2Space X := h₂
    let : TotallyDisconnectedSpace X := h₃
    let : Module (PadicInt p) X := μ
    let : ContinuousSMul (PadicInt p) X := cμ
    obtain ⟨hn, hN, q, cq, sq, hq, ⟨e, ce, _, _⟩, inj⟩ :=
      unramified_extension p K Ω D π cπ sπ
    have : N.Normal := hn
    have : IsClosed (N : Set G) := hN
    let B := G ⧸ N
    let f := QuotientGroup.mk' N
    let J := I.map f
    have hj : Function.Bijective (q.comp J.subtype) := by
      constructor
      · intro x y he
        exact Subtype.ext (inj I hi x.property y.property he)
      · intro a
        obtain ⟨x, hx, rfl⟩ := show a ∈ I.map π from ht.symm ▸ Subgroup.mem_top a
        exact ⟨⟨f x, x, hx, rfl⟩, DFunLike.congr_fun hq x⟩
    have : IsClosed ((commutator B).topologicalClosure : Set B) :=
      Subgroup.isClosed_topologicalClosure _
    let a : B →* TopologicalAbelianization B := QuotientGroup.mk' _
    have ca : Continuous (a.comp f) := QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk
    have ha : U ≤ (a.comp f).ker.comap H.subtype := by
      intro x hx
      have he : f x.val = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨x, hx, rfl⟩
      change a (f x.val) = 1
      rw [he, map_one]
    have hq' : Function.Injective q := by
      apply (subgroup_abelianization p d B X q cq sq e ce J hj).mp
      intro z
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective z
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N b
      obtain ⟨y, hy, he⟩ := inertia_abelianization π cπ sπ P hP h (a.comp f) ca ha x
      exact ⟨⟨f y, y, hy, rfl⟩, he⟩
    refine ⟨fun x y => ?_⟩
    apply Additive.toMul.injective
    apply e.injective
    exact Subtype.ext (hq' ((MonoidHom.mem_ker.mp (e x.toMul).property).trans
      (MonoidHom.mem_ker.mp (e y.toMul).property).symm))
  · rintro ⟨ht, hs⟩
    have hu := (abelian_pro_p_map p H G (H.subtype ⁻¹' S) S H.subtype
      continuous_subtype_val (fun _ hx => hx)).1
    apply top_unique
    intro x _
    obtain ⟨y, hy, he⟩ := show π x ∈ I.map π from ht.symm ▸ Subgroup.mem_top _
    let z : H := ⟨x * y⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]⟩
    have hz : z ∈ U := (QuotientGroup.eq_one_iff z).mp
      (congrArg Additive.toMul (hs.elim (.ofMul (QuotientGroup.mk z)) 0))
    have hx : x * y⁻¹ ∈ abelianProPKernel p S := hu hz
    exact (inv_mul_cancel_right x y) ▸
      (abelianProPKernel p S).mul_mem hx ((abelian_pro_p_quotient p G S).2.1 (hi hy))

end B0193
