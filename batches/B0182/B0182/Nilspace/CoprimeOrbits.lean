module

public import B0182.Nilspace.OrbitClosure
public import B0182.Nilspace.TranslationOrder

@[expose] public section

namespace B0182

open B0058 B0058.Nilspace B0063.Nilspace Function

variable {Γ Z : Type*} [AddCommGroup Γ] [AddAction Γ Z] [TopologicalSpace Z]
  [CompactSpace Z] [T2Space Z] {N : Nilspace Z} {k : ℕ}

omit [CompactSpace Z] [T2Space Z] in
theorem isClosed_setOf_translation (h : HasClosedCubes N) :
    IsClosed {f : Z → Z | IsTranslationOfHeight N 1 f} := by
  simp only [IsTranslationOfHeight, Set.ofPred_forall]
  refine isClosed_iInter fun n => isClosed_iInter fun c => isClosed_iInter fun _ => ?_
  apply (h.isClosed_cubeOn (Fin 1 ⊕ Fin n)).preimage
  refine continuous_pi fun v => ?_
  by_cases hv : ∀ a, v (Sum.inl a) = 1
  · simp only [arrow_of_forall hv]
    exact continuous_apply _
  · simp only [arrow_of_not hv]
    exact continuous_const

variable (hc : ∀ γ : Γ, Continuous fun x : Z => γ +ᵥ x)
  (he : ∀ n, N.cube n = dynamicalCubes Γ n) (hk : N.IsStep k)
  (H : AddSubgroup Γ) (z : Z)

include hc he hk

theorem exists_nilspace_orbitClosure :
    let _ := orbitClosureAction H z hc
    ∃ M : Nilspace (orbitClosure H z), M.IsStep k ∧ ∀ n, M.cube n = dynamicalCubes H n := by
  intro act
  have hu : ∀ c ∈ dynamicalCubes (Z := orbitClosure H z) H (k + 1),
      ∀ d ∈ dynamicalCubes H (k + 1), (∀ v, v ≠ 1 → c v = d v) → c = d := by
    intro c h1 d h2 h
    have hc' := orbitClosure_cube_mem H z hc c h1
    have hd' := orbitClosure_cube_mem H z hc d h2
    rw [← he] at hc' hd'
    have hcd := hk _ hc' _ hd' fun v hv => congrArg Subtype.val (h v hv)
    exact funext fun v => Subtype.ext (congrFun hcd v)
  have hd := denseRange_orbitClosure H z hc
  have ha := continuous_vadd_orbitClosure H z hc
  let M : Nilspace (orbitClosure H z) :=
    { cube := dynamicalCubes H
      comp_mem := fun _ hφ _ hmem => comp_mem_dynamicalCubes _ hφ hmem
      ergodic := mem_dynamicalCubes_one_of_denseRange hd
      corner_completion := fun _ c h =>
        dynamicalCornerCompletion_of_unique_completion ha hu hd c h }
  exact ⟨M, hu, fun _ => rfl⟩

theorem exists_translation_of_mem_orbitClosure {a : ℕ} [NeZero a]
    (ha : ∀ γ ∈ H, a • γ = 0) {y : Z} (hy : y ∈ orbitClosure H z) :
    ∃ f : Z → Z, IsTranslationOfHeight N 1 f ∧ f^[a ^ k] z = z ∧ f z = y := by
  let : AddAction H (orbitClosure H z) := orbitClosureAction H z hc
  obtain ⟨M, hm, hM⟩ := exists_nilspace_orbitClosure hc he hk H z
  let S := (Z → Z) × (orbitClosure H z → orbitClosure H z)
  let r : H → S := fun γ => (fun x => γ.val +ᵥ x, fun x => γ +ᵥ x)
  let p := fun s : S => s.1 z
  have hp : Continuous p := (continuous_apply z).comp continuous_fst
  have hs : IsClosed (p '' closure (Set.range r)) := (isClosed_closure.isCompact.image hp).isClosed
  have hy' : y ∈ p '' closure (Set.range r) := by
    refine closure_minimal ?_ hs hy
    rintro _ ⟨γ, rfl⟩
    exact ⟨r γ, subset_closure (Set.mem_range_self _), rfl⟩
  obtain ⟨s, hs', hsy⟩ := hy'
  have hf : IsTranslationOfHeight N 1 s.1 := by
    refine closure_minimal ?_
      ((isClosed_setOf_translation (hasClosedCubes_of_dynamicalCubes he)).preimage
        (continuous_fst (Y := orbitClosure H z → orbitClosure H z))) hs'
    rintro _ ⟨γ, rfl⟩
    exact isTranslationOfHeight_of_dynamicalCubes he _ (hc γ.val)
  have hg : IsTranslationOfHeight M 1 s.2 := by
    refine closure_minimal ?_
      ((isClosed_setOf_translation (hasClosedCubes_of_dynamicalCubes hM)).preimage
        (continuous_snd (X := Z → Z))) hs'
    rintro _ ⟨γ, rfl⟩
    exact isTranslationOfHeight_of_dynamicalCubes hM _ (continuous_vadd_orbitClosure H z hc γ)
  have hfg : Semiconj Subtype.val s.2 s.1 := by
    intro x
    have hclosed : IsClosed {b : S | (b.2 x).val = b.1 x.val} :=
      isClosed_eq (continuous_subtype_val.comp ((continuous_apply x).comp continuous_snd))
        ((continuous_apply x.val).comp continuous_fst)
    exact closure_minimal (by rintro _ ⟨γ, rfl⟩; rfl) hclosed hs'
  have ht : ∀ γ : H, a • γ = 0 := fun γ => Subtype.ext (ha γ γ.property)
  have hw := isWeaklyHomogeneous_of_dynamicalCubes ht hM
  let x : orbitClosure H z := ⟨z, mem_orbitClosure H z⟩
  have hx := iterate_eq_of_isWeaklyHomogeneous k hm hw hg x
  exact ⟨s.1, hf, (hfg.iterate_right (a ^ k) x).symm.trans (congrArg Subtype.val hx), hsy⟩

theorem eq_of_mem_orbitClosure_of_coprime (K : AddSubgroup Γ) {a b : ℕ} [NeZero a] [NeZero b]
    (hab : Nat.Coprime a b) (ha : ∀ γ ∈ H, a • γ = 0) (hb : ∀ γ ∈ K, b • γ = 0)
    {y : Z} (hy : y ∈ orbitClosure H z) (hy' : y ∈ orbitClosure K z) : y = z := by
  obtain ⟨f, hf, hfx, rfl⟩ := exists_translation_of_mem_orbitClosure hc he hk H z ha hy
  obtain ⟨g, hg, hgx, hg'⟩ := exists_translation_of_mem_orbitClosure hc he hk K z hb hy'
  exact eq_of_coprime_iterates k hk hf hg ((hab.pow_left k).pow_right k) z hfx hgx hg'.symm

end B0182
