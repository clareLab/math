module

public import B0182.Nilspace.DynamicalCubes
public import B0182.Coupling.Support
public import B0182.Range.Criteria

@[expose] public section

namespace B0182

open MeasureTheory

variable {Γ X Z : Type*} [AddCommGroup Γ] [Countable Γ]
  [MeasurableSpace X] [AddAction Γ X] [MeasurableConstVAdd Γ X] {μ : Measure X}
  (herg : Statements.IsErgodicAction Γ μ)

include herg

theorem ae_exists_vadd_mem_of_measure_ne_zero {s : Set X} (hs : MeasurableSet s)
    (hμ : μ s ≠ 0) : ∀ᵐ x ∂μ, ∃ γ : Γ, γ +ᵥ x ∈ s := by
  let A := ⋃ γ : Γ, (γ +ᵥ ·) ⁻¹' s
  have hm : MeasurableSet A := MeasurableSet.iUnion fun γ => measurable_const_vadd γ hs
  have ha (x : X) : x ∈ A ↔ ∃ γ : Γ, γ +ᵥ x ∈ s := Set.mem_iUnion
  have hi (γ : Γ) : (γ +ᵥ ·) ⁻¹' A = A := by
    ext x
    rw [Set.mem_preimage, ha, ha]
    constructor
    · rintro ⟨δ, h⟩
      exact ⟨δ + γ, by rwa [add_vadd]⟩
    · rintro ⟨δ, h⟩
      exact ⟨δ - γ, by rwa [← add_vadd, sub_add_cancel]⟩
  rcases herg A hm (fun γ => by rw [hi γ]) with h | h
  · have hsA : s ⊆ A := fun x hx => (ha x).2 ⟨0, by rwa [zero_vadd]⟩
    exact (hμ (measure_mono_null hsA h)).elim
  · exact (show ∀ᵐ x ∂μ, x ∈ A from h).mono fun x hx => (ha x).1 hx

variable [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [AddAction Γ Z]
  {π : X → Z} (hπ : Measurable π) (he : ∀ γ : Γ, ∀ᵐ x ∂μ, π (γ +ᵥ x) = γ +ᵥ π x)
  (hs : (μ.map π).support = Set.univ)

include hπ he hs

theorem dense_vadd_pairs : Dense {q : Z × Z | ∃ γ : Γ, γ +ᵥ q.1 = q.2} := by
  intro q
  rw [mem_closure_iff]
  intro W hW hq
  obtain ⟨U, V, hu, hv, hqu, hqv, huv⟩ := isOpen_prod_iff.1 hW q.1 q.2 hq
  have hpos : ∀ (z : Z) (A : Set Z), IsOpen A → z ∈ A → μ (π ⁻¹' A) ≠ 0 := by
    intro z A hA hz
    rw [← Measure.map_apply hπ hA.measurableSet]
    exact ((Measure.mem_support_iff_forall z).1 (by rw [hs]; trivial)
      A (hA.mem_nhds hz)).ne'
  have ha := ae_exists_vadd_mem_of_measure_ne_zero herg (hπ hv.measurableSet) (hpos _ _ hv hqv)
  have he' : ∀ᵐ x ∂μ, ∀ γ : Γ, π (γ +ᵥ x) = γ +ᵥ π x := ae_all_iff.2 he
  by_contra hn
  apply hpos _ _ hu hqu
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ha, he'] with x hx hxe
  intro hxu
  obtain ⟨γ, hγ⟩ := hx
  exact hn ⟨(π x, π (γ +ᵥ x)), huv ⟨hxu, hγ⟩, γ, (hxe γ).symm⟩

theorem mem_dynamicalCubes_one (c : (Fin 1 → Fin 2) → Z) :
    c ∈ dynamicalCubes Γ 1 := by
  let F : Z × Z → (Fin 1 → Fin 2) → Z := fun q v => if v 0 = 1 then q.2 else q.1
  have hF : Continuous F := by
    refine continuous_pi fun v => ?_
    by_cases h : v 0 = 1
    · simpa [F, h] using (continuous_snd : Continuous (Prod.snd : Z × Z → Z))
    · simpa [F, h] using (continuous_fst : Continuous (Prod.fst : Z × Z → Z))
  have hsub : {q : Z × Z | ∃ γ : Γ, γ +ᵥ q.1 = q.2} ⊆ F ⁻¹' dynamicalCubes Γ 1 := by
    rintro ⟨x, y⟩ ⟨γ, h⟩
    change γ +ᵥ x = y at h
    subst y
    refine subset_closure ⟨x, 0, fun _ => γ, ?_⟩
    funext v
    simp only [F, B0058.parallelepiped, Fin.sum_univ_one]
    generalize v 0 = b
    fin_cases b <;> simp
  have h := closure_minimal hsub (isClosed_closure.preimage hF)
    (dense_vadd_pairs herg hπ he hs (c 0, c 1))
  have e : F (c 0, c 1) = c := by
    funext v
    have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
    conv => rhs; rw [hv]
    simp only [F]
    generalize v 0 = b
    fin_cases b <;> rfl
  exact e ▸ (show F (c 0, c 1) ∈ dynamicalCubes Γ 1 from h)

end B0182
