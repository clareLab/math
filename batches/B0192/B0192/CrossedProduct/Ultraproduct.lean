module

public import B0192.CrossedProduct.PartialSection
public import B0192.Sylvester.UltraproductIndependence
public import B0192.GraphRing.TransportRank
public import B0192.GraphRing.Injectivity

public section

namespace B0192.CrossedProduct

open Filter

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
    {I : Type u} (l : Ultrafilter I) {H : I → Type u} [∀ i, Group (H i)]
    (p : ∀ i, H i →* G) (s : ∀ i, G → H i)
    (hs : ∀ g, ∀ᶠ i in l, p i (s i g) = g)
    (Y : ∀ i, CrossedProduct K (H i)) (V : ∀ i, DivRep ((Y i).sub ⊤))

include hs in
theorem independentCosets_of_sections (hv : ∀ i, (Y i).IsLinnell ⊤ (V i))
    (U : DivRep (X.sub ⊤)) (e : U.D →+* ReducedProduct l (fun i => (V i).D))
    (he : ∀ g a, e (X.totalMap U (X.coeff a * X.unit g)) =
      reducedMap l (fun i => (V i).D)
        (fun i => (Y i).totalMap (V i) ((Y i).coeff a * (Y i).unit (s i g))))
    (M : Subgroup G) : X.IndependentCosets U M := by
  classical
  let D := fun i => (V i).D
  let F := fun i => (Y i).coefficientField (V i) (M.comap (p i))
  have h : ∀ a ∈ U.map '' {x : X.sub ⊤ | x.val ∈ X.sub M},
      ∃ x : ∀ i, F i, reducedMap l D (fun i => (x i).val) = e a := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨f, hf⟩ := X.sub_subset_termSet M hx
    let t (i : I) (g : M) := (Y i).coeff (f g) * ((Y i).unit (s i g) : (Y i).R)
    have ht (i) (g : M) (h : p i (s i g) = g) : t i g ∈ (Y i).sub (M.comap (p i)) := by
      refine mul_mem ((Y i).coeff_mem_sub _ _) ((Y i).unit_mem_sub ?_)
      rw [Subgroup.mem_comap, h]
      exact g.2
    let z (g : M) (i : I) := if p i (s i g) = g then (Y i).totalMap (V i) (t i g) else 0
    have hz (g i) : z g i ∈ F i := by
      by_cases h : p i (s i g) = g
      · rw [show z g i = (Y i).totalMap (V i) (t i g) from ite_eq_left h]
        exact Subfield.subset_closure ⟨(Y i).topInclusion (t i g), ht i g h, rfl⟩
      rw [show z g i = 0 from ite_eq_right h]
      exact zero_mem _
    refine ⟨fun i => ⟨(∑ g ∈ f.support, z g) i, ?_⟩, ?_⟩
    · rw [Finset.sum_apply]
      exact sum_mem fun g _ => hz g i
    change reducedMap l D (∑ g ∈ f.support, z g) = e (X.totalMap U x.val)
    rw [← hf, map_sum, map_finsuppSum, map_finsuppSum]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine Eq.trans ?_ (he g (f g)).symm
    apply (reducedMap_eq l D).mpr
    exact (hs g).mono fun i hi => ite_eq_left hi
  intro n g hg
  let r (a : Fin n) (i : I) : (⊤ : Subgroup (H i)) := ⟨s i (g a), Subgroup.mem_top _⟩
  let w (a : Fin n) (i : I) := (V i).map ((Y i).subUnit ⊤ (r a i))
  refine linearIndependent_of_ultraproduct l F e h _ w ?_ ?_
  · intro a
    have hh := he (g a) 1
    simp only [map_one, one_mul] at hh
    exact hh.symm
  have hr : ∀ᶠ i in l, ∀ a, p i (s i (g a)) = g a := eventually_all.mpr fun a => hs _
  filter_upwards [hr] with i hi
  refine (hv i).2.2 _ le_top n (fun a => r a i) ?_
  intro a b hab
  change p i (s i (g a) * (s i (g b))⁻¹) ∈ M at hab
  rw [map_mul, map_inv, hi, hi] at hab
  exact hg a b hab

include hs in
theorem exists_linnell_of_sections
    (hm : ∀ g h, ∀ᶠ i in l, s i g * s i h = s i (g * h))
    (h : ∀ i, ∀ Z : CrossedProduct K (H i), ∃ W : DivRep (Z.sub ⊤), Z.IsLinnell ⊤ W) :
    ∃ U : DivRep (X.sub ⊤), X.IsLinnell ⊤ U := by
  choose Z j hi hc hu using fun i => X.exists_pullback (p i)
  choose W hw using fun i => h i (Z i)
  let D := fun i => (W i).D
  let _ := ultraproductDivisionRing l D
  obtain ⟨f, hf⟩ := X.exists_reduced_ringHom (l : Filter I) p s hs hm Z j hi hc hu
    (fun i => (Z i).totalMap (W i))
  let B : DivRep (X.sub ⊤) := ⟨ReducedProduct l D, f.comp (X.sub ⊤).subtype⟩
  let U := X.coefficientRep B (le_refl ⊤)
  have he (M : Subgroup G) : X.IndependentCosets U M :=
    X.independentCosets_of_sections l p s hs Z W hw U
      (X.coefficientField B ⊤).subtype hf M
  exact ⟨U, X.injective_of_independentCosets_bot (he ⊥),
    X.isEpic_coefficientRep B (le_refl ⊤), fun M _ => he M⟩

end B0192.CrossedProduct
