module

public import B0192.CrossedProduct.Ultraproduct
public import B0192.LocallyIndicable.FiniteQuotients
public import B0192.CrossedProduct.LinnellHughesFree
public import B0192.Descent.Section

public section

namespace B0192

open Filter

universe u v

variable {P G K : Type u} [Group P] [Group G] [DivisionRing K] (p : P →* G)
    (hp : Function.Surjective p) {I : Type u} (l : Ultrafilter I)
    {H : I → Type u} [∀ i, Group (H i)] (q : ∀ i, P →* H i)
    (r : ∀ i, H i →* G) (hr : ∀ x, ∀ᶠ i in l, r i (q i x) = p x)
    (hk : ∀ x ∈ p.ker, ∀ᶠ i in l, q i x = 1)

include hp hr hk in
theorem CrossedProduct.exists_linnell_of_eventually (X : CrossedProduct K G)
    (h : ∀ i, ∀ Z : CrossedProduct K (H i), ∃ W : DivRep (Z.sub ⊤), Z.IsLinnell ⊤ W) :
    ∃ U : DivRep (X.sub ⊤), X.IsLinnell ⊤ U := by
  choose t ht using hp
  let s (i : I) (x : G) := q i (t x)
  have hs (x) : ∀ᶠ i in l, r i (s i x) = x :=
    (hr (t x)).mono fun _ hi => hi.trans (ht x)
  refine X.exists_linnell_of_sections l r s hs ?_ h
  intro x y
  have he : t x * t y * (t (x * y))⁻¹ ∈ p.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, ht, ht, ht, mul_inv_cancel]
  filter_upwards [hk _ he] with i hi
  rw [map_mul, map_inv, map_mul, mul_inv_eq_one] at hi
  exact hi

variable {Q : Type v} [Group Q] [Finite Q]

include hp in
theorem exists_linnell_of_finite_relations (X : CrossedProduct K G)
    (h : ∀ F : Finset P, (F : Set P) ⊆ p.ker →
      ∃ (B : Type u) (_ : Group B) (a : P →* B) (b : B →* G),
        (∀ x, b (a x) = p x) ∧ (∀ x ∈ F, a x = 1) ∧
        ∀ Z : CrossedProduct K B, ∃ W : DivRep (Z.sub ⊤), Z.IsLinnell ⊤ W) :
    ∃ U : DivRep (X.sub ⊤), X.IsLinnell ⊤ U := by
  classical
  let l := Ultrafilter.of (atTop : Filter (Finset P))
  choose B t a b hb ha he using fun F : Finset P =>
    h (F.filter fun x => x ∈ p.ker) (fun _ hx => (Finset.mem_filter.mp hx).2)
  refine CrossedProduct.exists_linnell_of_eventually p hp l a b
    (fun x => Eventually.of_forall fun i => hb i x) ?_ X he
  intro x hx
  filter_upwards [(eventually_ge_atTop ({x} : Finset P)).filter_mono (Ultrafilter.of_le _)]
    with F hF
  exact ha F x (Finset.mem_filter.mpr ⟨hF (Finset.mem_singleton_self x), hx⟩)

include hp in
theorem exists_locallyIndicable_kernel_of_finite_relations
    (h : ∀ F : Finset P, (F : Set P) ⊆ p.ker →
      ∃ (B : Type u) (_ : Group B) (a : P →* B) (b : B →* G) (d : B →* Q),
        (∀ x, b (a x) = p x) ∧ (∀ x ∈ F, a x = 1) ∧ IsLocallyIndicable d.ker) :
    ∃ d : G →* Q, IsLocallyIndicable d.ker := by
  classical
  let l := Ultrafilter.of (atTop : Filter (Finset P))
  choose B t a b d hb ha he using fun F : Finset P =>
    h (F.filter fun x => x ∈ p.ker) (fun _ hx => (Finset.mem_filter.mp hx).2)
  refine exists_locallyIndicable_kernel l p hp a b
    (fun x => Eventually.of_forall fun i => hb i x) ?_ d he
  intro x hx
  filter_upwards [(eventually_ge_atTop ({x} : Finset P)).filter_mono (Ultrafilter.of_le _)]
    with F hF
  exact ha F x (Finset.mem_filter.mpr ⟨hF (Finset.mem_singleton_self x), hx⟩)

include hp in
theorem isHughesFreeEmbeddable_of_finite_relations
    (h : ∀ F : Finset P, (F : Set P) ⊆ p.ker →
      ∃ (B : Type u) (_ : Group B) (a : P →* B) (b : B →* G),
        (∀ x, b (a x) = p x) ∧ (∀ x ∈ F, a x = 1) ∧ IsHughesFreeEmbeddable B) :
    IsHughesFreeEmbeddable G := by
  classical
  let l := Ultrafilter.of (atTop : Filter (Finset P))
  choose B t a b hb ha he using fun F : Finset P =>
    h (F.filter fun x => x ∈ p.ker) (fun _ hx => (Finset.mem_filter.mp hx).2)
  have hk (x) (hx : x ∈ p.ker) : ∀ᶠ F in l, a F x = 1 := by
    filter_upwards [(eventually_ge_atTop ({x} : Finset P)).filter_mono (Ultrafilter.of_le _)]
      with F hF
    exact ha F x (Finset.mem_filter.mpr ⟨hF (Finset.mem_singleton_self x), hx⟩)
  have hr (x) : ∀ᶠ i in l, b i (a i x) = p x := Eventually.of_forall fun i => hb i x
  have hi := locallyIndicable_of_eventually l p hp a b hr hk (fun _ => ⊤)
    (fun i => isLocallyIndicable_of_injective _ (⊤ : Subgroup (B i)).subtype_injective (he i).1)
    ⊤ (fun _ _ => Eventually.of_forall fun _ => Subgroup.mem_top _)
  let e : G ≃* (⊤ : Subgroup G) := Subgroup.topEquiv.symm
  refine ⟨isLocallyIndicable_of_injective e.toMonoidHom e.injective hi, fun K _ X => ?_⟩
  have hh (i) (Z : CrossedProduct K (B i)) : ∃ W : DivRep (Z.sub ⊤), Z.IsLinnell ⊤ W := by
    obtain ⟨W, hw⟩ := (he i).2 K Z
    exact ⟨W, Z.isLinnell_of_isHughesFree hw⟩
  obtain ⟨U, hu⟩ := CrossedProduct.exists_linnell_of_eventually p hp l a b hr hk X hh
  exact ⟨U, X.isHughesFree_of_isLinnell hi hu⟩

end B0192
