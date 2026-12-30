module

public import B0192.CrossedProduct.QuotientComparison

public section

namespace B0192

universe u

namespace CrossedProduct

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
    {N : Subgroup G} [N.Normal] [N.FiniteIndex] {B : DivRep (X.sub N)}
    {s : G ⧸ N → G} {Y : CrossedProduct B.D (G ⧸ N)}

theorem exists_quotient_equiv_of_linnell (hb : X.IsHughesFree N B)
    (hs : ∀ a, (s a : G ⧸ N) = a) (q : X.R →+* Y.R)
    (hq : ∀ x : X.sub N, q x.val = Y.coeff (B.map x))
    (hu : ∀ a, q (X.unit (s a)) = Y.unit a) {i : DivRep (X.sub ⊤)} (hi : X.IsLinnell ⊤ i) :
    ∃ e : Y.R ≃+* i.D, ∀ x : X.sub ⊤, e (q x.val) = i.map x := by
  classical
  let _ := Fintype.ofFinite (G ⧸ N)
  let F := X.coefficientField i N
  let A := X.coefficientRep i (show N ≤ ⊤ from le_top)
  have ha : X.IsHughesFree N A :=
    X.isHughesFree_of_isLinnell hb.1 (X.isLinnell_coefficientRep le_top hi)
  obtain ⟨e, he, _⟩ := X.exists_unique_ringEquiv_of_isHughesFree hb ha
  let p := F.subtype.comp e.toRingHom
  let f := X.totalMap i
  have hp (x : X.sub N) : f x.val = p (B.map x) :=
    congrArg F.subtype (he x).symm
  obtain ⟨j, hj, hj'⟩ := X.exists_quotient_lift hb hs q hq hu p f hp
  obtain ⟨hl, ht⟩ := X.section_basis hi s hs
  have hinj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).mpr fun x hx => ?_
    obtain ⟨z, rfl⟩ := Y.bijective.2 x
    rw [map_finsuppSum] at hx
    have hh := linearIndependent_iff'.mp hl z.support (fun a => e (z a)) (by
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hx
      exact (hj a (z a)).symm)
    apply Finset.sum_eq_zero
    intro a h
    have hz : z a = 0 := e.injective ((hh a h).trans (map_zero e).symm)
    simp [hz]
  have hsurj : Function.Surjective j := by
    intro x
    have hx : x ∈ Submodule.span F
        (Set.range fun a => i.map (X.subUnit ⊤ ⟨s a, Subgroup.mem_top _⟩)) :=
      ht.symm ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
    refine ⟨∑ a, Y.coeff (e.symm (c a)) * Y.unit a, ?_⟩
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hc
    rw [hj]
    exact congrArg (fun z : F => z.val * f (X.unit (s a))) (e.apply_symm_apply (c a))
  exact ⟨RingEquiv.ofBijective j ⟨hinj, hsurj⟩, fun x => hj' x.val⟩

end CrossedProduct

theorem finiteExtensionDivision : FiniteExtensionDivision.{u} := by
  intro G K _ _ N _ _ X B hb s hs Y q hq hu
  have he := fun i => X.exists_quotient_equiv_of_linnell hb hs q hq hu (i := i)
  refine ⟨⟨?_, X.hasUniqueLinnell_of_quotient_domain hb hs q hq hu⟩, he⟩
  rintro ⟨i, hi, _⟩
  obtain ⟨e, _⟩ := he i hi
  constructor
  intro x y h
  have hz : e x * e y = 0 := by rw [← map_mul, h, map_zero]
  exact (mul_eq_zero.mp hz).imp (map_eq_zero_iff e e.injective).mp
    (map_eq_zero_iff e e.injective).mp


end B0192
