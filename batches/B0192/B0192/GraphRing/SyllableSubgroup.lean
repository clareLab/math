module

public import B0192.GraphRing.RelatorHeight

@[expose] public section

namespace B0192

open Monoid.Coprod

universe u

variable {A B : Type u} [Group A] [Group B]

def syllableInclusion (U : Subgroup A) (V : Subgroup B) :
    Monoid.Coprod U V →* Monoid.Coprod A B :=
  lift (inl.comp U.subtype) (inr.comp V.subtype)

theorem syllableInclusion_word (U : Subgroup A) (V : Subgroup B) (M : List (U × V)) :
    syllableInclusion U V (coprodWord M) =
      coprodWord (M.map fun x => (x.1.val, x.2.val)) := by
  induction M with
  | nil => exact map_one _
  | cons x M ih =>
    rw [List.map_cons]
    unfold coprodWord at *
    rw [alternatingProduct_cons, alternatingProduct_cons, map_mul, map_mul, ih]
    rfl

theorem closure_subgroup_generators {X Y : Type u} (L : List X) (p : X → A)
    (U : Subgroup A) (hu : U = Subgroup.closure (p '' {x | x ∈ L}))
    (f : {x // x ∈ L} → Y) (g : Y → U)
    (h : ∀ x, (g (f x)).val = p x.val) :
    Subgroup.closure (g '' {x | x ∈ L.attach.map f}) = ⊤ := by
  apply Subgroup.map_injective U.subtype_injective
  rw [MonoidHom.map_closure, Subgroup.map_top, Subgroup.range_subtype]
  refine Eq.trans ?_ hu.symm
  apply congrArg Subgroup.closure
  ext a
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    exact ⟨x.val, x.2, (h x).symm⟩
  rintro ⟨x, hx, rfl⟩
  let z : {x // x ∈ L} := ⟨x, hx⟩
  exact ⟨g (f z), ⟨f z, List.mem_map.mpr ⟨z, List.mem_attach _ _, rfl⟩, rfl⟩, h z⟩

theorem exists_syllable_subgroups (L : List (A × B)) :
    ∃ (U : Subgroup A) (V : Subgroup B) (M : List (U × V)),
      M.map (fun x => (x.1.val, x.2.val)) = L ∧
      Subgroup.closure (Prod.fst '' {x | x ∈ M}) = ⊤ ∧
      Subgroup.closure (Prod.snd '' {x | x ∈ M}) = ⊤ ∧
      U.FG ∧ V.FG := by
  let U := Subgroup.closure (Prod.fst '' {x | x ∈ L})
  let V := Subgroup.closure (Prod.snd '' {x | x ∈ L})
  let f (x : {x // x ∈ L}) : U × V :=
    (⟨x.val.1, Subgroup.subset_closure ⟨x.val, x.2, rfl⟩⟩,
      ⟨x.val.2, Subgroup.subset_closure ⟨x.val, x.2, rfl⟩⟩)
  have hf := List.finite_toSet L
  refine ⟨U, V, L.attach.map f, ?_,
    closure_subgroup_generators L Prod.fst U rfl f Prod.fst (fun _ => rfl),
    closure_subgroup_generators L Prod.snd V rfl f Prod.snd (fun _ => rfl),
    (Subgroup.fg_iff _).mpr ⟨_, rfl, hf.image Prod.fst⟩,
    (Subgroup.fg_iff _).mpr ⟨_, rfl, hf.image Prod.snd⟩⟩
  rw [List.map_map]
  change L.attach.map Subtype.val = L
  exact List.attach_map_subtype_val L

theorem exists_cyclic_cover_of_mixed_word (hA : IsLocallyIndicable A)
    (hB : IsLocallyIndicable B) {w : Monoid.Coprod A B}
    (hl : ∀ a, ¬ IsConj w (inl a)) (hr : ∀ b, ¬ IsConj w (inr b))
    (hw : ∀ (y : Monoid.Coprod A B) (m : ℕ), 2 ≤ m → w ≠ y ^ m) :
    ∃ (U : Subgroup A) (V : Subgroup B) (M : List (U × V))
      (χ : Monoid.Coprod U V →* Multiplicative ℤ),
      U.FG ∧ V.FG ∧ IsConj w (syllableInclusion U V (coprodWord M)) ∧
      (∀ (y : Monoid.Coprod U V) (m : ℕ), 2 ≤ m → coprodWord M ≠ y ^ m) ∧
      (∀ x ∈ M, x.1 ≠ 1 ∧ x.2 ≠ 1) ∧
      (∀ N, IsConj (coprodWord M) (coprodWord N) → M.length ≤ N.length) ∧
      Function.Surjective χ ∧ χ (coprodWord M) = 1 ∧ ∃ z ∈ edgeHeights χ M, z ≠ 0 := by
  obtain ⟨L, hc, hn, he, hm⟩ := isAmalgam_coprod.exists_cyclically_reduced hl hr
  obtain ⟨U, V, M, hM, hu, hv, hf, hg⟩ := exists_syllable_subgroups L
  let f := syllableInclusion U V
  have hc' : IsConj w (f (coprodWord M)) := by
    rw [show f = syllableInclusion U V from rfl, syllableInclusion_word, hM]
    exact hc
  have hm' : M.length = L.length := by rw [← hM, List.length_map]
  have hx (x : U × V) (h : x ∈ M) : x.1 ≠ 1 ∧ x.2 ≠ 1 := by
    have hh := he (x.1.val, x.2.val) (by rw [← hM]; exact List.mem_map.mpr ⟨x, h, rfl⟩)
    exact ⟨fun h => hh.1 (congrArg Subtype.val h), fun h => hh.2 (congrArg Subtype.val h)⟩
  obtain ⟨χ, hs, hχ, hz⟩ := exists_separating_character M
    (isLocallyIndicable_of_injective U.subtype U.subtype_injective hA)
    (isLocallyIndicable_of_injective V.subtype V.subtype_injective hB)
    hu hv (by rwa [hm']) hx
  refine ⟨U, V, M, χ, hf, hg, hc', ?_, hx, ?_, hs, hχ, hz⟩
  · intro y n hny hy
    exact nonpower_of_isConj hc' hw (f y) n hny (by rw [hy, map_pow])
  intro N hN
  have hh := hc'.trans (f.map_isConj hN)
  unfold f at hh
  rw [syllableInclusion_word] at hh
  have h := hm _ hh
  rwa [List.length_map, ← hm'] at h

end B0192
