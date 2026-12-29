module

public import B0063.Abelian.Layer
public import B0063.Splitting.Main

@[expose] public section

namespace B0063

open Finset Function B0058

variable {p : ℕ} [hp : Fact p.Prime] {B : Type*} [AddCommGroup B] {H : ℕ → AddSubgroup B}
  {r : ℕ} {b₁ : Fin r → B}

def degreeOneSection (b₁ : Fin r → B) (x : Fin r → ZMod p) : B :=
  ∑ t, ((x t).val : ℤ) • b₁ t

variable (hspan : ∀ x : B, ∃ c : Fin r → ℤ, x - ∑ t, c t • b₁ t ∈ H 2)
  (hind : ∀ c : Fin r → ℤ, ∑ t, c t • b₁ t ∈ H 2 → ∀ t, (p : ℤ) ∣ c t)

include hind in
theorem intCast_eq_of_sub_mem {x : B} {c c' : Fin r → ℤ} (hc : x - ∑ t, c t • b₁ t ∈ H 2)
    (hc' : x - ∑ t, c' t • b₁ t ∈ H 2) (t : Fin r) : (c t : ZMod p) = c' t := by
  have hsum : ∑ t, (c t - c' t) • b₁ t ∈ H 2 := by
    have := sub_mem hc' hc
    convert this using 1
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have := hind _ hsum t
  rw [← dvd_neg, neg_sub] at this
  exact this

noncomputable def degreeOneCoord : B →+ (Fin r → ZMod p) :=
  AddMonoidHom.mk' (fun x t => ((Classical.choose (hspan x)) t : ZMod p)) (by
    intro x y
    funext t
    have h1 := Classical.choose_spec (hspan (x + y))
    have h2 := add_mem (Classical.choose_spec (hspan x)) (Classical.choose_spec (hspan y))
    have h3 : x + y - ∑ t, (Classical.choose (hspan x) t + Classical.choose (hspan y) t) •
        b₁ t ∈ H 2 := by
      convert h2 using 1
      simp only [add_smul, Finset.sum_add_distrib]
      abel
    have := intCast_eq_of_sub_mem hind h1 h3 t
    simp only [Pi.add_apply]
    rw [this, Int.cast_add])

theorem degreeOneCoord_eq {x : B} {c : Fin r → ℤ} (hc : x - ∑ t, c t • b₁ t ∈ H 2) :
    degreeOneCoord hspan hind x = fun t => (c t : ZMod p) := by
  funext t
  exact intCast_eq_of_sub_mem hind (Classical.choose_spec (hspan x)) hc t

theorem degreeOneCoord_eq_zero {x : B} (hx : x ∈ H 2) : degreeOneCoord hspan hind x = 0 := by
  rw [degreeOneCoord_eq hspan hind (c := 0) (by simpa using hx)]
  funext t
  simp

theorem degreeOneSection_sub_mem (hH : IsFiltration H) (hHp : IsHomogeneousFiltration p H)
    (c : Fin r → ℤ) :
    degreeOneSection b₁ (fun t => (c t : ZMod p)) - ∑ t, c t • b₁ t ∈ H 2 := by
  have hp2 := hp.out.two_le
  have hpb : ∀ t, (p : ℤ) • b₁ t ∈ H 2 := fun t => by
    have h := hHp 1 (b₁ t) (by rw [hH.2.1]; exact AddSubgroup.mem_top _)
    rw [natCast_zsmul]
    exact hH.antitone (show 2 ≤ 1 + p - 1 by omega) h
  unfold degreeOneSection
  rw [← Finset.sum_sub_distrib]
  refine sum_mem fun t _ => ?_
  rw [← sub_smul, ZMod.val_intCast, Int.emod_def, sub_sub_cancel_left, neg_smul, mul_comm,
    mul_smul]
  exact neg_mem (zsmul_mem (hpb t) _)

theorem degreeOneCoord_section (x : Fin r → ZMod p) :
    degreeOneCoord hspan hind (degreeOneSection b₁ x) = x := by
  rw [degreeOneCoord_eq hspan hind (c := fun t => ((x t).val : ℤ)) (by
    simp [degreeOneSection])]
  funext t
  simp

theorem sub_degreeOneSection_mem (hH : IsFiltration H) (hHp : IsHomogeneousFiltration p H)
    (x : B) : x - degreeOneSection b₁ (degreeOneCoord hspan hind x) ∈ H 2 := by
  have h1 := Classical.choose_spec (hspan x)
  have h2 := degreeOneSection_sub_mem hH hHp (b₁ := b₁)
    (Classical.choose (hspan x))
  have h3 : degreeOneCoord hspan hind x = fun t => (Classical.choose (hspan x) t : ZMod p) :=
    rfl
  rw [h3]
  convert sub_mem h1 h2 using 1
  abel

theorem degreeOneCoord_isDegreeLT {d : ℕ} {c : (Fin d → Fin 2) → B}
    (hc : IsHostKraCube H c) (hH : IsFiltration H) :
    IsDegreeLT (Fin d) 2 (fun v => degreeOneCoord hspan hind (c v)) := by
  have := hc.map (degreeOneCoord hspan hind) (H := degreeFiltration (Fin r → ZMod p) 1)
    (fun i => by
      unfold degreeFiltration
      split_ifs with hi
      · exact le_top
      · rintro _ ⟨x, hx, rfl⟩
        rw [AddSubgroup.mem_bot]
        exact degreeOneCoord_eq_zero hspan hind (hH.antitone (by omega) hx))
  exact isHostKraCube_degreeFiltration_iff.1 this

theorem degreeOneSection_isHostKraCube (hH : IsFiltration H)
    (hHp : IsHomogeneousFiltration p H) {m : ℕ} (hm : H (m + 1) = ⊥) {d : ℕ}
    {c : (Fin d → Fin 2) → (Fin r → ZMod p)} (hc : IsDegreeLT (Fin d) 2 c) :
    IsHostKraCube H (fun v => degreeOneSection b₁ (c v)) := by
  have hW := isHomogeneous_ofFiltration hp.out hH hm hHp
  have hf : (CubeStructure.degree 1 (Fin r → ℤ)).IsMorphism
      (Nilspace.ofFiltration H hH).toCubeStructure (fun z => ∑ t, z t • b₁ t) := by
    rw [Nilspace.isMorphism_degree_one_iff]
    exact IsPolynomialMap.sum_ofFiltration hH univ fun t _ =>
      isPolynomialMap_smul_const hH (IsPolynomialLT.coord t)
        (by rw [hH.2.1]; exact AddSubgroup.mem_top _)
  have := hW r _ hf d c (mem_degree_iff.2 hc)
  exact mem_filtered_iff.1 this

variable {m n : ℕ} {ℓ : Fin n → ℕ} {b : Fin n → B}
  {hb : ∀ i, (p ^ ceilExponent p (ℓ i) (m + 1 + 1)) • b i = 0}

include hspan hind in
theorem exists_eq_degreeOneSection_add_layerMap (hH : IsFiltration H)
    (hHp : IsHomogeneousFiltration p H) (hm : H (m + 1) = ⊥) (hfam : IsLayerFamily p H 2 m b ℓ)
    (x : B) : ∃ q : (Fin r → ZMod p) × CyclicProduct p (m + 1) ℓ,
      degreeOneSection b₁ q.1 + layerMap (m + 1) ℓ b hb q.2 = x := by
  obtain ⟨y, -, hy⟩ := layerMap_surjective_level (hb := hb) hH hm hfam (m + 1) 2 le_rfl
    (by omega) _ (sub_degreeOneSection_mem hspan hind hH hHp x)
  exact ⟨(degreeOneCoord hspan hind x, y), by rw [hy]; abel⟩

include hspan hind in
theorem degreeOneSection_add_layerMap_injective (hH : IsFiltration H)
    (hHp : IsHomogeneousFiltration p H) (hfam : IsLayerFamily p H 2 m b ℓ)
    {x x' : Fin r → ZMod p} {y y' : CyclicProduct p (m + 1) ℓ}
    (h : degreeOneSection b₁ x + layerMap (m + 1) ℓ b hb y =
      degreeOneSection b₁ x' + layerMap (m + 1) ℓ b hb y') :
    x = x' ∧ layerMap (m + 1) ℓ b hb y = layerMap (m + 1) ℓ b hb y' := by
  have hY : ∀ z : CyclicProduct p (m + 1) ℓ, layerMap (m + 1) ℓ b hb z ∈ H 2 := fun z =>
    layerMap_mem hH hHp hfam.2.1 (by
      rw [cyclicFiltration_eq_top_of_le fun i => (hfam.1 i).1]
      exact AddSubgroup.mem_top _)
  have h1 := congrArg (degreeOneCoord hspan hind) h
  simp only [map_add, degreeOneCoord_section, degreeOneCoord_eq_zero hspan hind (hY _),
    add_zero] at h1
  subst h1
  exact ⟨rfl, add_left_cancel h⟩

include hspan hind in
theorem degreeOneSection_add_layerMap_fibers (hH : IsFiltration H)
    (hHp : IsHomogeneousFiltration p H) (hfam : IsLayerFamily p H 2 m b ℓ)
    {K : AddSubgroup ((Fin r → ZMod p) × CyclicProduct p (m + 1) ℓ)}
    (hK : K = (layerMap (m + 1) ℓ b hb).ker.map
      (AddMonoidHom.inr (Fin r → ZMod p) (CyclicProduct p (m + 1) ℓ))) :
    (∀ u ∈ K, u.1 = 0 ∧ layerMap (m + 1) ℓ b hb u.2 = 0) ∧
      (∀ q, ∀ u ∈ K, degreeOneSection b₁ (q + u).1 + layerMap (m + 1) ℓ b hb (q + u).2 =
        degreeOneSection b₁ q.1 + layerMap (m + 1) ℓ b hb q.2) ∧
      ∀ q q', degreeOneSection b₁ q.1 + layerMap (m + 1) ℓ b hb q.2 =
        degreeOneSection b₁ q'.1 + layerMap (m + 1) ℓ b hb q'.2 → q' - q ∈ K := by
  subst hK
  have hKmem : ∀ u ∈ (layerMap (m + 1) ℓ b hb).ker.map
      (AddMonoidHom.inr (Fin r → ZMod p) (CyclicProduct p (m + 1) ℓ)),
      u.1 = 0 ∧ layerMap (m + 1) ℓ b hb u.2 = 0 := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨rfl, hw⟩
  refine ⟨hKmem, fun q u hu => ?_, fun q q' h => ?_⟩
  · obtain ⟨h1, h2⟩ := hKmem u hu
    rw [Prod.fst_add, Prod.snd_add, h1, add_zero, map_add, h2, add_zero]
  · obtain ⟨h1, h2⟩ := degreeOneSection_add_layerMap_injective hspan hind hH hHp hfam h
    exact ⟨q'.2 - q.2, by
      show layerMap (m + 1) ℓ b hb (q'.2 - q.2) = 0
      rw [map_sub, h2, sub_self],
      Prod.ext (by simp [h1]) (by simp)⟩

include hspan hind in
theorem exists_cube_lift (hH : IsFiltration H) (hHp : IsHomogeneousFiltration p H)
    (hm : H (m + 1) = ⊥) (hfam : IsLayerFamily p H 2 m b ℓ) {d : ℕ}
    {c : (Fin d → Fin 2) → B} (hc : IsHostKraCube H c) :
    ∃ (c₁ : (Fin d → Fin 2) → Fin r → ZMod p) (c₂ : (Fin d → Fin 2) → CyclicProduct p (m + 1) ℓ),
      IsDegreeLT (Fin d) 2 c₁ ∧ IsHostKraCube (cyclicFiltration p (m + 1) ℓ) c₂ ∧
        ∀ v, degreeOneSection b₁ (c₁ v) + layerMap (m + 1) ℓ b hb (c₂ v) = c v := by
  classical
  have hYf := isFiltration_cyclicFiltration (p := p) (k := m + 1)
    (fun i => (show 1 ≤ ℓ i by have := (hfam.1 i).1; omega))
  set c₁ := fun v => degreeOneCoord hspan hind (c v) with hc₁
  have hc₁d : IsDegreeLT (Fin d) 2 c₁ := degreeOneCoord_isDegreeLT hspan hind hc hH
  set e := fun v => c v - degreeOneSection b₁ (c₁ v) with he
  have heH : IsHostKraCube H e :=
    hc.sub (degreeOneSection_isHostKraCube hH hHp hm hc₁d)
  have he2 : ∀ v, e v ∈ H 2 := fun v => sub_degreeOneSection_mem hspan hind hH hHp (c v)
  have hmob : ∀ S, mobius e S ∈ H (max 2 S.card) := by
    intro S
    rcases le_total 2 S.card with h | h
    · rw [max_eq_right h]
      exact isHostKraCube_iff.1 heH S
    · rw [max_eq_left h]
      unfold mobius
      exact sum_mem fun T _ => zsmul_mem (he2 _) _
  choose y hyS hyθ using fun S : Finset (Fin d) =>
    layerMap_surjective_level (hb := hb) hH hm hfam (m + 1) (max 2 S.card) (le_max_left _ _)
      (by omega) _ (hmob S)
  refine ⟨c₁, fun v => monomialSum y v, hc₁d,
    ⟨y, fun S => hYf.antitone (le_max_right _ _) (hyS S), fun v => rfl⟩, fun v => ?_⟩
  have h1 : layerMap (m + 1) ℓ b hb (monomialSum y v) = e v := by
    rw [← sum_mobius e v]
    unfold monomialSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs
    · exact hyθ S
    · exact map_zero _
  rw [h1]
  simp only [he]
  abel

end B0063
