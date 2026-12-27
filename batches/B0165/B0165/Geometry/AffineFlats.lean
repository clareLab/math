module

public import B0165.Geometry.AffinePlanes

@[expose] public section

namespace B0165

open Finset

noncomputable section

variable {k : ℕ}

theorem planeVector_add (j : Fin k) (u v : BinaryPlane) :
    planeVector j (u + v) = planeVector j u + planeVector j v :=
  eq_of_planePart _ _ fun i => by
    rw [planePart_add, planePart_planeVector, planePart_planeVector, planePart_planeVector]
    split_ifs <;> simp

theorem planeVector_smul (j : Fin k) (α : ZMod 2) (u : BinaryPlane) :
    planeVector j (α • u) = α • planeVector j u :=
  eq_of_planePart _ _ fun i => by
    rw [planePart_smul, planePart_planeVector, planePart_planeVector]
    split_ifs <;> simp

theorem basePoint_mem_planeFlat (τ : Fin k → TriplePoint) (c : Fin k → Bool) :
    basePoint τ ∈ planeFlat τ c := by
  rw [mem_planeFlat]
  intro j
  rw [planePart_basePoint]
  exact onPlaneLine_self _ _

theorem exists_basePoint_of_mem_planeFlat {τ : Fin k → TriplePoint} {c : Fin k → Bool}
    {v : AffineSpace k} (hv : v ∈ planeFlat τ c) : ∃ τ', basePoint τ' = v := by
  rw [mem_planeFlat] at hv
  refine ⟨fun j => ⟨planePart j v, onPlaneLine_mem (τ j) (c j) _ (hv j)⟩, ?_⟩
  exact sum_planeVector_planePart v

theorem planeFlat_eq_iff (τ τ' : Fin k → TriplePoint) (c c' : Fin k → Bool) :
    planeFlat τ c = planeFlat τ' c' ↔
      ∀ j, ∀ u, OnPlaneLine (τ j).1 (c j) u ↔ OnPlaneLine (τ' j).1 (c' j) u := by
  constructor
  · intro h j u
    have key : ∀ (τ₁ τ₂ : Fin k → TriplePoint) (c₁ c₂ : Fin k → Bool),
        planeFlat τ₁ c₁ = planeFlat τ₂ c₂ → OnPlaneLine (τ₁ j).1 (c₁ j) u →
          OnPlaneLine (τ₂ j).1 (c₂ j) u := by
      intro τ₁ τ₂ c₁ c₂ h₁ hu
      set v : AffineSpace k := ∑ i, planeVector i (if i = j then u else (τ₁ i).1) with hv
      have hmem : v ∈ planeFlat τ₁ c₁ := by
        rw [mem_planeFlat]
        intro i
        rw [hv, planePart_sum_planeVector]
        split_ifs with hij
        · subst hij
          exact hu
        · exact onPlaneLine_self _ _
      rw [h₁, mem_planeFlat] at hmem
      have := hmem j
      rwa [hv, planePart_sum_planeVector, ite_eq_left rfl] at this
    exact ⟨key τ τ' c c' h, key τ' τ c' c h.symm⟩
  · intro h
    ext v
    rw [mem_planeFlat, mem_planeFlat]
    exact forall_congr' fun j => h j _

theorem card_coins_planeFlat (τ τ' : Fin k → TriplePoint) (c' : Fin k → Bool) :
    (univ.filter fun c : Fin k → Bool => planeFlat τ c = planeFlat τ' c').card =
      if basePoint τ ∈ planeFlat τ' c' then 1 else 0 := by
  have h1 : (univ.filter fun c : Fin k → Bool => planeFlat τ c = planeFlat τ' c') =
      Fintype.piFinset fun j => univ.filter fun b : Bool =>
        ∀ u, OnPlaneLine (τ j).1 b u ↔ OnPlaneLine (τ' j).1 (c' j) u := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact planeFlat_eq_iff τ τ' c c'
  rw [h1, Fintype.card_piFinset]
  split_ifs with hmem
  · rw [mem_planeFlat] at hmem
    refine prod_eq_one fun j _ => ?_
    have := hmem j
    rw [planePart_basePoint] at this
    exact planeLine_unique (τ j) (τ' j) (c' j) this
  · rw [mem_planeFlat] at hmem
    push Not at hmem
    obtain ⟨j, hj⟩ := hmem
    rw [planePart_basePoint] at hj
    refine prod_eq_zero (mem_univ j) ?_
    rw [card_eq_zero, filter_eq_empty_iff]
    intro b _ hb
    exact hj ((hb _).1 (onPlaneLine_self _ _))

theorem directions_decompose (τ : Fin k → TriplePoint) (c : Fin k → Bool) (v : AffineSpace k) :
    ∃ α β : Fin k → ZMod 2,
      v = ∑ j, α j • directionA τ c j + ∑ j, β j • directionB τ c j := by
  choose α β hαβ using fun j => lineDirection_spans (τ j) (c j) (planePart j v)
  refine ⟨α, β, ?_⟩
  conv_lhs => rw [← sum_planeVector_planePart v]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [hαβ j, planeVector_add, planeVector_smul, planeVector_smul]
  rfl

theorem directions_unique (τ : Fin k → TriplePoint) (c : Fin k → Bool)
    (α β : Fin k → ZMod 2)
    (h : ∑ j, α j • directionA τ c j + ∑ j, β j • directionB τ c j = 0) :
    α = 0 ∧ β = 0 := by
  have hj : ∀ j, α j • lineDirection (τ j).1 (c j) + β j • lineDirection (τ j).1 (!c j) = 0 := by
    intro j
    have := congrArg (planePart j) h
    rw [planePart_add, planePart_sum, planePart_sum] at this
    simp only [planePart_smul, directionA, directionB, planePart_planeVector, smul_ite,
      smul_zero, sum_ite_eq', mem_univ, ite_true] at this
    exact this
  exact ⟨funext fun j => (lineDirection_independent (τ j) (c j) _ _ (hj j)).1,
    funext fun j => (lineDirection_independent (τ j) (c j) _ _ (hj j)).2⟩

abbrev AffineLinear (k : ℕ) : Type := AffineSpace k ≃ₗ[ZMod 2] AffineSpace k

theorem linearEquiv_eq_of_directions {f g : AffineLinear k} (τ : Fin k → TriplePoint)
    (c : Fin k → Bool) (hA : ∀ j, f (directionA τ c j) = g (directionA τ c j))
    (hB : ∀ j, f (directionB τ c j) = g (directionB τ c j)) : f = g := by
  ext v
  obtain ⟨α, β, rfl⟩ := directions_decompose τ c v
  simp only [map_add, map_sum, map_smul, hA, hB]

theorem linearIndependent_directionA (f : AffineLinear k) (τ : Fin k → TriplePoint)
    (c : Fin k → Bool) : LinearIndependent (ZMod 2) fun j => f (directionA τ c j) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 : ∑ j, g j • directionA τ c j = 0 := by
    apply f.injective
    rw [map_sum, map_zero]
    simpa [map_smul] using hg
  have := directions_unique τ c g 0 (by simpa using h1)
  exact fun j => congrFun this.1 j

theorem linearIndependent_directionB (f : AffineLinear k) (τ : Fin k → TriplePoint)
    (c : Fin k → Bool) : LinearIndependent (ZMod 2) fun j => f (directionB τ c j) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 : ∑ j, g j • directionB τ c j = 0 := by
    apply f.injective
    rw [map_sum, map_zero]
    simpa [map_smul] using hg
  have := directions_unique τ c 0 g (by simpa using h1)
  exact fun j => congrFun this.2 j

theorem isSubgroupSet_spanSet (P : Fin k → AffineSpace k) : IsSubgroupSet (spanSet P) := by
  refine ⟨mem_image.2 ⟨0, mem_univ _, by simp⟩, ?_⟩
  intro a ha b hb
  obtain ⟨w, -, rfl⟩ := mem_image.1 ha
  obtain ⟨w', -, rfl⟩ := mem_image.1 hb
  refine mem_image.2 ⟨w - w', mem_univ _, ?_⟩
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Pi.sub_apply, sub_smul]

theorem isComplementPair_directions (f : AffineLinear k) (τ : Fin k → TriplePoint)
    (c : Fin k → Bool) :
    IsComplementPair (spanSet fun j => f (directionA τ c j))
      (spanSet fun j => f (directionB τ c j)) := by
  refine ⟨isSubgroupSet_spanSet _, isSubgroupSet_spanSet _, fun v => ?_⟩
  obtain ⟨α, β, hv⟩ := directions_decompose τ c (f.symm v)
  refine ⟨(∑ j, α j • f (directionA τ c j), ∑ j, β j • f (directionB τ c j)),
    ⟨mem_image.2 ⟨α, mem_univ _, rfl⟩, mem_image.2 ⟨β, mem_univ _, rfl⟩, ?_⟩, ?_⟩
  · have := congrArg f hv
    rw [LinearEquiv.apply_symm_apply, map_add, map_sum, map_sum] at this
    simp only [map_smul] at this
    exact this.symm
  · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    obtain ⟨α', -, rfl⟩ := mem_image.1 ha
    obtain ⟨β', -, rfl⟩ := mem_image.1 hb
    have hsum : ∑ j, (α' j - α j) • directionA τ c j + ∑ j, (β' j - β j) • directionB τ c j =
        0 := by
      apply f.injective
      rw [map_zero, map_add, map_sum, map_sum]
      simp only [sub_smul, map_sub, map_smul, sum_sub_distrib]
      have hv' := congrArg f hv
      rw [LinearEquiv.apply_symm_apply, map_add, map_sum, map_sum] at hv'
      simp only [map_smul] at hv'
      simp only at hab
      rw [sub_add_sub_comm, hab, ← hv', sub_self]
    obtain ⟨h1, h2⟩ := directions_unique τ c _ _ hsum
    have e1 : α' = α := funext fun j => sub_eq_zero.1 (congrFun h1 j)
    have e2 : β' = β := funext fun j => sub_eq_zero.1 (congrFun h2 j)
    rw [e1, e2]

theorem exists_linearEquiv_apply_eq {w w' : AffineSpace k} (hw : w ≠ 0) (hw' : w' ≠ 0) :
    ∃ f : AffineLinear k, f w = w' := by
  obtain ⟨p, hp⟩ := Submodule.exists_isCompl (ZMod 2 ∙ w)
  obtain ⟨p', hp'⟩ := Submodule.exists_isCompl (ZMod 2 ∙ w')
  have hd : Module.finrank (ZMod 2) p = Module.finrank (ZMod 2) p' := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hp
    have h2 := Submodule.finrank_add_eq_of_isCompl hp'
    rw [finrank_span_singleton hw] at h1
    rw [finrank_span_singleton hw'] at h2
    omega
  let e₀ : p ≃ₗ[ZMod 2] p' := LinearEquiv.ofFinrankEq p p' hd
  let e₁ : (ZMod 2 ∙ w) ≃ₗ[ZMod 2] (ZMod 2 ∙ w') :=
    (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ w hw).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ w' hw')
  let f : AffineLinear k :=
    (Submodule.prodEquivOfIsCompl _ _ hp).symm.trans
      ((e₁.prodCongr e₀).trans (Submodule.prodEquivOfIsCompl _ _ hp'))
  refine ⟨f, ?_⟩
  have hw1 : (Submodule.prodEquivOfIsCompl _ _ hp).symm w =
      (⟨w, Submodule.mem_span_singleton_self w⟩, 0) := by
    rw [LinearEquiv.symm_apply_eq]
    simp
  simp only [f, LinearEquiv.trans_apply, hw1, LinearEquiv.prodCongr_apply, map_zero]
  have h1 : (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ w hw).symm
      ⟨w, Submodule.mem_span_singleton_self w⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.toSpanNonzeroSingleton_one]
  simp [e₁, Submodule.coe_prodEquivOfIsCompl', h1]

end

end B0165
