import B0008.Attachment.Sites

namespace B0008

open B0008.Statements
open OAI.LinearAlgebra.SpectralBooks OAI.MatrixMultiplication
open OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.SpectralBooks.SiteTensor.BookFactors
open scoped Classical

noncomputable section

variable {K : Type} [Field K] {X : Type} [MetricSpace X] [Fintype X] (u : X) (C Y₀ : Finset X)

theorem left_classPrice (P : SpectralPlacementPrices K X) (lam : ℝ)
    (g : NonzeroProduct.{0} (AttachSite u C Y₀) K →+ ℝ)
    (heq : ∀ p : PrivateData K {v : X // v ≠ u},
      classPrice g (ofRaw (p.leftRaw Y₀ C)) =
        lam * P.price (p.leftRaw Y₀ C) (placeA u C Y₀) +
          P.price (p.leftRaw Y₀ C) (placeB u C Y₀) + P.price (p.leftRaw Y₀ C) (placeC u C Y₀))
    {I : Type} [Fintype I] (T : Raw.{0} I K) (q : I → X) :
    classPrice g (ofRaw (T.group (leftSite u C Y₀ ∘ q))) = (lam + 1) * P.price T q := by
  by_cases hT : T.coeff = 0
  · have h0 : (T.group (leftSite u C Y₀ ∘ q)).coeff = 0 := by
      by_contra h
      exact (T.group_ne_zero_iff _).1 h hT
    rw [classPrice_ofRaw_zero g _ h0, P.zero_tensor T hT, mul_zero]
  obtain ⟨p, hp⟩ := exists_privateData_left_of_subsingleton
    (T.group (leftSite u C Y₀ ∘ q)) ((T.group_ne_zero_iff _).2 hT)
    (fun c => group_leg_subsingleton T _ _ fun i => leftSite_ne_right u C Y₀ (q i) c)
    (fun o => group_leg_subsingleton T _ _ fun i => leftSite_ne_aux u C Y₀ (q i) o)
  change ofRaw (p.leftRaw Y₀ C) = ofRaw (T.group (leftSite u C Y₀ ∘ q)) at hp
  have hA : placeA u C Y₀ ∘ (leftSite u C Y₀ ∘ q) = q :=
    funext fun i => placeA_leftSite u C Y₀ (q i)
  have hB : placeB u C Y₀ ∘ (leftSite u C Y₀ ∘ q) = q :=
    funext fun i => placeB_leftSite u C Y₀ (q i)
  have hC : placeC u C Y₀ ∘ (leftSite u C Y₀ ∘ q) = fun _ => u :=
    funext fun i => placeC_leftSite u C Y₀ (q i)
  rw [← hp, heq p, price_of_class_group P hp, price_of_class_group P hp,
    price_of_class_group P hp, hA, hB, hC, P.collapsed]
  ring

theorem right_classPrice (P : SpectralPlacementPrices K X) (lam : ℝ) (hu : u ∉ C)
    (g : NonzeroProduct.{0} (AttachSite u C Y₀) K →+ ℝ)
    (heq : ∀ p : PrivateData K C,
      classPrice g (ofRaw (p.rightRaw Y₀ {v : X // v ≠ u})) =
        lam * P.price (p.rightRaw Y₀ {v : X // v ≠ u}) (placeA u C Y₀) +
          P.price (p.rightRaw Y₀ {v : X // v ≠ u}) (placeB u C Y₀) +
            P.price (p.rightRaw Y₀ {v : X // v ≠ u}) (placeC u C Y₀))
    {I : Type} [Fintype I] (T : Raw.{0} I K) (q : I → X) (hq : ∀ i, q i = u ∨ q i ∈ C) :
    classPrice g (ofRaw (T.group (rightSite u C Y₀ ∘ q))) = (lam + 1) * P.price T q := by
  by_cases hT : T.coeff = 0
  · have h0 : (T.group (rightSite u C Y₀ ∘ q)).coeff = 0 := by
      by_contra h
      exact (T.group_ne_zero_iff _).1 h hT
    rw [classPrice_ofRaw_zero g _ h0, P.zero_tensor T hT, mul_zero]
  obtain ⟨p, hp⟩ := exists_privateData_right_of_subsingleton
    (T.group (rightSite u C Y₀ ∘ q)) ((T.group_ne_zero_iff _).2 hT)
    (fun b => group_leg_subsingleton T _ _ fun i => rightSite_ne_left u C Y₀ (q i) b)
    (fun o => group_leg_subsingleton T _ _ fun i => rightSite_ne_aux u C Y₀ (q i) o)
  change ofRaw (p.rightRaw Y₀ {v : X // v ≠ u}) = ofRaw (T.group (rightSite u C Y₀ ∘ q)) at hp
  have hA : placeA u C Y₀ ∘ (rightSite u C Y₀ ∘ q) = q :=
    funext fun i => placeA_rightSite u C Y₀ hu (hq i)
  have hB : placeB u C Y₀ ∘ (rightSite u C Y₀ ∘ q) = fun _ => u :=
    funext fun i => placeB_rightSite u C Y₀ (q i)
  have hC : placeC u C Y₀ ∘ (rightSite u C Y₀ ∘ q) = q :=
    funext fun i => placeC_rightSite u C Y₀ hu (hq i)
  rw [← hp, heq p, price_of_class_group P hp, price_of_class_group P hp,
    price_of_class_group P hp, hA, hB, hC, P.collapsed]
  ring

omit [Fintype X] in
theorem diagonal_singleton (P : SpectralPlacementPrices K X) : P.diagonal {u} = 0 := by
  have h := P.price_binaryDiagonal_eq (fun _ : Unit => u)
  rw [P.collapsed, Finset.image_const Finset.univ_nonempty] at h
  exact h.symm

theorem attachment : Attachment := by
  intro K _ X _ _ P u C Y₀ lam hu hY hlam
  rcases C.eq_empty_or_nonempty with rfl | ⟨c0, hc0⟩
  · refine ⟨X, inferInstance, inferInstance, P, PriceEmbedding.refl P, id, id, rfl,
      fun I _ T p _ => rfl, ?_, fun y hy => absurd (hY hy) (Finset.notMem_empty y)⟩
    show P.diagonal (Finset.univ.image id ∪ (∅ : Finset X).image id) = _
    rw [Finset.image_empty, Finset.union_empty, Finset.image_id, insert_empty_eq,
      diagonal_singleton u P, zero_div, add_zero]
  have hcu : c0 ≠ u := fun h => hu (h ▸ hc0)
  have : Nonempty {v : X // v ≠ u} := ⟨⟨c0, hcu⟩⟩
  have : Nonempty C := ⟨⟨c0, hc0⟩⟩
  have : Nonempty X := ⟨u⟩
  have hl1 : 0 < lam + 1 := by linarith
  have hδ : 0 < P.diagonal Finset.univ := by
    have h1 := P.dist_le_diagonal (id : X → X) u c0
    rw [P.price_binaryDiagonal_eq, Finset.image_id] at h1
    exact (dist_pos.2 hcu.symm).trans_le h1
  have hjA : P.price (jointRaw K {v : X // v ≠ u} C Y₀) (placeA u C Y₀) =
      P.diagonal Finset.univ := by
    rw [joint_price, image_placeA_inl]
  have hlA : P.price ((privateDiagonal K {v : X // v ≠ u}).leftRaw Y₀ C) (placeA u C Y₀) =
      P.diagonal Finset.univ := by
    rw [left_diagonal_price, image_placeA_leftSiteIndex]
  obtain ⟨g, hg, hle, heqB, heqC, heqJ⟩ := doubling_of_placements P (placeA u C Y₀)
    (placeB u C Y₀) (placeC u C Y₀) rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (hjA.trans hlA.symm) (by rw [hlA]; exact hδ) lam hlam
  have hJ : classPrice g (ofRaw (jointRaw K {v : X // v ≠ u} C Y₀)) =
      lam * P.price (jointRaw K {v : X // v ≠ u} C Y₀) (placeA u C Y₀) +
        P.price (jointRaw K {v : X // v ≠ u} C Y₀) (placeB u C Y₀) +
          P.price (jointRaw K {v : X // v ≠ u} C Y₀) (placeC u C Y₀) := heqJ
  have hg' := isSpectralPrice_smul hg (inv_pos.2 hl1)
  have : Nontrivial (AttachSite u C Y₀) :=
    ⟨⟨.inl (.inl ()), .inl (.inr (.inl ⟨c0, hcu⟩)), by simp⟩⟩
  obtain ⟨A, pm, -, hpm⟩ := IsSpectralPrice.exists_finite_metric_realization hg'
  have hem : ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (q : I → X),
      A.prices.price T ((pm ∘ leftSite u C Y₀) ∘ q) = P.price T q := by
    intro I _ T q
    rw [Function.comp_assoc, A.prices.group, hpm, classPrice_smul,
      left_classPrice u C Y₀ P lam g heqB T q,
      inv_mul_cancel_left₀ hl1.ne']
  have hjm : ∀ (I : Type) [Fintype I] (T : Raw.{0} I K) (q : I → X),
      (∀ i, q i = u ∨ q i ∈ C) → A.prices.price T ((pm ∘ rightSite u C Y₀) ∘ q) = P.price T q := by
    intro I _ T q hq
    rw [Function.comp_assoc, A.prices.group, hpm, classPrice_smul,
      right_classPrice u C Y₀ P lam hu g heqC T q hq,
      inv_mul_cancel_left₀ hl1.ne']
  have hiso : Isometry (pm ∘ leftSite u C Y₀) :=
    isometry_of_price P A.prices _ fun x => hem _ x
  have hwire : ∀ s t : AttachSite u C Y₀, dist (pm s) (pm t) ≤ (lam + 1)⁻¹ *
      (lam * dist (placeA u C Y₀ s) (placeA u C Y₀ t) +
        dist (placeB u C Y₀ s) (placeB u C Y₀ t) + dist (placeC u C Y₀ s) (placeC u C Y₀ t)) := by
    intro s t
    rw [← wire_price A.prices s t pm, hpm, classPrice_smul, ← wire_price P s t (placeA u C Y₀),
      ← wire_price P s t (placeB u C Y₀), ← wire_price P s t (placeC u C Y₀)]
    exact mul_le_mul_of_nonneg_left (hle _) (inv_nonneg.2 hl1.le)
  refine ⟨A.carrier, A.metric, A.finite, A.prices, ⟨pm ∘ leftSite u C Y₀, hiso, hem⟩,
    pm ∘ rightSite u C Y₀, pm ∘ auxSite u C Y₀, ?_, hjm, ?_, ?_⟩
  · show pm (rightSite u C Y₀ u) = pm (leftSite u C Y₀ u)
    rw [rightSite_self u C Y₀ hu, leftSite_self]
  · show A.prices.diagonal (Finset.univ.image (pm ∘ leftSite u C Y₀) ∪
      C.image (pm ∘ rightSite u C Y₀)) = _
    rw [image_sites_union u C Y₀ hu, ← joint_price u C Y₀ A.prices pm, hpm, classPrice_smul, hJ,
      joint_price u C Y₀ P (placeA u C Y₀), joint_price u C Y₀ P (placeB u C Y₀),
      joint_price u C Y₀ P (placeC u C Y₀), image_placeA_inl, image_placeB_inl,
      image_placeC_inl]
    field_simp
  · intro y hy
    have hyC := hY hy
    have hyu : y ≠ u := fun h => hu (h ▸ hyC)
    show dist (pm (auxSite u C Y₀ y)) (pm (leftSite u C Y₀ u)) = _ ∧
      dist (pm (auxSite u C Y₀ y)) (pm (leftSite u C Y₀ y)) = _ ∧
      dist (pm (auxSite u C Y₀ y)) (pm (rightSite u C Y₀ y)) = _
    rw [auxSite_of_mem u C Y₀ hy, leftSite_self, leftSite_of_ne u C Y₀ hyu,
      rightSite_of_mem u C Y₀ hyC]
    have k1 : dist (pm (.inr ⟨y, hy⟩)) (pm (.inl (.inl ()))) ≤
        (lam + 1)⁻¹ * (lam * dist y u + dist u u + dist u u) := hwire _ _
    have k2 : dist (pm (.inr ⟨y, hy⟩)) (pm (.inl (.inr (.inl ⟨y, hyu⟩)))) ≤
        (lam + 1)⁻¹ * (lam * dist y y + dist u y + dist u u) := hwire _ _
    have k3 : dist (pm (.inr ⟨y, hy⟩)) (pm (.inl (.inr (.inr ⟨y, hyC⟩)))) ≤
        (lam + 1)⁻¹ * (lam * dist y y + dist u u + dist u y) := hwire _ _
    have i1 : dist (pm (.inl (.inl ()))) (pm (.inl (.inr (.inl ⟨y, hyu⟩)))) = dist u y := by
      have h := hiso.dist_eq u y
      rwa [Function.comp_apply, Function.comp_apply, leftSite_self,
        leftSite_of_ne u C Y₀ hyu] at h
    have i2 : dist (pm (.inl (.inl ()))) (pm (.inl (.inr (.inr ⟨y, hyC⟩)))) = dist u y := by
      have h := hjm (Fin 2) (Raw.diagonal (Fin 2) K (Fin 2)) ![u, y] (by
        intro i
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr hyC)
      rw [A.prices.wire, P.wire] at h
      simpa [rightSite_self u C Y₀ hu, rightSite_of_mem u C Y₀ hyC] using h
    have t1 := dist_triangle (pm (.inl (.inl ()))) (pm (.inr ⟨y, hy⟩))
      (pm (.inl (.inr (.inl ⟨y, hyu⟩))))
    have t2 := dist_triangle (pm (.inl (.inl ()))) (pm (.inr ⟨y, hy⟩))
      (pm (.inl (.inr (.inr ⟨y, hyC⟩))))
    rw [dist_comm (pm (.inl (.inl ()))) (pm (.inr ⟨y, hy⟩))] at t1 t2
    rw [dist_self, dist_comm y u] at k1
    rw [dist_self, dist_self] at k2 k3
    have e1 : (lam + 1)⁻¹ * (lam * dist u y + 0 + 0) = lam / (lam + 1) * dist u y := by ring
    have e2 : (lam + 1)⁻¹ * (lam * 0 + dist u y + 0) = dist u y / (lam + 1) := by ring
    have e3 : (lam + 1)⁻¹ * (lam * 0 + 0 + dist u y) = dist u y / (lam + 1) := by ring
    have hsum : lam / (lam + 1) * dist u y + dist u y / (lam + 1) =
        (lam + 1) / (lam + 1) * dist u y := by ring
    rw [div_self hl1.ne', one_mul] at hsum
    rw [e1] at k1
    rw [e2] at k2
    rw [e3] at k3
    refine ⟨by linarith, by linarith, by linarith⟩

end

end B0008
