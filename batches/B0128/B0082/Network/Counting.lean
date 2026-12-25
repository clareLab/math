module

public import B0082.Certificate.Tanner

@[expose] public section

namespace B0082

open B0073 B0073.Network

open Matrix

variable {F : Type} [Field F] [Fintype F] {m : ℕ} [Fact (1 < m)] {h : ℕ}

theorem card_le_of_incident_row (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
    {r : RowVertex F m h} (s : Finset (tannerNetwork F m h).E)
    (hs : ∀ e ∈ s, (tannerEnds e).1 = .inl r ∨ (tannerEnds e).2 = .inl r) :
    s.card ≤ Fintype.card F := by
  classical
  have key : ∀ e ∈ s, ∃ t, r.out * unipotentRow h t = edgeElement e := fun e he => by
    rw [← (incident_row (hs e he)).2]
    exact exists_out_mul_row hfrob hh _
  choose τ hτ using key
  refine (Finset.card_le_card_of_injOn (fun e => if he : e ∈ s then τ e he else 0)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_).trans (Finset.card_univ).le
  intro e he e' he' hee
  have he1 := Finset.mem_coe.1 he
  have he2 := Finset.mem_coe.1 he'
  simp only [dite_eq_left he1, dite_eq_left he2] at hee
  have h1 := hτ e he1
  have h2 := hτ e' he2
  rw [hee] at h1
  exact edgeElement_injective_row (incident_row (hs e he1)).1 (incident_row (hs e' he2)).1
    (h1.symm.trans h2)

theorem card_le_of_incident_column {c : ColumnVertex F m} (s : Finset (tannerNetwork F m h).E)
    (hs : ∀ e ∈ s, (tannerEnds e).1 = .inr (.inl c) ∨ (tannerEnds e).2 = .inr (.inl c)) :
    s.card ≤ Fintype.card F := by
  classical
  have key : ∀ e ∈ s, ∃ t, c.out * unipotentColumn t = edgeElement e := fun e he => by
    rw [← (incident_column (hs e he)).2]
    exact exists_out_mul_column _
  choose τ hτ using key
  refine (Finset.card_le_card_of_injOn (fun e => if he : e ∈ s then τ e he else 0)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_).trans (Finset.card_univ).le
  intro e he e' he' hee
  have he1 := Finset.mem_coe.1 he
  have he2 := Finset.mem_coe.1 he'
  simp only [dite_eq_left he1, dite_eq_left he2] at hee
  have h1 := hτ e he1
  have h2 := hτ e' he2
  rw [hee] at h1
  exact edgeElement_injective_column (incident_column (hs e he1)).1
    (incident_column (hs e' he2)).1 (h1.symm.trans h2)

theorem tannerNetwork_degree_le (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
    (v : TannerVertex F m h) : (tannerNetwork F m h).degree v ≤ Fintype.card F := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  rcases v with r | c | δ | δ
  · unfold Network.degree
    refine card_le_of_incident_row hfrob hh (r := r) _ fun e he => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact he
  · unfold Network.degree
    refine card_le_of_incident_column (c := c) _ fun e he => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact he
  · exact (tannerNetwork_isLeaf_source (m := m) (h := h) δ).le.trans hq
  · exact (tannerNetwork_isLeaf_sink (m := m) (h := h) δ).le.trans hq

omit [Fintype F] in
theorem tannerNetwork_exists_incident (v : TannerVertex F m h) :
    ∃ e : TannerEdge F m h, (tannerEnds e).1 = v ∨ (tannerEnds e).2 = v := by
  rcases v with r | c | δ | δ
  · refine ⟨rowEdge r.out, Or.inl ?_⟩
    rw [tannerEnds_rowEdge, rowOf, QuotientGroup.out_eq']
  · refine ⟨columnEdge c.out, Or.inr ?_⟩
    rw [tannerEnds_columnEdge, columnOf, QuotientGroup.out_eq']
  · exact ⟨.inr (.inl δ), Or.inr rfl⟩
  · exact ⟨.inr (.inr δ), Or.inl rfl⟩

omit [Fintype F] in
theorem levelOneMap_inv (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
    (g : CongruenceElement F m) : levelOneMap h g⁻¹ = -levelOneMap h g := by
  have := levelOneMap_mul hfrob g⁻¹ g
  rw [inv_mul_cancel, levelOneMap_one h hh] at this
  exact (neg_eq_of_add_eq_zero_left this.symm).symm

theorem card_congruenceElement_le (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
    (hinv : ∀ a : F, (a ^ h) ^ h = a) [Fintype (CongruenceElement F m)]
    [Fintype (KernelElement F m h)] :
    Fintype.card (CongruenceElement F m) ≤
      Fintype.card F * Fintype.card F * Fintype.card (KernelElement F m h) := by
  classical
  set s : F × F → CongruenceElement F m := fun x => unipotentRow h x.1 * unipotentColumn x.2
  have hs : ∀ x, levelOneMap h (s x) = x := fun x => by
    simp only [s, levelOneMap_mul hfrob, levelOneMap_unipotentRow, levelOneMap_unipotentColumn hh,
      hinv]
    ext <;> simp
  have hmem : ∀ g : CongruenceElement F m, levelOneMap h ((s (levelOneMap h g))⁻¹ * g) = 0 :=
      fun g => by
    rw [levelOneMap_mul hfrob, levelOneMap_inv hfrob hh, hs, neg_add_cancel]
  have := Fintype.card_le_of_injective
    (fun g : CongruenceElement F m => (levelOneMap h g, (⟨(s (levelOneMap h g))⁻¹ * g, hmem g⟩ :
      KernelElement F m h))) (fun g g' hgg => by
        simp only [Prod.mk.injEq, Subtype.mk.injEq] at hgg
        have := hgg.2
        rw [hgg.1] at this
        exact mul_left_cancel this)
  simpa [Fintype.card_prod] using this

theorem card_tannerEdge_le (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
    (hinv : ∀ a : F, (a ^ h) ^ h = a) :
    Fintype.card (tannerNetwork F m h).E ≤
      (Fintype.card F * Fintype.card F + 1) * Fintype.card (tannerNetwork F m h).S := by
  classical
  have := Fintype.ofFinite (CongruenceElement F m)
  have hE : Fintype.card (tannerNetwork F m h).E = Fintype.card (OffKernelElement F m h) +
      (Fintype.card (KernelElement F m h) + Fintype.card (KernelElement F m h)) := by
    rw [show Fintype.card (tannerNetwork F m h).E = Fintype.card (TannerEdge F m h) from
      Fintype.card_congr (Equiv.refl _), Fintype.card_sum, Fintype.card_sum]
  have hS : Fintype.card (tannerNetwork F m h).S = Fintype.card (KernelElement F m h) :=
    Fintype.card_congr (Equiv.refl _)
  have hc : Fintype.card (OffKernelElement F m h) =
      Fintype.card (CongruenceElement F m) - Fintype.card (KernelElement F m h) := by
    convert Fintype.card_subtype_compl (fun g : CongruenceElement F m => levelOneMap h g = 0)
  have hle : Fintype.card (KernelElement F m h) ≤ Fintype.card (CongruenceElement F m) := by
    convert Fintype.card_subtype_le (fun g : CongruenceElement F m => levelOneMap h g = 0)
  have hsplit : Fintype.card (OffKernelElement F m h) + Fintype.card (KernelElement F m h) =
      Fintype.card (CongruenceElement F m) := by
    omega
  have hP := card_congruenceElement_le (m := m) hfrob hh hinv
  rw [hE, hS]
  nlinarith

omit [Fact (1 < m)] in
theorem card_truncated_le [Fintype (Truncated F m)] :
    Fintype.card (Truncated F m) ≤ Fintype.card F ^ m := by
  classical
  have := Fintype.card_le_of_injective
    (fun r : Truncated F m => fun k : Fin m => Truncated.coeff k r)
    (fun r s hrs => Truncated.ext fun k hk => congrFun hrs ⟨k, hk⟩)
  simpa using this

theorem card_tannerVertex_le [Fintype (CongruenceElement F m)] :
    Fintype.card (tannerNetwork F m h).V ≤ 4 * Fintype.card F ^ (4 * m) := by
  classical
  have hV : Fintype.card (tannerNetwork F m h).V = Fintype.card (RowVertex F m h) +
      (Fintype.card (ColumnVertex F m) +
        (Fintype.card (KernelElement F m h) + Fintype.card (KernelElement F m h))) := by
    rw [show Fintype.card (tannerNetwork F m h).V = Fintype.card (TannerVertex F m h) from
      Fintype.card_congr (Equiv.refl _), Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]
  have h1 : Fintype.card (RowVertex F m h) ≤ Fintype.card (CongruenceElement F m) :=
    Fintype.card_le_of_surjective _ QuotientGroup.mk_surjective
  have h2 : Fintype.card (ColumnVertex F m) ≤ Fintype.card (CongruenceElement F m) :=
    Fintype.card_le_of_surjective _ QuotientGroup.mk_surjective
  have h3 : Fintype.card (KernelElement F m h) ≤ Fintype.card (CongruenceElement F m) :=
    Fintype.card_subtype_le _
  have h4 : Fintype.card (CongruenceElement F m) ≤ Fintype.card F ^ (4 * m) := by
    have := Fintype.ofFinite (GL (Fin 2) (Truncated F m))
    have : Fintype (Truncated F m) := Fintype.ofFinite _
    have a1 : Fintype.card (CongruenceElement F m) ≤ Fintype.card (GL (Fin 2) (Truncated F m)) :=
      Fintype.card_subtype_le _
    have a2 : Fintype.card (GL (Fin 2) (Truncated F m)) ≤
        Fintype.card (Matrix (Fin 2) (Fin 2) (Truncated F m)) :=
      Fintype.card_le_of_injective _ Units.val_injective
    have a3 : Fintype.card (Matrix (Fin 2) (Fin 2) (Truncated F m)) =
        Fintype.card (Truncated F m) ^ 4 := by
      rw [show Fintype.card (Matrix (Fin 2) (Fin 2) (Truncated F m)) =
        Fintype.card (Fin 2 → Fin 2 → Truncated F m) from rfl]
      simp
      ring
    have a4 : Fintype.card (Truncated F m) ^ 4 ≤ (Fintype.card F ^ m) ^ 4 :=
      Nat.pow_le_pow_left card_truncated_le 4
    calc Fintype.card (CongruenceElement F m) ≤ (Fintype.card F ^ m) ^ 4 := by omega
      _ = Fintype.card F ^ (4 * m) := by ring
  rw [hV]
  omega

end B0082
