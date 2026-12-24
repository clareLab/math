module

public import B0082.Network.Construction
public import B0082.Interpolation.Extension
public import B0082.Certificate.Circulation

@[expose] public section

namespace B0082

open B0073 B0073.Network

open Matrix

variable {F : Type} [Field F] [Fintype F] {m : ℕ} [Fact (1 < m)] {h : ℕ}

local notation "N" => tannerNetwork F m h

open Classical in
noncomputable def rowEdge (g : CongruenceElement F m) : TannerEdge F m h :=
  if hg : levelOneMap h g = 0 then .inr (.inl ⟨g, hg⟩) else .inl ⟨g, hg⟩

open Classical in
noncomputable def columnEdge (g : CongruenceElement F m) : TannerEdge F m h :=
  if hg : levelOneMap h g = 0 then .inr (.inr ⟨g, hg⟩) else .inl ⟨g, hg⟩

omit [Fintype F] in
theorem edgeElement_rowEdge (g : CongruenceElement F m) : edgeElement (rowEdge (h := h) g) = g := by
  unfold rowEdge
  split_ifs <;> rfl

omit [Fintype F] in
theorem edgeElement_columnEdge (g : CongruenceElement F m) :
    edgeElement (columnEdge (h := h) g) = g := by
  unfold columnEdge
  split_ifs <;> rfl

omit [Fintype F] in
theorem tannerEnds_rowEdge (g : CongruenceElement F m) :
    (tannerEnds (rowEdge (h := h) g)).1 = rowOf g := by
  unfold rowEdge
  split_ifs <;> rfl

omit [Fintype F] in
theorem tannerEnds_columnEdge (g : CongruenceElement F m) :
    (tannerEnds (columnEdge (h := h) g)).2 = columnOf g := by
  unfold columnEdge
  split_ifs <;> rfl

omit [Fintype F] in
theorem rowEdge_of_ne {g : CongruenceElement F m} (hg : levelOneMap h g ≠ 0) :
    rowEdge (h := h) g = .inl ⟨g, hg⟩ :=
  dite_eq_right hg

omit [Fintype F] in
theorem columnEdge_of_ne {g : CongruenceElement F m} (hg : levelOneMap h g ≠ 0) :
    columnEdge (h := h) g = .inl ⟨g, hg⟩ :=
  dite_eq_right hg

omit [Fintype F] in
theorem mk_out_mul_row (r : RowVertex F m h) (t : F) :
    (QuotientGroup.mk (r.out * unipotentRow h t) : RowVertex F m h) = r := by
  have hb : unipotentRow h t ∈ rowSubgroup F m h := Subgroup.subset_closure (Set.mem_range_self t)
  rw [QuotientGroup.mk_mul_of_mem _ hb, QuotientGroup.out_eq']

omit [Fintype F] in
theorem mk_out_mul_column (c : ColumnVertex F m) (t : F) :
    (QuotientGroup.mk (c.out * unipotentColumn t) : ColumnVertex F m) = c := by
  have hb : unipotentColumn t ∈ columnSubgroup F m := Subgroup.subset_closure (Set.mem_range_self t)
  rw [QuotientGroup.mk_mul_of_mem _ hb, QuotientGroup.out_eq']

def slotOf (e : TannerEdge F m h) : (tannerNetwork F m h).Slot 1 :=
  Sigma.mk e (⟨0, by show 0 < 1 * 1; omega⟩ : Fin ((tannerNetwork F m h).cap e * 1))

noncomputable def rowIndex (r : RowVertex F m h) (t : F) :
    (tannerNetwork F m h).View 1 1 (.inl r) :=
  .inl ⟨slotOf (rowEdge (r.out * unipotentRow h t)), Or.inl (by
    show (tannerEnds (rowEdge (h := h) (r.out * unipotentRow h t))).1 = .inl r
    rw [tannerEnds_rowEdge, rowOf, mk_out_mul_row])⟩

noncomputable def columnIndex (c : ColumnVertex F m) (t : F) :
    (tannerNetwork F m h).View 1 1 (.inr (.inl c)) :=
  .inl ⟨slotOf (columnEdge (c.out * unipotentColumn t)), Or.inr (by
    show (tannerEnds (columnEdge (h := h) (c.out * unipotentColumn t))).2 = .inr (.inl c)
    rw [tannerEnds_columnEdge, columnOf, mk_out_mul_column])⟩

def sourceSlotIndex (δ : KernelElement F m h) : (tannerNetwork F m h).View 1 1 (sourceOf δ) :=
  .inl ⟨slotOf (.inr (.inl δ)), Or.inr rfl⟩

def inputIndex (δ : KernelElement F m h) : (tannerNetwork F m h).View 1 1 (sourceOf δ) :=
  .inr (.inl ⟨(δ, 0), rfl⟩)

def sinkSlotIndex (δ : KernelElement F m h) : (tannerNetwork F m h).View 1 1 (sinkOf δ) :=
  .inl ⟨slotOf (.inr (.inr δ)), Or.inl rfl⟩

def claimIndex (δ : KernelElement F m h) : (tannerNetwork F m h).View 1 1 (sinkOf δ) :=
  .inr (.inr ⟨(δ, 0), rfl⟩)

variable (h) in
noncomputable def tannerCheck : (v : TannerVertex F m h) →
    Submodule F ((tannerNetwork F m h).View 1 1 v → F)
  | .inl r => (reedSolomonCode F (2 * h)).comap (LinearMap.funLeft F F (rowIndex r))
  | .inr (.inl c) => (reedSolomonCode F (2 * h)).comap (LinearMap.funLeft F F (columnIndex c))
  | .inr (.inr (.inl δ)) =>
    LinearMap.ker (LinearMap.proj (R := F)
      (φ := fun _ : (tannerNetwork F m h).View 1 1 (sourceOf δ) => F) (sourceSlotIndex δ) -
      LinearMap.proj (R := F)
        (φ := fun _ : (tannerNetwork F m h).View 1 1 (sourceOf δ) => F) (inputIndex δ))
  | .inr (.inr (.inr δ)) =>
    LinearMap.ker (LinearMap.proj (R := F)
      (φ := fun _ : (tannerNetwork F m h).View 1 1 (sinkOf δ) => F) (sinkSlotIndex δ) -
      LinearMap.proj (R := F)
        (φ := fun _ : (tannerNetwork F m h).View 1 1 (sinkOf δ) => F) (claimIndex δ))

theorem exists_interpolant_of_values (hF : IsFrobeniusInvolution F h)
    (α : KernelElement F m h → F) :
    ∃ f : CongruenceElement F m → F,
      (∀ g, (fun t => f (g * unipotentRow h t)) ∈ reedSolomonCode F (2 * h)) ∧
      (∀ g, (fun t => f (g * unipotentColumn t)) ∈ reedSolomonCode F (2 * h)) ∧
      ∀ δ : KernelElement F m h, f δ.1 = α δ := by
  classical
  choose f hrow hcol hval using fun δ : KernelElement F m h =>
    exists_interpolant hF δ.1
  have := Fintype.ofFinite (KernelElement F m h)
  refine ⟨fun g => ∑ δ, α δ * f δ g, fun g => ?_, fun g => ?_, fun δ => ?_⟩
  · have := Submodule.sum_mem _ fun δ (_ : δ ∈ Finset.univ) =>
      Submodule.smul_mem (reedSolomonCode F (2 * h)) (α δ) (hrow δ g)
    convert this using 1
    funext t
    simp [Finset.sum_apply, smul_eq_mul]
  · have := Submodule.sum_mem _ fun δ (_ : δ ∈ Finset.univ) =>
      Submodule.smul_mem (reedSolomonCode F (2 * h)) (α δ) (hcol δ g)
    convert this using 1
    funext t
    simp [Finset.sum_apply, smul_eq_mul]
  · simp only
    rw [Fintype.sum_eq_single δ]
    · rw [hval δ δ.1 δ.2, ite_eq_left rfl, mul_one]
    · intro δ' hδ'
      rw [hval δ' δ.1 δ.2, ite_eq_right (fun h' => hδ' (Subtype.ext h'.symm)), mul_zero]

omit [Fintype F] in
theorem rowEdge_of_eq {δ : KernelElement F m h} : rowEdge (h := h) δ.1 = .inr (.inl δ) :=
  dite_eq_left δ.2

omit [Fintype F] in
theorem columnEdge_of_eq {δ : KernelElement F m h} : columnEdge (h := h) δ.1 = .inr (.inr δ) :=
  dite_eq_left δ.2

omit [Fintype F] in
theorem exists_out_mul_row (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
    (g : CongruenceElement F m) :
    ∃ t, ((QuotientGroup.mk g : RowVertex F m h).out * unipotentRow h t) = g := by
  obtain ⟨⟨k, hk⟩, hkg⟩ := QuotientGroup.mk_out_eq_mul (rowSubgroup F m h) g
  obtain ⟨t, ht⟩ := (mem_rowSubgroup hfrob hh).1 ((rowSubgroup F m h).inv_mem hk)
  exact ⟨t, by rw [hkg, ht, mul_inv_cancel_right]⟩

omit [Fintype F] in
theorem exists_out_mul_column (g : CongruenceElement F m) :
    ∃ t, ((QuotientGroup.mk g : ColumnVertex F m).out * unipotentColumn t) = g := by
  obtain ⟨⟨k, hk⟩, hkg⟩ := QuotientGroup.mk_out_eq_mul (columnSubgroup F m) g
  obtain ⟨t, ht⟩ := mem_columnSubgroup.1 ((columnSubgroup F m).inv_mem hk)
  exact ⟨t, by rw [hkg, ht, mul_inv_cancel_right]⟩

theorem tannerNetwork_certifiesRate (hF : IsFrobeniusInvolution F h)
    (hd : 2 * (2 * h) < Fintype.card F - 1) :
    (tannerNetwork F m h).CertifiesRate F 1 1 := by
  classical
  refine ⟨⟨tannerCheck h, fun a => ?_, fun x a c hacc => ?_⟩⟩
  · obtain ⟨f, hrow, hcol, hval⟩ := exists_interpolant_of_values hF fun δ => a (δ, 0)
    refine ⟨fun s => f (edgeElement s.1), fun v => ?_⟩
    rcases v with r | c | δ | δ
    · simp only [tannerCheck, Submodule.mem_comap]
      convert hrow r.out using 1
      funext t
      simp [LinearMap.funLeft_apply, rowIndex, Network.view, slotOf, edgeElement_rowEdge]
    · simp only [tannerCheck, Submodule.mem_comap]
      convert hcol c.out using 1
      funext t
      simp [LinearMap.funLeft_apply, columnIndex, Network.view, slotOf, edgeElement_columnEdge]
    · refine LinearMap.mem_ker.2 ?_
      change ((tannerNetwork F m h).view (sourceOf δ) (fun s => f (edgeElement s.1)) a a)
          (sourceSlotIndex δ) -
        ((tannerNetwork F m h).view (sourceOf δ) (fun s => f (edgeElement s.1)) a a)
          (inputIndex δ) = 0
      simp [sourceSlotIndex, inputIndex, Network.view, slotOf, edgeElement, hval]
    · refine LinearMap.mem_ker.2 ?_
      change ((tannerNetwork F m h).view (sinkOf δ) (fun s => f (edgeElement s.1)) a a)
          (sinkSlotIndex δ) -
        ((tannerNetwork F m h).view (sinkOf δ) (fun s => f (edgeElement s.1)) a a)
          (claimIndex δ) = 0
      simp [sinkSlotIndex, claimIndex, Network.view, slotOf, edgeElement, hval]
  · have := Fintype.ofFinite (CongruenceElement F m)
    have := Fintype.ofFinite (RowVertex F m h)
    have := Fintype.ofFinite (ColumnVertex F m)
    set ρ : CongruenceElement F m → F := fun g => x (slotOf (rowEdge g)) with hρ
    set κ : CongruenceElement F m → F := fun g => x (slotOf (columnEdge g)) with hκ
    have hsrc : ∀ δ : KernelElement F m h, x (slotOf (.inr (.inl δ))) = a (δ, 0) := fun δ => by
      have h0 := hacc (sourceOf δ)
      simp only [tannerCheck, sourceOf] at h0
      have h1 : (tannerNetwork F m h).view _ x a c (sourceSlotIndex δ) -
          (tannerNetwork F m h).view _ x a c (inputIndex δ) = 0 :=
        LinearMap.mem_ker.1 h0
      simpa [sourceSlotIndex, inputIndex, Network.view, sub_eq_zero] using h1
    have hsnk : ∀ δ : KernelElement F m h, x (slotOf (.inr (.inr δ))) = c (δ, 0) := fun δ => by
      have h0 := hacc (sinkOf δ)
      simp only [tannerCheck, sinkOf] at h0
      have h1 : (tannerNetwork F m h).view _ x a c (sinkSlotIndex δ) -
          (tannerNetwork F m h).view _ x a c (claimIndex δ) = 0 :=
        LinearMap.mem_ker.1 h0
      simpa [sinkSlotIndex, claimIndex, Network.view, sub_eq_zero] using h1
    have hρrow : ∀ g, (fun t => ρ (g * unipotentRow h t)) ∈ reedSolomonCode F (2 * h) := by
      intro g
      have hmem := hacc (.inl (QuotientGroup.mk g))
      simp only [tannerCheck, Submodule.mem_comap] at hmem
      obtain ⟨t₀, ht₀⟩ := exists_out_mul_row hF.add_pow hF.pos g
      have := mem_reedSolomonCode_comp_add hmem t₀
      convert this using 1
      funext t
      simp only [LinearMap.funLeft_apply, rowIndex, Network.view, hρ]
      conv_lhs => rw [← ht₀]
      rw [mul_assoc, unipotentRow_mul hF.add_pow]
    have hκcol : ∀ g, (fun t => κ (g * unipotentColumn t)) ∈ reedSolomonCode F (2 * h) := by
      intro g
      have hmem := hacc (.inr (.inl (QuotientGroup.mk g)))
      simp only [tannerCheck, Submodule.mem_comap] at hmem
      obtain ⟨t₀, ht₀⟩ := exists_out_mul_column g
      have := mem_reedSolomonCode_comp_add hmem t₀
      convert this using 1
      funext t
      simp only [LinearMap.funLeft_apply, columnIndex, Network.view, hκ]
      conv_lhs => rw [← ht₀]
      rw [mul_assoc, unipotentColumn_mul]
    funext ⟨δ₀, i⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    obtain ⟨f, hrow, hcol, hval⟩ := exists_interpolant hF δ₀.1
    have h1 := sum_mul_eq_zero_of_cosets (K := rowSubgroup F m h) (unipotentRow h)
      (unipotentRow_injective hF.pow_pow) (fun g => mem_rowSubgroup hF.add_pow hF.pos) hd ρ f hρrow
      hrow
    have h2 := sum_mul_eq_zero_of_cosets (K := columnSubgroup F m) unipotentColumn
      (unipotentColumn_injective hF.pos) (fun g => mem_columnSubgroup) hd κ f hκcol hcol
    have h3 : ∑ g, (ρ g - κ g) * f g = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, h1, h2, sub_zero]
    rw [Fintype.sum_eq_single δ₀.1] at h3
    · have e1 : ρ δ₀.1 = a (δ₀, 0) := by
        show x (slotOf (rowEdge δ₀.1)) = a (δ₀, 0)
        refine (congrArg (fun e => x (slotOf e)) rowEdge_of_eq).trans ?_
        exact hsrc δ₀
      have e2 : κ δ₀.1 = c (δ₀, 0) := by
        show x (slotOf (columnEdge δ₀.1)) = c (δ₀, 0)
        refine (congrArg (fun e => x (slotOf e)) columnEdge_of_eq).trans ?_
        exact hsnk δ₀
      rw [hval δ₀.1 δ₀.2, ite_eq_left rfl, mul_one, e1, e2] at h3
      exact (sub_eq_zero.1 h3).symm
    · intro g hg
      by_cases hpg : levelOneMap h g = 0
      · rw [hval g hpg, ite_eq_right hg, mul_zero]
      · show (x (slotOf (rowEdge g)) - x (slotOf (columnEdge g))) * f g = 0
        rw [rowEdge_of_ne hpg, columnEdge_of_ne hpg, sub_self, zero_mul]

end B0082
