module

public import B0128.Cayley.Level
public import B0128.Certificate.Relabel
public import B0082.Certificate.Tanner
public import B0082.Network.Counting
public import B0128.Statements.Main

@[expose] public section

namespace B0128

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network

open Matrix

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ} [Fact (1 < m)] {h : ℕ}

section Kernel

variable (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)

def kernelSubgroup : Subgroup (CongruenceElement F m) where
  carrier := {g | levelOneMap h g = 0}
  mul_mem' {g g'} hg hg' := by
    simp only [Set.mem_ofPred_eq] at hg hg' ⊢
    rw [levelOneMap_mul hfrob, hg, hg', add_zero]
  one_mem' := levelOneMap_one h hh
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rw [levelOneMap_inv hfrob hh, hg, neg_zero]

variable {hfrob hh}

omit [Fintype F] [DecidableEq F] in
theorem mem_kernelSubgroup {g : CongruenceElement F m} :
    g ∈ kernelSubgroup (m := m) hfrob hh ↔ levelOneMap h g = 0 := Iff.rfl

end Kernel

variable (h) in
noncomputable def rowNormalize (g : CongruenceElement F m) : CongruenceElement F m :=
  g * unipotentRow h (-(levelOneMap h g).1) * unipotentColumn (-(levelOneMap h g).2)

variable (h) in
noncomputable def columnNormalize (g : CongruenceElement F m) : CongruenceElement F m :=
  g * unipotentColumn (-(levelOneMap h g).2) * unipotentRow h (-(levelOneMap h g).1)

section LevelOneMap

variable (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
  (hinv : ∀ a : F, (a ^ h) ^ h = a)

include hfrob hh hinv

omit [Fintype F] [DecidableEq F] hfrob hh in
theorem levelOneMap_unipotentRow' (t : F) : levelOneMap h (unipotentRow (m := m) h t) = (t, 0) := by
  rw [levelOneMap_unipotentRow, hinv]

omit [Fintype F] [DecidableEq F] hfrob hinv in
theorem levelOneMap_unipotentColumn' (t : F) :
    levelOneMap h (unipotentColumn (m := m) t) = (0, t) :=
  levelOneMap_unipotentColumn hh t

omit [Fintype F] [DecidableEq F] in
theorem levelOneMap_rowNormalize (g : CongruenceElement F m) :
    levelOneMap h (rowNormalize h g) = 0 := by
  rw [rowNormalize, levelOneMap_mul hfrob, levelOneMap_mul hfrob,
    levelOneMap_unipotentRow' hinv,
    levelOneMap_unipotentColumn' hh]
  ext <;> simp

omit [Fintype F] [DecidableEq F] in
theorem levelOneMap_columnNormalize (g : CongruenceElement F m) :
    levelOneMap h (columnNormalize h g) = 0 := by
  rw [columnNormalize, levelOneMap_mul hfrob, levelOneMap_mul hfrob,
    levelOneMap_unipotentRow' hinv,
    levelOneMap_unipotentColumn' hh]
  ext <;> simp

omit [Fintype F] [DecidableEq F] hh in
theorem rowNormalize_mul_row (g : CongruenceElement F m) (t : F) :
    rowNormalize h (g * unipotentRow h t) = rowNormalize h g := by
  have hp : levelOneMap h (g * unipotentRow h t) = levelOneMap h g + (t, 0) := by
    rw [levelOneMap_mul hfrob, levelOneMap_unipotentRow' hinv]
  rw [rowNormalize, rowNormalize, hp]
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  rw [mul_assoc g, unipotentRow_mul hfrob,
    show t + -((levelOneMap h g).1 + t) = -(levelOneMap h g).1 by ring]

omit [Fintype F] [DecidableEq F] hinv in
theorem columnNormalize_mul_column (g : CongruenceElement F m) (t : F) :
    columnNormalize h (g * unipotentColumn t) = columnNormalize h g := by
  have hp : levelOneMap h (g * unipotentColumn t) = levelOneMap h g + (0, t) := by
    rw [levelOneMap_mul hfrob, levelOneMap_unipotentColumn' hh]
  rw [columnNormalize, columnNormalize, hp]
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  rw [mul_assoc g, unipotentColumn_mul,
    show t + -((levelOneMap h g).2 + t) = -(levelOneMap h g).2 by ring]

omit [Fintype F] [DecidableEq F] hh in
theorem levelOneMap_mul_row (g : CongruenceElement F m) (t : F) :
    (levelOneMap h (g * unipotentRow h t)).2 = (levelOneMap h g).2 := by
  rw [levelOneMap_mul hfrob, levelOneMap_unipotentRow' hinv]
  simp

omit [Fintype F] [DecidableEq F] hinv in
theorem levelOneMap_mul_column (g : CongruenceElement F m) (t : F) :
    (levelOneMap h (g * unipotentColumn t)).1 = (levelOneMap h g).1 := by
  rw [levelOneMap_mul hfrob, levelOneMap_unipotentColumn' hh]
  simp

omit [Fintype F] [DecidableEq F] in
theorem levelOneMap_pathElement {g : CongruenceElement F m} (hg : levelOneMap h g = 0) (a b : F) :
    levelOneMap h (g * unipotentColumn b * unipotentRow h a) = (a, b) := by
  rw [levelOneMap_mul hfrob, levelOneMap_mul hfrob, hg, levelOneMap_unipotentRow' hinv,
    levelOneMap_unipotentColumn' hh]
  ext <;> simp

omit [Fintype F] [DecidableEq F] in
theorem rowNormalize_pathElement {g : CongruenceElement F m} (hg : levelOneMap h g = 0) (a b : F) :
    rowNormalize h (g * unipotentColumn b * unipotentRow h a) = g := by
  rw [rowNormalize, levelOneMap_pathElement hfrob hh hinv hg]
  dsimp only
  rw [mul_assoc (g * unipotentColumn b), unipotentRow_mul hfrob, add_neg_cancel,
    unipotentRow_zero hh, mul_one, mul_assoc, unipotentColumn_mul, add_neg_cancel,
    unipotentColumn_zero, mul_one]

omit [Fintype F] [DecidableEq F] in
theorem columnNormalize_pathElement {g : CongruenceElement F m} (hg : levelOneMap h g = 0)
    (a b : F) :
    columnNormalize h (g * unipotentColumn b * unipotentRow h a) =
      g * (unipotentColumn b * unipotentRow h a * unipotentColumn (-b) * unipotentRow h (-a)) := by
  rw [columnNormalize, levelOneMap_pathElement hfrob hh hinv hg]
  dsimp only
  simp only [mul_assoc]

omit [Fintype F] [DecidableEq F] hinv in
theorem pathElement_rowNormalize (g : CongruenceElement F m) :
    rowNormalize h g * unipotentColumn (levelOneMap h g).2 *
      unipotentRow h (levelOneMap h g).1 = g := by
  rw [rowNormalize, mul_assoc (g * _), unipotentColumn_mul, neg_add_cancel, unipotentColumn_zero,
    mul_one, mul_assoc, unipotentRow_mul hfrob, neg_add_cancel, unipotentRow_zero hh, mul_one]

end LevelOneMap

section Blocks

variable (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
  (hinv : ∀ a : F, (a ^ h) ^ h = a)

noncomputable def rowBlock (g : CongruenceElement F m) : CongruenceElement F m :=
  if (levelOneMap h g).2 = 0 then rowNormalize h g * (commutatorElement h unitPair)⁻¹
  else rowNormalize h g

noncomputable def columnBlock (g : CongruenceElement F m) : CongruenceElement F m :=
  if (levelOneMap h g).1 = 0 then columnNormalize h g
  else columnNormalize h g * (commutatorElement h unitPair)⁻¹

include hfrob hh hinv

omit [Fintype F] hh in
theorem rowBlock_mul (g : CongruenceElement F m) (t : F) :
    rowBlock (h := h) (g * unipotentRow h t) = rowBlock (h := h) g := by
  unfold rowBlock
  rw [levelOneMap_mul_row hfrob hinv, rowNormalize_mul_row hfrob hinv]

omit [Fintype F] hinv in
theorem columnBlock_mul (g : CongruenceElement F m) (t : F) :
    columnBlock (h := h) (g * unipotentColumn t) = columnBlock (h := h) g := by
  unfold columnBlock
  rw [levelOneMap_mul_column hfrob hh, columnNormalize_mul_column hfrob hh]

end Blocks

section KernelNetwork

variable (hfrob : ∀ a b : F, (a + b) ^ h = a ^ h + b ^ h) (hh : 0 < h)
  (hinv : ∀ a : F, (a ^ h) ^ h = a)

include hfrob hh hinv in
omit [Fintype F] [DecidableEq F] in
theorem levelOneMap_commutatorElement (x : NonzeroPair F) :
    levelOneMap h (commutatorElement (m := m) h x) = 0 := by
  rw [commutatorElement, levelOneMap_mul hfrob, levelOneMap_mul hfrob, levelOneMap_mul hfrob,
    levelOneMap_unipotentRow' hinv, levelOneMap_unipotentRow' hinv,
    levelOneMap_unipotentColumn' hh, levelOneMap_unipotentColumn' hh]
  ext <;> simp

include hfrob hh hinv in
omit [Fintype F] [DecidableEq F] in
theorem pairHom_mem (w : FreeGroup (NonzeroPair F)) :
    pairHom (m := m) h w ∈ kernelSubgroup hfrob hh := by
  have key : (kernelSubgroup (m := m) hfrob hh).subtype.comp
      (FreeGroup.lift fun x => (⟨commutatorElement h x,
        levelOneMap_commutatorElement hfrob hh hinv x⟩ :
        kernelSubgroup (m := m) hfrob hh)) = pairHom h :=
    FreeGroup.ext_hom _ _ fun x => by
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, Subgroup.subtype_apply, pairHom]
  rw [← key]
  exact Subtype.property _

variable {n : ℕ} (hc : Fintype.card (NonzeroPair F) = n + 1)

theorem levelHom_of_zero : levelHom (m := m) h hc (FreeGroup.of 0) =
    commutatorElement h unitPair := by
  rw [levelHom, MonoidHom.comp_apply, wordHom, FreeGroup.lift_apply_of, ite_eq_left rfl, pairHom,
    FreeGroup.lift_apply_of]

theorem levelHom_of_succ (i : Fin n) : levelHom (m := m) h hc (FreeGroup.of i.succ) =
    commutatorElement h (pairEquiv hc i.succ) * (commutatorElement h unitPair)⁻¹ := by
  rw [levelHom, MonoidHom.comp_apply, wordHom, FreeGroup.lift_apply_of,
    ite_eq_right (Fin.succ_ne_zero i), map_mul, map_inv, pairHom, FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of]

include hinv in
theorem levelHom_mem (w : FreeGroup (Fin (n + 1))) :
    levelHom (m := m) h hc w ∈ kernelSubgroup hfrob hh :=
  pairHom_mem hfrob hh hinv _

noncomputable def kernelNetwork : Network :=
  letI : Fintype (kernelSubgroup (m := m) hfrob hh) := Fintype.ofFinite _
  letI : DecidableEq (kernelSubgroup (m := m) hfrob hh) := Classical.decEq _
  cayleyNetwork (kernelSubgroup (m := m) hfrob hh)
    (fun i : Fin n => ⟨levelHom h hc (FreeGroup.of i.succ), levelHom_mem hfrob hh hinv hc _⟩)
    ⟨levelHom h hc (FreeGroup.of 0), levelHom_mem hfrob hh hinv hc _⟩

include hinv in
omit [Fintype F] in
theorem rowBlock_mem (g : CongruenceElement F m) :
    rowBlock (h := h) g ∈ kernelSubgroup hfrob hh := by
  have h1 : rowNormalize h g ∈ kernelSubgroup (m := m) hfrob hh :=
    levelOneMap_rowNormalize hfrob hh hinv g
  have h2 : commutatorElement h unitPair ∈ kernelSubgroup (m := m) hfrob hh :=
    levelOneMap_commutatorElement hfrob hh hinv unitPair
  unfold rowBlock
  split_ifs
  · exact mul_mem h1 (inv_mem h2)
  · exact h1

include hinv in
omit [Fintype F] in
theorem columnBlock_mem (g : CongruenceElement F m) :
    columnBlock (h := h) g ∈ kernelSubgroup hfrob hh := by
  have h1 : columnNormalize h g ∈ kernelSubgroup (m := m) hfrob hh :=
    levelOneMap_columnNormalize hfrob hh hinv g
  have h2 : commutatorElement h unitPair ∈ kernelSubgroup (m := m) hfrob hh :=
    levelOneMap_commutatorElement hfrob hh hinv unitPair
  unfold columnBlock
  split_ifs
  · exact h1
  · exact mul_mem h1 (inv_mem h2)

noncomputable def rowVertexBlock : RowVertex F m h → kernelSubgroup (m := m) hfrob hh :=
  Quotient.lift (fun g => ⟨rowBlock g, rowBlock_mem hfrob hh hinv g⟩) fun a b hab => by
    have hab' : a⁻¹ * b ∈ rowSubgroup F m h := QuotientGroup.leftRel_apply.1 hab
    obtain ⟨t, ht⟩ := (mem_rowSubgroup hfrob hh).1 hab'
    have hb : b = a * unipotentRow h t := by rw [ht, mul_inv_cancel_left]
    apply Subtype.ext
    show rowBlock a = rowBlock b
    rw [hb, rowBlock_mul hfrob hinv]

noncomputable def columnVertexBlock : ColumnVertex F m → kernelSubgroup (m := m) hfrob hh :=
  Quotient.lift (fun g => ⟨columnBlock (h := h) g, columnBlock_mem hfrob hh hinv g⟩)
    fun a b hab => by
      have hab' : a⁻¹ * b ∈ columnSubgroup F m := QuotientGroup.leftRel_apply.1 hab
      obtain ⟨t, ht⟩ := mem_columnSubgroup.1 hab'
      have hb : b = a * unipotentColumn t := by rw [ht, mul_inv_cancel_left]
      apply Subtype.ext
      show columnBlock (h := h) a = columnBlock b
      rw [hb, columnBlock_mul hfrob hh]

noncomputable def vertexBlock : TannerVertex F m h → kernelSubgroup (m := m) hfrob hh
  | .inl r => rowVertexBlock hfrob hh hinv r
  | .inr (.inl c) => columnVertexBlock hfrob hh hinv c
  | .inr (.inr (.inl δ)) => ⟨δ.1 * (commutatorElement h unitPair)⁻¹,
      mul_mem (show δ.1 ∈ kernelSubgroup (m := m) hfrob hh from δ.2)
        (inv_mem (levelOneMap_commutatorElement hfrob hh hinv unitPair))⟩
  | .inr (.inr (.inr δ)) => ⟨δ.1, δ.2⟩

include hinv in
omit [Fintype F] [DecidableEq F] in
theorem levelOneMap_pathEdge (x : NonzeroPair F) (y₀ : kernelSubgroup (m := m) hfrob hh) :
    levelOneMap h (y₀.1 * unipotentColumn x.1.2 * unipotentRow h x.1.1) ≠ 0 := by
  rw [levelOneMap_pathElement hfrob hh hinv y₀.2]
  intro h0
  exact x.2.1 (congrArg Prod.fst h0)

noncomputable def pathEdge : (kernelNetwork (m := m) hfrob hh hinv hc).E → TannerEdge F m h :=
  fun e => .inl ⟨e.1.1 * unipotentColumn (pairEquiv hc e.2.succ).1.2 *
    unipotentRow h (pairEquiv hc e.2.succ).1.1, levelOneMap_pathEdge hfrob hh hinv _ e.1⟩

noncomputable def sessionShift : KernelElement F m h ≃ kernelSubgroup (m := m) hfrob hh where
  toFun δ := ⟨δ.1 * (commutatorElement h unitPair)⁻¹,
    mul_mem (show δ.1 ∈ kernelSubgroup (m := m) hfrob hh from δ.2)
      (inv_mem (levelOneMap_commutatorElement hfrob hh hinv unitPair))⟩
  invFun y := ⟨y.1 * commutatorElement h unitPair,
    mul_mem y.2 (levelOneMap_commutatorElement hfrob hh hinv unitPair)⟩
  left_inv _ := Subtype.ext (inv_mul_cancel_right _ _)
  right_inv _ := Subtype.ext (mul_inv_cancel_right _ _)

include hfrob hh hinv in
omit [Fintype F] hfrob hinv in
theorem rowBlock_of_kernel {δ : CongruenceElement F m} (hδ : levelOneMap h δ = 0) :
    rowBlock (h := h) δ = δ * (commutatorElement h unitPair)⁻¹ := by
  rw [rowBlock, ite_eq_left (show (levelOneMap h δ).2 = 0 by simp [hδ]), rowNormalize, hδ,
    show (0 : F × F).1 = 0 from rfl, show (0 : F × F).2 = 0 from rfl, neg_zero,
    unipotentRow_zero hh, unipotentColumn_zero, mul_one, mul_one]

include hfrob hh hinv in
omit [Fintype F] hfrob hinv in
theorem columnBlock_of_kernel {δ : CongruenceElement F m} (hδ : levelOneMap h δ = 0) :
    columnBlock (h := h) δ = δ := by
  rw [columnBlock, ite_eq_left (show (levelOneMap h δ).1 = 0 by simp [hδ]), columnNormalize, hδ,
    show (0 : F × F).1 = 0 from rfl, show (0 : F × F).2 = 0 from rfl, neg_zero,
    unipotentRow_zero hh, unipotentColumn_zero, mul_one, mul_one]

include hfrob hh hinv in
omit [Fintype F] hfrob hinv in
theorem rowBlock_eq_columnBlock_of_axis {γ : CongruenceElement F m} (hγ : levelOneMap h γ ≠ 0)
    (h0 : (levelOneMap h γ).1 = 0 ∨ (levelOneMap h γ).2 = 0) :
    rowBlock (h := h) γ = columnBlock (h := h) γ := by
  rcases hab : levelOneMap h γ with ⟨a, b⟩
  rw [hab] at hγ h0
  rw [rowBlock, columnBlock, rowNormalize, columnNormalize, hab]
  dsimp only at h0 ⊢
  rcases h0 with ha0 | hb0
  · have hb0 : b ≠ 0 := fun hb0 => hγ (by simp [ha0, hb0])
    rw [ite_eq_right hb0, ite_eq_left ha0, ha0, neg_zero, unipotentRow_zero hh, mul_one, mul_one]
  · have ha0 : a ≠ 0 := fun ha0 => hγ (by simp [ha0, hb0])
    rw [ite_eq_left hb0, ite_eq_right ha0, hb0, neg_zero, unipotentColumn_zero, mul_one, mul_one]

include hfrob hh hinv in
omit [Fintype F] hinv in
theorem rowBlock_eq_columnBlock_of_one {γ : CongruenceElement F m}
    (h11 : levelOneMap h γ = (1, 1)) :
    rowBlock (h := h) γ = columnBlock (h := h) γ := by
  rw [rowBlock, columnBlock, rowNormalize, columnNormalize, h11]
  dsimp only
  rw [ite_eq_right one_ne_zero, ite_eq_right one_ne_zero]
  simp only [commutatorElement, unitPair, _root_.mul_inv_rev, mul_assoc,
    unipotentRow_neg hfrob hh, unipotentColumn_neg, inv_inv, inv_mul_cancel_left]

theorem exists_pathEdge {γ : CongruenceElement F m} (hγ : levelOneMap h γ ≠ 0)
    (ha : (levelOneMap h γ).1 ≠ 0)
    (hb : (levelOneMap h γ).2 ≠ 0) (h11 : levelOneMap h γ ≠ (1, 1)) :
    ∃ e', pathEdge hfrob hh hinv hc e' = .inl ⟨γ, hγ⟩ := by
  set x : NonzeroPair F := ⟨levelOneMap h γ, ha, hb⟩ with hxdef
  have hne : (pairEquiv hc).symm x ≠ 0 := by
    intro h0
    apply h11
    have := congrArg (pairEquiv hc) h0
    rw [Equiv.apply_symm_apply, pairEquiv_zero] at this
    exact congrArg Subtype.val this
  refine ⟨(⟨rowNormalize h γ, levelOneMap_rowNormalize hfrob hh hinv γ⟩,
    ((pairEquiv hc).symm x).pred hne),
    ?_⟩
  have hx' : pairEquiv hc (((pairEquiv hc).symm x).pred hne).succ = x := by
    rw [Fin.succ_pred, Equiv.apply_symm_apply]
  apply congrArg Sum.inl
  apply Subtype.ext
  show rowNormalize h γ *
      unipotentColumn (pairEquiv hc (((pairEquiv hc).symm x).pred hne).succ).1.2 *
      unipotentRow h (pairEquiv hc (((pairEquiv hc).symm x).pred hne).succ).1.1 = γ
  rw [hx']
  exact pathElement_rowNormalize hfrob hh γ

theorem pathEdge_injective : Function.Injective (pathEdge (m := m) hfrob hh hinv hc) := by
  rintro ⟨y₁, i₁⟩ ⟨y₂, i₂⟩ he
  have he1 := congrArg Subtype.val (Sum.inl_injective he)
  have hp := congrArg (levelOneMap h) he1
  rw [levelOneMap_pathElement hfrob hh hinv y₁.2, levelOneMap_pathElement hfrob hh hinv y₂.2] at hp
  have hx : pairEquiv hc i₁.succ = pairEquiv hc i₂.succ := Subtype.ext hp
  have hi : i₁ = i₂ := Fin.succ_injective _ ((pairEquiv hc).injective hx)
  subst hi
  have hl := congrArg (rowNormalize h) he1
  rw [rowNormalize_pathElement hfrob hh hinv y₁.2,
    rowNormalize_pathElement hfrob hh hinv y₂.2] at hl
  exact Prod.ext (Subtype.ext hl) rfl

theorem vertexBlock_pathEdge (e' : (kernelNetwork (m := m) hfrob hh hinv hc).E) :
    vertexBlock hfrob hh hinv ((tannerNetwork F m h).ends (pathEdge hfrob hh hinv hc e')).1 =
        ((kernelNetwork (m := m) hfrob hh hinv hc).ends e').1 ∧
      vertexBlock hfrob hh hinv ((tannerNetwork F m h).ends (pathEdge hfrob hh hinv hc e')).2 =
        ((kernelNetwork (m := m) hfrob hh hinv hc).ends e').2 := by
  obtain ⟨y₀, i⟩ := e'
  set x := pairEquiv hc i.succ with hx
  have hb : x.1.2 ≠ 0 := x.2.2
  have ha : x.1.1 ≠ 0 := x.2.1
  have hpos := levelOneMap_pathElement hfrob hh hinv y₀.2 x.1.1 x.1.2
  constructor
  · apply Subtype.ext
    show rowBlock (h := h) (y₀.1 * unipotentColumn x.1.2 * unipotentRow h x.1.1) = y₀.1
    rw [rowBlock, hpos]
    dsimp only
    rw [ite_eq_right hb, rowNormalize_pathElement hfrob hh hinv y₀.2]
  · apply Subtype.ext
    show columnBlock (h := h) (y₀.1 * unipotentColumn x.1.2 * unipotentRow h x.1.1) =
      y₀.1 * levelHom h hc (FreeGroup.of i.succ)
    rw [columnBlock, hpos]
    dsimp only
    rw [ite_eq_right ha, columnNormalize_pathElement hfrob hh hinv y₀.2, levelHom_of_succ, ← hx]
    simp only [commutatorElement, mul_assoc]

theorem vertexBlock_internal (e : TannerEdge F m h)
    (he : ∀ e', pathEdge (m := m) hfrob hh hinv hc e' ≠ e) :
    vertexBlock hfrob hh hinv ((tannerNetwork F m h).ends e).1 =
      vertexBlock hfrob hh hinv ((tannerNetwork F m h).ends e).2 := by
  apply Subtype.ext
  rcases e with ⟨γ, hγ⟩ | δ | δ
  · show rowBlock (h := h) γ = columnBlock (h := h) γ
    by_cases h0 : (levelOneMap h γ).1 = 0 ∨ (levelOneMap h γ).2 = 0
    · exact rowBlock_eq_columnBlock_of_axis hh hγ h0
    by_cases h11 : levelOneMap h γ = (1, 1)
    · exact rowBlock_eq_columnBlock_of_one hfrob hh h11
    push Not at h0
    obtain ⟨e', he'⟩ := exists_pathEdge hfrob hh hinv hc hγ h0.1 h0.2 h11
    exact absurd he' (he e')
  · show rowBlock (h := h) δ.1 = δ.1 * (commutatorElement h unitPair)⁻¹
    exact rowBlock_of_kernel hh δ.2
  · show δ.1 = columnBlock (h := h) δ.1
    exact (columnBlock_of_kernel hh δ.2).symm

theorem kernelNetwork_certifiesRate (hC : (tannerNetwork F m h).CertifiesRate F 1 1) :
    (kernelNetwork (m := m) hfrob hh hinv hc).CertifiesRate F 1 1 :=
  Network.certifiesRate_of_relabel (vertexBlock hfrob hh hinv) (pathEdge hfrob hh hinv hc)
    (pathEdge_injective hfrob hh hinv hc) (sessionShift hfrob hh hinv)
    (vertexBlock_pathEdge hfrob hh hinv hc) (fun _ => rfl)
    (vertexBlock_internal hfrob hh hinv hc) (fun _ => rfl)
    (fun δ => Subtype.ext (by
      show δ.1 * (commutatorElement h unitPair)⁻¹ * levelHom h hc (FreeGroup.of 0) = δ.1
      rw [levelHom_of_zero, inv_mul_cancel_right])) hC

end KernelNetwork

end B0128
