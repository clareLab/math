module

public import B0177.PositivePrimitive.Calculus

@[expose] public section

namespace B0177

open Matrix

universe u

variable {R : Type u} [Ring R]

section Action

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommGroup M] [Module R M]

theorem smulVec_one_submatrix (f : κ → ι) (x : ι → M) :
    smulVec ((1 : Matrix ι ι R).submatrix f id) x = x ∘ f := by
  ext i
  simp [smulVec_apply, Matrix.one_apply, ite_smul]

end Action

namespace PPFormula

variable {α β γ ν ν' : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ν] [Fintype ν']

def dom (G : PPFormula R (β ⊕ α)) : PPFormula R α := G.proj

def vert (G : PPFormula R (β ⊕ α)) : PPFormula R β := G.zeroFiber

def out (G : PPFormula R (β ⊕ α)) : PPFormula R β := (G.reindex (Equiv.sumComm α β)).proj

def kernel (G : PPFormula R (β ⊕ α)) : PPFormula R α :=
  (G.reindex (Equiv.sumComm α β)).zeroFiber

section Semantics

variable {M : Type*} [AddCommGroup M] [Module R M]

theorem mem_dom_sol (G : PPFormula R (β ⊕ α)) (x : α → M) :
    x ∈ (dom G).sol M ↔ ∃ y, Sum.elim y x ∈ G.sol M :=
  mem_proj_sol G x

theorem mem_vert_sol (G : PPFormula R (β ⊕ α)) (y : β → M) :
    y ∈ (vert G).sol M ↔ Sum.elim y 0 ∈ G.sol M :=
  mem_zeroFiber_sol G y

theorem mem_out_sol (G : PPFormula R (β ⊕ α)) (y : β → M) :
    y ∈ (out G).sol M ↔ ∃ x, Sum.elim y x ∈ G.sol M :=
  mem_proj_reindex_sol G y

theorem mem_kernel_sol' (G : PPFormula R (β ⊕ α)) (x : α → M) :
    x ∈ (kernel G).sol M ↔ Sum.elim (0 : β → M) x ∈ G.sol M :=
  mem_zeroFiber_reindex_sol G x

theorem mem_sol_of_sumElim (φ : PPFormula R (β ⊕ α)) {w : β ⊕ α → M}
    (h : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) ∈ φ.sol M) : w ∈ φ.sol M := by
  rwa [Sum.elim_comp_inl_inr] at h

theorem sumElim_mem_add (φ : PPFormula R (β ⊕ α)) {y y' : β → M} {x x' : α → M}
    (h : Sum.elim y x ∈ φ.sol M) (h' : Sum.elim y' x' ∈ φ.sol M) :
    Sum.elim (y + y') (x + x') ∈ φ.sol M := by
  rw [← sumElim_add_sumElim]
  exact φ.add_mem_sol h h'

end Semantics

theorem implies_refl (φ : PPFormula R ν) : φ.Implies φ := fun _ _ _ => subset_rfl

theorem implies_trans {φ ψ χ : PPFormula R ν} (h : φ.Implies ψ) (h' : ψ.Implies χ) :
    φ.Implies χ := fun M _ _ => (h M).trans (h' M)

theorem implies_of_sumElim {φ ψ : PPFormula R (β ⊕ α)}
    (h : ∀ (M : Type u) [AddCommGroup M] [Module R M] (y : β → M) (x : α → M),
      Sum.elim y x ∈ φ.sol M → Sum.elim y x ∈ ψ.sol M) : φ.Implies ψ := by
  intro M _ _ w hw
  rw [← Sum.elim_comp_inl_inr w] at hw ⊢
  exact h M _ _ hw

theorem sol_eq_of_sumElim {φ ψ : PPFormula R (β ⊕ α)}
    (h : ∀ (M : Type u) [AddCommGroup M] [Module R M] (y : β → M) (x : α → M),
      Sum.elim y x ∈ φ.sol M ↔ Sum.elim y x ∈ ψ.sol M) (M : Type u) [AddCommGroup M]
    [Module R M] : φ.sol M = ψ.sol M := by
  ext w
  rw [← Sum.elim_comp_inl_inr w]
  exact h M _ _

variable (r : SylvesterRank R)

def Admitted (G : PPFormula R (β ⊕ α)) : Prop :=
  (dom G).dim r = Fintype.card α ∧ (vert G).dim r = 0

def Equivalent (G H : PPFormula R (β ⊕ α)) : Prop :=
  (dom (G.inf H)).dim r = Fintype.card α

theorem dim_eq_of_admitted {G : PPFormula R (β ⊕ α)} (hG : Admitted r G) :
    G.dim r = Fintype.card α := by
  rw [dim_eq_zeroFiber_add_proj r G]
  exact (congrArg₂ (· + ·) hG.2 hG.1).trans (zero_add _)

theorem dim_eq_kernel_add_out (G : PPFormula R (β ⊕ α)) :
    G.dim r = (kernel G).dim r + (out G).dim r :=
  dim_eq_zeroFiber_add_proj_swap r G

theorem dim_out_le (G : PPFormula R (β ⊕ α)) : (out G).dim r ≤ G.dim r := by
  rw [dim_eq_kernel_add_out r G]
  linarith [dim_nonneg r (kernel G)]

theorem dim_le_dim_vert_add_dim_dom (G : PPFormula R (β ⊕ α)) :
    G.dim r ≤ (vert G).dim r + (dom G).dim r :=
  (dim_eq_zeroFiber_add_proj r G).le

theorem dom_implies {G H : PPFormula R (β ⊕ α)} (h : G.Implies H) : (dom G).Implies (dom H) := by
  intro M _ _ x hx
  rw [mem_dom_sol] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, h M hy⟩

theorem vert_implies {G H : PPFormula R (β ⊕ α)} (h : G.Implies H) : (vert G).Implies (vert H) :=
  fun M _ _ y hy => by
    rw [mem_vert_sol] at hy ⊢
    exact h M hy

theorem out_implies {G H : PPFormula R (β ⊕ α)} (h : G.Implies H) : (out G).Implies (out H) := by
  intro M _ _ y hy
  rw [mem_out_sol] at hy ⊢
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, h M hx⟩

theorem kernel_implies {G H : PPFormula R (β ⊕ α)} (h : G.Implies H) :
    (kernel G).Implies (kernel H) := fun M _ _ x hx => by
  rw [mem_kernel_sol'] at hx ⊢
  exact h M hx

theorem inf_implies_left (φ ψ : PPFormula R ν) : (φ.inf ψ).Implies φ :=
  fun _ _ _ _ h => ((mem_inf_sol φ ψ _).1 h).1

theorem inf_implies_right (φ ψ : PPFormula R ν) : (φ.inf ψ).Implies ψ :=
  fun _ _ _ _ h => ((mem_inf_sol φ ψ _).1 h).2

theorem implies_inf {χ φ ψ : PPFormula R ν} (h : χ.Implies φ) (h' : χ.Implies ψ) :
    χ.Implies (φ.inf ψ) :=
  fun M _ _ _ hx => (mem_inf_sol φ ψ _).2 ⟨h M hx, h' M hx⟩

theorem dim_eq_of_implies_of_le {φ ψ : PPFormula R ν} (h : φ.Implies ψ)
    (h' : ψ.dim r ≤ φ.dim r) : φ.dim r = ψ.dim r :=
  le_antisymm (dim_le_of_implies r h) h'

theorem admitted_of_implies {G K : PPFormula R (β ⊕ α)} (hG : Admitted r G) (h : K.Implies G)
    (hd : (dom K).dim r = Fintype.card α) : Admitted r K := by
  refine ⟨hd, le_antisymm ?_ (dim_nonneg r _)⟩
  exact (dim_le_of_implies r (vert_implies h)).trans hG.2.le

theorem equivalent_of_implies {G H K : PPFormula R (β ⊕ α)}
    (hK : (dom K).dim r = Fintype.card α) (hG : K.Implies G) (hH : K.Implies H) :
    Equivalent r G H :=
  le_antisymm (dim_le_card r _) (hK.symm.le.trans (dim_le_of_implies r
    (dom_implies (implies_inf hG hH))))

theorem equivalent_of_implies' {G H : PPFormula R (β ⊕ α)} (hG : Admitted r G)
    (h : G.Implies H) : Equivalent r G H :=
  equivalent_of_implies r hG.1 (implies_refl G) h

theorem equivalent_refl {G : PPFormula R (β ⊕ α)} (hG : Admitted r G) : Equivalent r G G :=
  equivalent_of_implies' r hG (implies_refl G)

theorem equivalent_symm {G H : PPFormula R (β ⊕ α)} (h : Equivalent r G H) :
    Equivalent r H G := by
  unfold Equivalent at h ⊢
  rw [← h]
  refine dim_eq_of_sol_eq r fun M _ _ => ?_
  ext x
  simp only [mem_dom_sol, mem_inf_sol]
  exact exists_congr fun _ => And.comm

theorem admitted_inf {G H : PPFormula R (β ⊕ α)} (hG : Admitted r G) (h : Equivalent r G H) :
    Admitted r (G.inf H) :=
  admitted_of_implies r hG (inf_implies_left G H) h

theorem dim_out_eq_of_implies {G K : PPFormula R (β ⊕ α)} (hG : Admitted r G)
    (hK : Admitted r K) (h : K.Implies G) : (out K).dim r = (out G).dim r := by
  refine le_antisymm (dim_le_of_implies r (out_implies h)) ?_
  have e₁ := dim_eq_kernel_add_out r K
  have e₂ := dim_eq_kernel_add_out r G
  have e₃ := dim_le_of_implies r (kernel_implies h)
  rw [dim_eq_of_admitted r hK] at e₁
  rw [dim_eq_of_admitted r hG] at e₂
  linarith

theorem dim_out_eq_of_equivalent {G H : PPFormula R (β ⊕ α)} (hG : Admitted r G)
    (hH : Admitted r H) (h : Equivalent r G H) : (out G).dim r = (out H).dim r := by
  have hI := admitted_inf r hG h
  rw [← dim_out_eq_of_implies r hG hI (inf_implies_left G H),
    dim_out_eq_of_implies r hH hI (inf_implies_right G H)]


variable [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq ν] [DecidableEq ν']

def comapFun (f : ν → ν') (φ : PPFormula R ν) : PPFormula R ν' :=
  φ.comap ((1 : Matrix ν' ν' R).submatrix f id)

def mapFun (f : ν' → ν) (φ : PPFormula R ν) : PPFormula R ν' :=
  map ((1 : Matrix ν ν R).submatrix f id) φ

def matrixGraph (P : Matrix β α R) : PPFormula R (β ⊕ α) :=
  ker (fromCols (1 : Matrix β β R) (-P))

def comp (G : PPFormula R (γ ⊕ β)) (H : PPFormula R (β ⊕ α)) : PPFormula R (γ ⊕ α) :=
  mapFun (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
    ((comapFun (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) G).inf
      (comapFun (Sum.inr : β ⊕ α → γ ⊕ (β ⊕ α)) H))

def add (G H : PPFormula R (β ⊕ α)) : PPFormula R (β ⊕ α) :=
  map (fromBlocks (fromCols (1 : Matrix β β R) 1) 0 0 (1 : Matrix α α R))
    ((comapFun (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) G).inf
      (comapFun (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) H))

def neg (G : PPFormula R (β ⊕ α)) : PPFormula R (β ⊕ α) :=
  G.comap (fromBlocks (-1 : Matrix β β R) 0 0 (1 : Matrix α α R))

def restrictDom (G : PPFormula R (β ⊕ α)) (D : PPFormula R α) : PPFormula R (β ⊕ α) :=
  G.inf (comapFun Sum.inr D)

def restrictOut (G : PPFormula R (β ⊕ α)) (D : PPFormula R β) : PPFormula R (β ⊕ α) :=
  G.inf (comapFun Sum.inl D)

section Semantics

variable {M : Type*} [AddCommGroup M] [Module R M]

omit [DecidableEq ν] in
theorem mem_comapFun_sol (f : ν → ν') (φ : PPFormula R ν) (x : ν' → M) :
    x ∈ (comapFun f φ).sol M ↔ x ∘ f ∈ φ.sol M := by
  rw [comapFun, mem_comap_sol, smulVec_one_submatrix]

theorem mem_mapFun_sol (f : ν' → ν) (φ : PPFormula R ν) (z : ν' → M) :
    z ∈ (mapFun f φ).sol M ↔ ∃ x ∈ φ.sol M, x ∘ f = z := by
  simp only [mapFun, mem_map_sol, smulVec_one_submatrix]

omit [DecidableEq α] in
theorem mem_matrixGraph_sol (P : Matrix β α R) (y : β → M) (x : α → M) :
    Sum.elim y x ∈ (matrixGraph P).sol M ↔ y = smulVec P x := by
  rw [matrixGraph, mem_ker_sol, fromCols_smulVec, one_smulVec, neg_smulVec, add_neg_eq_zero]

theorem mem_comp_sol (G : PPFormula R (γ ⊕ β)) (H : PPFormula R (β ⊕ α)) (z : γ → M)
    (x : α → M) :
    Sum.elim z x ∈ (comp G H).sol M ↔ ∃ y, Sum.elim z y ∈ G.sol M ∧ Sum.elim y x ∈ H.sol M := by
  rw [comp, mem_mapFun_sol]
  constructor
  · rintro ⟨v, hv, hz⟩
    rw [mem_inf_sol, mem_comapFun_sol, mem_comapFun_sol] at hv
    refine ⟨v ∘ Sum.inr ∘ Sum.inl, ?_, ?_⟩
    · have h : v ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) = Sum.elim z (v ∘ Sum.inr ∘ Sum.inl) := by
        ext (i | i)
        · exact congrFun hz (Sum.inl i)
        · rfl
      rw [← h]
      exact hv.1
    · have h : v ∘ (Sum.inr : β ⊕ α → γ ⊕ (β ⊕ α)) = Sum.elim (v ∘ Sum.inr ∘ Sum.inl) x := by
        ext (i | i)
        · rfl
        · exact congrFun hz (Sum.inr i)
      rw [← h]
      exact hv.2
  · rintro ⟨y, hy, hx⟩
    refine ⟨Sum.elim z (Sum.elim y x), ?_, ?_⟩
    · rw [mem_inf_sol, mem_comapFun_sol, mem_comapFun_sol]
      have h : Sum.elim z (Sum.elim y x) ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) = Sum.elim z y := by
        ext (i | i) <;> rfl
      rw [h]
      exact ⟨hy, hx⟩
    · ext (i | i) <;> rfl

theorem mem_add_sol (G H : PPFormula R (β ⊕ α)) (y : β → M) (x : α → M) :
    Sum.elim y x ∈ (add G H).sol M ↔
      ∃ y₁ y₂, Sum.elim y₁ x ∈ G.sol M ∧ Sum.elim y₂ x ∈ H.sol M ∧ y₁ + y₂ = y := by
  rw [add, mem_map_sol]
  constructor
  · rintro ⟨v, hv, hz⟩
    rw [mem_inf_sol, mem_comapFun_sol, mem_comapFun_sol] at hv
    rw [← Sum.elim_comp_inl_inr v, ← Sum.elim_comp_inl_inr (v ∘ Sum.inl), fromBlocks_smulVec,
      fromCols_smulVec, one_smulVec, one_smulVec, one_smulVec, zero_smulVec, zero_smulVec,
      add_zero, zero_add] at hz
    have h1 := congrArg (· ∘ Sum.inl) hz
    have h2 := congrArg (· ∘ Sum.inr) hz
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at h1 h2
    refine ⟨v ∘ Sum.inl ∘ Sum.inl, v ∘ Sum.inl ∘ Sum.inr, ?_, ?_, h1⟩
    · have h : v ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr = Sum.elim (v ∘ Sum.inl ∘ Sum.inl) x := by
        rw [← h2]
        ext (i | i) <;> rfl
      rw [← h]
      exact hv.1
    · have h : v ∘ Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr = Sum.elim (v ∘ Sum.inl ∘ Sum.inr) x := by
        rw [← h2]
        ext (i | i) <;> rfl
      rw [← h]
      exact hv.2
  · rintro ⟨y₁, y₂, h₁, h₂, rfl⟩
    refine ⟨Sum.elim (Sum.elim y₁ y₂) x, ?_, ?_⟩
    · rw [mem_inf_sol, mem_comapFun_sol, mem_comapFun_sol]
      have e₁ : Sum.elim (Sum.elim y₁ y₂) x ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr =
          Sum.elim y₁ x := by
        ext (i | i) <;> rfl
      have e₂ : Sum.elim (Sum.elim y₁ y₂) x ∘ Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr =
          Sum.elim y₂ x := by
        ext (i | i) <;> rfl
      rw [e₁, e₂]
      exact ⟨h₁, h₂⟩
    · rw [fromBlocks_smulVec, fromCols_smulVec, one_smulVec, one_smulVec, one_smulVec,
        zero_smulVec, zero_smulVec, add_zero, zero_add]

theorem mem_neg_sol (G : PPFormula R (β ⊕ α)) (y : β → M) (x : α → M) :
    Sum.elim y x ∈ (neg G).sol M ↔ Sum.elim (-y) x ∈ G.sol M := by
  rw [neg, mem_comap_sol, fromBlocks_smulVec, neg_smulVec, one_smulVec, one_smulVec,
    zero_smulVec, zero_smulVec, add_zero, zero_add]


theorem mem_restrictDom_sol (G : PPFormula R (β ⊕ α)) (D : PPFormula R α) (y : β → M)
    (x : α → M) :
    Sum.elim y x ∈ (restrictDom G D).sol M ↔ Sum.elim y x ∈ G.sol M ∧ x ∈ D.sol M := by
  rw [restrictDom, mem_inf_sol, mem_comapFun_sol, Sum.elim_comp_inr]

theorem mem_restrictOut_sol (G : PPFormula R (β ⊕ α)) (D : PPFormula R β) (y : β → M)
    (x : α → M) :
    Sum.elim y x ∈ (restrictOut G D).sol M ↔ Sum.elim y x ∈ G.sol M ∧ y ∈ D.sol M := by
  rw [restrictOut, mem_inf_sol, mem_comapFun_sol, Sum.elim_comp_inl]

end Semantics

theorem dim_inf_ge (φ ψ : PPFormula R ν) :
    φ.dim r + ψ.dim r - Fintype.card ν ≤ (φ.inf ψ).dim r := by
  have h := dim_sup_add_dim_inf r φ ψ
  have h' := dim_le_card r (φ.sup ψ)
  linarith

theorem dim_sup_le (φ ψ : PPFormula R ν) :
    (φ.sup ψ).dim r ≤ φ.dim r + ψ.dim r := by
  have h := dim_sup_add_dim_inf r φ ψ
  have h' := dim_nonneg r (φ.inf ψ)
  linarith

theorem equivalent_trans {G H K : PPFormula R (β ⊕ α)} (hG : Admitted r G) (hH : Admitted r H)
    (h₁ : Equivalent r G H) (h₂ : Equivalent r H K) : Equivalent r G K := by
  have hX := admitted_inf r hG h₁
  have hY := admitted_inf r hH h₂
  have dX := dim_eq_of_admitted r hX
  have dY := dim_eq_of_admitted r hY
  have hsup : ((G.inf H).sup (H.inf K)).dim r ≤ Fintype.card α := by
    rw [← dim_eq_of_admitted r hH]
    refine dim_le_of_implies r fun M _ _ w hw => ?_
    rw [mem_sup_sol] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := hw
    exact H.add_mem_sol (inf_implies_right G H M ha) (inf_implies_left H K M hb)
  have hmod := dim_sup_add_dim_inf r (G.inf H) (H.inf K)
  have hint : (Fintype.card α : ℝ) ≤ ((G.inf H).inf (H.inf K)).dim r := by
    linarith
  have hI : ((G.inf H).inf (H.inf K)).Implies (G.inf K) :=
    implies_inf (implies_trans (inf_implies_left _ _) (inf_implies_left _ _))
      (implies_trans (inf_implies_right _ _) (inf_implies_right _ _))
  have hv : (vert ((G.inf H).inf (H.inf K))).dim r = 0 :=
    le_antisymm ((dim_le_of_implies r (vert_implies (implies_trans (inf_implies_left _ _)
      (inf_implies_left _ _)))).trans hG.2.le) (dim_nonneg r _)
  have hd := dim_le_dim_vert_add_dim_dom r ((G.inf H).inf (H.inf K))
  refine le_antisymm (dim_le_card r _) ?_
  have hd' := dim_le_of_implies r (dom_implies hI)
  linarith

theorem dim_comapFun_inl (D : PPFormula R β) :
    (comapFun (Sum.inl : β → β ⊕ α) D).dim r = D.dim r + Fintype.card α := by
  rw [← dim_top r (ν := α), ← dim_prod]
  refine dim_eq_of_sol_eq r fun M _ _ => ?_
  ext w
  rw [mem_comapFun_sol, ← Sum.elim_comp_inl_inr w, mem_prod_sol, Sum.elim_comp_inl]
  exact ⟨fun h => ⟨h, mem_top_sol _⟩, fun h => h.1⟩

theorem dim_comapFun_inr (D : PPFormula R α) :
    (comapFun (Sum.inr : α → β ⊕ α) D).dim r = Fintype.card β + D.dim r := by
  rw [← dim_top r (ν := β), ← dim_prod]
  refine dim_eq_of_sol_eq r fun M _ _ => ?_
  ext w
  rw [mem_comapFun_sol, ← Sum.elim_comp_inl_inr w, mem_prod_sol, Sum.elim_comp_inr]
  exact ⟨fun h => ⟨mem_top_sol _, h⟩, fun h => h.2⟩

omit [DecidableEq α] in
theorem admitted_matrixGraph (P : Matrix β α R) : Admitted r (matrixGraph P) := by
  constructor
  · rw [← dim_top r (ν := α)]
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext x
    rw [mem_dom_sol]
    exact ⟨fun _ => mem_top_sol x, fun _ => ⟨_, (mem_matrixGraph_sol P _ x).2 rfl⟩⟩
  · rw [← dim_bot r (ν := β)]
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext y
    rw [mem_vert_sol, mem_matrixGraph_sol, mem_bot_sol, smulVec_zero]

theorem admitted_neg {G : PPFormula R (β ⊕ α)} (hG : Admitted r G) : Admitted r (neg G) := by
  constructor
  · rw [← hG.1]
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext x
    simp only [mem_dom_sol, mem_neg_sol]
    exact ⟨fun ⟨y, h⟩ => ⟨-y, h⟩, fun ⟨y, h⟩ => ⟨-y, by rwa [neg_neg]⟩⟩
  · rw [← hG.2]
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext y
    rw [mem_vert_sol, mem_neg_sol, ← mem_vert_sol, neg_mem_sol_iff]

theorem admitted_add {G H : PPFormula R (β ⊕ α)} (hG : Admitted r G) (hH : Admitted r H) :
    Admitted r (add G H) := by
  constructor
  · refine le_antisymm (dim_le_card r _) ?_
    have h1 := dim_inf_ge r (dom G) (dom H)
    have h2 : ((dom G).inf (dom H)).Implies (dom (add G H)) := by
      intro M _ _ x hx
      rw [mem_inf_sol, mem_dom_sol, mem_dom_sol] at hx
      obtain ⟨⟨y₁, h₁⟩, ⟨y₂, h₂⟩⟩ := hx
      exact (mem_dom_sol _ x).2 ⟨y₁ + y₂, (mem_add_sol G H _ x).2 ⟨y₁, y₂, h₁, h₂, rfl⟩⟩
    have h3 := dim_le_of_implies r h2
    rw [hG.1, hH.1] at h1
    linarith
  · refine le_antisymm ?_ (dim_nonneg r _)
    have h1 : (vert (add G H)).Implies ((vert G).sup (vert H)) := by
      intro M _ _ y hy
      rw [mem_vert_sol, mem_add_sol] at hy
      obtain ⟨y₁, y₂, h₁, h₂, rfl⟩ := hy
      exact (mem_sup_sol _ _ _).2 ⟨y₁, (mem_vert_sol G y₁).2 h₁, y₂, (mem_vert_sol H y₂).2 h₂, rfl⟩
    have h2 := dim_sup_le r (vert G) (vert H)
    have h3 := dim_le_of_implies r h1
    rw [hG.2, hH.2] at h2
    linarith

theorem admitted_comp {G : PPFormula R (γ ⊕ β)} {H : PPFormula R (β ⊕ α)} (hG : Admitted r G)
    (hH : Admitted r H) : Admitted r (comp G H) := by
  constructor
  · refine le_antisymm (dim_le_card r _) ?_
    have h1 := dim_inf_ge r H (comapFun (Sum.inl : β → β ⊕ α) (dom G))
    rw [dim_eq_of_admitted r hH, dim_comapFun_inl, hG.1, Fintype.card_sum] at h1
    have h2 := dim_le_dim_vert_add_dim_dom r (restrictOut H (dom G))
    have h3 : (vert (restrictOut H (dom G))).dim r ≤ 0 :=
      (dim_le_of_implies r (vert_implies (inf_implies_left H _))).trans hH.2.le
    have h4 : (dom (restrictOut H (dom G))).Implies (dom (comp G H)) := by
      intro M _ _ x hx
      rw [mem_dom_sol] at hx
      obtain ⟨y, hy⟩ := hx
      rw [mem_restrictOut_sol, mem_dom_sol] at hy
      obtain ⟨hy, z, hz⟩ := hy
      exact (mem_dom_sol _ x).2 ⟨z, (mem_comp_sol G H z x).2 ⟨y, hz, hy⟩⟩
    have h5 := dim_le_of_implies r h4
    push_cast at h1
    have h6 : (restrictOut H (dom G)).dim r = (H.inf (comapFun Sum.inl (dom G))).dim r := rfl
    linarith
  · refine le_antisymm ?_ (dim_nonneg r _)
    have h1 : (vert (comp G H)).Implies (out (restrictDom G (vert H))) := by
      intro M _ _ z hz
      rw [mem_vert_sol, mem_comp_sol] at hz
      obtain ⟨y, h₁, h₂⟩ := hz
      exact (mem_out_sol _ z).2 ⟨y, (mem_restrictDom_sol G _ z y).2 ⟨h₁, (mem_vert_sol H y).2 h₂⟩⟩
    have h2 := dim_out_le r (restrictDom G (vert H))
    have h3 := dim_le_dim_vert_add_dim_dom r (restrictDom G (vert H))
    have h4 : (vert (restrictDom G (vert H))).dim r ≤ 0 :=
      (dim_le_of_implies r (vert_implies (inf_implies_left G _))).trans hG.2.le
    have h5 : (dom (restrictDom G (vert H))).dim r ≤ 0 := by
      refine (dim_le_of_implies r fun M _ _ y hy => ?_).trans hH.2.le
      rw [mem_dom_sol] at hy
      obtain ⟨z, hz⟩ := hy
      exact ((mem_restrictDom_sol G _ z y).1 hz).2
    have h6 := dim_le_of_implies r h1
    linarith

theorem comp_implies {G G' : PPFormula R (γ ⊕ β)} {H H' : PPFormula R (β ⊕ α)}
    (hG : G.Implies G') (hH : H.Implies H') : (comp G H).Implies (comp G' H') := by
  refine implies_of_sumElim fun M _ _ z x h => ?_
  rw [mem_comp_sol] at h ⊢
  obtain ⟨y, h₁, h₂⟩ := h
  exact ⟨y, hG M h₁, hH M h₂⟩

theorem add_implies {G G' H H' : PPFormula R (β ⊕ α)} (hG : G.Implies G') (hH : H.Implies H') :
    (add G H).Implies (add G' H') := by
  refine implies_of_sumElim fun M _ _ y x h => ?_
  rw [mem_add_sol] at h ⊢
  obtain ⟨y₁, y₂, h₁, h₂, h₃⟩ := h
  exact ⟨y₁, y₂, hG M h₁, hH M h₂, h₃⟩

theorem neg_implies {G G' : PPFormula R (β ⊕ α)} (hG : G.Implies G') :
    (neg G).Implies (neg G') := by
  refine implies_of_sumElim fun M _ _ y x h => ?_
  rw [mem_neg_sol] at h ⊢
  exact hG M h

theorem dim_out_comp_le_left (G : PPFormula R (γ ⊕ β)) (H : PPFormula R (β ⊕ α)) :
    (out (comp G H)).dim r ≤ (out G).dim r := by
  refine dim_le_of_implies r fun M _ _ z hz => ?_
  rw [mem_out_sol] at hz ⊢
  obtain ⟨x, hx⟩ := hz
  rw [mem_comp_sol] at hx
  obtain ⟨y, hy, _⟩ := hx
  exact ⟨y, hy⟩

theorem dim_out_comp_le_right {G : PPFormula R (γ ⊕ β)} (hG : Admitted r G)
    (H : PPFormula R (β ⊕ α)) : (out (comp G H)).dim r ≤ (out H).dim r := by
  have h1 : (out (comp G H)).Implies (out (restrictDom G (out H))) := by
    intro M _ _ z hz
    rw [mem_out_sol] at hz
    obtain ⟨x, hx⟩ := hz
    rw [mem_comp_sol] at hx
    obtain ⟨y, h₁, h₂⟩ := hx
    exact (mem_out_sol _ z).2 ⟨y, (mem_restrictDom_sol G _ z y).2 ⟨h₁, (mem_out_sol H y).2
      ⟨x, h₂⟩⟩⟩
  have h2 := dim_out_le r (restrictDom G (out H))
  have h3 := dim_le_dim_vert_add_dim_dom r (restrictDom G (out H))
  have h4 : (vert (restrictDom G (out H))).dim r ≤ 0 :=
    (dim_le_of_implies r (vert_implies (inf_implies_left G _))).trans hG.2.le
  have h5 : (dom (restrictDom G (out H))).dim r ≤ (out H).dim r := by
    refine dim_le_of_implies r fun M _ _ y hy => ?_
    rw [mem_dom_sol] at hy
    obtain ⟨z, hz⟩ := hy
    exact ((mem_restrictDom_sol G _ z y).1 hz).2
  have h6 := dim_le_of_implies r h1
  linarith

theorem dim_out_add_le (G H : PPFormula R (β ⊕ α)) :
    (out (add G H)).dim r ≤ (out G).dim r + (out H).dim r := by
  refine (dim_le_of_implies r fun M _ _ y hy => ?_).trans (dim_sup_le r (out G) (out H))
  rw [mem_out_sol] at hy
  obtain ⟨x, hx⟩ := hy
  rw [mem_add_sol] at hx
  obtain ⟨y₁, y₂, h₁, h₂, rfl⟩ := hx
  exact (mem_sup_sol _ _ _).2 ⟨y₁, (mem_out_sol G _).2 ⟨x, h₁⟩, y₂, (mem_out_sol H _).2 ⟨x, h₂⟩,
    rfl⟩

theorem mem_out_neg_sol {M : Type*} [AddCommGroup M] [Module R M] (G : PPFormula R (β ⊕ α))
    (y : β → M) : y ∈ (out (neg G)).sol M ↔ -y ∈ (out G).sol M := by
  rw [mem_out_sol, mem_out_sol]
  exact exists_congr fun x => mem_neg_sol G y x

theorem dim_out_neg (G : PPFormula R (β ⊕ α)) : (out (neg G)).dim r = (out G).dim r := by
  refine dim_eq_of_sol_eq r fun M _ _ => ?_
  ext y
  rw [mem_out_neg_sol, neg_mem_sol_iff]

omit [DecidableEq α] in
theorem dim_out_matrixGraph (P : Matrix β α R) :
    (out (matrixGraph P)).dim r = r.rankOn P := by
  rw [← dim_map_top r P]
  refine dim_eq_of_sol_eq r fun M _ _ => ?_
  ext y
  rw [mem_out_sol, mem_map_sol]
  simp only [mem_matrixGraph_sol]
  exact ⟨fun ⟨x, h⟩ => ⟨x, mem_top_sol x, h.symm⟩, fun ⟨x, _, h⟩ => ⟨x, h.symm⟩⟩

omit [DecidableEq α] in
theorem equivalent_zero_of_dim_out {G : PPFormula R (β ⊕ α)} (hG : Admitted r G)
    (h : (out G).dim r = 0) : Equivalent r G (matrixGraph 0) := by
  refine equivalent_of_implies r (K := G.inf (matrixGraph 0)) ?_ (inf_implies_left _ _)
    (inf_implies_right _ _)
  have e := dim_eq_kernel_add_out r G
  rw [dim_eq_of_admitted r hG, h, add_zero] at e
  rw [e]
  refine dim_eq_of_sol_eq r fun M _ _ => ?_
  ext x
  rw [mem_dom_sol, mem_kernel_sol']
  simp only [mem_inf_sol, mem_matrixGraph_sol, zero_smulVec]
  constructor
  · rintro ⟨y, h₁, rfl⟩
    exact h₁
  · exact fun h₁ => ⟨0, h₁, rfl⟩

end PPFormula

end B0177
