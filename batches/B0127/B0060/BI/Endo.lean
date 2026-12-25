module

public import B0060.Basic.Corner
public import B0060.BI.Boolean

@[expose] public section

namespace B0060.BI

open Statements Statements.BI

universe u

variable {I : ConstraintSystem}

theorem E_mem (z : Var I) : (![Base.s, .var z] : Fin 2 → Base I) ∈ (Table.E z).tuples I :=
  Or.inl rfl

theorem E_cases {z : Var I} {b₁ b₂ : Base I}
    (h : (![b₁, b₂] : Fin 2 → Base I) ∈ (Table.E z).tuples I) :
    (b₁ = .s ∧ b₂ = .var z) ∨ (b₁ = .const .col ∧ ∃ a, b₂ = .const (.val z a)) := by
  rcases h with h | ⟨a, ha⟩
  · have h0 := congrFun h (0 : Fin 2)
    have h1 := congrFun h (1 : Fin 2)
    exact Or.inl ⟨h0, h1⟩
  · have h0 := congrFun ha (0 : Fin 2)
    have h1 := congrFun ha (1 : Fin 2)
    exact Or.inr ⟨h0.symm, a, h1.symm⟩

theorem G_mem (γ : I.Con) (i : Fin (I.arity γ)) :
    (![Base.var (.row γ), .var (.var (I.scope γ i))] : Fin 2 → Base I) ∈ (Table.G γ i).tuples I :=
  Or.inl rfl

section Endo

variable {𝒜 : Type*} [CStarAlgebra 𝒜] {Q₀ : 𝒜} {g : Base I → Base I → 𝒜}

theorem CornerEndo.pair (hg : CornerEndo I Q₀ g) {T : Table I} (hT : T.arity = 2)
    {t : Fin T.arity → Base I} (ht : t ∈ T.tuples I) {b : Fin T.arity → Base I}
    (hb : b ∉ T.tuples I) :
    g (t ⟨0, by omega⟩) (b ⟨0, by omega⟩) * g (t ⟨1, by omega⟩) (b ⟨1, by omega⟩) = 0 := by
  have h := hg.table T t ht b hb
  rwa [list_ofFn_prod_two_of_eq hT] at h

theorem CornerEndo.E_zero (hg : CornerEndo I Q₀ g) (z : Var I) {b₁ b₂ : Base I}
    (hb : ¬ ((b₁ = .s ∧ b₂ = .var z) ∨ (b₁ = .const .col ∧ ∃ a, b₂ = .const (.val z a)))) :
    g .s b₁ * g (.var z) b₂ = 0 :=
  hg.pair (T := .E z) rfl (E_mem z) (b := ![b₁, b₂]) fun h => hb (E_cases h)

theorem CornerEndo.G_zero (hg : CornerEndo I Q₀ g) (γ : I.Con) (i : Fin (I.arity γ))
    (t : ↥(I.allowed γ)) (b : I.D (I.scope γ i)) (hb : b ≠ t.1 i) :
    g (.var (.row γ)) (.const (.val (.row γ) t)) *
      g (.var (.var (I.scope γ i))) (.const (.val (.var (I.scope γ i)) b)) = 0 :=
  hg.pair (T := .G γ i) rfl (G_mem γ i)
    (b := ![.const (.val (.row γ) t), .const (.val (.var (I.scope γ i)) b)]) fun h => by
      rcases h with h | ⟨t', ht'⟩
      · have h0 := congrFun h (0 : Fin 2)
        change Base.const _ = Base.var _ at h0
        cases h0
      · have h0 := congrFun ht' (0 : Fin 2)
        have h1 := congrFun ht' (1 : Fin 2)
        change Base.const (.val (.row γ) t') = .const (.val (.row γ) t) at h0
        change Base.const (.val (.var (I.scope γ i)) (t'.1 i)) =
          .const (.val (.var (I.scope γ i)) b) at h1
        cases h0
        cases h1
        exact hb rfl

theorem CornerEndo.s_support (hg : CornerEndo I Q₀ g) {b : Base I} (h1 : b ≠ .s)
    (h2 : b ≠ .const .col) : g .s b = 0 :=
  eq_zero_of_forall_mul (hg.sum (.var .u)) (hg.right _ _) fun _ => hg.E_zero .u fun h => by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact h1 h
    · exact h2 h

theorem CornerEndo.s_eq_var (hg : CornerEndo I Q₀ g) (z : Var I) :
    g .s .s = g (.var z) (.var z) := by
  have h1 : g .s .s = g .s .s * g (.var z) (.var z) :=
    eq_mul_of_forall_ne (hg.sum (.var z)) (hg.right _ _) fun b₂ hb₂ => hg.E_zero z fun h => by
      rcases h with ⟨-, h⟩ | ⟨h, -⟩
      · exact hb₂ h
      · cases h
  have h2 : g (.var z) (.var z) = g .s .s * g (.var z) (.var z) :=
    eq_mul_of_forall_ne' (hg.sum .s) (hg.left _ _) fun b₁ hb₁ => hg.E_zero z fun h => by
      rcases h with ⟨h, -⟩ | ⟨-, a, h⟩
      · exact hb₁ h
      · cases h
  exact h1.trans h2.symm

theorem CornerEndo.s_add_col (hg : CornerEndo I Q₀ g) : g .s .s + g .s (.const .col) = Q₀ := by
  rw [← hg.sum .s, Finset.sum_eq_add Base.s (Base.const .col) (fun h => by cases h)]
  · intro c _ hc
    exact hg.s_support hc.1 hc.2
  · intro hn
    exact absurd (Finset.mem_univ _) hn
  · intro hn
    exact absurd (Finset.mem_univ _) hn

theorem CornerEndo.var_support (hg : CornerEndo I Q₀ g) (z : Var I) {b : Base I} (h1 : b ≠ .var z)
    (h2 : ∀ a, b ≠ .const (.val z a)) : g (.var z) b = 0 :=
  eq_zero_of_forall_mul' (hg.sum .s) (hg.left _ _) fun _ => hg.E_zero z fun h => by
    rcases h with ⟨-, h⟩ | ⟨-, a, h⟩
    · exact h1 h
    · exact h2 a h

theorem CornerEndo.var_sum (hg : CornerEndo I Q₀ g) (z : Var I) :
    g (.var z) (.var z) + ∑ a : z.Val, g (.var z) (.const (.val z a)) = Q₀ := by
  classical
  let emb : z.Val ↪ Base I := ⟨fun a => .const (.val z a), fun a a' h => by simpa using h⟩
  have hnot : Base.var z ∉ Finset.univ.map emb := by simp [emb]
  rw [← hg.sum (.var z)]
  calc g (.var z) (.var z) + ∑ a, g (.var z) (.const (.val z a)) =
        g (.var z) (.var z) + ∑ b ∈ Finset.univ.map emb, g (.var z) b :=
        congrArg (g (.var z) (.var z) + ·) (Finset.sum_map Finset.univ emb (g (.var z))).symm
    _ = ∑ b ∈ insert (Base.var z) (Finset.univ.map emb), g (.var z) b :=
        (Finset.sum_insert hnot).symm
    _ = ∑ b, g (.var z) b := by
        refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
        refine hg.var_support z (fun h => hb ?_) fun a h => hb ?_
        · rw [h]
          exact Finset.mem_insert_self _ _
        · rw [h]
          exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb (Finset.mem_univ a))

theorem cornerEndo_switch (hg : CornerEndo I Q₀ g) (z : Var I) :
    g (.var z) (.var z) = Q₀ - g .s (.const .col) ∧
      g .s (.const .col) = ∑ a : z.Val, g (.var z) (.const (.val z a)) := by
  have h1 := hg.s_add_col
  have h2 := hg.var_sum z
  have h3 := hg.s_eq_var z
  refine ⟨?_, ?_⟩
  · rw [← h3]
    exact eq_sub_of_add_eq h1
  · have h4 := h1.trans h2.symm
    rw [h3] at h4
    exact add_left_cancel h4

open scoped Classical in
theorem cornerEndo_id (hg : CornerEndo I Q₀ g) (h0 : g .s (.const .col) = 0) (w c : Base I) :
    g w c = if w = c then Q₀ else 0 := by
  have hdiag : ∀ w, g w w = Q₀ := by
    intro w
    cases w with
    | var z => rw [(cornerEndo_switch hg z).1, h0, sub_zero]
    | s =>
      have h1 := hg.s_add_col
      rw [h0, add_zero] at h1
      exact h1
    | const κ => exact hg.fixed κ
  split_ifs with hwc
  · rw [hwc, hdiag]
  · calc g w c = g w c * g w w := by rw [hdiag, hg.right]
      _ = 0 := mul_eq_zero_of_sum_eq_proj (hg.proj w) (hg.sum w) (hg.right w) (Ne.symm hwc)

theorem CornerEndo.val_mul_col (hg : CornerEndo I Q₀ g) (z : Var I) (a : z.Val) :
    g (.var z) (.const (.val z a)) * g .s (.const .col) = g (.var z) (.const (.val z a)) := by
  classical
  rw [(cornerEndo_switch hg z).2, Finset.mul_sum, Finset.sum_eq_single a]
  · exact (hg.proj _ _).isIdempotentElem.eq
  · intro a' _ ha'
    exact mul_eq_zero_of_sum_eq_proj (hg.proj _) (hg.sum _) (hg.right _)
      (by simpa using ha'.symm)
  · intro hn
    exact absurd (Finset.mem_univ a) hn

theorem CornerEndo.col_mul_val (hg : CornerEndo I Q₀ g) (z : Var I) (a : z.Val) :
    g .s (.const .col) * g (.var z) (.const (.val z a)) = g (.var z) (.const (.val z a)) := by
  classical
  rw [(cornerEndo_switch hg z).2, Finset.sum_mul, Finset.sum_eq_single a]
  · exact (hg.proj _ _).isIdempotentElem.eq
  · intro a' _ ha'
    exact mul_eq_zero_of_sum_eq_proj (hg.proj _) (hg.sum _) (hg.right _) (by simpa using ha')
  · intro hn
    exact absurd (Finset.mem_univ a) hn

end Endo

theorem solution_of_rows {𝒞 : Type*} [CStarAlgebra 𝒞] (qv : (x : I.V) → I.D x → 𝒞)
    (qr : (γ : I.Con) → ↥(I.allowed γ) → 𝒞) (hv : ∀ x a, IsStarProjection (qv x a))
    (hsv : ∀ x, ∑ a, qv x a = 1) (hr : ∀ γ t, IsStarProjection (qr γ t))
    (hsr : ∀ γ, ∑ t, qr γ t = 1)
    (hrow : ∀ (γ : I.Con) (i : Fin (I.arity γ)) (t : ↥(I.allowed γ)) (b : I.D (I.scope γ i)),
      b ≠ t.1 i → qr γ t * qv (I.scope γ i) b = 0) :
    IsSolution I qv := by
  classical
  have hidem : ∀ γ t, qr γ t * qr γ t = qr γ t := fun γ t => (hr γ t).isIdempotentElem.eq
  have horth : ∀ γ (t t' : ↥(I.allowed γ)), t ≠ t' → qr γ t * qr γ t' = 0 :=
    fun γ t t' htt => mul_eq_zero_of_sum_eq_one (hr γ) (hsr γ) htt
  have hcol : ∀ γ i (b : I.D (I.scope γ i)),
      qv (I.scope γ i) b = ∑ t with t.1 i = b, qr γ t := fun γ i b =>
    coarse_eq (qr γ) (qv (I.scope γ i)) (hsr γ) (hsv _) (fun t => t.1 i)
      (fun t b hb => hrow γ i t b hb) b
  refine ⟨hv, hsv, fun γ i j a b => ?_, fun γ t ht => ?_⟩
  · rw [hcol γ i a, hcol γ j b]
    unfold Commute SemiconjBy
    rw [sum_mul_sum_of_orth _ (hidem γ) (horth γ), sum_mul_sum_of_orth _ (hidem γ) (horth γ),
      Finset.inter_comm]
  · have hfun : (fun i => qv (I.scope γ i) (t i)) = fun i =>
        ∑ s ∈ Finset.univ.filter (fun s : ↥(I.allowed γ) => s.1 i = t i), qr γ s :=
      funext fun i => hcol γ i (t i)
    rw [hfun, prod_ofFn_sum_filter (qr γ) (hidem γ) (horth γ) (hsr γ)]
    refine Finset.sum_eq_zero fun s hs' => ?_
    exfalso
    have hs2 := (Finset.mem_filter.mp hs').2
    have hst : s.1 = t := funext fun i => (Finset.mem_filter.mp (hs2 i)).2
    exact ht (hst ▸ s.2)

theorem solution_of_cornerEndo (k : ModelClass) {𝒜 : Type u} [CStarAlgebra 𝒜] (h𝒜 : k.model 𝒜)
    {Q₀ : 𝒜} {g : Base I → Base I → 𝒜} (hg : CornerEndo I Q₀ g) (hP : g .s (.const .col) ≠ 0) :
    SolvableIn k.model.{u} I := by
  have hPp : IsStarProjection (g .s (.const .col)) := hg.proj _ _
  have hmem : ∀ z (a : z.Val), g .s (.const .col) * g (.var z) (.const (.val z a)) *
      g .s (.const .col) = g (.var z) (.const (.val z a)) := fun z a => by
    rw [hg.col_mul_val z a, hg.val_mul_col z a]
  let q : (z : Var I) → z.Val → Corner (g .s (.const .col)) hPp := fun z a =>
    Corner.mk (g (.var z) (.const (.val z a))) (hmem z a)
  have hq : ∀ z a, IsStarProjection (q z a) := fun z a => by
    rw [Corner.isStarProjection_iff]
    exact hg.proj _ _
  have hs : ∀ z, ∑ a, q z a = 1 := fun z => by
    apply Corner.ext
    rw [Corner.val_sum, Corner.val_one]
    exact (cornerEndo_switch hg z).2.symm
  refine ⟨Corner (g .s (.const .col)) hPp, inferInstance, ModelClass.corner k h𝒜 hPp hP,
    fun x a => q (.var x) a, solution_of_rows (fun x a => q (.var x) a) (fun γ t => q (.row γ) t)
      (fun x => hq (.var x)) (fun x => hs (.var x)) (fun γ => hq (.row γ)) (fun γ => hs (.row γ))
      fun γ i t b hb => ?_⟩
  apply Corner.ext
  rw [Corner.val_mul, Corner.val_zero]
  exact hg.G_zero γ i t b hb

end B0060.BI
