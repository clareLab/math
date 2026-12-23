module

public import B0060.Basic.Models
public import B0060.Gadget.Compose
public import B0060.BI.Endo

@[expose] public section

namespace B0060.BI

open Statements Statements.BI

variable {I : ConstraintSystem}

def rowProj {𝒜 : Type*} [Monoid 𝒜] (p : (x : I.V) → I.D x → 𝒜) (γ : I.Con)
    (t : ↥(I.allowed γ)) : 𝒜 :=
  (List.ofFn fun i => p (I.scope γ i) (t.1 i)).prod

theorem forall_fin_two_of_eq {n : ℕ} (hn : n = 2) {P : Fin n → Prop} (h0 : P ⟨0, by omega⟩)
    (h1 : P ⟨1, by omega⟩) : ∀ k, P k := by
  rintro ⟨k, hk⟩
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact h0
  · exact h1

theorem forall_fin_three_of_eq {n : ℕ} (hn : n = 3) {P : Fin n → Prop} (h0 : P ⟨0, by omega⟩)
    (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩) : ∀ k, P k := by
  rintro ⟨k, hk⟩
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · exact h0
  · exact h1
  · exact h2

theorem coord_row_ge (j : Fin 4) (T : Table I) (t : Fin T.arity → Base I) (h : t ∈ T.tuples I)
    (hj : ¬ j.val < T.arity) (hj3 : j ≠ 3) : coord I j (.row T t h) = .const .zero := by
  simp [coord, hj, hj3]

theorem row_of_coord_three {T : Table I} {w : Elt I} (h : coord I 3 w = .const (.table T)) :
    ∃ t ht, w = .row T t ht := by
  cases w with
  | base o =>
    rw [coord_three_base] at h
    exact absurd h (by simp)
  | row T' t ht =>
    rw [coord_three_row] at h
    simp only [Base.const.injEq, Const.table.injEq] at h
    subst h
    exact ⟨t, ht, rfl⟩

section RowProj

variable {𝒜 : Type*} [CStarAlgebra 𝒜] {p : (x : I.V) → I.D x → 𝒜}

theorem solution_orth (hp : IsSolution I p) (x : I.V) {a b : I.D x} (hab : a ≠ b) :
    p x a * p x b = 0 :=
  mul_eq_zero_of_sum_eq_one (hp.1 x) (hp.2.1 x) hab

theorem rowProj_proj (hp : IsSolution I p) (γ : I.Con) (t : ↥(I.allowed γ)) :
    IsStarProjection (rowProj p γ t) := by
  refine isStarProjection_list_prod _ (fun x hx => ?_) ?_
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hp.1 _ _
  · rw [List.pairwise_ofFn]
    intro i j _
    exact hp.2.2.1 γ i j _ _

theorem sum_rowProj (hp : IsSolution I p) (γ : I.Con) : ∑ t, rowProj p γ t = 1 := by
  classical
  calc ∑ t, rowProj p γ t =
        ∑ t ∈ I.allowed γ, (List.ofFn fun i => p (I.scope γ i) (t i)).prod :=
        Finset.sum_coe_sort (I.allowed γ) fun t => (List.ofFn fun i => p (I.scope γ i) (t i)).prod
    _ = ∑ t : (i : Fin (I.arity γ)) → I.D (I.scope γ i),
          (List.ofFn fun i => p (I.scope γ i) (t i)).prod :=
        Finset.sum_subset (Finset.subset_univ _) fun t _ ht => hp.2.2.2 γ t ht
    _ = (List.ofFn fun i => ∑ a, p (I.scope γ i) a).prod :=
        (prod_ofFn_sum fun i a => p (I.scope γ i) a).symm
    _ = 1 := by simp [hp.2.1]

theorem rowProj_commute (hp : IsSolution I p) (γ : I.Con) (t : ↥(I.allowed γ))
    (i : Fin (I.arity γ)) (b : I.D (I.scope γ i)) :
    Commute (rowProj p γ t) (p (I.scope γ i) b) :=
  Commute.list_prod_left _ _ fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact hp.2.2.1 γ j i _ _

theorem rowProj_mul_eq_zero (hp : IsSolution I p) (γ : I.Con) (t : ↥(I.allowed γ))
    (i : Fin (I.arity γ)) (b : I.D (I.scope γ i)) (hb : b ≠ t.1 i) :
    rowProj p γ t * p (I.scope γ i) b = 0 := by
  rw [(rowProj_commute hp γ t i b).eq]
  exact mul_list_prod_eq_zero (fun k => hp.2.2.1 γ i k _ _) i (solution_orth hp _ hb)

end RowProj

section SolutionEndo

variable {𝒜 𝒞 : Type*} [CStarAlgebra 𝒜] [CStarAlgebra 𝒞]

noncomputable def solEndoVal (p : (x : I.V) → I.D x → 𝒜) (ι : 𝒜 →⋆ₐ[ℂ] 𝒞) (μ : M₂ →⋆ₐ[ℂ] 𝒞) :
    (z : Var I) → z.Val → 𝒞
  | .var x, a => ι (p x a)
  | .row γ, t => ι (rowProj p γ t)
  | .u, b => μ (cond b (1 - E₂) E₂)
  | .v, b => μ (cond b (1 - Fθ (Real.pi / 4)) (Fθ (Real.pi / 4)))

open scoped Classical in
noncomputable def solEndoBase (p : (x : I.V) → I.D x → 𝒜) (ι : 𝒜 →⋆ₐ[ℂ] 𝒞) (μ : M₂ →⋆ₐ[ℂ] 𝒞) :
    Base I → Base I → 𝒞
  | .const κ, c => if c = .const κ then 1 else 0
  | .s, c => if c = .const .col then 1 else 0
  | .var z, c => ∑ a : z.Val, if c = .const (.val z a) then solEndoVal p ι μ z a else 0

open scoped Classical in
noncomputable def solEndo (p : (x : I.V) → I.D x → 𝒜) (ι : 𝒜 →⋆ₐ[ℂ] 𝒞) (μ : M₂ →⋆ₐ[ℂ] 𝒞) :
    Elt I → Elt I → 𝒞
  | .base o, .base o' => solEndoBase p ι μ o o'
  | .base _, .row _ _ _ => 0
  | .row T t _, w' => if coord I 3 w' = .const (.table T) then
      (List.ofFn fun k => solEndoBase p ι μ (t k) (coord I (colIdx T k) w')).prod else 0

variable {p : (x : I.V) → I.D x → 𝒜} {ι : 𝒜 →⋆ₐ[ℂ] 𝒞} {μ : M₂ →⋆ₐ[ℂ] 𝒞}

theorem solEndoVal_proj (hp : IsSolution I p) (z : Var I) (a : z.Val) :
    IsStarProjection (solEndoVal p ι μ z a) := by
  cases z with
  | var x => exact (hp.1 x a).map ι
  | row γ => exact (rowProj_proj hp γ a).map ι
  | u =>
    revert a
    show ∀ a : Bool, IsStarProjection (μ (cond a (1 - E₂) E₂))
    intro a
    cases a
    · exact E₂_proj.map μ
    · exact E₂_proj.one_sub.map μ
  | v =>
    revert a
    show ∀ a : Bool, IsStarProjection (μ (cond a (1 - Fθ (Real.pi / 4)) (Fθ (Real.pi / 4))))
    intro a
    cases a
    · exact (Fθ_proj _).map μ
    · exact (Fθ_proj _).one_sub.map μ

theorem solEndoVal_sum (hp : IsSolution I p) (z : Var I) : ∑ a, solEndoVal p ι μ z a = 1 := by
  cases z with
  | var x =>
    show ∑ a : I.D x, ι (p x a) = 1
    rw [← map_sum, hp.2.1, map_one]
  | row γ =>
    show ∑ t : ↥(I.allowed γ), ι (rowProj p γ t) = 1
    rw [← map_sum, sum_rowProj hp γ, map_one]
  | u =>
    show ∑ b : Bool, μ (cond b (1 - E₂) E₂) = 1
    rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ← map_add, sub_add_cancel, map_one]
  | v =>
    show ∑ b : Bool, μ (cond b (1 - Fθ (Real.pi / 4)) (Fθ (Real.pi / 4))) = 1
    rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ← map_add, sub_add_cancel, map_one]

open scoped Classical in
theorem solEndoBase_const (κ : Const I) (c : Base I) :
    solEndoBase p ι μ (.const κ) c = if c = .const κ then 1 else 0 := rfl

open scoped Classical in
theorem solEndoBase_s (c : Base I) :
    solEndoBase p ι μ .s c = if c = .const .col then 1 else 0 := rfl

open scoped Classical in
theorem solEndoBase_var (z : Var I) (c : Base I) :
    solEndoBase p ι μ (.var z) c =
      ∑ a : z.Val, if c = .const (.val z a) then solEndoVal p ι μ z a else 0 :=
  rfl

theorem solEndoBase_var_val (z : Var I) (a : z.Val) :
    solEndoBase p ι μ (.var z) (.const (.val z a)) = solEndoVal p ι μ z a := by
  classical
  rw [solEndoBase_var, Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'
    simp [ha'.symm]
  · intro hn
    exact absurd (Finset.mem_univ a) hn

theorem solEndoBase_var_zero (z : Var I) (c : Base I) (hc : ∀ a, c ≠ .const (.val z a)) :
    solEndoBase p ι μ (.var z) c = 0 := by
  classical
  rw [solEndoBase_var]
  exact Finset.sum_eq_zero fun a _ => ite_eq_right (hc a)

theorem solEndoBase_proj (hp : IsSolution I p) (w c : Base I) :
    IsStarProjection (solEndoBase p ι μ w c) := by
  classical
  cases w with
  | const κ =>
    rw [solEndoBase_const]
    split_ifs
    · exact IsStarProjection.one _
    · exact IsStarProjection.zero _
  | s =>
    rw [solEndoBase_s]
    split_ifs
    · exact IsStarProjection.one _
    · exact IsStarProjection.zero _
  | var z =>
    by_cases hc : ∃ a, c = .const (.val z a)
    · obtain ⟨a, rfl⟩ := hc
      rw [solEndoBase_var_val]
      exact solEndoVal_proj hp z a
    · push Not at hc
      rw [solEndoBase_var_zero z c hc]
      exact IsStarProjection.zero _

theorem solEndoBase_sum (hp : IsSolution I p) (w : Base I) : ∑ c, solEndoBase p ι μ w c = 1 := by
  classical
  cases w with
  | const κ => simp [solEndoBase_const]
  | s => simp [solEndoBase_s]
  | var z =>
    let emb : z.Val ↪ Base I := ⟨fun a => .const (.val z a), fun a a' h => by simpa using h⟩
    calc ∑ c, solEndoBase p ι μ (.var z) c =
          ∑ c ∈ Finset.univ.map emb, solEndoBase p ι μ (.var z) c := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_).symm
          refine solEndoBase_var_zero z c fun a h => hc ?_
          rw [h]
          exact Finset.mem_map_of_mem emb (Finset.mem_univ a)
      _ = ∑ a, solEndoBase p ι μ (.var z) (.const (.val z a)) :=
          Finset.sum_map Finset.univ emb (solEndoBase p ι μ (.var z))
      _ = ∑ a, solEndoVal p ι μ z a := Finset.sum_congr rfl fun a _ => solEndoBase_var_val z a
      _ = 1 := solEndoVal_sum hp z

theorem solEndoBase_orth (hp : IsSolution I p) (w : Base I) {c c' : Base I} (hcc : c ≠ c') :
    solEndoBase p ι μ w c * solEndoBase p ι μ w c' = 0 :=
  mul_eq_zero_of_sum_eq_one (solEndoBase_proj hp w) (solEndoBase_sum hp w) hcc

theorem solEndoBase_self_commute (hp : IsSolution I p) (w c c' : Base I) :
    Commute (solEndoBase p ι μ w c) (solEndoBase p ι μ w c') := by
  by_cases h : c = c'
  · subst h
    exact Commute.refl _
  · show _ * _ = _ * _
    rw [solEndoBase_orth hp w h, solEndoBase_orth hp w (Ne.symm h)]

theorem solEndoBase_scalar_commute (w : Base I) (hw : ∀ z, w ≠ .var z) (c : Base I) (x : 𝒞) :
    Commute (solEndoBase p ι μ w c) x := by
  classical
  cases w with
  | var z => exact absurd rfl (hw z)
  | s =>
    rw [solEndoBase_s]
    split_ifs
    · exact Commute.one_left x
    · exact Commute.zero_left x
  | const κ =>
    rw [solEndoBase_const]
    split_ifs
    · exact Commute.one_left x
    · exact Commute.zero_left x

theorem solEndoBase_commute_of (hp : IsSolution I p) {n : ℕ} (t : Fin n → Base I) (w₁ w₂ : Base I)
    (h12 : ∀ c c', Commute (solEndoBase p ι μ w₁ c) (solEndoBase p ι μ w₂ c'))
    (ht : ∀ k, (∀ z, t k ≠ .var z) ∨ t k = w₁ ∨ t k = w₂) (k k' : Fin n) (c c' : Base I) :
    Commute (solEndoBase p ι μ (t k) c) (solEndoBase p ι μ (t k') c') := by
  rcases ht k with hk | hk | hk
  · exact solEndoBase_scalar_commute _ hk c _
  · rcases ht k' with hk' | hk' | hk'
    · exact (solEndoBase_scalar_commute _ hk' c' _).symm
    · rw [hk, hk']
      exact solEndoBase_self_commute hp _ c c'
    · rw [hk, hk']
      exact h12 c c'
  · rcases ht k' with hk' | hk' | hk'
    · exact (solEndoBase_scalar_commute _ hk' c' _).symm
    · rw [hk, hk']
      exact (h12 c' c).symm
    · rw [hk, hk']
      exact solEndoBase_self_commute hp _ c c'

theorem prod_solEndoBase_const {n : ℕ} (t b : Fin n → Base I) (ht : ∀ k, ∃ κ, t k = .const κ)
    (hb : b ≠ t) : (List.ofFn fun k => solEndoBase p ι μ (t k) (b k)).prod = 0 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, b k ≠ t k := by
    by_contra h
    push Not at h
    exact hb (funext h)
  refine List.prod_eq_zero (List.mem_ofFn.mpr ⟨k, ?_⟩)
  obtain ⟨κ, hκ⟩ := ht k
  rw [hκ] at hk ⊢
  rw [solEndoBase_const, ite_eq_right hk]

theorem solEndoBase_row_var (hp : IsSolution I p) (γ : I.Con) (i : Fin (I.arity γ))
    (c c' : Base I) :
    Commute (solEndoBase p ι μ (.var (.row γ)) c)
      (solEndoBase p ι μ (.var (.var (I.scope γ i))) c') := by
  by_cases hc : ∃ t, c = .const (.val (.row γ) t)
  · by_cases hc' : ∃ b, c' = .const (.val (.var (I.scope γ i)) b)
    · obtain ⟨t, rfl⟩ := hc
      obtain ⟨b, rfl⟩ := hc'
      rw [solEndoBase_var_val, solEndoBase_var_val]
      exact (rowProj_commute hp γ t i b).map ι
    · push Not at hc'
      rw [solEndoBase_var_zero _ c' hc']
      exact Commute.zero_right _
  · push Not at hc
    rw [solEndoBase_var_zero _ c hc]
    exact Commute.zero_left _

theorem solEndoBase_table (hp : IsSolution I p) (T : Table I) (t : Fin T.arity → Base I)
    (ht : t ∈ T.tuples I) :
    (∀ k k' c c', Commute (solEndoBase p ι μ (t k) c) (solEndoBase p ι μ (t k') c')) ∧
      ∀ b, b ∉ T.tuples I → (List.ofFn fun k => solEndoBase p ι μ (t k) (b k)).prod = 0 := by
  classical
  have hconst : (∀ k, ∃ κ, t k = .const κ) →
      (∀ k k' c c', Commute (solEndoBase p ι μ (t k) c) (solEndoBase p ι μ (t k') c')) ∧
        ∀ b, b ∉ T.tuples I → (List.ofFn fun k => solEndoBase p ι μ (t k) (b k)).prod = 0 :=
    fun hk => ⟨fun k k' c c' => solEndoBase_scalar_commute _ (fun z h => by
        obtain ⟨κ, hκ⟩ := hk k
        rw [hκ] at h
        cases h) c _,
      fun b hb => prod_solEndoBase_const t b hk fun h => hb (h ▸ ht)⟩
  cases T with
  | E z =>
    rcases ht with rfl | ⟨a, rfl⟩
    · refine ⟨solEndoBase_commute_of hp _ (.var z) (.var z) (solEndoBase_self_commute hp _)
        (forall_fin_two_of_eq rfl (Or.inl fun z' h => by cases h)
          (Or.inr (Or.inl rfl))), fun b hb => ?_⟩
      rw [list_ofFn_prod_two_of_eq (n := Table.arity I (.E z)) rfl]
      by_cases h0 : b ⟨0, by simp [Table.arity]⟩ = .const .col
      · by_cases h1 : ∃ a, b ⟨1, by simp [Table.arity]⟩ = .const (.val z a)
        · obtain ⟨a, ha⟩ := h1
          exfalso
          exact hb (Or.inr ⟨a, funext (forall_fin_two_of_eq rfl h0.symm ha.symm)⟩)
        · push Not at h1
          show solEndoBase p ι μ .s _ * solEndoBase p ι μ (.var z) _ = 0
          rw [solEndoBase_var_zero z _ h1, mul_zero]
      · show solEndoBase p ι μ .s _ * solEndoBase p ι μ (.var z) _ = 0
        rw [solEndoBase_s, ite_eq_right h0, zero_mul]
    · exact hconst (forall_fin_two_of_eq rfl ⟨_, rfl⟩ ⟨_, rfl⟩)
  | G γ i =>
    rcases ht with rfl | ⟨t', rfl⟩
    · refine ⟨solEndoBase_commute_of hp _ (.var (.row γ)) (.var (.var (I.scope γ i)))
        (solEndoBase_row_var hp γ i)
        (forall_fin_two_of_eq rfl (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))),
        fun b hb => ?_⟩
      rw [list_ofFn_prod_two_of_eq (n := Table.arity I (.G γ i)) rfl]
      show solEndoBase p ι μ (.var (.row γ)) _ * solEndoBase p ι μ (.var (.var (I.scope γ i))) _ = 0
      by_cases h0 : ∃ s, b ⟨0, by simp [Table.arity]⟩ = .const (.val (.row γ) s)
      · by_cases h1 : ∃ c, b ⟨1, by simp [Table.arity]⟩ = .const (.val (.var (I.scope γ i)) c)
        · obtain ⟨s, hs⟩ := h0
          obtain ⟨c, hc⟩ := h1
          rw [hs, hc, solEndoBase_var_val, solEndoBase_var_val]
          by_cases hcs : c = s.1 i
          · exfalso
            subst hcs
            exact hb (Or.inr ⟨s, funext (forall_fin_two_of_eq rfl hs.symm hc.symm)⟩)
          · show ι (rowProj p γ s) * ι (p (I.scope γ i) c) = 0
            rw [← map_mul, rowProj_mul_eq_zero hp γ s i c hcs, map_zero]
        · push Not at h1
          rw [solEndoBase_var_zero _ _ h1, mul_zero]
      · push Not at h0
        rw [solEndoBase_var_zero _ _ h0, zero_mul]
    · exact hconst (forall_fin_two_of_eq rfl ⟨_, rfl⟩ ⟨_, rfl⟩)
  | NOT =>
    rcases ht with rfl | rfl
    · exact hconst (forall_fin_two_of_eq rfl ⟨_, rfl⟩ ⟨_, rfl⟩)
    · exact hconst (forall_fin_two_of_eq rfl ⟨_, rfl⟩ ⟨_, rfl⟩)
  | AND =>
    obtain ⟨ab, rfl⟩ := ht
    exact hconst (forall_fin_three_of_eq rfl ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩)
  | M =>
    rcases ht with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · refine ⟨solEndoBase_commute_of hp _ w w (solEndoBase_self_commute hp w)
        (forall_fin_three_of_eq rfl (Or.inl fun z h => by cases h) (Or.inr (Or.inl rfl))
          (Or.inr (Or.inl rfl))), fun b hb => ?_⟩
      rw [list_ofFn_prod_three_of_eq (n := Table.arity I .M) rfl]
      show solEndoBase p ι μ (bit I true) _ * solEndoBase p ι μ w _ * solEndoBase p ι μ w _ = 0
      by_cases h0 : b ⟨0, by simp [Table.arity]⟩ = bit I true
      · by_cases h12 : b ⟨1, by simp [Table.arity]⟩ = b ⟨2, by simp [Table.arity]⟩
        · exfalso
          exact hb (Or.inl ⟨b ⟨1, by simp [Table.arity]⟩,
            funext (forall_fin_three_of_eq rfl h0.symm rfl h12)⟩)
        · rw [mul_assoc, solEndoBase_orth hp w h12, mul_zero]
      · have hz : solEndoBase p ι μ (bit I true) (b ⟨0, by simp [Table.arity]⟩) = 0 :=
          ite_eq_right h0
        rw [hz, zero_mul, zero_mul]
    · refine ⟨solEndoBase_commute_of hp _ w w (solEndoBase_self_commute hp w)
        (forall_fin_three_of_eq rfl (Or.inl fun z h => by cases h) (Or.inr (Or.inl rfl))
          (Or.inl fun z h => by cases h)), fun b hb => ?_⟩
      rw [list_ofFn_prod_three_of_eq (n := Table.arity I .M) rfl]
      show solEndoBase p ι μ (bit I false) _ * solEndoBase p ι μ w _ *
        solEndoBase p ι μ (bit I false) _ = 0
      by_cases h0 : b ⟨0, by simp [Table.arity]⟩ = bit I false
      · by_cases h2 : b ⟨2, by simp [Table.arity]⟩ = bit I false
        · exfalso
          exact hb (Or.inr ⟨b ⟨1, by simp [Table.arity]⟩,
            funext (forall_fin_three_of_eq rfl h0.symm rfl h2.symm)⟩)
        · have hz : solEndoBase p ι μ (bit I false) (b ⟨2, by simp [Table.arity]⟩) = 0 :=
            ite_eq_right h2
          rw [hz, mul_zero]
      · have hz : solEndoBase p ι μ (bit I false) (b ⟨0, by simp [Table.arity]⟩) = 0 :=
          ite_eq_right h0
        rw [hz, zero_mul, zero_mul]

theorem solEndo_base_base (o o' : Base I) :
    solEndo p ι μ (.base o) (.base o') = solEndoBase p ι μ o o' := rfl

theorem solEndo_base_row (o : Base I) (T : Table I) (t : Fin T.arity → Base I)
    (h : t ∈ T.tuples I) :
    solEndo p ι μ (.base o) (.row T t h) = 0 := rfl

open scoped Classical in
theorem solEndo_row (T : Table I) (t : Fin T.arity → Base I) (h : t ∈ T.tuples I) (w' : Elt I) :
    solEndo p ι μ (.row T t h) w' = if coord I 3 w' = .const (.table T) then
      (List.ofFn fun k => solEndoBase p ι μ (t k) (coord I (colIdx T k) w')).prod else 0 := rfl

open scoped Classical in
theorem solEndo_const (κ : Const I) (b : Elt I) :
    solEndo p ι μ (.base (.const κ)) b = if b = .base (.const κ) then 1 else 0 := by
  cases b with
  | base o => simp [solEndo_base_base, solEndoBase_const]
  | row T t h => simp [solEndo_base_row]

theorem solEndo_const_commute (κ : Const I) (b : Elt I) (x : 𝒞) :
    Commute (solEndo p ι μ (.base (.const κ)) b) x := by
  classical
  rw [solEndo_const]
  split_ifs
  · exact Commute.one_left x
  · exact Commute.zero_left x

theorem solEndo_proj (hp : IsSolution I p) (w w' : Elt I) :
    IsStarProjection (solEndo p ι μ w w') := by
  classical
  cases w with
  | base o =>
    cases w' with
    | base o' => exact solEndoBase_proj hp o o'
    | row T t h => exact IsStarProjection.zero _
  | row T t ht =>
    rw [solEndo_row]
    split_ifs
    · refine isStarProjection_list_prod _ (fun x hx => ?_) ?_
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
        exact solEndoBase_proj hp _ _
      · rw [List.pairwise_ofFn]
        intro k k' _
        exact (solEndoBase_table hp T t ht).1 k k' _ _
    · exact IsStarProjection.zero _

open scoped Classical in
theorem sum_table_rows (T : Table I) (F : Elt I → 𝒞) :
    ∑ w with coord I 3 w = .const (.table T), F w =
      ∑ s : {s // s ∈ T.tuples I}, F (.row T s.1 s.2) := by
  let emb : {s // s ∈ T.tuples I} ↪ Elt I :=
    ⟨fun s => .row T s.1 s.2, fun s s' hs => Subtype.ext (eq_of_heq (Elt.row.inj hs).2)⟩
  have hset : Finset.univ.filter (fun w => coord I 3 w = .const (.table T)) =
      Finset.univ.map emb := by
    ext w
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨t, ht, rfl⟩ := row_of_coord_three h
      exact ⟨⟨t, ht⟩, Finset.mem_univ _, rfl⟩
    · rintro ⟨s, -, rfl⟩
      exact ⟨Finset.mem_univ _, coord_three_row T s.1 s.2⟩
  rw [hset]
  exact Finset.sum_map Finset.univ emb F

theorem solEndo_sum (hp : IsSolution I p) (w : Elt I) : ∑ w', solEndo p ι μ w w' = 1 := by
  classical
  cases w with
  | base o =>
    let emb : Base I ↪ Elt I := ⟨Elt.base, fun _ _ hc => Elt.base.inj hc⟩
    calc ∑ w', solEndo p ι μ (.base o) w' =
        ∑ w' ∈ Finset.univ.map emb, solEndo p ι μ (.base o) w' := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_).symm
          cases b with
          | base c => exact absurd (Finset.mem_map_of_mem emb (Finset.mem_univ c)) hb
          | row T t h => rfl
      _ = ∑ c, solEndoBase p ι μ o c := Finset.sum_map Finset.univ emb (solEndo p ι μ (.base o))
      _ = 1 := solEndoBase_sum hp o
  | row T t ht =>
    have hrow : ∀ s : {s // s ∈ T.tuples I}, (List.ofFn fun k =>
        solEndoBase p ι μ (t k) (coord I (colIdx T k) (.row T s.1 s.2))).prod =
          (List.ofFn fun k => solEndoBase p ι μ (t k) (s.1 k)).prod := by
      intro s
      simp only [coord_colIdx]
    calc ∑ w', solEndo p ι μ (.row T t ht) w' =
          ∑ w' with coord I 3 w' = .const (.table T),
            (List.ofFn fun k => solEndoBase p ι μ (t k) (coord I (colIdx T k) w')).prod := by
          rw [Finset.sum_filter]
          rfl
      _ = ∑ s : {s // s ∈ T.tuples I},
            (List.ofFn fun k => solEndoBase p ι μ (t k) (s.1 k)).prod := by
          rw [sum_table_rows]
          exact Finset.sum_congr rfl fun s _ => hrow s
      _ = ∑ b ∈ Finset.univ.filter (· ∈ T.tuples I),
            (List.ofFn fun k => solEndoBase p ι μ (t k) (b k)).prod :=
          (Finset.sum_subtype (p := (· ∈ T.tuples I)) (Finset.univ.filter (· ∈ T.tuples I))
            (fun b => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ b)))
            (fun b => (List.ofFn fun k => solEndoBase p ι μ (t k) (b k)).prod)).symm
      _ = ∑ b : Fin T.arity → Base I, (List.ofFn fun k => solEndoBase p ι μ (t k) (b k)).prod := by
          refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
          exact (solEndoBase_table hp T t ht).2 b fun hm =>
            hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      _ = (List.ofFn fun k => ∑ c, solEndoBase p ι μ (t k) c).prod :=
          (prod_ofFn_sum fun k c => solEndoBase p ι μ (t k) c).symm
      _ = 1 := by simp [solEndoBase_sum hp]

theorem solEndo_orth (hp : IsSolution I p) (w : Elt I) {b b' : Elt I} (hb : b ≠ b') :
    solEndo p ι μ w b * solEndo p ι μ w b' = 0 :=
  mul_eq_zero_of_sum_eq_one (solEndo_proj hp w) (solEndo_sum hp w) hb

theorem solEndo_self_commute (hp : IsSolution I p) (w b b' : Elt I) :
    Commute (solEndo p ι μ w b) (solEndo p ι μ w b') := by
  by_cases h : b = b'
  · subst h
    exact Commute.refl _
  · show _ * _ = _ * _
    rw [solEndo_orth hp w h, solEndo_orth hp w (Ne.symm h)]

theorem solEndo_graph_zero (hp : IsSolution I p) (j : Fin 4) (x b b' : Elt I)
    (hb : b' ≠ .base (coord I j b)) :
    solEndo p ι μ x b * solEndo p ι μ (.base (coord I j x)) b' = 0 := by
  classical
  cases x with
  | base o =>
    cases b with
    | row T t h => rw [solEndo_base_row, zero_mul]
    | base o' =>
      by_cases hj : j = 3
      · subst hj
        rw [coord_three_base] at hb ⊢
        rw [solEndo_const, ite_eq_right hb, mul_zero]
      · rw [coord_base_lt j hj] at hb ⊢
        exact solEndo_orth hp _ (Ne.symm hb)
  | row T t ht =>
    rw [solEndo_row]
    split_ifs with h3
    · obtain ⟨t', ht', rfl⟩ := row_of_coord_three h3
      by_cases hj3 : j = 3
      · subst hj3
        rw [coord_three_row] at hb ⊢
        rw [solEndo_const, ite_eq_right hb, mul_zero]
      · by_cases hjT : j.val < T.arity
        · rw [coord_row_lt j T t ht hjT]
          rw [coord_row_lt j T t' ht' hjT] at hb
          cases b' with
          | row T'' t'' h'' => rw [solEndo_base_row, mul_zero]
          | base c =>
            have hc : c ≠ t' ⟨j.val, hjT⟩ := fun h => hb (by rw [h])
            rw [solEndo_base_base]
            simp only [coord_colIdx]
            rw [((Commute.list_prod_left _ _ fun x hx => by
                obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
                exact (solEndoBase_table hp T t ht).1 k ⟨j.val, hjT⟩ _ _) :
              Commute (List.ofFn fun k => solEndoBase p ι μ (t k) (t' k)).prod
                (solEndoBase p ι μ (t ⟨j.val, hjT⟩) c)).eq]
            exact mul_list_prod_eq_zero
              (fun k => (solEndoBase_table hp T t ht).1 ⟨j.val, hjT⟩ k _ _)
              ⟨j.val, hjT⟩ (solEndoBase_orth hp _ hc)
        · rw [coord_row_ge j T t ht hjT hj3]
          rw [coord_row_ge j T t' ht' hjT hj3] at hb
          rw [solEndo_const, ite_eq_right hb, mul_zero]
    · rw [zero_mul]

theorem solEndo_graph_commute (hp : IsSolution I p) (j : Fin 4) (x b b' : Elt I) :
    Commute (solEndo p ι μ x b) (solEndo p ι μ (.base (coord I j x)) b') := by
  classical
  cases x with
  | base o =>
    by_cases hj : j = 3
    · subst hj
      rw [coord_three_base]
      exact (solEndo_const_commute _ _ _).symm
    · rw [coord_base_lt j hj]
      exact solEndo_self_commute hp _ b b'
  | row T t ht =>
    by_cases hj3 : j = 3
    · subst hj3
      rw [coord_three_row]
      exact (solEndo_const_commute _ _ _).symm
    · by_cases hjT : j.val < T.arity
      · rw [coord_row_lt j T t ht hjT]
        cases b' with
        | row T'' t'' h'' =>
          rw [solEndo_base_row]
          exact Commute.zero_right _
        | base c =>
          rw [solEndo_base_base, solEndo_row]
          split_ifs
          · exact Commute.list_prod_left _ _ fun x hx => by
              obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
              exact (solEndoBase_table hp T t ht).1 k ⟨j.val, hjT⟩ _ _
          · exact Commute.zero_left _
      · rw [coord_row_ge j T t ht hjT hj3]
        exact (solEndo_const_commute _ _ _).symm

theorem solEndo_pair (hp : IsSolution I p) (e : Const I ≃ Fin (Nat.card (Const I))) {R : Fin 5}
    {x y : Elt I} (hxy : (x, y) ∈ (if R.val = 0 then chainRel I e
      else graphRel I ⟨R.val - 1, by have := R.isLt; omega⟩)) :
    (∀ {b b' : Elt I}, (b, b') ∉ (if R.val = 0 then chainRel I e
      else graphRel I ⟨R.val - 1, by have := R.isLt; omega⟩) →
        solEndo p ι μ x b * solEndo p ι μ y b' = 0) ∧
      ∀ b b', Commute (solEndo p ι μ x b) (solEndo p ι μ y b') := by
  classical
  by_cases hR : R.val = 0
  · rw [ite_eq_left hR] at hxy ⊢
    obtain ⟨c, c', rfl, rfl, hcc⟩ := chain_mem_cases e hxy
    refine ⟨fun {b b'} hb => ?_, fun b b' => solEndo_const_commute _ _ _⟩
    rw [solEndo_const, solEndo_const]
    by_cases h1 : b = .base (.const c)
    · by_cases h2 : b' = .base (.const c')
      · subst h1 h2
        exact absurd hxy hb
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  · rw [ite_eq_right hR] at hxy ⊢
    have hy : y = .base (coord I ⟨R.val - 1, by have := R.isLt; omega⟩ x) := hxy
    subst hy
    exact ⟨fun {b b'} hb => solEndo_graph_zero hp _ x b b' hb, solEndo_graph_commute hp _ x⟩

theorem solEndo_isQHom (hp : IsSolution I p) (e : Const I ≃ Fin (Nat.card (Const I))) :
    IsQHom true (B I e) (B I e) (solEndo p ι μ) := by
  refine ⟨solEndo_proj hp, solEndo_sum hp, fun R t ht s hs => ?_, fun _ R t ht i j a b => ?_⟩
  · rw [list_ofFn_prod_two_of_eq rfl]
    exact (solEndo_pair (ι := ι) (μ := μ) hp e ((mem_B_rel e).mp ht)).1
      fun h => hs ((mem_B_rel e).mpr h)
  · have hpair := (solEndo_pair (ι := ι) (μ := μ) hp e ((mem_B_rel e).mp ht)).2
    fin_cases i <;> fin_cases j
    · exact solEndo_self_commute hp _ a b
    · exact hpair a b
    · exact (hpair b a).symm
    · exact solEndo_self_commute hp _ a b

theorem solEndo_u_v [Nontrivial 𝒞] :
    ¬ Commute (solEndo p ι μ (.base (.var .u)) (.base (.const (.val .u false))))
      (solEndo p ι μ (.base (.var .v)) (.base (.const (.val .v false)))) := by
  intro hcomm
  have h := hcomm.eq
  rw [solEndo_base_base, solEndo_base_base, solEndoBase_var_val (z := .u) (a := false),
    solEndoBase_var_val (z := .v) (a := false)] at h
  exact map_comm_ne_zero μ h

theorem solEndo_not_classical [Nontrivial 𝒞] : ¬ IsClassical (solEndo p ι μ) :=
  fun hcl => solEndo_u_v (hcl _ _ _ _)

theorem solEndo_commute {ℬ : Type*} [CStarAlgebra ℬ] (ν : ℬ →⋆ₐ[ℂ] 𝒞)
    (h1 : ∀ b a, Commute (ν b) (ι a)) (h2 : ∀ b m, Commute (ν b) (μ m)) (b : ℬ)
    (w w' : Elt I) : Commute (ν b) (solEndo p ι μ w w') := by
  classical
  have hval : ∀ z a, Commute (ν b) (solEndoVal p ι μ z a) := by
    intro z a
    cases z with
    | var x => exact h1 b _
    | row γ => exact h1 b _
    | u => exact h2 b _
    | v => exact h2 b _
  have hbase : ∀ o c, Commute (ν b) (solEndoBase p ι μ o c) := by
    intro o c
    cases o with
    | const κ =>
      rw [solEndoBase_const]
      split_ifs
      · exact Commute.one_right _
      · exact Commute.zero_right _
    | s =>
      rw [solEndoBase_s]
      split_ifs
      · exact Commute.one_right _
      · exact Commute.zero_right _
    | var z =>
      rw [solEndoBase_var]
      refine Commute.sum_right _ _ _ fun a _ => ?_
      split_ifs
      · exact hval z a
      · exact Commute.zero_right _
  cases w with
  | base o =>
    cases w' with
    | base o' => exact hbase o o'
    | row T t h => exact Commute.zero_right _
  | row T t ht =>
    rw [solEndo_row]
    split_ifs
    · exact Commute.list_prod_right _ _ fun x hx => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
        exact hbase _ _
    · exact Commute.zero_right _

end SolutionEndo

end B0060.BI
