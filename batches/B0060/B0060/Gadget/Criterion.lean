module

public import B0060.Basic.Copies
public import B0060.Gadget.Compose

@[expose] public section

namespace B0060

open Statements

universe u

variable {σ : Signature} {A G : Struct σ} {orac : Bool}

theorem eq_zero_of_eq_one {𝒞 : Type*} [CStarAlgebra 𝒞] {S : Type*} [Fintype S] {p : S → 𝒞}
    (hp : ∀ a, IsStarProjection (p a)) (hs : ∑ a, p a = 1) {a₀ : S} (h₀ : p a₀ = 1) {a : S}
    (ha : a ≠ a₀) : p a = 0 := by
  calc p a = p a * p a₀ := by rw [h₀, mul_one]
    _ = 0 := mul_eq_zero_of_sum_eq_one hp hs ha

theorem sum_mul_of_eq_one {𝒞 : Type*} [CStarAlgebra 𝒞] {S : Type*} [Fintype S] [DecidableEq S]
    {p : S → 𝒞} (hp : ∀ a, IsStarProjection (p a)) (hs : ∑ a, p a = 1) {a₀ : S}
    (h₀ : p a₀ = 1) (q : S → 𝒞) : ∑ a, p a * q a = q a₀ := by
  rw [Finset.sum_eq_single a₀ (fun a _ ha => by rw [eq_zero_of_eq_one hp hs h₀ ha, zero_mul])
    (fun h => absurd (Finset.mem_univ a₀) h), h₀, one_mul]

theorem list_prod_ofFn_map {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (f : F) {n : ℕ} (g : Fin n → M) :
    (List.ofFn fun k => f (g k)).prod = f (List.ofFn g).prod := by
  rw [map_list_prod, List.map_ofFn]
  rfl

noncomputable def coordHom (A : Struct σ) (J : Type) [Fintype J] [DecidableEq J] (j : J) :
    (A.pow J).Dom → A.Dom → PointAlg.{u} := by
  classical
  exact fun w c => if w j = c then 1 else 0

theorem coordHom_isQHom (A : Struct σ) (J : Type) [Fintype J] [DecidableEq J] (j : J) :
    IsQHom true (A.pow J) A (coordHom.{u} A J j) := by
  classical
  refine ⟨fun w c => ?_, fun w => ?_, fun R t ht s hs => ?_, fun _ R t _ i k a b => ?_⟩
  · unfold coordHom
    split_ifs
    · exact IsStarProjection.one _
    · exact IsStarProjection.zero _
  · unfold coordHom
    rw [Finset.sum_ite_eq]
    simp
  · obtain ⟨i, hi⟩ : ∃ i, t i j ≠ s i := by
      by_contra hc
      push Not at hc
      exact hs (by
        have : (fun i => t i j) = s := funext hc
        exact this ▸ ht j)
    refine List.prod_eq_zero ((List.mem_ofFn' _ _).mpr ⟨i, ?_⟩)
    unfold coordHom
    simp [hi]
  · exact Commute.all _ _

theorem pow_empty_isQHom (A : Struct σ) [DecidableEq PEmpty] :
    IsQHom orac G (A.pow PEmpty) (fun _ _ => (1 : PointAlg.{u})) := by
  refine ⟨fun _ _ => IsStarProjection.one _, fun g => ?_, fun R t ht s hs => ?_,
    fun _ R t _ i j a b => Commute.refl _⟩
  · have : Unique (A.pow PEmpty).Dom := inferInstanceAs (Unique (PEmpty → A.Dom))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
  · exact absurd (fun j => j.elim) hs

theorem pow_equiv_rel (A : Struct σ) {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J']
    [DecidableEq J'] (e : J ≃ J') (R : σ.Sym) (s : Fin (σ.arity R) → (A.pow J).Dom) :
    s ∈ (A.pow J).rel R ↔
      (Equiv.arrowCongr e (Equiv.refl A.Dom) : (A.pow J).Dom ≃ (A.pow J').Dom) ∘ s ∈
        (A.pow J').rel R := by
  constructor
  · intro h j'
    exact h (e.symm j')
  · intro h j
    have := h (e j)
    have key : (fun i => ((Equiv.arrowCongr e (Equiv.refl A.Dom)) ∘ s) i (e j)) =
        fun i => s i j := by
      funext i
      show s i (e.symm (e j)) = s i j
      rw [Equiv.symm_apply_apply]
    rw [key] at this
    exact this

theorem realise_tuples {x y : G.Dom} (hG : IsGadget cstarModel.{u} orac A G x y) :
    ∀ (J : Type) [Fintype J], ∀ [DecidableEq J] (a b : (A.pow J).Dom),
      ∃ (𝒞 : Type u) (_ : CStarAlgebra 𝒞), Nontrivial 𝒞 ∧
        ∃ φ : G.Dom → (A.pow J).Dom → 𝒞, IsQHom orac G (A.pow J) φ ∧ φ x a = 1 ∧ φ y b = 1 := by
  intro J _
  refine Fintype.induction_empty_option (P := fun J _ => ∀ [DecidableEq J] (a b : (A.pow J).Dom),
      ∃ (𝒞 : Type u) (_ : CStarAlgebra 𝒞), Nontrivial 𝒞 ∧
        ∃ φ : G.Dom → (A.pow J).Dom → 𝒞, IsQHom orac G (A.pow J) φ ∧ φ x a = 1 ∧ φ y b = 1)
    ?_ ?_ ?_ J
  · intro α β _ e ih _ a b
    classical
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    obtain ⟨𝒞, _, h𝒞, φ, hφ, hx, hy⟩ := ih (a ∘ e) (b ∘ e)
    refine ⟨𝒞, inferInstance, h𝒞, fun g c => φ g (c ∘ e), ?_, hx, hy⟩
    exact hφ.transport_target (A' := A.pow β) (Equiv.arrowCongr e (Equiv.refl A.Dom))
      (pow_equiv_rel A e)
  · intro _ a b
    exact ⟨PointAlg.{u}, inferInstance, inferInstance, fun _ _ => 1, pow_empty_isQHom A, rfl, rfl⟩
  · intro α _ ih _ a b
    classical
    obtain ⟨𝒞₁, _, h𝒞₁, φ, hφ, hx, hy⟩ := ih (fun j => a (some j)) (fun j => b (some j))
    obtain ⟨ℬ, _, hℬ, π, hπ, hπx, hπy⟩ := hG.1 (a none) (b none)
    obtain ⟨𝒞, _, ι, ι', h𝒞, hc⟩ := exists_commCopies ModelClass.cstar 𝒞₁ ℬ h𝒞₁ hℬ
    refine ⟨𝒞, inferInstance, h𝒞, fun g c => ι (φ g fun j => c (some j)) * ι' (π g (c none)),
      ⟨fun g c => ?_, fun g => ?_, fun R t ht s hs => ?_, fun ho R t ht i k c c' => ?_⟩, ?_, ?_⟩
    · exact ((hφ.proj g _).map ι).mul ((hπ.proj g _).map ι') (hc _ _)
    · show ∑ c : (Option α → A.Dom), ι (φ g fun j => c (some j)) * ι' (π g (c none)) = 1
      refine (Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ => A.Dom)) _
        (fun q : A.Dom × (α → A.Dom) => ι (φ g q.2) * ι' (π g q.1)) fun c => rfl).trans ?_
      rw [Fintype.sum_prod_type]
      have h1 : ∑ c : (α → A.Dom), ι (φ g c) = 1 := by
        have h2 := congrArg ι (hφ.sum_eq_one g)
        rw [map_sum, map_one] at h2
        exact h2
      simp only [← Finset.sum_mul, h1, one_mul]
      rw [← map_sum, hπ.sum_eq_one, map_one]
    · rw [prod_ofFn_mul_of_commute (fun k => ι (φ (t k) fun j => s k (some j)))
        (fun k => ι' (π (t k) (s k none))) fun k l => hc _ _]
      have hs' : ¬ ∀ j : Option α, (fun i => s i j) ∈ A.rel R := hs
      push Not at hs'
      obtain ⟨j, hj⟩ := hs'
      cases j with
      | none =>
        rw [list_prod_ofFn_map ι', hπ.forbid ht hj, map_zero, mul_zero]
      | some j =>
        have hj' : (fun i j' => s i (some j')) ∉ (A.pow α).rel R := fun h => hj (h j)
        rw [list_prod_ofFn_map ι, hφ.forbid ht hj', map_zero, zero_mul]
    · have h1 := (hφ.2.2.2 ho R t ht i k (fun j => c (some j)) (fun j => c' (some j))).map ι
      have h2 := (hπ.2.2.2 ho R t ht i k (c none) (c' none)).map ι'
      exact (h1.mul_right (hc _ _)).mul_left ((hc _ _).symm.mul_right h2)
    · show ι (φ x fun j => a (some j)) * ι' (π x (a none)) = 1
      rw [hx, hπx, map_one, map_one, one_mul]
    · show ι (φ y fun j => b (some j)) * ι' (π y (b none)) = 1
      rw [hy, hπy, map_one, map_one, one_mul]

theorem classical_of_hasGadget (h : HasGadget cstarModel.{u} orac A) (J : Type) [Fintype J]
    [DecidableEq J] (𝒟 : Type u) [CStarAlgebra 𝒟] (p : (A.pow J).Dom → A.Dom → 𝒟)
    (hp : IsQHom orac (A.pow J) A p) : IsClassical p := by
  classical
  obtain ⟨G, x, y, hG⟩ := h
  intro w a w' b
  by_contra hne
  have hX : p w a * p w' b - p w' b * p w a ≠ 0 := fun h0 => hne (sub_eq_zero.mp h0)
  have : Nontrivial 𝒟 := ⟨⟨_, 0, hX⟩⟩
  obtain ⟨𝒞₁, _, h𝒞₁, φ, hφ, hx, hy⟩ := realise_tuples hG J w w'
  obtain ⟨𝒞, _, ι, ι', h𝒞, hc, hX'⟩ := exists_commCopies_ne 𝒞₁ 𝒟 _ hX
  have hΦ := IsQHom.comp (hφ.map ι) (hp.map ι') fun _ _ _ _ => hc _ _
  have hcomm := hG.2 𝒞 h𝒞 _ hΦ a b
  have hxa : QComp (fun g c => ι (φ g c)) (fun c d => ι' (p c d)) x a = ι' (p w a) :=
    sum_mul_of_eq_one (fun c => (hφ.proj x c).map ι) (by rw [← map_sum, hφ.sum_eq_one, map_one])
      (by rw [hx, map_one]) _
  have hyb : QComp (fun g c => ι (φ g c)) (fun c d => ι' (p c d)) y b = ι' (p w' b) :=
    sum_mul_of_eq_one (fun c => (hφ.proj y c).map ι) (by rw [← map_sum, hφ.sum_eq_one, map_one])
      (by rw [hy, map_one]) _
  apply hX'
  rw [map_sub, map_mul, map_mul, ← hxa, ← hyb, hcomm.eq, sub_self]

theorem hasGadget_of_classical (Q : Model.{u}) (hQ : Q PointAlg.{u}) [DecidableEq A.Dom]
    (h : ∀ (𝒜 : Type u) [CStarAlgebra 𝒜], Q 𝒜 → ∀ p : (A.pow (A.Dom × A.Dom)).Dom → A.Dom → 𝒜,
      IsQHom orac (A.pow (A.Dom × A.Dom)) A p → IsClassical p) :
    HasGadget Q orac A := by
  refine ⟨A.pow (A.Dom × A.Dom), fun q => q.1, fun q => q.2, fun a b => ⟨PointAlg.{u},
    inferInstance, hQ, coordHom A _ (a, b), (coordHom_isQHom A _ (a, b)).of_orac orac, ?_, ?_⟩,
    fun 𝒜 _ h𝒜 p hp a b => h 𝒜 h𝒜 p hp _ a _ b⟩
  · simp [coordHom]
  · simp [coordHom]

end B0060
