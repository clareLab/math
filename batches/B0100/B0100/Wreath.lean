module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Group.Action.Sum
public import B0100.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Basic.Finite.Sum
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section

namespace B0100

section Arrow

variable (G Ω B : Type) [Group G] [MulAction G Ω] [Group B]

def arrowAction : G →* MulAut (Ω → B) where
  toFun g :=
    { toFun := fun f ω => f (g⁻¹ • ω)
      invFun := fun f ω => f (g • ω)
      left_inv := fun f => by ext ω; simp
      right_inv := fun f => by ext ω; simp
      map_mul' := fun f f' => rfl }
  map_one' := by ext f ω; simp
  map_mul' g h := by ext f ω; simp [mul_smul]

variable {G Ω B}

theorem arrowAction_apply (g : G) (f : Ω → B) (ω : Ω) :
    arrowAction G Ω B g f ω = f (g⁻¹ • ω) := rfl

theorem arrowAction_mulSingle [DecidableEq Ω] (g : G) (ω : Ω) (b : B) :
    arrowAction G Ω B g (Pi.mulSingle ω b) = Pi.mulSingle (g • ω) b := by
  ext ω'
  rw [arrowAction_apply]
  by_cases h : ω' = g • ω
  · subst h
    simp
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne]
    intro h'
    exact h (by rw [← h', smul_inv_smul])

end Arrow

section Factor

variable {Ω B : Type} [DecidableEq Ω] [Group B]

def factor (B : Type) [Group B] (ω : Ω) : Subgroup (Ω → B) :=
  (MonoidHom.mulSingle (fun _ : Ω => B) ω).range

theorem mem_factor {ω : Ω} {f : Ω → B} : f ∈ factor B ω ↔ ∃ b, Pi.mulSingle ω b = f := by
  simp [factor, MonoidHom.mem_range]

theorem factor_normal (ω : Ω) : (factor B ω).Normal := by
  constructor
  intro f hf h
  obtain ⟨b, rfl⟩ := mem_factor.mp hf
  refine mem_factor.mpr ⟨h ω * b * (h ω)⁻¹, ?_⟩
  ext ω'
  by_cases hω : ω' = ω
  · subst hω
    simp
  · simp [Pi.mulSingle_eq_of_ne hω]

theorem eq_of_mulSingle_mem_factor {ω ω' : Ω} {b : B} (hb : b ≠ 1)
    (h : Pi.mulSingle ω' b ∈ factor B ω) : ω' = ω := by
  obtain ⟨b', hb'⟩ := mem_factor.mp h
  by_contra hne
  have := congrFun hb' ω'
  rw [Pi.mulSingle_eq_of_ne hne, Pi.mulSingle_eq_same] at this
  exact hb this.symm

theorem card_factor [Finite B] (ω : Ω) : Nat.card (factor B ω) = Nat.card B :=
  (Nat.card_congr (MonoidHom.ofInjective (Pi.mulSingle_injective (M := fun _ : Ω => B) ω)
    ).toEquiv).symm

theorem eq_factor_of_normal [Finite Ω] [Finite B] [IsSimpleGroup B]
    (hZ : Subgroup.center B = ⊥) (M : Subgroup (Ω → B)) (hM : M.Normal) (e : M ≃* B) :
    ∃ ω, M = factor B ω := by
  have hnt : Nontrivial M := e.toEquiv.nontrivial
  obtain ⟨⟨m, hm⟩, hm1⟩ := exists_ne (1 : M)
  have hm1' : m ≠ 1 := fun h => hm1 (Subtype.ext h)
  obtain ⟨ω, hω⟩ : ∃ ω, m ω ≠ 1 := by
    by_contra h
    push Not at h
    exact hm1' (funext h)
  have hnc : m ω ∉ Subgroup.center B := by
    rw [hZ, Subgroup.mem_bot]
    exact hω
  rw [Subgroup.mem_center_iff] at hnc
  push Not at hnc
  obtain ⟨b, hb⟩ := hnc
  let c : Ω → B := m * Pi.mulSingle ω b * m⁻¹ * (Pi.mulSingle ω b)⁻¹
  have hcM : c ∈ M := by
    have h1 : Pi.mulSingle ω b * m⁻¹ * (Pi.mulSingle ω b)⁻¹ ∈ M :=
      hM.conj_mem _ (M.inv_mem hm) _
    have := M.mul_mem hm h1
    simpa [c, mul_assoc] using this
  have hc : c = Pi.mulSingle ω (m ω * b * (m ω)⁻¹ * b⁻¹) := by
    ext ω'
    by_cases h : ω' = ω
    · subst h
      simp [c]
    · simp [c, Pi.mulSingle_eq_of_ne h]
  have hc1 : m ω * b * (m ω)⁻¹ * b⁻¹ ≠ 1 := by
    intro h
    exact hb (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)).symm
  have hsimple : IsSimpleGroup (factor B ω) :=
    (MonoidHom.ofInjective (Pi.mulSingle_injective (M := fun _ : Ω => B) ω)).symm.isSimpleGroup
  have hle : factor B ω ≤ M := by
    have hN := hM.subgroupOf (factor B ω)
    rcases Subgroup.Normal.eq_bot_or_eq_top (M.subgroupOf (factor B ω)) with h | h
    · exfalso
      have hcf : c ∈ factor B ω := mem_factor.mpr ⟨_, hc.symm⟩
      have hmem : (⟨c, hcf⟩ : factor B ω) ∈ M.subgroupOf (factor B ω) := hcM
      rw [h, Subgroup.mem_bot] at hmem
      have := congrArg Subtype.val hmem
      simp only [OneMemClass.coe_one] at this
      rw [hc] at this
      exact hc1 ((Pi.mulSingle_eq_one_iff).mp this)
    · exact Subgroup.subgroupOf_eq_top.mp h
  refine ⟨ω, (Subgroup.eq_of_le_of_card_ge hle ?_).symm⟩
  rw [card_factor, Nat.card_congr e.toEquiv]

end Factor

section Centralizer

variable {G Ω B : Type} [Group G] [MulAction G Ω] [DecidableEq Ω] [Group B]

theorem eq_one_of_commute_inl [Nontrivial B] (hZ : Subgroup.center B = ⊥)
    (hfaith : ∀ g : G, (∀ ω : Ω, g • ω = ω) → g = 1)
    (x : (Ω → B) ⋊[arrowAction G Ω B] G)
    (hx : ∀ f : Ω → B, x * SemidirectProduct.inl f = SemidirectProduct.inl f * x) : x = 1 := by
  have key : ∀ f : Ω → B, x.left * arrowAction G Ω B x.right f = f * x.left := by
    intro f
    have := congrArg SemidirectProduct.left (hx f)
    simpa [SemidirectProduct.mul_left] using this
  obtain ⟨b, hb⟩ := exists_ne (1 : B)
  have hg : x.right = 1 := by
    apply hfaith
    intro ω
    by_contra hne
    have := congrFun (key (Pi.mulSingle ω b)) ω
    rw [arrowAction_mulSingle] at this
    simp only [Pi.mul_apply, Pi.mulSingle_eq_of_ne' hne, Pi.mulSingle_eq_same, mul_one] at this
    apply hb
    have h2 := congrArg (· * (x.left ω)⁻¹) this
    simpa using h2.symm
  have hf : x.left = 1 := by
    funext ω
    have hc : x.left ω ∈ Subgroup.center B := by
      rw [Subgroup.mem_center_iff]
      intro b'
      have := congrFun (key (Pi.mulSingle ω b')) ω
      rw [hg, map_one] at this
      simpa using this.symm
    rw [hZ, Subgroup.mem_bot] at hc
    exact hc
  exact SemidirectProduct.ext hf hg

end Centralizer

section NonIsomorphism

open SemidirectProduct

variable {G B : Type} [Group G] [Group B]

abbrev WreathProduct (B G Ω : Type) [Group B] [Group G] [MulAction G Ω] : Type :=
  (Ω → B) ⋊[arrowAction G Ω B] G

theorem conj_inl {Ω : Type} [MulAction G Ω] (x : WreathProduct B G Ω) (n : Ω → B) :
    x * inl n * x⁻¹ = inl (x.left * arrowAction G Ω B x.right n * x.left⁻¹) := by
  ext ω <;> simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
    SemidirectProduct.mul_right, SemidirectProduct.inv_right, arrowAction_apply]

open scoped Classical in
theorem exists_normal_mulEquiv (H₁ : Subgroup G) :
    ∃ K : Subgroup (H₁.comap (rightHom : WreathProduct B G ((G ⧸ H₁) ⊕ G) →* G)),
      K.Normal ∧ Nonempty (K ≃* B) := by
  let ω₀ : (G ⧸ H₁) ⊕ G := Sum.inl ((1 : G) : G ⧸ H₁)
  let N₀ : Subgroup (WreathProduct B G ((G ⧸ H₁) ⊕ G)) := (factor B ω₀).map inl
  have hle : N₀ ≤ H₁.comap rightHom := by
    rintro _ ⟨f, -, rfl⟩
    simp [Subgroup.mem_comap]
  refine ⟨N₀.subgroupOf (H₁.comap rightHom), ⟨fun n hn x => ?_⟩, ⟨?_⟩⟩
  · rw [Subgroup.mem_subgroupOf] at hn ⊢
    obtain ⟨f, hf, hfn⟩ := hn
    obtain ⟨b, rfl⟩ := mem_factor.mp hf
    have hx : (x : WreathProduct B G ((G ⧸ H₁) ⊕ G)).right ∈ H₁ := by
      have := x.2
      rw [Subgroup.mem_comap] at this
      simpa [SemidirectProduct.rightHom_eq_right] using this
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, ← hfn]
    rw [conj_inl]
    refine ⟨_, ?_, rfl⟩
    have hω : (x : WreathProduct B G ((G ⧸ H₁) ⊕ G)).right • ω₀ = ω₀ := by
      simp only [ω₀, Sum.smul_inl, smul_coe, mul_one]
      congr 1
      rw [QuotientGroup.eq]
      simpa using hx
    rw [arrowAction_mulSingle, hω]
    exact (factor_normal (B := B) ω₀).conj_mem (Pi.mulSingle ω₀ b) (mem_factor.mpr ⟨b, rfl⟩)
      (x : WreathProduct B G ((G ⧸ H₁) ⊕ G)).left
  · exact (Subgroup.subgroupOfEquivOfLe hle).trans
      ((Subgroup.equivMapOfInjective _ _ inl_injective).symm.trans
        (MonoidHom.ofInjective (Pi.mulSingle_injective (M := fun _ => B) ω₀)).symm)

open scoped Classical in
theorem not_normal_mulEquiv [Finite G] [Finite B] [IsSimpleGroup B]
    (hZ : Subgroup.center B = ⊥) (H₁ H₂ : Subgroup G) (hcard : Nat.card H₁ = Nat.card H₂)
    (hconj : ∀ g : G, H₁.map (MulAut.conj g).toMonoidHom ≠ H₂)
    (K : Subgroup (H₂.comap (rightHom : WreathProduct B G ((G ⧸ H₁) ⊕ G) →* G)))
    (hK : K.Normal) : IsEmpty (K ≃* B) := by
  constructor
  intro e
  let H := H₂.comap (rightHom : WreathProduct B G ((G ⧸ H₁) ⊕ G) →* G)
  let M' := K.map H.subtype
  have eM : M' ≃* B := (Subgroup.equivMapOfInjective K H.subtype H.subtype_injective).symm.trans e
  have hntM : Nontrivial M' := eM.toEquiv.nontrivial
  have hsM : IsSimpleGroup M' := eM.isSimpleGroup
  have hnorm : ∀ x ∈ H, ∀ m ∈ M', x * m * x⁻¹ ∈ M' := by
    intro x hx m hm
    obtain ⟨k, hk, rfl⟩ := hm
    have hc := hK.conj_mem k hk ⟨x, hx⟩
    refine ⟨_, hc, ?_⟩
    simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv]
  have hinlH : ∀ f, (inl f : WreathProduct B G ((G ⧸ H₁) ⊕ G)) ∈ H := by
    intro f
    simp [H, Subgroup.mem_comap]
  let N := (inl : ((G ⧸ H₁) ⊕ G → B) →* WreathProduct B G ((G ⧸ H₁) ⊕ G)).range
  have hN : N.Normal := by
    rw [show N = _ from range_inl_eq_ker_rightHom]
    exact MonoidHom.normal_ker _
  have hfaith : ∀ g : G, (∀ ω : (G ⧸ H₁) ⊕ G, g • ω = ω) → g = 1 := by
    intro g hg
    have := hg (Sum.inr 1)
    rw [Sum.smul_inr, smul_eq_mul, mul_one] at this
    exact Sum.inr_injective this
  have hnB : Nontrivial B := IsSimpleGroup.toNontrivial
  have hexists_mem_inl : ∃ m ∈ M', m ∈ N ∧ m ≠ 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨m, hm⟩, hm1⟩ := exists_ne (1 : M')
    apply hm1
    apply Subtype.ext
    apply eq_one_of_commute_inl hZ hfaith m
    intro f
    have hc1 : m * inl f * m⁻¹ * (inl f)⁻¹ ∈ M' := by
      have := M'.mul_mem hm (hnorm _ (hinlH f) _ (M'.inv_mem hm))
      simpa [mul_assoc] using this
    have hc2 : m * inl f * m⁻¹ * (inl f)⁻¹ ∈ N :=
      N.mul_mem (hN.conj_mem _ ⟨f, rfl⟩ m) (N.inv_mem ⟨f, rfl⟩)
    have := hcon _ hc1 hc2
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
    exact this
  obtain ⟨m₁, hm₁M, hm₁N, hm₁⟩ := hexists_mem_inl
  have hle_range_inl : M' ≤ N := by
    have hN' := hN.subgroupOf M'
    rcases Subgroup.Normal.eq_bot_or_eq_top (N.subgroupOf M') with h | h
    · exfalso
      have : (⟨m₁, hm₁M⟩ : M') ∈ N.subgroupOf M' := hm₁N
      rw [h, Subgroup.mem_bot] at this
      exact hm₁ (congrArg Subtype.val this)
    · exact Subgroup.subgroupOf_eq_top.mp h
  let M₀ := M'.comap inl
  have hM₀ : M₀.Normal := by
    constructor
    intro f₀ hf₀ φ
    show inl (φ * f₀ * φ⁻¹) ∈ M'
    rw [map_mul, map_mul, map_inv]
    exact hnorm _ (hinlH φ) _ hf₀
  have hmap : M₀.map inl = M' := Subgroup.map_comap_eq_self hle_range_inl
  have eM₀ : M₀ ≃* B := ((Subgroup.equivMapOfInjective M₀ _ inl_injective).trans
    (MulEquiv.subgroupCongr hmap)).trans eM
  obtain ⟨ω, hω⟩ := eq_factor_of_normal hZ M₀ hM₀ eM₀
  obtain ⟨b, hb⟩ := exists_ne (1 : B)
  have hfix : ∀ h ∈ H₂, h • ω = ω := by
    intro h hh
    have h1 : inl (Pi.mulSingle ω b) ∈ M' := by
      show Pi.mulSingle ω b ∈ M₀
      rw [hω]
      exact mem_factor.mpr ⟨b, rfl⟩
    have hinr : (inr h : WreathProduct B G ((G ⧸ H₁) ⊕ G)) ∈ H := by
      simp [H, Subgroup.mem_comap, hh]
    have h2 := hnorm _ hinr _ h1
    rw [conj_inl] at h2
    simp only [left_inr, right_inr, one_mul, inv_one, mul_one, arrowAction_mulSingle] at h2
    have h3 : Pi.mulSingle (h • ω) b ∈ M₀ := h2
    rw [hω] at h3
    exact eq_of_mulSingle_mem_factor hb h3
  rcases ω with z | g₀
  · induction z using QuotientGroup.induction_on with
    | H g =>
    have hle : H₂ ≤ H₁.map (MulAut.conj g).toMonoidHom := by
      intro h hh
      have := hfix h hh
      rw [Sum.smul_inl, smul_coe] at this
      have h' := QuotientGroup.eq.mp (Sum.inl_injective this)
      refine ⟨g⁻¹ * h * g, ?_, ?_⟩
      · have := H₁.inv_mem h'
        simpa [mul_assoc] using this
      · simp [mul_assoc]
    apply hconj g
    refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
    rw [Subgroup.card_map_of_injective (MulAut.conj g).injective, hcard]
  · have hbot : H₂ = ⊥ := by
      rw [eq_bot_iff]
      intro h hh
      have := hfix h hh
      rw [Sum.smul_inr, smul_eq_mul] at this
      rw [Subgroup.mem_bot]
      simpa using Sum.inr_injective this
    have hbot1 : H₁ = ⊥ := by
      apply Subgroup.eq_bot_of_card_eq
      rw [hcard, hbot, Subgroup.card_bot]
    apply hconj 1
    rw [hbot, hbot1, Subgroup.map_bot]

theorem isEmpty_mulEquiv_map [Finite G] [Finite B] [IsSimpleGroup B]
    (hZ : Subgroup.center B = ⊥) (H₁ H₂ : Subgroup G) (hcard : Nat.card H₁ = Nat.card H₂)
    (hconj : ∀ g : G, H₁.map (MulAut.conj g).toMonoidHom ≠ H₂) {S : Type} [Group S]
    (ι : WreathProduct B G ((G ⧸ H₁) ⊕ G) →* S) (hι : Function.Injective ι) :
    IsEmpty ((H₁.comap rightHom).map ι ≃* (H₂.comap rightHom).map ι) := by
  constructor
  intro e
  let e' := (Subgroup.equivMapOfInjective _ ι hι).trans
    (e.trans (Subgroup.equivMapOfInjective _ ι hι).symm)
  obtain ⟨K, hK, ⟨eK⟩⟩ := exists_normal_mulEquiv (B := B) H₁
  have hK' := hK.map e'.toMonoidHom e'.surjective
  exact (not_normal_mulEquiv hZ H₁ H₂ hcard hconj _ hK').false
    ((Subgroup.equivMapOfInjective K e'.toMonoidHom e'.injective).symm.trans eK)

end NonIsomorphism

end B0100
