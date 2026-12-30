module

public import B0192.CrossedProduct.Restrict
public import B0192.Restriction

@[expose] public section

namespace B0192

universe u

theorem isLocallyIndicable_of_injective {A B : Type*} [Group A] [Group B] (f : A →* B)
    (hf : Function.Injective f) (hB : IsLocallyIndicable B) : IsLocallyIndicable A := by
  intro H hH hfg
  have hfg' : (H.map f).FG := by
    have := hfg
    exact IsMulFG.of_surjective (f.subgroupMap H) (f.subgroupMap_surjective H)
  obtain ⟨χ, hχ⟩ := hB (H.map f)
    (fun hb => hH ((Subgroup.map_eq_bot_iff_of_injective H hf).1 hb)) hfg'
  exact ⟨χ.comp (H.equivMapOfInjective f hf).toMonoidHom,
    hχ.comp (H.equivMapOfInjective f hf).surjective⟩

namespace CrossedProduct

variable {K G₁ G₂ : Type u} [DivisionRing K] [Group G₁] [Group G₂]

theorem isHughesFree_transfer (Y : CrossedProduct K G₁) (Z : CrossedProduct K G₂)
    {L₁ : Subgroup G₁} {L₂ : Subgroup G₂} (e : L₂ ≃* L₁) (ψ : Z.sub L₂ →+* Y.sub L₁)
    (hψ : Function.Bijective ψ)
    (hunit : ∀ g : L₂, ψ (Z.subUnit L₂ g) = Y.subUnit L₁ (e g))
    (hsub : ∀ (M₂ : Subgroup G₂) (M₁ : Subgroup G₁), M₂ ≤ L₂ → M₁ ≤ L₁ →
      (∀ g : L₂, (g : G₂) ∈ M₂ ↔ (e g : G₁) ∈ M₁) →
      ∀ x : Z.sub L₂, (x : Z.R) ∈ Z.sub M₂ ↔ (ψ x : Y.R) ∈ Y.sub M₁)
    {i : DivRep (Y.sub L₁)} (hi : Y.IsHughesFree L₁ i) :
    Z.IsHughesFree L₂ (i.comp ψ) := by
  obtain ⟨hLI, hinj, hepic, hfree⟩ := hi
  refine ⟨isLocallyIndicable_of_injective e.toMonoidHom e.injective hLI,
    fun a b h => hψ.1 (hinj h), ?_, ?_⟩
  · change Subfield.closure (Set.range (i.map.comp ψ)) = ⊤
    rw [RingHom.coe_comp, hψ.2.range_comp]
    exact hepic
  intro H hH hne hfg χ hχ t ht
  let f : H →* G₁ := L₁.subtype.comp (e.toMonoidHom.comp (Subgroup.inclusion hH))
  have hf : Function.Injective f := Subtype.val_injective.comp
    (e.injective.comp (Subgroup.inclusion_injective hH))
  let φ : H ≃* f.range := MonoidHom.ofInjective hf
  have hfh : ∀ h : H, f h = ((e (Subgroup.inclusion hH h) : L₁) : G₁) := fun h => rfl
  have hφ : ∀ (h : H) (g : L₂), ((φ h : f.range) : G₁) = e g ↔ (h : G₂) = g := by
    intro h g
    show ((MonoidHom.ofInjective hf h : f.range) : G₁) = e g ↔ (h : G₂) = g
    rw [MonoidHom.ofInjective_apply, hfh, SetLike.coe_eq_coe, e.apply_eq_iff_eq,
      Subtype.ext_iff, Subgroup.coe_inclusion]
  have hle : f.range ≤ L₁ := by
    rintro _ ⟨h, rfl⟩
    exact (e (Subgroup.inclusion hH h)).2
  have hne₁ : f.range ≠ ⊥ := by
    intro hb
    refine hne ((Subgroup.eq_bot_iff_forall H).2 fun h hh => ?_)
    have h1 : f ⟨h, hh⟩ ∈ f.range := ⟨_, rfl⟩
    rw [hb, Subgroup.mem_bot, ← map_one f] at h1
    exact congrArg Subtype.val (hf h1)
  have hfg₁ : f.range.FG := by
    have := hfg
    exact IsMulFG.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  let χ₁ : f.range →* Multiplicative ℤ := χ.comp φ.symm.toMonoidHom
  have hχ₁ : Function.Surjective χ₁ := hχ.comp φ.symm.surjective
  have hχφ : ∀ h : H, χ₁ (φ h) = χ h := fun h => by
    simp only [χ₁, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  have hlin := hfree f.range hle hne₁ hfg₁ χ₁ hχ₁ (φ t) ((hχφ t).trans ht)
  have hcorr : ∀ g : L₂, (g : G₂) ∈ χ.ker.map H.subtype ↔
      (e g : G₁) ∈ χ₁.ker.map f.range.subtype := by
    intro g
    constructor
    · intro hg
      obtain ⟨h, hk, hg⟩ := Subgroup.mem_map.1 hg
      refine Subgroup.mem_map.2 ⟨φ h, ?_, (hφ h g).2 hg⟩
      rw [MonoidHom.mem_ker] at hk ⊢
      rw [hχφ, hk]
    · intro hg
      obtain ⟨y, hk, hy⟩ := Subgroup.mem_map.1 hg
      refine Subgroup.mem_map.2 ⟨φ.symm y, ?_, (hφ (φ.symm y) g).1 ?_⟩
      · rw [MonoidHom.mem_ker] at hk ⊢
        rw [← hk, ← hχφ, MulEquiv.apply_symm_apply]
      · rw [MulEquiv.apply_symm_apply]
        exact hy
  have hs := hsub _ _ (by rintro _ ⟨x, -, rfl⟩; exact hH x.2)
    (by rintro _ ⟨x, -, rfl⟩; exact hle x.2) hcorr
  have hset : ψ '' {x : Z.sub L₂ | (x : Z.R) ∈ Z.sub (χ.ker.map H.subtype)} =
      {y : Y.sub L₁ | (y : Y.R) ∈ Y.sub (χ₁.ker.map f.range.subtype)} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hs x).1 hx
    · intro hy
      obtain ⟨x, rfl⟩ := hψ.2 y
      exact ⟨x, (hs x).2 hy, rfl⟩
  have hcoeff : Z.coefficientField (i.comp ψ) (χ.ker.map H.subtype) =
      Y.coefficientField i (χ₁.ker.map f.range.subtype) := by
    unfold coefficientField
    rw [← hset, ← Set.image_comp]
    rfl
  have h1 : (⟨((φ t : f.range) : G₁), hle (φ t).2⟩ : L₁) = e ⟨t, hH t.2⟩ :=
    Subtype.ext ((hφ t ⟨t, hH t.2⟩).2 rfl)
  have hvec : (fun j : ℤ => (i.comp ψ).map (Z.subUnit L₂ ⟨t, hH t.2⟩) ^ j) =
      fun j : ℤ => i.map (Y.subUnit L₁ ⟨((φ t : f.range) : G₁), hle (φ t).2⟩) ^ j := by
    funext j
    change i.map (ψ (Z.subUnit L₂ ⟨t, hH t.2⟩)) ^ j = _
    rw [hunit, h1]
  rw [hcoeff, hvec]
  exact hlin

variable {G : Type u} [Group G]

theorem mem_restrict_sub_top (X : CrossedProduct K G) (L : Subgroup G) (y : X.sub L) :
    y ∈ (X.restrict L).sub ⊤ := by
  rw [mem_restrict_sub_iff]
  exact X.sub_mono (fun g hg => Subgroup.mem_map.2 ⟨⟨g, hg⟩, Subgroup.mem_top _, rfl⟩) y.2

def restrictTop (X : CrossedProduct K G) (L : Subgroup G) : X.sub L →+* (X.restrict L).sub ⊤ :=
  (RingHom.id (X.sub L)).codRestrict _ (X.mem_restrict_sub_top L)

theorem restrictTop_bijective (X : CrossedProduct K G) (L : Subgroup G) :
    Function.Bijective (X.restrictTop L) :=
  ⟨fun _ _ h => congrArg Subtype.val h, fun y => ⟨y.1, rfl⟩⟩

theorem isHughesFree_of_restrict (X : CrossedProduct K G) (L : Subgroup G)
    {i : DivRep ((X.restrict L).sub ⊤)} (hi : (X.restrict L).IsHughesFree ⊤ i) :
    X.IsHughesFree L (i.comp (X.restrictTop L)) := by
  refine isHughesFree_transfer (X.restrict L) X Subgroup.topEquiv.symm (X.restrictTop L)
    (X.restrictTop_bijective L) (fun g => rfl) ?_ hi
  intro M₂ M₁ hM₂ _ hcorr x
  have hc : ∀ g : L, (g : G) ∈ M₂ ↔ g ∈ M₁ := hcorr
  have hmap : M₁.map L.subtype = M₂ := by
    ext g
    constructor
    · intro hg
      obtain ⟨g', hg', rfl⟩ := Subgroup.mem_map.1 hg
      exact (hc g').2 hg'
    · intro hg
      exact Subgroup.mem_map.2 ⟨⟨g, hM₂ hg⟩, (hc _).1 hg, rfl⟩
  rw [← hmap]
  exact (X.mem_restrict_sub_iff L M₁ x).symm

theorem hasHughesFree_of_restrict (X : CrossedProduct K G) (L : Subgroup G)
    (h : (X.restrict L).HasHughesFree ⊤) : X.HasHughesFree L :=
  let ⟨_, hi⟩ := h
  ⟨_, X.isHughesFree_of_restrict L hi⟩

theorem relabel_bijective (X : CrossedProduct K G₂) (e : G₁ ≃* G₂) :
    Function.Bijective fun f : G₁ →₀ K => f.sum fun g a => X.coeff a * (X.unit (e g) : X.R) := by
  have h : (fun f : G₁ →₀ K => f.sum fun g a => X.coeff a * (X.unit (e g) : X.R)) =
      (fun f : G₂ →₀ K => f.sum fun g a => X.coeff a * (X.unit g : X.R)) ∘
        Finsupp.equivCongrLeft e.toEquiv := by
    funext f
    rw [Function.comp_apply, Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain,
      Finsupp.sum_mapDomain_index_inj e.toEquiv.injective]
    rfl
  rw [h]
  exact X.bijective.comp (Finsupp.equivCongrLeft e.toEquiv).bijective

def relabel (X : CrossedProduct K G₂) (e : G₁ ≃* G₂) : CrossedProduct K G₁ where
  R := X.R
  coeff := X.coeff
  unit g := X.unit (e g)
  bijective := X.relabel_bijective e
  conj g a := X.conj (e g) a
  mul g h := by
    obtain ⟨c, hc⟩ := X.mul (e g) (e h)
    refine ⟨c, ?_⟩
    show (X.unit (e g) : X.R) * X.unit (e h) = X.coeff c * X.unit (e (g * h))
    rw [map_mul]
    exact hc

theorem relabel_sub (X : CrossedProduct K G₂) (e : G₁ ≃* G₂) (M : Subgroup G₁) :
    (X.relabel e).sub M = X.sub (M.map e.toMonoidHom) := by
  unfold sub
  rw [Subgroup.coe_map, Set.image_image]
  rfl

theorem relabel_sub_top (X : CrossedProduct K G₂) (e : G₁ ≃* G₂) :
    X.sub ⊤ = (X.relabel e).sub ⊤ := by
  rw [relabel_sub, Subgroup.map_top_of_surjective _ e.surjective]

def relabelTop (X : CrossedProduct K G₂) (e : G₁ ≃* G₂) : X.sub ⊤ →+* (X.relabel e).sub ⊤ :=
  Subring.inclusion (le_of_eq (X.relabel_sub_top e))

theorem isHughesFree_of_relabel (X : CrossedProduct K G₂) (e : G₁ ≃* G₂)
    {i : DivRep ((X.relabel e).sub ⊤)} (hi : (X.relabel e).IsHughesFree ⊤ i) :
    X.IsHughesFree ⊤ (i.comp (X.relabelTop e)) := by
  refine isHughesFree_transfer (X.relabel e) X
    (Subgroup.topEquiv.trans (e.symm.trans Subgroup.topEquiv.symm)) (X.relabelTop e)
    ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h :), fun y => ?_⟩ (fun g => ?_) ?_ hi
  · exact ⟨⟨y.1, by rw [X.relabel_sub_top e]; exact y.2⟩, rfl⟩
  · apply Subtype.ext
    change (X.unit (g : G₂) : X.R) = X.unit (e (e.symm (g : G₂)))
    rw [MulEquiv.apply_symm_apply]
  · intro M₂ M₁ _ _ hcorr x
    have hmap : M₁.map e.toMonoidHom = M₂ := by
      ext g
      rw [Subgroup.mem_map_equiv]
      exact (hcorr ⟨g, Subgroup.mem_top g⟩).symm
    change (x : X.R) ∈ X.sub M₂ ↔ (x : X.R) ∈ (X.relabel e).sub M₁
    rw [relabel_sub, hmap]
    exact Iff.rfl

end CrossedProduct

theorem isHughesFreeEmbeddable_of_mulEquiv {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (h : IsHughesFreeEmbeddable G₁) : IsHughesFreeEmbeddable G₂ := by
  refine ⟨isLocallyIndicable_of_injective e.symm.toMonoidHom e.symm.injective h.1,
    fun K _ X => ?_⟩
  obtain ⟨i, hi⟩ := h.2 K (X.relabel e)
  exact ⟨_, X.isHughesFree_of_relabel e hi⟩

end B0192
