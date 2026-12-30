module

public import B0194.Rank.RelativeExtension

@[expose] public noncomputable section

namespace B0194

open SemidirectProduct

universe u

namespace WreathProduct

variable {F G Q : Type u} [Group F] [Group G] [Group Q] (K : Subgroup G) [K.Normal]

abbrev Extension :=
  ((G ⧸ K) → Multiplicative ℤ) ⋊[(SemidirectExtension.shift (G ⧸ K)).comp
    (QuotientGroup.mk' K)] G

abbrev sectionHom : G →* Extension K := inr

abbrev projection : Extension K →* G := rightHom

def quotient : Extension K →* SemidirectExtension.Extension (G ⧸ K) where
  toFun x := ⟨x.left, QuotientGroup.mk' K x.right⟩
  map_one' := SemidirectProduct.ext rfl (map_one _)
  map_mul' _ _ := SemidirectProduct.ext rfl (map_mul _ _ _)

theorem mem_kernel (x : Extension K) :
    x ∈ (quotient K).ker ↔ x.left = 1 ∧ x.right ∈ K := by
  constructor
  · intro hx
    exact ⟨congrArg SemidirectProduct.left (show quotient K x = 1 from hx),
      (QuotientGroup.eq_one_iff _).mp
        (congrArg SemidirectProduct.right (show quotient K x = 1 from hx))⟩
  · exact fun h => SemidirectProduct.ext h.1 ((QuotientGroup.eq_one_iff _).mpr h.2)

variable {K}

theorem relativeExtension {p : G →* Q} (h : RelativeExtension p K) :
    RelativeExtension (p.comp (projection K)) (quotient K).ker := by
  apply h.lift (projection K) inferInstance (fun x hx => ((mem_kernel K x).mp hx).2)
  intro L _ s hs
  let q : L →* ((G ⧸ K) → Multiplicative ℤ) :=
    { toFun := fun x => (s x).left
      map_one' := by simp
      map_mul' := fun x y => by
        rw [map_mul, SemidirectProduct.mul_left, MonoidHom.comp_apply,
          show QuotientGroup.mk' K (s x).right = 1 from
            (QuotientGroup.eq_one_iff _).mpr (hs x), map_one]
        rfl }
  have he : (quotient K).ker.comap s = q.ker := by
    ext x
    exact (mem_kernel K (s x)).trans (and_iff_left (hs x))
  rw [he]
  exact RankTransfer.coamenable (isCoamenable_ker_of_isAmenable q (isAmenable_commGroup _))

variable (K)

theorem lift_endomorphism (ψ : SemidirectExtension.Extension (G ⧸ K) →*
    SemidirectExtension.Extension (G ⧸ K)) (hi : Function.Injective ψ)
    (he : ∀ y, (ψ y).right = y.right) :
    ∃ φ : Extension K →* Extension K, Function.Injective φ ∧
      (∀ y, (φ y).right = y.right) ∧ ∀ y, quotient K (φ y) = ψ (quotient K y) := by
  let φ : Extension K →* Extension K :=
    { toFun := fun x => ⟨(ψ (quotient K x)).left, x.right⟩
      map_one' := SemidirectProduct.ext (by simp) rfl
      map_mul' := fun x y => by
        refine SemidirectProduct.ext ?_ rfl
        rw [map_mul, map_mul, SemidirectProduct.mul_left, he]
        rfl }
  have hh (y) : quotient K (φ y) = ψ (quotient K y) :=
    SemidirectProduct.ext rfl (he (quotient K y)).symm
  refine ⟨φ, ?_, fun _ => rfl, hh⟩
  intro x y h
  have ha := hi ((hh x).symm.trans ((congrArg (quotient K) h).trans (hh y)))
  have hl := congrArg SemidirectProduct.left ha
  have hr := congrArg SemidirectProduct.right h
  exact SemidirectProduct.ext hl hr

theorem separates (J : Subgroup G) (hj : K ≤ J) (x : Extension K)
    (hx : x.left ≠ 1 ∨ x.right ∉ J) :
    ∃ φ : Extension K →* Extension K, Function.Injective φ ∧
      (∀ g ∈ J, φ (sectionHom K g) = sectionHom K g) ∧
      (∀ y, (φ y).right = y.right) ∧ x ∉ φ.range := by
  let q := QuotientGroup.mk' K
  have hm : (quotient K x).left ≠ 1 ∨ (quotient K x).right ∉ J.map q := by
    refine hx.imp_right fun h he => h ?_
    obtain ⟨g, hg, he⟩ := he
    have hl : g⁻¹ * x.right ∈ K := QuotientGroup.eq.mp he
    exact (J.mul_mem_cancel_left (J.inv_mem hg)).mp (hj hl)
  obtain ⟨ψ, hi, hf, he, hn⟩ := SemidirectExtension.exists_endomorphism _ _ hm
  obtain ⟨φ, hφ, hr, ha⟩ := lift_endomorphism K ψ hi he
  refine ⟨φ, hφ, fun g hg => SemidirectProduct.ext ?_ (hr _), hr, ?_⟩
  · have hh := (ha (sectionHom K g)).trans (hf (q g) ⟨g, hg, rfl⟩)
    exact congrArg (fun y : SemidirectExtension.Extension (G ⧸ K) => y.left) hh
  · rintro ⟨y, rfl⟩
    exact hn ⟨_, (ha y).symm⟩

theorem separates_inclusion (i : F →* G) (hk : K ≤ i.range)
    (x : Extension K) (hx : x ∉ ((sectionHom K).comp i).range) :
    ∃ φ : Extension K →* Extension K, Function.Injective φ ∧
      φ.comp ((sectionHom K).comp i) = (sectionHom K).comp i ∧
      (∀ y, (φ y).right = y.right) ∧ x ∉ φ.range := by
  have hm : x.left ≠ 1 ∨ x.right ∉ i.range := by
    by_cases h : x.left = 1
    · right
      rintro ⟨g, hg⟩
      exact hx ⟨g, SemidirectProduct.ext h.symm hg⟩
    exact Or.inl h
  obtain ⟨φ, hi, hf, he, hn⟩ := separates K i.range hk x hm
  exact ⟨φ, hi, MonoidHom.ext fun g => hf _ ⟨g, rfl⟩, he, hn⟩

theorem kernel_le (i : F →* G) (hk : K ≤ i.range) :
    (quotient K).ker ≤ ((sectionHom K).comp i).range := by
  intro x hx
  obtain ⟨hl, hr⟩ := (mem_kernel K x).mp hx
  obtain ⟨g, hg⟩ := hk hr
  exact ⟨g, SemidirectProduct.ext hl.symm hg⟩

end WreathProduct

end B0194
