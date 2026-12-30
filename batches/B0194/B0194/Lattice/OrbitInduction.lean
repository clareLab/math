module

public import B0194.Lattice.OrbitCoordinates
public import B0194.Lattice.InducedSubspace

@[expose] public noncomputable section

namespace B0194.OrbitCoordinates

variable {G V ι : Type*} [Group G] [MulAction G V] {label : ι → V}
  (C : OrbitCoordinates G label) (a : C.A) (u : G) (K : Subgroup G)

def blockEmbedding (p : C.J a × K) : ι × G :=
  (C.e ⟨a, p.1⟩, C.t a p.1 * u * (p.2 : G))

theorem blockEmbedding_injective : Function.Injective (C.blockEmbedding a u K) := by
  rintro ⟨i, g⟩ ⟨j, h⟩ he
  have h1 : (⟨a, i⟩ : Σ b, C.J b) = ⟨a, j⟩ := C.e.injective (congrArg Prod.fst he)
  have hij := sigma_mk_injective h1
  subst j
  have h2 : C.t a i * u * (g : G) = C.t a i * u * (h : G) := congrArg Prod.snd he
  rw [show g = h from Subtype.ext (mul_left_cancel h2)]

def blockExtension : L2 (C.J a × K) →L[ℂ] L2 (ι × G) :=
  l2Extend _ (C.blockEmbedding_injective a u K)

def blockRestriction : L2 (ι × G) →L[ℂ] L2 (C.J a × K) :=
  l2Restrict _ (C.blockEmbedding_injective a u K)

theorem blockRestriction_translate (k : K) (x : L2 (ι × G)) :
    C.blockRestriction a u K (rightTranslate (k : G) x) =
      rightTranslate k (C.blockRestriction a u K x) := by
  refine lp.ext (funext fun p => ?_)
  change (x : ι × G → ℂ) (C.e ⟨a, p.1⟩, C.t a p.1 * u * (p.2 : G) * (k : G)) =
    (x : ι × G → ℂ) (C.e ⟨a, p.1⟩, C.t a p.1 * u * ((p.2 : G) * (k : G)))
  rw [mul_assoc]

theorem blockExtension_translate (k : K) (y : L2 (C.J a × K)) :
    C.blockExtension a u K (rightTranslate k y) =
      rightTranslate (k : G) (C.blockExtension a u K y) := by
  refine ext_inner_right ℂ fun x => ?_
  unfold blockExtension l2Extend
  rw [ContinuousLinearMap.adjoint_inner_left, inner_rightTranslate_left,
    inner_rightTranslate_left, ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (fun z => inner ℂ y z) (C.blockRestriction_translate a u K k⁻¹ x).symm

variable {K} (hu : ∀ h : C.H a, u⁻¹ * (h : G) * u ∈ K)

def inclusion (hu : ∀ h : C.H a, u⁻¹ * (h : G) * u ∈ K) : C.H a →* K where
  toFun := fun h => ⟨_, hu h⟩
  map_one' := Subtype.ext (by simp)
  map_mul' := by
    intro x y
    apply Subtype.ext
    change u⁻¹ * ((x : G) * (y : G)) * u =
      u⁻¹ * (x : G) * u * (u⁻¹ * (y : G) * u)
    group

include hu

theorem inclusion_injective : Function.Injective (C.inclusion a u hu) := by
  intro x y e
  have h : u⁻¹ * (x : G) * u = u⁻¹ * (y : G) * u := congrArg Subtype.val e
  exact Subtype.ext (mul_left_cancel (mul_right_cancel h))

theorem restrict_blockRestriction (k : K) (x : L2 (ι × G)) :
    homRestrict (C.inclusion_injective a u hu) (C.J a)
        (rightTranslate k (C.blockRestriction a u K x)) =
      orbitRestriction C.r C.e C.t a (u * (k : G)) x := by
  refine lp.ext (funext fun p => ?_)
  change (x : ι × G → ℂ) (C.e ⟨a, p.1⟩, C.t a p.1 * u *
    (u⁻¹ * (p.2 : G) * u * (k : G))) =
    (x : ι × G → ℂ) (C.e ⟨a, p.1⟩, C.t a p.1 * (p.2 : G) * (u * (k : G)))
  simp only [← mul_assoc, mul_inv_cancel_right]

theorem blockRestriction_mem (W : C.Family) {x : L2 (ι × G)}
    (hx : x ∈ (C.assemble W).1) :
    C.blockRestriction a u K x ∈ (induced (C.inclusion_injective a u hu) (W a)).1 := by
  intro k
  rw [C.restrict_blockRestriction a u hu]
  exact (C.mem_assemble W x).mp hx a _

theorem blockExtension_mem (W : C.Family) {y : L2 (C.J a × K)}
    (hy : y ∈ (induced (C.inclusion_injective a u hu) (W a)).1) :
    C.blockExtension a u K y ∈ (C.assemble W).1 := by
  rw [mem_assemble]
  intro b g
  by_cases h : b = a ∧ u⁻¹ * g ∈ K
  · obtain ⟨rfl, hk⟩ := h
    let k : K := ⟨_, hk⟩
    have e : g = u * (k : G) := (mul_inv_cancel_left u g).symm
    rw [e, ← C.restrict_blockRestriction b u hu, blockRestriction, blockExtension,
      l2Restrict_l2Extend]
    exact hy k
  · have e : orbitRestriction C.r C.e C.t b g (C.blockExtension a u K y) = 0 := by
      refine lp.ext (funext fun p => ?_)
      change (C.blockExtension a u K y : ι × G → ℂ)
        (C.e ⟨b, p.1⟩, C.t b p.1 * (p.2 : G) * g) = 0
      refine l2Extend_apply_of_not_mem _ (C.blockEmbedding_injective a u K) y _ ?_
      rintro ⟨i, k⟩ he
      have e1 : (⟨a, i⟩ : Σ c, C.J c) = ⟨b, p.1⟩ := C.e.injective (congrArg Prod.fst he)
      have e2 : a = b := congrArg Sigma.fst e1
      subst b
      have e3 := sigma_mk_injective e1
      subst i
      have e4 : C.t a p.1 * u * (k : G) = C.t a p.1 * (p.2 : G) * g := congrArg Prod.snd he
      rw [mul_assoc, mul_assoc] at e4
      have e5 := mul_left_cancel e4
      apply h
      refine ⟨rfl, ?_⟩
      have e6 : u⁻¹ * g = (u⁻¹ * (p.2⁻¹ : C.H a) * u) * (k : G) := by
        change u⁻¹ * g = u⁻¹ * (p.2 : G)⁻¹ * u * (k : G)
        rw [mul_assoc, e5]
        group
      rw [e6]
      exact K.mul_mem (hu _) k.property
    rw [e]
    exact (W b).1.zero_mem

end B0194.OrbitCoordinates
