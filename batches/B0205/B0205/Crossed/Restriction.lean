module

public import B0205.Crossed.CyclicSection
public import B0205.Crossed.HomogeneousUnits
public import B0194.Rank.CyclicRestriction

@[expose] public noncomputable section

namespace B0205

open B0194 Matrix
open scoped Classical

variable {E : Type*} {G : Type*} {R : Type*} [DivisionRing E] [Group G] [Ring R]

namespace CrossedProduct

variable (C : CrossedProduct E G R) (H : Subgroup G)

theorem isSupportedIn_u {g : G} (hg : g ∈ H) : C.IsSupportedIn H (C.u g) := by
  have h := C.isSupportedIn_homogeneous hg 1
  rwa [map_one, one_mul] at h

theorem isSupportedIn_u_inv {g : G} (hg : g ∈ H) : C.IsSupportedIn H ((C.u g)⁻¹ : Rˣ).val := by
  rw [val_u_inv]
  exact C.isSupportedIn_homogeneous (H.inv_mem hg) _

theorem isSupportedIn_ι (a : E) : C.IsSupportedIn H (C.ι a) := by
  rw [C.ι_eq]
  exact C.isSupportedIn_homogeneous H.one_mem a

def restrictUnit (h : H) : (C.sub H)ˣ where
  val := ⟨C.u h, C.isSupportedIn_u H h.2⟩
  inv := ⟨((C.u h)⁻¹ : Rˣ).val, C.isSupportedIn_u_inv H h.2⟩
  val_inv := Subtype.ext (C.u h).mul_inv
  inv_val := Subtype.ext (C.u h).inv_mul

def restrictEmbedding : E →+* C.sub H :=
  C.ι.codRestrict (C.sub H) (C.isSupportedIn_ι H)

theorem restrict_sum (c : H →₀ E) :
    ((c.sum fun g a => C.restrictEmbedding H a * (C.restrictUnit H g : C.sub H) : C.sub H) : R) =
      (c.mapDomain Subtype.val).sum fun g a => C.ι a * C.u g := by
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])]
  exact map_finsuppSum (C.sub H).subtype c _

theorem mapDomain_subtypeDomain {x : R} (hx : C.IsSupportedIn H x) :
    ((C.coeff x).subtypeDomain (· ∈ H)).mapDomain Subtype.val = C.coeff x := by
  ext g
  by_cases hg : g ∈ H
  · obtain ⟨h, rfl⟩ : ∃ h : H, (h : G) = g := ⟨⟨g, hg⟩, rfl⟩
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective, Finsupp.subtypeDomain_apply]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨h, he⟩ => hg (he ▸ h.2)]
    by_contra hne
    exact hg (hx g (Finsupp.mem_support_iff.mpr (Ne.symm hne)))

theorem restrict_repr_unique (x : C.sub H) :
    ∃! c : H →₀ E,
      x = c.sum fun g a => C.restrictEmbedding H a * (C.restrictUnit H g : C.sub H) := by
  refine ⟨(C.coeff x.val).subtypeDomain (· ∈ H), Subtype.ext ?_, fun c hc => ?_⟩
  · rw [restrict_sum, C.mapDomain_subtypeDomain H x.2, C.sum_coeff]
  · have h1 := congrArg Subtype.val hc
    rw [restrict_sum] at h1
    have h2 := C.coeff_eq_of_sum h1.symm
    ext g
    rw [Finsupp.subtypeDomain_apply, h2, Finsupp.mapDomain_apply_of_injective Subtype.val_injective]

def restrict : CrossedProduct E H (C.sub H) where
  ι := C.restrictEmbedding H
  u := C.restrictUnit H
  u_one := Units.ext (Subtype.ext (by simp [restrictUnit, C.u_one]))
  repr_unique := C.restrict_repr_unique H
  conj_mem g a := by
    obtain ⟨b, hb⟩ := C.conj_mem g a
    exact ⟨b, Subtype.ext hb⟩
  cocycle_mem g h := by
    obtain ⟨c, hc⟩ := C.cocycle_mem g h
    exact ⟨c, Subtype.ext hc⟩

theorem restrict_coeff (x : C.sub H) :
    (C.restrict H).coeff x = (C.coeff x.val).subtypeDomain (· ∈ H) := by
  refine (C.restrict H).coeff_eq_of_sum (Subtype.ext ?_)
  show ((((C.coeff x.val).subtypeDomain (· ∈ H)).sum fun g a =>
    C.restrictEmbedding H a * (C.restrictUnit H g : C.sub H) : C.sub H) : R) = x.val
  rw [restrict_sum, C.mapDomain_subtypeDomain H x.2, C.sum_coeff]

theorem restrict_twistWith {X : Type*} (f' : H → Equiv.Perm X) (f : G → Equiv.Perm X)
    (hf : ∀ h : H, f' h = f h) (x : C.sub H) (α β : X) :
    ((C.restrict H).twistWith f' x α β : R) = C.twistWith f x.val α β := by
  change (C.sub H).subtype (((C.restrict H).coeff x).sum fun g a =>
    if f' g β = α then C.restrictEmbedding H a * (C.restrictUnit H g : C.sub H) else 0) = _
  rw [map_finsuppSum, restrict_coeff]
  refine (Finsupp.sum_congr fun g _ => ?_).trans
    (Finsupp.sum_subtypeDomain_index (p := (· ∈ H)) (v := C.coeff x.val)
      (h := fun g a => if f g β = α then C.ι a * C.u g else 0) fun g hg => x.2 g hg)
  rw [hf]
  split_ifs <;> rfl

theorem restrict_twistFlat {X ι κ : Type*} (f' : H → Equiv.Perm X) (f : G → Equiv.Perm X)
    (hf : ∀ h : H, f' h = f h) (A : Matrix ι κ (C.sub H)) :
    ((C.restrict H).twistFlat f' A).map Subtype.val = C.twistFlat f (A.map Subtype.val) := by
  ext p q
  exact C.restrict_twistWith H f' f hf (A p.1 q.1) p.2 q.2

variable {C H} in
theorem IsSupportedIn.of_restrict {K : Subgroup H} {x : C.sub H}
    (hx : (C.restrict H).IsSupportedIn K x) : C.IsSupportedIn (K.map H.subtype) x.val := by
  intro g hg
  have hgH : g ∈ H := x.2 g hg
  refine ⟨⟨g, hgH⟩, hx ⟨g, hgH⟩ ?_, rfl⟩
  rw [restrict_coeff, Finsupp.mem_support_iff, Finsupp.subtypeDomain_apply]
  exact Finsupp.mem_support_iff.mp hg

end CrossedProduct

theorem cyclicShift_comap {H : Subgroup G} {K : Subgroup H}
    (χ : K.map H.subtype →* Multiplicative ℤ) (N : ℕ) (h : H) :
    cyclicShift (χ.comp (subgroupEquivMap K).toMonoidHom) N h = cyclicShift χ N h.val := by
  by_cases hk : h ∈ K
  · have hk' : h.val ∈ K.map H.subtype := ⟨h, hk, rfl⟩
    unfold cyclicShift
    rw [dite_eq_left hk, dite_eq_left hk']
    rfl
  · have hk' : h.val ∉ K.map H.subtype := by
      rintro ⟨k, hk1, hk2⟩
      exact hk ((Subtype.ext hk2 : k = h) ▸ hk1)
    unfold cyclicShift
    rw [dite_eq_right hk, dite_eq_right hk']

end B0205
