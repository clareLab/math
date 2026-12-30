module

public import B0194.Lemmas
public import B0194.Groups.TopologicalAbelianization

@[expose] public noncomputable section

namespace B0194

open Filter Topology

universe u v

section

variable {K Q : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group Q] (p : K →* Q) (ho : IsOpen (p.ker : Set K))

include ho in
theorem isOpen_fiber (x : K) : IsOpen {y | p y = p x} := by
  have he : {y | p y = p x} = (fun y => x⁻¹ * y) ⁻¹' (p.ker : Set K) := by
    ext y
    change p y = p x ↔ p (x⁻¹ * y) = 1
    rw [map_mul, map_inv, inv_mul_eq_one, eq_comm]
  rw [he]
  exact ho.preimage (continuous_const.mul continuous_id)

include ho in
theorem continuous_of_open_kernel [TopologicalSpace Q] : Continuous p := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_const_nhds.congr'
  filter_upwards [(isOpen_fiber p ho x).mem_nhds (show p x = p x from rfl)] with y hy
  exact Eq.symm hy

variable (H : Subgroup K)
include ho

def closureMap : H.topologicalClosure →* H.map p :=
  (p.comp H.topologicalClosure.subtype).codRestrict _ fun x => by
    have hx : x.val ∈ closure (H : Set K) := x.property
    obtain ⟨y, hy, hm⟩ := mem_closure_iff.mp hx _ (isOpen_fiber p ho x.val) rfl
    exact ⟨y, hm, hy⟩

theorem closureMap_surjective : Function.Surjective (closureMap p ho H) := by
  rintro ⟨_, a, ha, rfl⟩
  exact ⟨⟨a, H.le_topologicalClosure ha⟩, rfl⟩

end

theorem compactAbelianization : Statements.CompactAbelianization.{u} := by
  intro K I _ _ _ _ P l _ ho ht hr H
  let : ∀ i, TopologicalSpace (P.Q i) := fun _ => ⊥
  let : ∀ i, DiscreteTopology (P.Q i) := fun _ => ⟨rfl⟩
  have hc (i : I) := continuous_of_open_kernel (P.π i) (ho i)
  let d := MonoidHom.pi P.π
  have hi : Function.Injective d := by
    intro x y he
    have h : x⁻¹ * y ∈ ⨅ i, (P.π i).ker := by
      refine Subgroup.mem_iInf.mpr fun i => ?_
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      exact congrFun he i
    rwa [ht, Subgroup.mem_bot, inv_mul_eq_one] at h
  have hd : Continuous d := continuous_pi hc
  let p := fun i => closureMap (P.π i) (ho i) H
  apply tendsto_card_abelianization_iff p l (fun i => closureMap_surjective _ (ho i) H)
  · intro i
    have he : ((p i).ker : Set H.topologicalClosure) =
        (fun x : H.topologicalClosure => P.π i x.val) ⁻¹' {1} := by
      ext x
      exact Subtype.ext_iff
    rw [he]
    exact isClosed_singleton.preimage ((hc i).comp continuous_subtype_val)
  intro x y he
  apply tendsto_subtype_rng.mpr
  apply (hd.isClosedEmbedding hi).isInducing.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_const_nhds.congr'
  filter_upwards [hr j] with i h
  have hk : x.val⁻¹ * (y i).val ∈ (P.π i).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    exact congrArg Subtype.val (he i).symm
  have hk' := h hk
  rwa [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hk'

theorem compactAbelianImages : Statements.CompactAbelianImages.{u,v} := by
  intro K I _ _ _ _ P l _ ho ht hr hs G _ f hi H hn hg
  have heq (i : I) : H.map ((P.π i).comp f) = (H.map f).map (P.π i) :=
    (Subgroup.map_map _ _ _).symm
  refine Tendsto.congr' (f₁ := fun i =>
    Nat.card (Group.Abelianization ((H.map f).map (P.π i)))) ?_
    ((compactAbelianization K I P l ho ht hr (H.map f)).mpr ?_)
  · exact Eventually.of_forall fun i =>
      congrArg (fun S : Subgroup (P.Q i) => Nat.card (Group.Abelianization S)) (heq i).symm
  have hne : H.map f ≠ ⊥ := by
    intro he
    apply hn
    apply bot_unique
    intro x hx
    have h : f x ∈ H.map f := ⟨x, hx, rfl⟩
    rw [he, Subgroup.mem_bot] at h
    exact Subgroup.mem_bot.mpr (hi (h.trans (map_one f).symm))
  have hfg : (H.map f).FG := by
    have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hg
    apply (Group.fg_iff_subgroup_fg _).mp
    apply Group.fg_of_surjective (f := f.subgroupMap H)
    rintro ⟨_, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  obtain ⟨A, _, _, _, _, _, q, hc, hq⟩ := hs _ hne hfg
  have he : (commutator (H.map f).topologicalClosure).topologicalClosure ≤ q.ker := by
    apply Subgroup.topologicalClosure_minimal _ (Group.Abelianization.commutator_le_ker q)
    exact isClosed_singleton.preimage hc
  exact Infinite.of_surjective _ (QuotientGroup.lift_surjective_of_surjective _ q hq he)

end B0194
