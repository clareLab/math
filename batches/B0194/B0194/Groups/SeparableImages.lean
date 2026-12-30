module

public import B0194.Groups.AbelianQuotient
public import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section

namespace B0194

open Filter

universe u

variable {G I : Type u} [Group G] {P : FiniteQuotientFamily G I} {l : Filter I}

def FiniteQuotientFamily.EventuallyCofinal (P : FiniteQuotientFamily G I) (l : Filter I) :
    Prop :=
  ∀ N : Subgroup G, N.Normal → N.FiniteIndex → ∀ᶠ i in l, (P.π i).ker ≤ N

theorem FiniteQuotientFamily.EventuallyCofinal.subgroup
    (hc : P.EventuallyCofinal l) (K : Subgroup G) [K.FiniteIndex] :
    ∀ᶠ i in l, (P.π i).ker ≤ K :=
  (hc K.normalCore inferInstance inferInstance).mono fun _ h => h.trans K.normalCore_le

theorem FiniteQuotientFamily.EventuallyCofinal.separate_coset
    (hc : P.EventuallyCofinal l) {K : Subgroup G} (hs : IsSeparableSubgroup K)
    {x : G} (hx : x ∉ K) :
    ∀ᶠ i in l, P.π i x ∉ K.map (P.π i) := by
  obtain ⟨L, hl, hf, h⟩ : ∃ L : Subgroup G, K ≤ L ∧ L.FiniteIndex ∧ x ∉ L := by
    by_contra! h
    apply hx
    rw [hs]
    exact Subgroup.mem_iInf.mpr fun L => Subgroup.mem_iInf.mpr fun ht => h L ht.1 ht.2
  filter_upwards [hc.subgroup L] with i hi
  rintro ⟨y, hy, he⟩
  have hm : y⁻¹ * x ∈ (P.π i).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  exact h ((L.mul_mem_cancel_left (L.inv_mem (hl hy))).mp (hi hm))

theorem FiniteQuotientFamily.EventuallyCofinal.ker_le
    (hc : P.EventuallyCofinal l) (H : Subgroup G) {B : Type*} [Group B] [Finite B]
    (q : H →* B) (hq : Function.Surjective q)
    (hs : IsSeparableSubgroup (q.ker.map H.subtype)) :
    ∀ᶠ i in l, ((P.π i).subgroupMap H).ker ≤ q.ker := by
  choose r hr using hq
  have ht (b : B) : ∀ᶠ i in l, b ≠ 1 →
      P.π i (r b) ∉ (q.ker.map H.subtype).map (P.π i) := by
    by_cases h : b = 1
    · simp [h]
    have hn : (r b).val ∉ q.ker.map H.subtype := by
      rintro ⟨y, hy, he⟩
      have he' : y = r b := Subtype.ext he
      change q y = 1 at hy
      rw [he', hr] at hy
      exact h hy
    exact (hc.separate_coset hs hn).mono fun _ hi _ => hi
  filter_upwards [eventually_all.mpr ht] with i hi
  intro g hg
  by_contra hn
  apply hi (q g) hn
  have hm : r (q g) * g⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul, hr, map_inv, mul_inv_cancel]
  have hg' : P.π i g = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
  refine ⟨_, ⟨_, hm, rfl⟩, ?_⟩
  change P.π i ((r (q g)).val * g.val⁻¹) = _
  rw [map_mul, map_inv, hg', inv_one, mul_one]

theorem FiniteQuotientFamily.EventuallyCofinal.abelian_order
    (hc : P.EventuallyCofinal l) (H : Subgroup G) {B : Type*} [CommGroup B] [Finite B]
    (q : H →* B) (hq : Function.Surjective q)
    (hs : IsSeparableSubgroup (q.ker.map H.subtype)) :
    ∀ᶠ i in l, Nat.card B ≤ Nat.card (Group.Abelianization (H.map (P.π i))) := by
  filter_upwards [hc.ker_le H q hq hs] with i hi
  let f := (P.π i).subgroupMap H
  let e := QuotientGroup.quotientKerEquivOfSurjective f ((P.π i).subgroupMap_surjective H)
  let a := (QuotientGroup.lift f.ker q hi).comp e.symm.toMonoidHom
  have ha : Function.Surjective a :=
    (QuotientGroup.lift_surjective_of_surjective f.ker q hq hi).comp e.symm.surjective
  have : Finite (Group.Abelianization (H.map (P.π i))) :=
    Finite.of_surjective _ (Group.Abelianization.surjective_of _)
  apply Nat.card_le_card_of_surjective (Group.Abelianization.lift a)
  intro b
  obtain ⟨x, rfl⟩ := ha b
  exact ⟨Group.Abelianization.of x, rfl⟩

theorem FiniteQuotientFamily.EventuallyCofinal.growing
    (hc : P.EventuallyCofinal l) (hl : LocallyIndicable G)
    (hs : ∀ K : Subgroup G, K.FG → IsSeparableSubgroup K) : P.Growing l := by
  intro H hn hg
  obtain ⟨χ, hχ⟩ := hl H hn hg
  have : Group.FG H := (Group.fg_iff_subgroup_fg _).mpr hg
  apply tendsto_atTop.2
  intro n
  let q := (Int.castRingHom (ZMod (n + 1))).toAddMonoidHom.toMultiplicative.comp χ
  have hq : Function.Surjective q := by
    intro b
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective b.toAdd
    obtain ⟨x, hx⟩ := hχ (Multiplicative.ofAdd z)
    refine ⟨x, ?_⟩
    unfold q
    rw [MonoidHom.comp_apply, hx]
    exact congrArg Multiplicative.ofAdd hz
  have hfg : (q.ker.map H.subtype).FG := by
    have : Group.FG q.ker := inferInstance
    unfold Subgroup.FG
    infer_instance
  filter_upwards [hc.abelian_order H q hq (hs _ hfg)] with i hi
  have he : Nat.card (Multiplicative (ZMod (n + 1))) = n + 1 := by
    change Nat.card (ZMod (n + 1)) = _
    rw [Nat.card_eq_fintype_card, ZMod.card]
  exact (Nat.le_succ n).trans (he.ge.trans hi)

end B0194
