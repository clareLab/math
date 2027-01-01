module

public import B0205.Permutation.Statements
public import Mathlib.GroupTheory.Schreier
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Order.OrderClosed

@[expose] public noncomputable section

namespace B0205

open B0194 Filter Topology
open scoped Classical

universe u

theorem exists_normal_inf_le {G : Type*} [Group G]
    (hs : ∀ K : Subgroup G, K.FG → IsSeparableSubgroup K) {H : Subgroup G} (hg : H.FG)
    {K : Subgroup H} [K.FiniteIndex] :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ h : H, (h : G) ∈ N → h ∈ K := by
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hg
  have : Group.FG K := Subgroup.fg_of_index_ne_zero K
  have := Fintype.ofFinite (H ⧸ K)
  let K' : Subgroup G := K.map H.subtype
  have hK' : K'.FG := by
    have : Group.FG K' := Group.fg_of_surjective
      (f := (K.equivMapOfInjective H.subtype H.subtype_injective).toMonoidHom)
      (K.equivMapOfInjective H.subtype H.subtype_injective).surjective
    exact (Group.fg_iff_subgroup_fg K').mp inferInstance
  have hmem (h : H) : (h : G) ∈ K' ↔ h ∈ K := by
    constructor
    · rintro ⟨k, hk, he⟩
      rwa [← H.subtype_injective he]
    · intro hk
      exact ⟨h, hk, rfl⟩
  have hsep (g : G) (hgK : g ∉ K') : ∃ L : Subgroup G, K' ≤ L ∧ L.FiniteIndex ∧ g ∉ L := by
    have he := hs K' hK'
    unfold IsSeparableSubgroup at he
    rw [he] at hgK
    simp only [Subgroup.mem_iInf, not_forall] at hgK
    obtain ⟨L, ⟨h1, h2⟩, h3⟩ := hgK
    exact ⟨L, h1, h2, h3⟩
  have hq (q : H ⧸ K) : ∃ L : Subgroup G, K' ≤ L ∧ L.FiniteIndex ∧
      (q.out ∉ K → ((q.out : H) : G) ∉ L) := by
    by_cases hk : q.out ∈ K
    · exact ⟨⊤, le_top, inferInstance, fun h => absurd hk h⟩
    · obtain ⟨L, h1, h2, h3⟩ := hsep _ (fun h => hk ((hmem _).mp h))
      exact ⟨L, h1, h2, fun _ => h3⟩
  choose L hL1 hL2 hL3 using hq
  let M : Subgroup G := ⨅ q, L q
  have : M.FiniteIndex := Subgroup.finiteIndex_iInf hL2
  have hKM : K' ≤ M := le_iInf hL1
  refine ⟨M.normalCore, inferInstance, inferInstance, fun h hh => ?_⟩
  have hM : (h : G) ∈ M := M.normalCore_le hh
  by_contra hK
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K h
  have hq : (QuotientGroup.mk h : H ⧸ K).out ∉ K := by
    rw [hk]
    intro hc
    exact hK (by simpa using K.mul_mem hc (K.inv_mem k.2))
  apply hL3 _ hq
  rw [hk]
  have hkM : ((k : H) : G) ∈ M := hKM ((hmem k).mpr k.2)
  exact Subgroup.mem_iInf.mp (M.mul_mem hM hkM) _

theorem cofinal_stabilizer_growth : Statements.CofinalStabilizerGrowth.{u} := by
  intro G I _ l X _ _ hli hs hN H hn hg a
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact Eventually.of_forall fun i => ⟨⊤, ∅, le_top, Nat.zero_le _, by simp, by simp, by simp⟩
  obtain ⟨χ, hχ⟩ := hli H hn hg
  have : NeZero a := ⟨ha.ne'⟩
  let f : H →* Multiplicative (ZMod a) :=
    (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod a))).comp χ
  have hf : Function.Surjective f := fun z => by
    obtain ⟨n, hn'⟩ := ZMod.intCast_surjective (Multiplicative.toAdd z)
    obtain ⟨h, hh⟩ := hχ (Multiplicative.ofAdd n)
    exact ⟨h, by simp [f, hh, hn']⟩
  let K : Subgroup H := f.ker
  have hidx : K.index = a := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective f hf, Subgroup.card_top]
    exact Nat.card_zmod a
  have : K.FiniteIndex := ⟨by omega⟩
  have hcK : commutator H ≤ K := Group.Abelianization.commutator_le_ker f
  obtain ⟨N, hNn, hNf, hNK⟩ := exists_normal_inf_le hs hg (K := K)
  have hlt : (1 : ℝ) - 1 / a < 1 := by
    have : (0 : ℝ) < 1 / a := by positivity
    linarith
  filter_upwards [(hN N hNn hNf).eventually_const_lt hlt] with i hi
  refine ⟨K, Finset.univ.filter fun x : X i => MulAction.stabilizer G x ≤ N, hcK, hidx.ge,
    ?_, ?_, ?_⟩
  · intro h y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    intro x hx
    have hx' : (h : G)⁻¹ * x * h ∈ MulAction.stabilizer G y := by
      rw [MulAction.mem_stabilizer_iff] at hx ⊢
      rw [mul_smul, mul_smul, hx, inv_smul_smul]
    have hc := hNn.conj_mem _ (hy hx') h
    simpa [mul_assoc] using hc
  · intro y hy h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact hNK h (hy (MulAction.mem_stabilizer_iff.mpr hh))
  · set c := Fintype.card (X i)
    set y := (Finset.univ.filter fun x : X i => MulAction.stabilizer G x ≤ N).card
    have hyc : y ≤ c := Finset.card_le_univ _
    rcases Nat.eq_zero_or_pos c with hc | hc
    · simp [hc]
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    rw [lt_div_iff₀ hc'] at hi
    have key : (a : ℝ) * ((c : ℝ) - y) < c := by
      have h1 : (1 - 1 / (a : ℝ)) * c = c - c / a := by ring
      have h2 : (c : ℝ) - y < c / a := by linarith
      rw [lt_div_iff₀ ha'] at h2
      linarith
    have : ((c - y : ℕ) : ℝ) = (c : ℝ) - y := by push_cast [hyc]; ring
    have h3 : ((a * (c - y) : ℕ) : ℝ) < c := by push_cast [hyc]; linarith
    exact_mod_cast h3.le

theorem coset_stabilizer_growth : Statements.CosetStabilizerGrowth.{u} := by
  intro G I _ l V _ hli hs hV
  refine @cofinal_stabilizer_growth G I _ l (fun i => G ⧸ V i) (fun _ => inferInstance)
    (fun i => (V i).fintypeQuotientOfFiniteIndex) hli hs fun N hN hfi => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hV N hN hfi] with i hi
  let := (V i).fintypeQuotientOfFiniteIndex
  have hall : (Finset.univ.filter fun x : G ⧸ V i => MulAction.stabilizer G x ≤ N) =
      Finset.univ := by
    refine Finset.filter_true_of_mem fun x _ => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    intro h hh
    rw [MulAction.mem_stabilizer_iff] at hh
    have hm : g⁻¹ * (h * g) ∈ V i := by
      have := QuotientGroup.eq.mp hh.symm
      simpa [mul_assoc] using this
    have hc := hN.conj_mem _ (hi hm) g
    simpa [mul_assoc] using hc
  rw [hall, Finset.card_univ]
  have hc : (0 : ℝ) < Fintype.card (G ⧸ V i) := by exact_mod_cast Fintype.card_pos
  exact (div_self hc.ne').symm

end B0205
