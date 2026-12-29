module

public import B0182.Range.CharacterSeparation
public import B0182.Correspondence.Evaluation
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Connected.TotallyDisconnected

@[expose] public section

namespace B0182

open Finset

variable {A : Type*} [AddCommGroup A]

theorem exists_finite_addSubgroup_superset {p : ℕ} [NeZero p] (hp : ∀ a : A, p • a = 0)
    (s : Finset A) : ∃ H : AddSubgroup A, Finite H ∧ (↑s : Set A) ⊆ H := by
  classical
  let L : (s → ZMod p) →+ A :=
    { toFun := fun v => ∑ i : s, zmodSMulHom hp i.val (v i)
      map_zero' := by simp
      map_add' := by intros; simp [sum_add_distrib] }
  refine ⟨L.range, ?_, ?_⟩
  · exact Set.finite_range L
  · intro a ha
    let j : s := ⟨a, ha⟩
    refine ⟨fun i => if i = j then 1 else 0, ?_⟩
    change (∑ i : s, zmodSMulHom hp i.val (if i = j then 1 else 0)) = a
    rw [sum_eq_single j]
    · rw [ite_eq_left rfl, ← Int.cast_one (R := ZMod p), zmodSMulHom, ZMod.lift_coe]
      simp [j]
    · intro i _ hi
      rw [ite_eq_right hi, map_zero]
    · simp

theorem exists_finset_of_mem_addSubgroup_closure {U : Set A} {a : A}
    (ha : a ∈ AddSubgroup.closure U) :
    ∃ t : Finset A, (↑t : Set A) ⊆ U ∧ a ∈ AddSubgroup.closure (↑t : Set A) := by
  classical
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    exact ⟨{x}, by simpa, AddSubgroup.subset_closure (by simp)⟩
  | zero => exact ⟨∅, by simp, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hx⟩ := hx
    obtain ⟨t, ht, hy⟩ := hy
    refine ⟨s ∪ t, ?_, ?_⟩
    · rw [coe_union]
      exact Set.union_subset hs ht
    · rw [coe_union]
      exact add_mem (AddSubgroup.closure_mono Set.subset_union_left hx)
        (AddSubgroup.closure_mono Set.subset_union_right hy)
  | neg x _ hx =>
    obtain ⟨t, ht, hx⟩ := hx
    exact ⟨t, ht, neg_mem hx⟩

theorem addChar_eq_one_of_mem_closure {H : AddSubgroup A} (ψ : AddChar H ℂ)
    {U : Set A} (hU : U ⊆ H) (hψ : ∀ x : H, (x : A) ∈ U → ψ x = 1)
    {a : A} (ha : a ∈ AddSubgroup.closure U) (haH : a ∈ H) : ψ ⟨a, haH⟩ = 1 := by
  let K : AddSubgroup H :=
    { carrier := {x | ψ x = 1}
      zero_mem' := ψ.map_zero_eq_one
      add_mem' := fun {x y} hx hy => by
        change ψ x = 1 at hx
        change ψ y = 1 at hy
        rw [Set.mem_ofPred_eq, AddChar.map_add_eq_mul, hx, hy, one_mul]
      neg_mem' := fun {x} hx => by
        change ψ x = 1 at hx
        rw [Set.mem_ofPred_eq, AddChar.map_neg_eq_inv, hx, inv_one] }
  have h : AddSubgroup.closure U ≤ K.map H.subtype := (AddSubgroup.closure_le _).2
    fun u hu => ⟨⟨u, hU hu⟩, hψ _ hu, rfl⟩
  obtain ⟨x, hx, e⟩ := h ha
  exact (show x = ⟨a, haH⟩ from Subtype.ext e) ▸ (show ψ x = 1 from hx)

variable [TopologicalSpace A] [CompactSpace A] [IsTopologicalAddGroup A] [T2Space A]

theorem exists_open_addSubgroup_notMem {p : ℕ} [NeZero p] (hp : ∀ a : A, p • a = 0)
    {a : A} (ha : a ≠ 0) : ∃ K : AddSubgroup A, IsOpen (K : Set A) ∧ a ∉ K := by
  classical
  obtain ⟨g, hg, s, b, hb, hs⟩ := exists_isotypicProjection_ne_one ha
  obtain ⟨U, ho, hz, hu⟩ := exists_open_isotypicProjection_eq_one hp hg hb
  refine ⟨AddSubgroup.closure U, AddSubgroup.isOpen_of_mem_nhds _ (g := 0)
    (Filter.mem_of_superset (ho.mem_nhds hz) AddSubgroup.subset_closure), fun h => ?_⟩
  obtain ⟨t, ht, hat⟩ := exists_finset_of_mem_addSubgroup_closure h
  obtain ⟨H, hH, hst⟩ := exists_finite_addSubgroup_superset hp (s ∪ t)
  let : Fintype H := Fintype.ofFinite H
  rw [coe_union, Set.union_subset_iff] at hst
  have haH : a ∈ H := (AddSubgroup.closure_le H).2 hst.2 hat
  obtain ⟨ψ, x, hn, hx⟩ := hs H hst.1 haH
  exact hn (addChar_eq_one_of_mem_closure ψ hst.2 (fun u h => hu H ψ x hx u (ht h)) hat haH)

theorem totallyDisconnectedSpace_of_nsmul_eq_zero {p : ℕ} [NeZero p]
    (hp : ∀ a : A, p • a = 0) : TotallyDisconnectedSpace A := by
  suffices TotallySeparatedSpace A from inferInstance
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro x y hxy
  obtain ⟨K, ho, hn⟩ := exists_open_addSubgroup_notMem hp (sub_ne_zero.mpr hxy.symm)
  have hc : IsClopen (K : Set A) := ⟨K.isClosed_of_isOpen ho, ho⟩
  exact ⟨(· - x) ⁻¹' (K : Set A), hc.preimage (continuous_id.sub continuous_const),
    show x - x ∈ K by rw [sub_self]; exact zero_mem _, hn⟩

end B0182
