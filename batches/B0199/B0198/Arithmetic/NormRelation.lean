module

public import B0198.Arithmetic.HilbertPairing

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] (a : Kˣ) (S : Finset (PrimeIdeal K))

def normRelation (a : Kˣ) (S : Finset (PrimeIdeal K)) (V : Finset (Place K)) : Prop :=
  V ⊆ nonsplitPlaces a S ∧ V.Nonempty ∧
    ∀ b : Kˣ, isSUnit S b → ∑ v ∈ V, hilbertSymbol a b v = 0

theorem hilbertSymbol_prod {ι : Type*} (I : Finset ι) (f : ι → Kˣ) (v : Place K) :
    hilbertSymbol a (∏ i ∈ I, f i) v = ∑ i ∈ I, hilbertSymbol a (f i) v := by
  induction I using Finset.induction_on with
  | empty => simpa using (hilbertSymbol_eq_zero a 1 v).mpr (localNorm_one a v)
  | @insert i t hi ih =>
    rw [prod_insert hi, hilbertSymbol_mul, ih, sum_insert hi]

theorem hilbertSymbol_single (p : Place K) :
    ∃ b : Kˣ, ∀ v ∈ nonsplitPlaces a S, hilbertSymbol a b v = if v = p then 1 else 0 := by
  obtain ⟨b, hb⟩ := hilbertSymbol_surjective a S (fun v => if v.val = p then 1 else 0)
  exact ⟨b, fun v hv => congrFun hb ⟨v, hv⟩⟩

theorem hilbertSymbol_subset {V : Finset (Place K)} (hV : V ⊆ nonsplitPlaces a S)
    (b : Kˣ) (p : Place K)
    (hb : ∀ v ∈ nonsplitPlaces a S, hilbertSymbol a b v = if v = p then 1 else 0) :
    ∑ v ∈ V, hilbertSymbol a b v = if p ∈ V then 1 else 0 := by
  rw [sum_congr rfl (fun v hv => hb v (hV hv)), sum_ite_eq']

theorem localNormSubgroup_mem (b : Kˣ) :
    b ∈ localNormSubgroup a (allPlaces S) ↔
      ∀ v ∈ nonsplitPlaces a S, hilbertSymbol a b v = 0 := by
  refine ⟨fun h v hv => (hilbertSymbol_eq_zero _ _ _).mpr (h v (mem_filter.mp hv).1),
    fun h v hv => ?_⟩
  apply (hilbertSymbol_eq_zero _ _ _).mp
  by_cases hn : nonsplit a v
  · exact h v (mem_filter.mpr ⟨hv, hn⟩)
  · exact hilbertSymbol_split _ _ _ hn

noncomputable def normUnitSubgroup (a : Kˣ) (S : Finset (PrimeIdeal K)) : Subgroup Kˣ :=
  localNormSubgroup a (allPlaces S) ⊔ sUnits S

theorem normRelation_sum {V : Finset (Place K)} (h : normRelation a S V)
    (hi : (normUnitSubgroup a S).index = 2) (x : Kˣ) :
    ∑ v ∈ V, hilbertSymbol a x v = if x ∈ normUnitSubgroup a S then 0 else 1 := by
  have he (y : Kˣ) (hy : y ∈ normUnitSubgroup a S) :
      ∑ v ∈ V, hilbertSymbol a y v = 0 := by
    obtain ⟨z, hz, t, ht, rfl⟩ := Subgroup.mem_sup.mp hy
    simp only [hilbertSymbol_mul, sum_add_distrib, h.2.2 t ((mem_sUnits S t).mp ht), add_zero]
    exact sum_eq_zero fun v hv => (localNormSubgroup_mem a S z).mp hz v (h.1 hv)
  split
  · exact he x ‹_›
  rename_i hx
  obtain ⟨p, hp⟩ := h.2.1
  obtain ⟨b, hb⟩ := hilbertSymbol_single a S p
  have e := hilbertSymbol_subset a S h.1 b p hb
  rw [ite_eq_left hp] at e
  have hn : b ∉ normUnitSubgroup a S := fun h => one_ne_zero (e.symm.trans (he b h))
  have hm := he (x * b) ((Subgroup.mul_mem_iff_of_index_two hi).mpr (iff_of_false hx hn))
  simp only [hilbertSymbol_mul, sum_add_distrib, e] at hm
  exact add_right_cancel (hm.trans (show (0 : ZMod 2) = 1 + 1 by decide))

theorem normRelation_unique {V W : Finset (Place K)} (hv : normRelation a S V)
    (hw : normRelation a S W) (hi : (normUnitSubgroup a S).index = 2) : V = W := by
  ext p
  obtain ⟨b, hb⟩ := hilbertSymbol_single a S p
  have he := (normRelation_sum a S hv hi b).trans (normRelation_sum a S hw hi b).symm
  rw [hilbertSymbol_subset a S hv.1 b p hb, hilbertSymbol_subset a S hw.1 b p hb] at he
  split_ifs at he <;> simp_all

end B0198.Arithmetic
