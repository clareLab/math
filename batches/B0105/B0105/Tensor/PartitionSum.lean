module

public import B0105.Statements.Main
public import B0105.Tensor.Form

@[expose] public section

namespace B0105

open B0055 B0055.Statements

open Finset Module

section

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
  {α : Type*} [DecidableEq α] [Fintype α]

def IsPartitionSum (m : ℕ) (f : (α → V) → F) : Prop :=
  ∃ (A : Fin m → Finset α) (a b : Fin m → (α → V) → F), (∀ j, (A j).Nonempty ∧
    (A j)ᶜ.Nonempty ∧ a j ∈ forms (A j) ∧ b j ∈ forms (A j)ᶜ) ∧ f = ∑ j, a j * b j

theorem isPartitionSum_zero : IsPartitionSum 0 (0 : (α → V) → F) :=
  ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

theorem IsPartitionSum.add {m m' : ℕ} {f g : (α → V) → F} (hf : IsPartitionSum m f)
    (hg : IsPartitionSum m' g) : IsPartitionSum (m + m') (f + g) := by
  obtain ⟨A, a, b, h, rfl⟩ := hf
  obtain ⟨A', a', b', h', rfl⟩ := hg
  refine ⟨Fin.append A A', Fin.append a a', Fin.append b b', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [Fin.append_left] using h i
    · simpa only [Fin.append_right] using h' i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

theorem isPartitionSum_mul {A : Finset α} (hA : A.Nonempty) (hA' : Aᶜ.Nonempty)
    {a b : (α → V) → F} (ha : a ∈ forms A) (hb : b ∈ forms Aᶜ) :
    IsPartitionSum 1 (a * b) :=
  ⟨fun _ => A, fun _ => a, fun _ => b, fun _ => ⟨hA, hA', ha, hb⟩, by simp⟩

theorem isPartitionSum_zero_of {A : Finset α} (hA : A.Nonempty) (hA' : Aᶜ.Nonempty) (m : ℕ) :
    IsPartitionSum m (0 : (α → V) → F) :=
  ⟨fun _ => A, fun _ => 0, fun _ => 0, fun _ => ⟨hA, hA', Submodule.zero_mem _,
    Submodule.zero_mem _⟩, by simp⟩

theorem IsPartitionSum.mono {A : Finset α} (hA : A.Nonempty) (hA' : Aᶜ.Nonempty) {m m' : ℕ}
    {f : (α → V) → F} (hf : IsPartitionSum m f) (hm : m ≤ m') : IsPartitionSum m' f := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa using hf.add (isPartitionSum_zero_of (F := F) (V := V) hA hA' t)

theorem isPartitionSum_sum {ι : Type*} (s : Finset ι) {m : ℕ} (f : ι → (α → V) → F)
    (h : ∀ i ∈ s, IsPartitionSum m (f i)) : IsPartitionSum (s.card * m) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPartitionSum_zero
  | insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, add_mul, one_mul, add_comm (s.card * m)]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))


end

theorem partitionRankLE_of_isPartitionSum {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d C : ℕ} {T : (Fin d → V) → K} (h : IsPartitionSum (F := K) C T) : PartitionRankLE T C := by
  obtain ⟨A, a, b, hab, hT⟩ := h
  refine ⟨A, fun j => multilinearMapOfMemForms (hab j).2.2.1,
    fun j => multilinearMapOfMemForms (hab j).2.2.2,
    fun j => ⟨(hab j).1, (hab j).2.1⟩, fun u => ?_⟩
  rw [hT, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [Pi.mul_apply, multilinearMapOfMemForms_apply, multilinearMapOfMemForms_apply]

end B0105
