module

public import B0079.Schedule.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

@[expose] public section

namespace B0079

noncomputable section

universe u v

attribute [instance] ScheduledCode.fintype

variable {N : GraphNetwork}

theorem single_mem_knowledge {F : Type u} [Field F] {h : ℕ} {ι : Type} (receiver : ι → N.V)
    (time : ι → ℕ) (coeff : ι → N.S × Fin h → F) {v : N.V} {n : ℕ} (p : N.S × Fin h)
    (hp : N.source p.1 = v) : Pi.single p 1 ∈ knowledge F N receiver time coeff v n :=
  Submodule.subset_span (Or.inl ⟨p, hp, rfl⟩)

theorem coeff_mem_knowledge {F : Type u} [Field F] {h : ℕ} {ι : Type} (receiver : ι → N.V)
    (time : ι → ℕ) (coeff : ι → N.S × Fin h → F) {v : N.V} {n : ℕ} (t : ι)
    (hv : receiver t = v) (hn : time t < n) : coeff t ∈ knowledge F N receiver time coeff v n :=
  Submodule.subset_span (Or.inr ⟨t, hv, hn, rfl⟩)

theorem map_mem_knowledge {k : Type u} {F : Type v} [Field k] [Field F] (σ : k →+* F) {h : ℕ}
    {ι : Type} (receiver : ι → N.V) (time : ι → ℕ) (coeff : ι → N.S × Fin h → k) {w : N.V}
    {n : ℕ} {f : N.S × Fin h → k} (hf : f ∈ knowledge k N receiver time coeff w n) :
    (fun p => σ (f p)) ∈ knowledge F N receiver time (fun t p => σ (coeff t p)) w n := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨p, hp, rfl⟩ | ⟨t, ht, hn, rfl⟩
    · have : (fun q => σ ((Pi.single p (1 : k) : N.S × Fin h → k) q)) = Pi.single p 1 := by
        ext q
        by_cases hq : q = p
        · subst hq; simp
        · simp [hq]
      rw [this]
      exact single_mem_knowledge _ _ _ p hp
    · exact coeff_mem_knowledge receiver time (fun t p => σ (coeff t p)) t ht hn
  | zero =>
    have h0 : (fun p => σ ((0 : N.S × Fin h → k) p)) = 0 := by
      ext q
      simp
    rw [h0]
    exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    convert Submodule.add_mem _ hf hg using 1
    ext q
    simp
  | smul a f _ hf =>
    convert Submodule.smul_mem _ (σ a) hf using 1
    ext q
    simp

def ScheduledCode.map {k : Type u} {F : Type v} [Field k] [Field F] (σ : k →+* F)
    {b h : ℕ} (C : ScheduledCode k N b h) : ScheduledCode F N b h where
  ι := C.ι
  fintype := C.fintype
  sender := C.sender
  receiver := C.receiver
  time := C.time
  coeff t p := σ (C.coeff t p)
  adj := C.adj
  causal t := map_mem_knowledge σ _ _ _ (C.causal t)
  decodes i j := by
    obtain ⟨n, hn⟩ := C.decodes i j
    refine ⟨n, ?_⟩
    have := map_mem_knowledge σ _ _ _ hn
    convert this using 1
    ext q
    by_cases hq : q = (i, j)
    · subst hq; simp
    · simp [hq]
  usage := C.usage

section Restrict

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {d : ℕ}

def splitCoeff (β : Module.Basis (Fin d) k K) {S : Type} {h : ℕ} (r : Fin d)
    (f : S × Fin h → K) : S × Fin (h * d) → k :=
  fun p => β.repr (f (p.1, (finProdFinEquiv.symm p.2).1) * β (finProdFinEquiv.symm p.2).2) r

theorem splitCoeff_add (β : Module.Basis (Fin d) k K) {S : Type} {h : ℕ} (r : Fin d)
    (f g : S × Fin h → K) : splitCoeff β r (f + g) = splitCoeff β r f + splitCoeff β r g := by
  ext p
  simp [splitCoeff, add_mul]

theorem splitCoeff_zero (β : Module.Basis (Fin d) k K) {S : Type} {h : ℕ} (r : Fin d) :
    splitCoeff β r (0 : S × Fin h → K) = 0 := by
  ext p
  simp [splitCoeff]

theorem repr_mul_apply (β : Module.Basis (Fin d) k K) (a x : K) (r : Fin d) :
    β.repr (a * x) r = ∑ r', β.repr x r' * β.repr (a * β r') r := by
  have key : β.coord r (a * x) = ∑ r', β.repr x r' * β.coord r (a * β r') := by
    conv_lhs => rw [← β.sum_repr x]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
  simpa [Module.Basis.coord_apply] using key

theorem splitCoeff_smul (β : Module.Basis (Fin d) k K) {S : Type} {h : ℕ} (r : Fin d) (a : K)
    (f : S × Fin h → K) :
    splitCoeff β r (a • f) = ∑ r', β.repr (a * β r') r • splitCoeff β r' f := by
  ext p
  simp only [splitCoeff, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_assoc]
  rw [repr_mul_apply]
  exact Finset.sum_congr rfl fun r' _ => mul_comm _ _

theorem splitCoeff_single (β : Module.Basis (Fin d) k K) {S : Type} [DecidableEq S] {h : ℕ}
    (i : S) (j : Fin h) (r : Fin d) :
    splitCoeff β r (Pi.single (i, j) 1) = Pi.single (i, finProdFinEquiv (j, r)) 1 := by
  ext ⟨i', j'⟩
  obtain ⟨⟨j'', r'⟩, rfl⟩ := finProdFinEquiv.surjective j'
  simp only [splitCoeff, Equiv.symm_apply_apply]
  by_cases hi : i' = i
  · subst hi
    by_cases hj : j'' = j
    · subst hj
      by_cases hr : r' = r
      · subst hr; simp
      · have : (i', finProdFinEquiv (j'', r')) ≠ (i', finProdFinEquiv (j'', r)) := by
          intro he
          exact hr (by simpa using he)
        rw [Pi.single_eq_of_ne this]
        simp [Ne.symm hr]
    · have h1 : (i', j'') ≠ (i', j) := by simpa using hj
      have h2 : (i', finProdFinEquiv (j'', r')) ≠ (i', finProdFinEquiv (j, r)) := by
        intro he
        have he' : j'' = j ∧ r' = r := by simpa using he
        exact hj he'.1
      rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
      simp
  · have h1 : (i', j'') ≠ (i, j) := by simp [hi]
    have h2 : (i', finProdFinEquiv (j'', r')) ≠ (i, finProdFinEquiv (j, r)) := by simp [hi]
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
    simp

theorem split_mem_knowledge (β : Module.Basis (Fin d) k K) {h : ℕ} {ι : Type}
    (receiver : ι → N.V) (time : ι → ℕ) (coeff : ι → N.S × Fin h → K) {w : N.V} {n : ℕ}
    {f : N.S × Fin h → K} (hf : f ∈ knowledge K N receiver time coeff w n) (r : Fin d) :
    splitCoeff β r f ∈ knowledge k N (fun t : ι × Fin d => receiver t.1)
      (fun t => time t.1) (fun t => splitCoeff β t.2 (coeff t.1)) w n := by
  induction hf using Submodule.span_induction generalizing r with
  | mem f hf =>
    rcases hf with ⟨p, hp, rfl⟩ | ⟨t, ht, hn, rfl⟩
    · rw [splitCoeff_single]
      exact single_mem_knowledge _ _ _ _ hp
    · exact coeff_mem_knowledge _ _ (fun t : ι × Fin d => splitCoeff β t.2 (coeff t.1))
        (t, r) ht hn
  | zero => rw [splitCoeff_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [splitCoeff_add]; exact Submodule.add_mem _ (hf r) (hg r)
  | smul a f _ hf =>
    rw [splitCoeff_smul]
    exact Submodule.sum_mem _ fun r' _ => Submodule.smul_mem _ _ (hf r')

def ScheduledCode.restrictScalars (β : Module.Basis (Fin d) k K) {b h : ℕ}
    (C : ScheduledCode K N b h) : ScheduledCode k N (b * d) (h * d) where
  ι := C.ι × Fin d
  sender t := C.sender t.1
  receiver t := C.receiver t.1
  time t := C.time t.1
  coeff t := splitCoeff β t.2 (C.coeff t.1)
  adj t := C.adj t.1
  causal t := split_mem_knowledge β _ _ _ (C.causal t.1) t.2
  decodes i j' := by
    obtain ⟨⟨j, r⟩, rfl⟩ := finProdFinEquiv.surjective j'
    obtain ⟨n, hn⟩ := C.decodes i j
    refine ⟨n, ?_⟩
    rw [← splitCoeff_single β i j r]
    exact split_mem_knowledge β _ _ _ hn r
  usage u v := by
    rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
      (p := fun t => s(C.sender t, C.receiver t) = s(u, v))), Fintype.card_prod,
      Fintype.card_fin]
    exact Nat.mul_le_mul_right d (C.usage u v)

end Restrict

end

end B0079
