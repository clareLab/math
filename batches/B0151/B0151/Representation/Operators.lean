module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel

@[expose] public section

namespace B0151

abbrev RepresentationIndex (K : ℕ) :=
  (Fin K → Fin 3) × ℕ × (Fin K → ℕ) × Finset (Fin (K + 1))

abbrev RepresentationSpace (K : ℕ) := RepresentationIndex K →₀ ZMod 2

abbrev CoefficientTable := Fin 3 → Fin 3 → Fin 2 → ZMod 2

namespace RepresentationSpace

variable {K : ℕ}

def shiftAt (n : Fin K) (j : Fin 3) (s : ℕ) (x : RepresentationIndex K) : RepresentationIndex K :=
  (Function.update x.1 n j, x.2.1, Function.update x.2.2.1 n (x.2.2.1 n + s), x.2.2.2)

def flagAt (f : Fin (K + 1)) (x : RepresentationIndex K) : RepresentationIndex K :=
  (x.1, x.2.1, x.2.2.1, insert f x.2.2.2)

theorem shiftAt_flags (n : Fin K) (j : Fin 3) (s : ℕ) (x : RepresentationIndex K) :
    (shiftAt n j s x).2.2.2 = x.2.2.2 := rfl

theorem shiftAt_coord (n : Fin K) (j : Fin 3) (s : ℕ) (x : RepresentationIndex K) :
    (shiftAt n j s x).1 n = j := Function.update_self _ _ _

theorem shiftAt_coord_ne {n m : Fin K} (h : m ≠ n) (j : Fin 3) (s : ℕ)
    (x : RepresentationIndex K) : (shiftAt n j s x).1 m = x.1 m := Function.update_of_ne h _ _

theorem shiftAt_shiftAt (n : Fin K) (j j' : Fin 3) (s s' : ℕ) (x : RepresentationIndex K) :
    shiftAt n j s (shiftAt n j' s' x) = shiftAt n j (s' + s) x := by
  simp only [shiftAt, Function.update_idem, Function.update_self, add_assoc]

theorem shiftAt_zero (n : Fin K) (x : RepresentationIndex K) : shiftAt n (x.1 n) 0 x = x := by
  simp only [shiftAt, Function.update_eq_self, add_zero]

theorem shiftAt_comm {n m : Fin K} (h : n ≠ m) (j j' : Fin 3) (s s' : ℕ)
    (x : RepresentationIndex K) :
    shiftAt n j s (shiftAt m j' s' x) = shiftAt m j' s' (shiftAt n j s x) := by
  have e1 : (Function.update x.2.2.1 m (x.2.2.1 m + s')) n = x.2.2.1 n :=
    Function.update_of_ne h _ _
  have e2 : (Function.update x.2.2.1 n (x.2.2.1 n + s)) m = x.2.2.1 m :=
    Function.update_of_ne h.symm _ _
  simp only [shiftAt, e1, e2, Function.update_comm h.symm]

theorem flagAt_fst (f : Fin (K + 1)) (x : RepresentationIndex K) : (flagAt f x).1 = x.1 := rfl

theorem flagAt_shiftAt (f : Fin (K + 1)) (n : Fin K) (j : Fin 3) (s : ℕ)
    (x : RepresentationIndex K) : flagAt f (shiftAt n j s x) = shiftAt n j s (flagAt f x) := rfl

theorem flagAt_comm (f f' : Fin (K + 1)) (x : RepresentationIndex K) :
    flagAt f (flagAt f' x) = flagAt f' (flagAt f x) := by
  simp only [flagAt, Finset.insert_comm]

theorem add_self (v : RepresentationSpace K) : v + v = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]

theorem linearMap_ext {φ ψ : RepresentationSpace K →ₗ[ZMod 2] RepresentationSpace K}
    (h : ∀ x, φ (Finsupp.single x 1) = ψ (Finsupp.single x 1)) : φ = ψ :=
  Finsupp.lhom_ext fun x r => by rw [← Finsupp.smul_single_one, map_smul, map_smul, h]

noncomputable def coordinateImage (n : Fin K) (k : CoefficientTable) (f : Fin (K + 1))
    (x : RepresentationIndex K) : RepresentationSpace K :=
  if f ∈ x.2.2.2 then Finsupp.single x 1
  else ∑ j : Fin 3, ∑ s : Fin 2, k (x.1 n) j s • Finsupp.single (shiftAt n j s x) 1

noncomputable def coordinateMap (n : Fin K) (k : CoefficientTable) (f : Fin (K + 1)) :
    RepresentationSpace K →ₗ[ZMod 2] RepresentationSpace K :=
  Finsupp.linearCombination (ZMod 2) (coordinateImage n k f)

noncomputable def flagImage (f : Fin (K + 1)) (x : RepresentationIndex K) :
    RepresentationSpace K :=
  if f ∈ x.2.2.2 then Finsupp.single x 1 else Finsupp.single x 1 + Finsupp.single (flagAt f x) 1

noncomputable def flagMap (f : Fin (K + 1)) :
    RepresentationSpace K →ₗ[ZMod 2] RepresentationSpace K :=
  Finsupp.linearCombination (ZMod 2) (flagImage f)

def compose (k k' : CoefficientTable) (a j u : Fin 3) : ZMod 2 :=
  ∑ j' : Fin 3, ∑ s' : Fin 2, ∑ s : Fin 2,
    if (s' : ℕ) + s = u then k' a j' s' * k j' j s else 0

def identityTable (a j u : Fin 3) : ZMod 2 := if j = a ∧ u = 0 then 1 else 0

variable {n m : Fin K} {k k' : CoefficientTable} {f f' : Fin (K + 1)}

theorem coordinateMap_single (x : RepresentationIndex K) (r : ZMod 2) :
    coordinateMap n k f (Finsupp.single x r) = r • coordinateImage n k f x :=
  Finsupp.linearCombination_single _ _ _

theorem flagMap_single (x : RepresentationIndex K) (r : ZMod 2) :
    flagMap f (Finsupp.single x r) = r • flagImage f x :=
  Finsupp.linearCombination_single _ _ _

theorem coordinateImage_of_mem {x : RepresentationIndex K} (h : f ∈ x.2.2.2) :
    coordinateImage n k f x = Finsupp.single x 1 := ite_eq_left h

theorem coordinateImage_of_notMem {x : RepresentationIndex K} (h : f ∉ x.2.2.2) :
    coordinateImage n k f x =
      ∑ j : Fin 3, ∑ s : Fin 2, k (x.1 n) j s • Finsupp.single (shiftAt n j s x) 1 := ite_eq_right h

theorem flagImage_of_mem {x : RepresentationIndex K} (h : f ∈ x.2.2.2) :
    flagImage f x = Finsupp.single x 1 := ite_eq_left h

theorem flagImage_of_notMem {x : RepresentationIndex K} (h : f ∉ x.2.2.2) :
    flagImage f x = Finsupp.single x 1 + Finsupp.single (flagAt f x) 1 := ite_eq_right h

theorem coordinateMap_single_of_mem {x : RepresentationIndex K} (h : f ∈ x.2.2.2) :
    coordinateMap n k f (Finsupp.single x 1) = Finsupp.single x 1 := by
  rw [coordinateMap_single, one_smul, coordinateImage_of_mem h]

theorem flagMap_single_of_mem {x : RepresentationIndex K} (h : f ∈ x.2.2.2) :
    flagMap f (Finsupp.single x 1) = Finsupp.single x 1 := by
  rw [flagMap_single, one_smul, flagImage_of_mem h]

theorem coordinateMap_coordinateImage_of_mem {x : RepresentationIndex K} (h : f ∈ x.2.2.2) :
    coordinateMap n k f (coordinateImage m k' f' x) = coordinateImage m k' f' x := by
  by_cases h' : f' ∈ x.2.2.2
  · rw [coordinateImage_of_mem h', coordinateMap_single_of_mem h]
  · rw [coordinateImage_of_notMem h']
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by
      rw [coordinateMap_single_of_mem (x := shiftAt m j s x) h]

theorem flagMap_coordinateImage_of_mem {x : RepresentationIndex K} (h : f ∈ x.2.2.2) :
    flagMap f (coordinateImage m k' f' x) = coordinateImage m k' f' x := by
  by_cases h' : f' ∈ x.2.2.2
  · rw [coordinateImage_of_mem h', flagMap_single_of_mem h]
  · rw [coordinateImage_of_notMem h']
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by
      rw [flagMap_single_of_mem (x := shiftAt m j s x) h]

theorem single_shiftAt_add (n : Fin K) (j : Fin 3) (x : RepresentationIndex K) (s' s : Fin 2) :
    Finsupp.single (shiftAt n j ((s' : ℕ) + s) x) (1 : ZMod 2) =
      ∑ u : Fin 3, if (s' : ℕ) + s = u then Finsupp.single (shiftAt n j u x) 1 else 0 := by
  fin_cases s' <;> fin_cases s <;> simp [Fin.sum_univ_three]

theorem sum_reorder {M : Type*} [AddCommMonoid M]
    (F : Fin 3 → Fin 2 → Fin 3 → Fin 2 → Fin 3 → M) :
    ∑ j', ∑ s', ∑ j, ∑ s, ∑ u, F j' s' j s u = ∑ j, ∑ u, ∑ j', ∑ s', ∑ s, F j' s' j s u := by
  calc ∑ j', ∑ s', ∑ j, ∑ s, ∑ u, F j' s' j s u
      = ∑ j', ∑ j, ∑ s', ∑ s, ∑ u, F j' s' j s u :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ j', ∑ s', ∑ s, ∑ u, F j' s' j s u := Finset.sum_comm
    _ = ∑ j, ∑ j', ∑ s', ∑ u, ∑ s, F j' s' j s u :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ j', ∑ u, ∑ s', ∑ s, F j' s' j s u :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ u, ∑ j', ∑ s', ∑ s, F j' s' j s u :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem sum_reorder_four {M : Type*} [AddCommMonoid M] (F : Fin 3 → Fin 2 → Fin 3 → Fin 2 → M) :
    ∑ j', ∑ s', ∑ j, ∑ s, F j' s' j s = ∑ j, ∑ s, ∑ j', ∑ s', F j' s' j s := by
  calc ∑ j', ∑ s', ∑ j, ∑ s, F j' s' j s
      = ∑ j', ∑ j, ∑ s', ∑ s, F j' s' j s := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ j', ∑ s', ∑ s, F j' s' j s := Finset.sum_comm
    _ = ∑ j, ∑ j', ∑ s, ∑ s', F j' s' j s :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ s, ∑ j', ∑ s', F j' s' j s := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem coordinateMap_coordinateImage {x : RepresentationIndex K} (hf : f ∉ x.2.2.2)
    (hf' : f' ∉ x.2.2.2) :
    coordinateMap n k f (coordinateImage n k' f' x) =
      ∑ j : Fin 3, ∑ u : Fin 3, compose k k' (x.1 n) j u • Finsupp.single (shiftAt n j u x) 1 := by
  rw [coordinateImage_of_notMem hf']
  simp only [map_sum, map_smul, coordinateMap_single, one_smul]
  simp only [coordinateImage, shiftAt_flags, hf, ↓reduceIte, shiftAt_coord, shiftAt_shiftAt,
    single_shiftAt_add, Finset.smul_sum, smul_ite, smul_zero, smul_smul, compose,
    Finset.sum_smul, ite_smul, zero_smul]
  exact sum_reorder _

theorem coordinateMap_comm_same (h : ∀ a j u, compose k k' a j u = compose k' k a j u) :
    coordinateMap n k f ∘ₗ coordinateMap n k' f' =
      coordinateMap n k' f' ∘ₗ coordinateMap n k f := by
  refine linearMap_ext fun x => ?_
  simp only [LinearMap.comp_apply, coordinateMap_single, one_smul]
  by_cases hf : f ∈ x.2.2.2
  · rw [coordinateMap_coordinateImage_of_mem hf, coordinateImage_of_mem hf, coordinateMap_single,
      one_smul]
  by_cases hf' : f' ∈ x.2.2.2
  · rw [coordinateMap_coordinateImage_of_mem hf', coordinateImage_of_mem hf',
      coordinateMap_single, one_smul]
  rw [coordinateMap_coordinateImage hf hf', coordinateMap_coordinateImage hf' hf]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => by rw [h]

theorem coordinateMap_inverse (h : ∀ a j u, compose k k' a j u = identityTable a j u) :
    coordinateMap n k f ∘ₗ coordinateMap n k' f = LinearMap.id := by
  refine linearMap_ext fun x => ?_
  simp only [LinearMap.comp_apply, coordinateMap_single, one_smul, LinearMap.id_apply]
  by_cases hf : f ∈ x.2.2.2
  · rw [coordinateImage_of_mem hf, coordinateMap_single, one_smul, coordinateImage_of_mem hf]
  rw [coordinateMap_coordinateImage hf hf]
  simp only [h, identityTable]
  rw [Finset.sum_eq_single (x.1 n) (fun j _ hj => Finset.sum_eq_zero fun u _ => by simp [hj])
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (0 : Fin 3) (fun u _ hu => by simp [hu])
      (fun h => absurd (Finset.mem_univ _) h),
    ite_eq_left ⟨rfl, rfl⟩, one_smul]
  exact congrArg (fun y => Finsupp.single y (1 : ZMod 2)) (shiftAt_zero n x)

theorem coordinateMap_comm_ne (h : n ≠ m) :
    coordinateMap n k f ∘ₗ coordinateMap m k' f' =
      coordinateMap m k' f' ∘ₗ coordinateMap n k f := by
  refine linearMap_ext fun x => ?_
  simp only [LinearMap.comp_apply, coordinateMap_single, one_smul]
  by_cases hf : f ∈ x.2.2.2
  · rw [coordinateMap_coordinateImage_of_mem hf, coordinateImage_of_mem hf, coordinateMap_single,
      one_smul]
  by_cases hf' : f' ∈ x.2.2.2
  · rw [coordinateMap_coordinateImage_of_mem hf', coordinateImage_of_mem hf',
      coordinateMap_single, one_smul]
  rw [coordinateImage_of_notMem hf', coordinateImage_of_notMem hf]
  simp only [map_sum, map_smul, coordinateMap_single, one_smul]
  simp only [coordinateImage, shiftAt_flags, hf, hf', ↓reduceIte, shiftAt_coord_ne h,
    shiftAt_coord_ne h.symm, Finset.smul_sum, smul_smul]
  refine (sum_reorder_four _).trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl
    fun s _ => Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun s' _ => ?_)
  rw [shiftAt_comm h, mul_comm]

theorem flagMap_flagMap (f : Fin (K + 1)) :
    flagMap f ∘ₗ flagMap f = (LinearMap.id : RepresentationSpace K →ₗ[ZMod 2] _) := by
  refine linearMap_ext fun x => ?_
  simp only [LinearMap.comp_apply, flagMap_single, one_smul, LinearMap.id_apply]
  by_cases hf : f ∈ x.2.2.2
  · rw [flagImage_of_mem hf, flagMap_single, one_smul, flagImage_of_mem hf]
  simp only [flagImage_of_notMem hf, map_add, flagMap_single, one_smul,
    flagImage_of_mem (show f ∈ (flagAt f x).2.2.2 from Finset.mem_insert_self _ _)]
  rw [add_assoc, add_self, add_zero]

theorem flagMap_comm (f f' : Fin (K + 1)) :
    flagMap f ∘ₗ flagMap f' = (flagMap f' ∘ₗ flagMap f : RepresentationSpace K →ₗ[ZMod 2] _) := by
  by_cases hff : f = f'
  · subst hff; rfl
  refine linearMap_ext fun x => ?_
  simp only [LinearMap.comp_apply, flagMap_single, one_smul]
  by_cases hf : f ∈ x.2.2.2 <;> by_cases hf' : f' ∈ x.2.2.2
  · simp only [flagImage_of_mem hf, flagImage_of_mem hf', flagMap_single, one_smul]
  · simp only [flagImage_of_mem hf, flagImage_of_notMem hf', map_add, flagMap_single, one_smul,
      flagImage_of_mem (show f ∈ (flagAt f' x).2.2.2 from Finset.mem_insert_of_mem hf)]
  · simp only [flagImage_of_mem hf', flagImage_of_notMem hf, map_add, flagMap_single, one_smul,
      flagImage_of_mem (show f' ∈ (flagAt f x).2.2.2 from Finset.mem_insert_of_mem hf')]
  · have h1 : f ∉ (flagAt f' x).2.2.2 := by
      simp only [flagAt, Finset.mem_insert, not_or]; exact ⟨hff, hf⟩
    have h2 : f' ∉ (flagAt f x).2.2.2 := by
      simp only [flagAt, Finset.mem_insert, not_or]; exact ⟨Ne.symm hff, hf'⟩
    simp only [flagImage_of_notMem hf, flagImage_of_notMem hf', flagImage_of_notMem h1,
      flagImage_of_notMem h2, map_add, flagMap_single, one_smul, flagAt_comm f f' x]
    abel

theorem flagMap_coordinateMap_comm (h : f ≠ f') :
    flagMap f ∘ₗ coordinateMap n k f' = coordinateMap n k f' ∘ₗ flagMap f := by
  refine linearMap_ext fun x => ?_
  simp only [LinearMap.comp_apply, coordinateMap_single, flagMap_single, one_smul]
  by_cases hf' : f' ∈ x.2.2.2
  · by_cases hf : f ∈ x.2.2.2
    · simp only [coordinateImage_of_mem hf', flagMap_single, one_smul, flagImage_of_mem hf,
        coordinateMap_single_of_mem hf']
    · simp only [coordinateImage_of_mem hf', flagMap_single, one_smul, flagImage_of_notMem hf,
        map_add, coordinateMap_single_of_mem hf',
        coordinateMap_single_of_mem
          (show f' ∈ (flagAt f x).2.2.2 from Finset.mem_insert_of_mem hf')]
  by_cases hf : f ∈ x.2.2.2
  · rw [flagMap_coordinateImage_of_mem hf, flagImage_of_mem hf, coordinateMap_single, one_smul]
  have h2 : f' ∉ (flagAt f x).2.2.2 := by
    simp only [flagAt, Finset.mem_insert, not_or]; exact ⟨Ne.symm h, hf'⟩
  simp only [flagImage_of_notMem hf, map_add, coordinateMap_single, one_smul,
    coordinateImage_of_notMem hf', coordinateImage_of_notMem h2, map_sum, map_smul,
    flagMap_single, flagAt_fst, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  rw [flagImage_of_notMem (x := shiftAt n j s x) hf, flagAt_shiftAt]

def tableG : CoefficientTable :=
  ![![![1, 1], ![1, 0], ![1, 0]], ![![1, 0], ![1, 0], ![0, 0]], ![![1, 0], ![0, 0], ![0, 0]]]

def tableGInverse : CoefficientTable :=
  ![![![0, 0], ![0, 0], ![1, 0]], ![![0, 0], ![1, 0], ![1, 0]], ![![1, 0], ![1, 0], ![0, 1]]]

def tableB : CoefficientTable :=
  ![![![0, 1], ![1, 0], ![1, 0]], ![![1, 0], ![0, 0], ![0, 0]], ![![1, 0], ![0, 0], ![1, 0]]]

def tableBInverse : CoefficientTable :=
  ![![![0, 0], ![1, 0], ![0, 0]], ![![1, 0], ![1, 1], ![1, 0]], ![![0, 0], ![1, 0], ![1, 0]]]

theorem compose_G_GInverse : ∀ a j u, compose tableG tableGInverse a j u = identityTable a j u := by
  decide

theorem compose_GInverse_G : ∀ a j u, compose tableGInverse tableG a j u = identityTable a j u := by
  decide

theorem compose_B_BInverse : ∀ a j u, compose tableB tableBInverse a j u = identityTable a j u := by
  decide

theorem compose_BInverse_B : ∀ a j u, compose tableBInverse tableB a j u = identityTable a j u := by
  decide

theorem compose_G_B : ∀ a j u, compose tableG tableB a j u = compose tableB tableG a j u := by
  decide

theorem compose_self (k : CoefficientTable) : ∀ a j u, compose k k a j u = compose k k a j u :=
  fun _ _ _ => rfl

end RepresentationSpace

end B0151
