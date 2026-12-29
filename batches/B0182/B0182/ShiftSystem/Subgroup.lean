module

public import B0057.AffineInvariant.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

@[expose] public section

namespace B0182

open Finset B0057

@[instance_reducible]
def shiftAction (Γ α : Type*) [AddCommGroup Γ] : AddAction Γ (Γ → α) where
  vadd γ V := fun δ => V (δ + γ)
  zero_vadd V := funext fun δ => by
    change V (δ + 0) = V δ
    rw [add_zero]
  add_vadd γ γ' V := funext fun δ => by
    change V (δ + (γ + γ')) = V (δ + γ + γ')
    rw [add_assoc]

attribute [local instance] shiftAction

theorem shift_apply {Γ α : Type*} [AddCommGroup Γ] (γ : Γ) (V : Γ → α) (δ : Γ) :
    (γ +ᵥ V) δ = V (δ + γ) := rfl

variable {q : ℕ}

noncomputable def coordinateEmbedding (q n : ℕ) : (Fin n → ZMod q) →+ (ℕ →₀ ZMod q) where
  toFun t := ∑ i : Fin n, Finsupp.single (i : ℕ) (t i)
  map_zero' := by simp
  map_add' t t' := by simp [Finsupp.single_add, sum_add_distrib]

theorem coordinateEmbedding_apply (n : ℕ) (t : Fin n → ZMod q) (j : ℕ) :
    coordinateEmbedding q n t j = if h : j < n then t ⟨j, h⟩ else 0 := by
  change (∑ i : Fin n, Finsupp.single (i : ℕ) (t i)) j = _
  rw [Finsupp.finsetSum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro i _ hi
      have hij : (i : ℕ) ≠ j := fun hij => hi (Fin.ext hij)
      simp [hij]
    · intro hn
      exact absurd (mem_univ _) hn
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hij : (i : ℕ) ≠ j := fun hij => h (hij ▸ i.2)
    simp [hij]

def coordinateProjection (q n : ℕ) : (ℕ →₀ ZMod q) →+ (Fin n → ZMod q) where
  toFun γ i := γ i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coordinateProjection_embedding (n : ℕ) (t : Fin n → ZMod q) :
    coordinateProjection q n (coordinateEmbedding q n t) = t := by
  funext i
  change coordinateEmbedding q n t i = t i
  rw [coordinateEmbedding_apply, dite_eq_left_of_eq_true (eq_true i.2)]

def supportedBelow (q n : ℕ) : AddSubgroup (ℕ →₀ ZMod q) where
  carrier := {γ | ∀ j, n ≤ j → γ j = 0}
  add_mem' := fun {a b} ha hb j hj => by
    rw [Finsupp.add_apply, ha j hj, hb j hj, add_zero]
  zero_mem' := fun _ _ => rfl
  neg_mem' := fun {a} ha j hj => by
    rw [Finsupp.neg_apply, ha j hj, neg_zero]

theorem coordinateEmbedding_mem (n : ℕ) (t : Fin n → ZMod q) :
    coordinateEmbedding q n t ∈ supportedBelow q n := fun j hj => by
  rw [coordinateEmbedding_apply, dite_eq_right_of_eq_false (eq_false (by omega))]

theorem coordinateEmbedding_projection {n : ℕ} {γ : ℕ →₀ ZMod q}
    (hγ : γ ∈ supportedBelow q n) :
    coordinateEmbedding q n (coordinateProjection q n γ) = γ := by
  ext j
  rw [coordinateEmbedding_apply]
  split_ifs with h
  · rfl
  · exact (hγ j (not_lt.1 h)).symm

theorem supportedBelow_mono {n N : ℕ} (h : n ≤ N) : supportedBelow q n ≤ supportedBelow q N :=
  fun _ hγ j hj => hγ j (h.trans hj)

theorem exists_mem_supportedBelow (γ : ℕ →₀ ZMod q) : ∃ n, γ ∈ supportedBelow q n := by
  refine ⟨γ.support.sup id + 1, fun j hj => ?_⟩
  by_contra hne
  have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne)
  simp only [id] at this
  omega

theorem exists_mem_supportedBelow_finset {ι : Type*} (s : Finset ι) (γ : ι → ℕ →₀ ZMod q) :
    ∃ n, ∀ i ∈ s, γ i ∈ supportedBelow q n := by
  classical
  choose N hN using fun i => exists_mem_supportedBelow (γ i)
  exact ⟨s.sup N, fun i hi => supportedBelow_mono (Finset.le_sup hi) (hN i)⟩

theorem map_mem_supportedBelow [NeZero q] {r N : ℕ} (φ : (Fin r → ZMod q) →+ (ℕ →₀ ZMod q))
    (hφ : ∀ i, φ (Pi.single i 1) ∈ supportedBelow q N) (t : Fin r → ZMod q) :
    φ t ∈ supportedBelow q N := by
  have e : t = ∑ i, (t i).val • (Pi.single i 1 : Fin r → ZMod q) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · intro i _ hij
      simp [Ne.symm hij]
    · intro h
      exact absurd (mem_univ j) h
  rw [e, map_sum]
  exact AddSubgroup.sum_mem _ fun i _ => by
    rw [map_nsmul]
    exact AddSubgroup.nsmul_mem _ (hφ i) _

theorem exists_supportedBelow_map {r : ℕ} (φ : (Fin r → ZMod q) →+ (ℕ →₀ ZMod q))
    (c : ℕ →₀ ZMod q) (M : ℕ) :
    ∃ N, M ≤ N ∧ (∀ i, φ (Pi.single i 1) ∈ supportedBelow q N) ∧ c ∈ supportedBelow q N := by
  obtain ⟨N₁, hN₁⟩ := exists_mem_supportedBelow_finset univ fun i => φ (Pi.single i 1)
  obtain ⟨N₂, hN₂⟩ := exists_mem_supportedBelow c
  refine ⟨max M (max N₁ N₂), le_max_left _ _, fun i => ?_, ?_⟩
  · exact supportedBelow_mono ((le_max_left _ _).trans (le_max_right _ _)) (hN₁ i (mem_univ _))
  · exact supportedBelow_mono ((le_max_right _ _).trans (le_max_right _ _)) hN₂

variable {E : Type} [AddCommGroup E] (R : AffineInvariantFamily q E)

def subshift : AddSubgroup ((ℕ →₀ ZMod q) → E) where
  carrier := {V | ∀ n, (fun t => V (coordinateEmbedding q n t)) ∈ R.carrier n}
  add_mem' := fun ha hb n => (R.carrier n).add_mem (ha n) (hb n)
  zero_mem' := fun n => (R.carrier n).zero_mem
  neg_mem' := fun ha n => (R.carrier n).neg_mem (ha n)

variable {R}

theorem comp_mem_of_mem_subshift [NeZero q] {V : (ℕ →₀ ZMod q) → E} (hV : V ∈ subshift R)
    {r : ℕ} (φ : (Fin r → ZMod q) →+ (ℕ →₀ ZMod q)) (c : ℕ →₀ ZMod q) :
    (fun t => V (φ t + c)) ∈ R.carrier r := by
  obtain ⟨N, -, hφ, hc⟩ := exists_supportedBelow_map φ c 0
  have e : (fun t => V (φ t + c)) = fun t => (fun u => V (coordinateEmbedding q N u))
      (((coordinateProjection q N).comp φ) t + coordinateProjection q N c) := by
    funext t
    simp only [AddMonoidHom.comp_apply, ← map_add]
    rw [coordinateEmbedding_projection (AddSubgroup.add_mem _ (map_mem_supportedBelow φ hφ t) hc)]
  rw [e]
  exact R.comp_mem ((coordinateProjection q N).comp φ) (coordinateProjection q N c) (hV N)

theorem shift_mem_subshift [NeZero q] (γ : ℕ →₀ ZMod q) {V : (ℕ →₀ ZMod q) → E}
    (hV : V ∈ subshift R) : γ +ᵥ V ∈ subshift R := fun n =>
  comp_mem_of_mem_subshift hV (coordinateEmbedding q n) γ

theorem coordinateEmbedding_mem_subshift [NeZero q] {n : ℕ} {W : (Fin n → ZMod q) → E}
    (hW : W ∈ R.carrier n) : (fun γ => W (coordinateProjection q n γ)) ∈ subshift R := fun m => by
  simpa using R.comp_mem ((coordinateProjection q n).comp (coordinateEmbedding q m)) 0 hW

variable (R)

def diffGroup : AddSubgroup ((ℕ →₀ ZMod q) → E) where
  carrier := {V | V ∈ subshift R ∧
    ∀ M, (fun t => V (coordinateEmbedding q M t)) ∈ R.derivSubgroup M 1}
  add_mem' := fun ha hb => ⟨(subshift R).add_mem ha.1 hb.1,
    fun M => (R.derivSubgroup M 1).add_mem (ha.2 M) (hb.2 M)⟩
  zero_mem' := ⟨(subshift R).zero_mem, fun M => (R.derivSubgroup M 1).zero_mem⟩
  neg_mem' := fun ha => ⟨(subshift R).neg_mem ha.1, fun M => (R.derivSubgroup M 1).neg_mem (ha.2 M)⟩

variable {R}

theorem diffGroup_le_subshift : diffGroup R ≤ subshift R := fun _ h => h.1

theorem shift_sub_mem_diffGroup [NeZero q] {V : (ℕ →₀ ZMod q) → E} (hV : V ∈ subshift R)
    (γ : ℕ →₀ ZMod q) : (γ +ᵥ V) - V ∈ diffGroup R := by
  refine ⟨(subshift R).sub_mem (shift_mem_subshift γ hV) hV, fun M => ?_⟩
  obtain ⟨N, -, hφ, hγ⟩ := exists_supportedBelow_map (coordinateEmbedding q M) γ 0
  have h := R.mem_derivSubgroup (hV N) ((coordinateProjection q N).comp (coordinateEmbedding q M)) 0
    (fun _ : Fin 1 => coordinateProjection q N γ)
  have hι : ∀ t, coordinateEmbedding q N (coordinateProjection q N
      (coordinateEmbedding q M t)) = coordinateEmbedding q M t := fun t =>
    coordinateEmbedding_projection (map_mem_supportedBelow _ hφ t)
  convert h using 1
  funext t
  rw [B0057.cubeDiff_eq_mixedDiff, B0057.mixedDiff_single]
  simp only [AddMonoidHom.comp_apply, zero_add, Pi.sub_apply, shift_apply]
  rw [← map_add, hι, coordinateEmbedding_projection
    (AddSubgroup.add_mem _ hγ (map_mem_supportedBelow _ hφ t)), add_comm γ]

end B0182
