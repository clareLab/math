module

public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0096

noncomputable section

open Module

section Rank

variable {k : Type*} [Field k] {M N P : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
  [Module k N] [AddCommGroup P] [Module k P]

theorem finrank_map_mkQ_add_finrank [FiniteDimensional k M] {Z B : Submodule k M} (h : B ≤ Z) :
    finrank k (Z.map B.mkQ) + finrank k B = finrank k Z := by
  have e := LinearMap.finrank_range_add_finrank_ker (B.mkQ.domRestrict Z)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at e
  rwa [(Submodule.comapSubtypeEquivOfLe h).finrank_eq] at e

theorem finrank_range_le_finrank_range_comp_add [FiniteDimensional k M] [FiniteDimensional k N]
    (f : N →ₗ[k] P) (g : M →ₗ[k] N) :
    finrank k (LinearMap.range g) ≤
      finrank k (LinearMap.range (f.comp g)) + finrank k (LinearMap.ker f) := by
  have e := LinearMap.finrank_range_add_finrank_ker (f.domRestrict (LinearMap.range g))
  rw [LinearMap.range_domRestrict, ← LinearMap.range_comp, LinearMap.ker_domRestrict] at e
  have h : finrank k ((LinearMap.ker f).comap (LinearMap.range g).subtype) ≤
      finrank k (LinearMap.ker f) := by
    rw [← Submodule.finrank_map_subtype_eq]
    exact Submodule.finrank_mono (by rw [Submodule.map_comap_subtype]; exact inf_le_right)
  omega

theorem finrank_ker_comp_le [FiniteDimensional k M] [FiniteDimensional k N]
    (f : N →ₗ[k] P) (g : M →ₗ[k] N) :
    finrank k (LinearMap.ker (f.comp g)) ≤
      finrank k (LinearMap.ker f) + finrank k (LinearMap.ker g) := by
  have e1 := LinearMap.finrank_range_add_finrank_ker (f.comp g)
  have e2 := LinearMap.finrank_range_add_finrank_ker g
  have h := finrank_range_le_finrank_range_comp_add f g
  omega

end Rank

section Complexes

variable {k : Type*} [Field k] {C : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]

def cycles (d : ∀ n, C (n + 1) →ₗ[k] C n) : (n : ℕ) → Submodule k (C n)
  | 0 => ⊤
  | m + 1 => LinearMap.ker (d m)

theorem cycles_zero (d : ∀ n, C (n + 1) →ₗ[k] C n) : cycles d 0 = ⊤ :=
  rfl

theorem cycles_succ (d : ∀ n, C (n + 1) →ₗ[k] C n) (m : ℕ) :
    cycles d (m + 1) = LinearMap.ker (d m) :=
  rfl

def betti (d : ∀ n, C (n + 1) →ₗ[k] C n) (n : ℕ) : ℕ :=
  finrank k ((cycles d n).map (LinearMap.range (d n)).mkQ)

def IsComplex (d : ∀ n, C (n + 1) →ₗ[k] C n) : Prop :=
  ∀ n, (d n).comp (d (n + 1)) = 0

theorem IsComplex.apply {d : ∀ n, C (n + 1) →ₗ[k] C n} (hd : IsComplex d) (n : ℕ)
    (x : C (n + 2)) : d n (d (n + 1) x) = 0 :=
  DFunLike.congr_fun (hd n) x

theorem IsComplex.range_le_cycles {d : ∀ n, C (n + 1) →ₗ[k] C n} (hd : IsComplex d) (n : ℕ) :
    LinearMap.range (d n) ≤ cycles d n := by
  cases n with
  | zero => exact le_top
  | succ m =>
    rintro _ ⟨y, rfl⟩
    exact LinearMap.mem_ker.2 (hd.apply m y)

theorem betti_add_finrank_range [∀ n, FiniteDimensional k (C n)] {d : ∀ n, C (n + 1) →ₗ[k] C n}
    (hd : IsComplex d) (n : ℕ) :
    betti d n + finrank k (LinearMap.range (d n)) = finrank k (cycles d n) :=
  finrank_map_mkQ_add_finrank (hd.range_le_cycles n)

theorem finrank_cycles_succ [∀ n, FiniteDimensional k (C n)] (d : ∀ n, C (n + 1) →ₗ[k] C n)
    (m : ℕ) :
    finrank k (cycles d (m + 1)) + finrank k (LinearMap.range (d m)) = finrank k (C (m + 1)) := by
  rw [cycles_succ, add_comm]
  exact LinearMap.finrank_range_add_finrank_ker (d m)

theorem betti_zero_eq [∀ n, FiniteDimensional k (C n)] {d : ∀ n, C (n + 1) →ₗ[k] C n}
    (hd : IsComplex d) :
    (betti d 0 : ℤ) = finrank k (C 0) - finrank k (LinearMap.range (d 0)) := by
  have h := betti_add_finrank_range hd 0
  rw [cycles_zero, finrank_top] at h
  omega

theorem betti_succ_eq [∀ n, FiniteDimensional k (C n)] {d : ∀ n, C (n + 1) →ₗ[k] C n}
    (hd : IsComplex d) (m : ℕ) :
    (betti d (m + 1) : ℤ) = finrank k (C (m + 1)) - finrank k (LinearMap.range (d m)) -
      finrank k (LinearMap.range (d (m + 1))) := by
  have h := betti_add_finrank_range hd (m + 1)
  have h' := finrank_cycles_succ d m
  omega

theorem abs_finrank_range_sub_le {B B' : ∀ n, C (n + 1) →ₗ[k] C n} [∀ n, FiniteDimensional k (C n)]
    (D : ∀ n, C n →ₗ[k] C n) (n : ℕ) (hD : (D n).comp (B n) = (B' n).comp (D (n + 1))) :
    |(finrank k (LinearMap.range (B n)) : ℤ) - finrank k (LinearMap.range (B' n))| ≤
      finrank k (LinearMap.ker (D n)) + finrank k (LinearMap.ker (D (n + 1))) := by
  have h1 := finrank_range_le_finrank_range_comp_add (D n) (B n)
  have h2 := LinearMap.finrank_range_le ((D n).comp (B n))
  have h3 := finrank_range_le_finrank_range_comp_add (B' n) (D (n + 1))
  have h4 := LinearMap.finrank_range_add_finrank_ker (D (n + 1))
  have h5 := LinearMap.finrank_range_add_finrank_ker (B' n)
  have h6 : finrank k (LinearMap.range ((D n).comp (B n))) ≤ finrank k (LinearMap.range (B n)) := by
    rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  have h7 : finrank k (LinearMap.range ((B' n).comp (D (n + 1)))) ≤
      finrank k (LinearMap.range (B' n)) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  rw [hD] at h1 h6
  rw [abs_le]
  constructor <;> omega

theorem abs_betti_succ_sub_le {B B' : ∀ n, C (n + 1) →ₗ[k] C n} [∀ n, FiniteDimensional k (C n)]
    (hB : IsComplex B) (hB' : IsComplex B') (D : ∀ n, C n →ₗ[k] C n)
    (hD : ∀ n, (D n).comp (B n) = (B' n).comp (D (n + 1))) (m : ℕ) :
    |(betti B (m + 1) : ℤ) - betti B' (m + 1)| ≤
      finrank k (LinearMap.ker (D m)) + 2 * finrank k (LinearMap.ker (D (m + 1))) +
        finrank k (LinearMap.ker (D (m + 2))) := by
  rw [betti_succ_eq hB, betti_succ_eq hB']
  have h1 := abs_finrank_range_sub_le D m (hD m)
  have h2 : |(finrank k (LinearMap.range (B (m + 1))) : ℤ) -
      finrank k (LinearMap.range (B' (m + 1)))| ≤
      finrank k (LinearMap.ker (D (m + 1))) + finrank k (LinearMap.ker (D (m + 2))) :=
    abs_finrank_range_sub_le D (m + 1) (hD (m + 1))
  rw [abs_le] at h1 h2 ⊢
  constructor <;> omega

end Complexes

section ChainMaps

variable {k : Type*} [Field k] {C C' : ℕ → Type*} [∀ n, AddCommGroup (C n)]
  [∀ n, Module k (C n)] [∀ n, AddCommGroup (C' n)] [∀ n, Module k (C' n)]
  {d : ∀ n, C (n + 1) →ₗ[k] C n} {d' : ∀ n, C' (n + 1) →ₗ[k] C' n}

def IsChainMap (d : ∀ n, C (n + 1) →ₗ[k] C n) (d' : ∀ n, C' (n + 1) →ₗ[k] C' n)
    (κ : ∀ n, C n →ₗ[k] C' n) : Prop :=
  ∀ n, (κ n).comp (d n) = (d' n).comp (κ (n + 1))

def IsExactOnKernelAt (d : ∀ n, C (n + 1) →ₗ[k] C n) (κ : ∀ n, C n →ₗ[k] C' n) (n : ℕ) :
    Prop :=
  ∀ z : C n, κ n z = 0 → z ∈ cycles d n → ∃ y, κ (n + 1) y = 0 ∧ d n y = z

theorem IsChainMap.apply {κ : ∀ n, C n →ₗ[k] C' n} (hκ : IsChainMap d d' κ) (n : ℕ)
    (x : C (n + 1)) : κ n (d n x) = d' n (κ (n + 1) x) :=
  DFunLike.congr_fun (hκ n) x

theorem IsChainMap.mem_cycles {κ : ∀ n, C n →ₗ[k] C' n} (hκ : IsChainMap d d' κ) {n : ℕ}
    {z : C n} (hz : z ∈ cycles d n) : κ n z ∈ cycles d' n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ m =>
    rw [cycles_succ, LinearMap.mem_ker] at hz ⊢
    rw [← hκ.apply, hz, map_zero]

theorem IsChainMap.cycles_le_range {κ : ∀ n, C n →ₗ[k] C' n} (hd : IsComplex d)
    (hκ : IsChainMap d d' κ) (hs : ∀ n, Function.Surjective (κ n)) (n : ℕ)
    (hK : IsExactOnKernelAt d κ n) (h' : cycles d' n ≤ LinearMap.range (d' n)) :
    cycles d n ≤ LinearMap.range (d n) := by
  intro z hz
  obtain ⟨y', hy'⟩ := h' (hκ.mem_cycles hz)
  obtain ⟨y, rfl⟩ := hs (n + 1) y'
  have hz' : z - d n y ∈ cycles d n := Submodule.sub_mem _ hz (hd.range_le_cycles n ⟨y, rfl⟩)
  have hk : κ n (z - d n y) = 0 := by rw [map_sub, hκ.apply, hy', sub_self]
  obtain ⟨u, -, hu⟩ := hK _ hk hz'
  exact ⟨y + u, by rw [map_add, hu]; abel⟩

theorem IsChainMap.betti_eq [∀ n, FiniteDimensional k (C n)] [∀ n, FiniteDimensional k (C' n)]
    {κ : ∀ n, C n →ₗ[k] C' n} (hd : IsComplex d) (hκ : IsChainMap d d' κ)
    (hs : ∀ n, Function.Surjective (κ n)) (n : ℕ) (h0 : IsExactOnKernelAt d κ n)
    (h1 : IsExactOnKernelAt d κ (n + 1)) : betti d (n + 1) = betti d' (n + 1) := by
  let φ : cycles d (n + 1) →ₗ[k] C' (n + 1) ⧸ LinearMap.range (d' (n + 1)) :=
    (LinearMap.range (d' (n + 1))).mkQ ∘ₗ κ (n + 1) ∘ₗ (cycles d (n + 1)).subtype
  have hrange : LinearMap.range φ =
      (cycles d' (n + 1)).map (LinearMap.range (d' (n + 1))).mkQ := by
    apply le_antisymm
    · rintro _ ⟨⟨z, hz⟩, rfl⟩
      exact ⟨κ (n + 1) z, hκ.mem_cycles hz, rfl⟩
    · rintro _ ⟨z', hz', rfl⟩
      obtain ⟨z, rfl⟩ := hs (n + 1) z'
      simp only [cycles_succ, SetLike.mem_coe, LinearMap.mem_ker] at hz'
      have hdz : κ n (d n z) = 0 := by rw [hκ.apply]; exact hz'
      obtain ⟨u, hu0, hu⟩ := h0 (d n z) hdz (hd.range_le_cycles n ⟨z, rfl⟩)
      refine ⟨⟨z - u, ?_⟩, ?_⟩
      · rw [cycles_succ, LinearMap.mem_ker, map_sub, hu, sub_self]
      · simp [φ, hu0]
  have hker : LinearMap.ker φ =
      (LinearMap.range (d (n + 1))).comap (cycles d (n + 1)).subtype := by
    ext ⟨z, hz⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · intro h
      have h' : κ (n + 1) z ∈ LinearMap.range (d' (n + 1)) := by
        simpa [φ] using h
      obtain ⟨y', hy'⟩ := h'
      obtain ⟨y, rfl⟩ := hs (n + 2) y'
      have hk : κ (n + 1) (z - d (n + 1) y) = 0 := by rw [map_sub, hκ.apply, hy', sub_self]
      obtain ⟨u, -, hu⟩ :=
        h1 _ hk (Submodule.sub_mem _ hz (hd.range_le_cycles (n + 1) ⟨y, rfl⟩))
      exact ⟨y + u, by rw [map_add, hu]; abel⟩
    · rintro ⟨y, rfl⟩
      simp only [φ, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨κ (n + 2) y, (hκ.apply (n + 1) y).symm⟩
  have e := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, hker, (Submodule.comapSubtypeEquivOfLe (hd.range_le_cycles (n + 1))).finrank_eq] at e
  have e1 := betti_add_finrank_range hd (n + 1)
  change betti d (n + 1) = finrank k ((cycles d' (n + 1)).map (LinearMap.range (d' (n + 1))).mkQ)
  omega

end ChainMaps

end

end B0096
