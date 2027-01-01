module

public import B0179.Gate.Splitting
public import B0177.Rank.NullQuotient
public import B0179.Statements.Main
public import B0177.Relation.Basic

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix PPFormula

universe u

variable {U : Type u} [Ring U] {ν : Type} [Fintype ν] [DecidableEq ν]

namespace PPFormula

open B0177.PPFormula

variable (r : SylvesterRank U)

theorem sup_implies_sup {φ φ' ψ ψ' : PPFormula U ν} (h : φ.Implies φ') (h' : ψ.Implies ψ') :
    (φ.sup ψ).Implies (φ'.sup ψ') := fun M _ _ x hx => by
  obtain ⟨y, hy, z, hz, rfl⟩ := (mem_sup_sol _ _ _).1 hx
  exact (mem_sup_sol _ _ _).2 ⟨y, h M hy, z, h' M hz, rfl⟩

omit [DecidableEq ν] in
theorem inf_implies_inf {φ φ' ψ ψ' : PPFormula U ν} (h : φ.Implies φ') (h' : ψ.Implies ψ') :
    (φ.inf ψ).Implies (φ'.inf ψ') := fun M _ _ x hx => by
  rw [mem_inf_sol] at hx ⊢
  exact ⟨h M hx.1, h' M hx.2⟩

theorem dim_inf_ge_sup (φ ψ : PPFormula U ν) :
    φ.dim r + ψ.dim r - (φ.sup ψ).dim r ≤ (φ.inf ψ).dim r := by
  linarith [dim_sup_add_dim_inf r φ ψ]

theorem dim_inf_ge_of_implies {φ χ : PPFormula U ν} (ψ : PPFormula U ν) (h : φ.Implies χ) :
    φ.dim r - ((χ.sup ψ).dim r - ψ.dim r) ≤ (φ.inf ψ).dim r := by
  have h₁ := dim_le_of_implies r (sup_implies_sup h fun _ _ _ _ hx => hx : (φ.sup ψ).Implies _)
  linarith [dim_inf_ge_sup r φ ψ]

theorem dim_inf_ker_ge (φ : PPFormula U ν) (K : Matrix ν ν U) :
    φ.dim r - r.rankOn K ≤ (φ.inf (ker K)).dim r := by
  have h := dim_eq_kernel_add_map r K φ
  have h₁ : (graph K φ).zeroFiber.dim r = (φ.inf (ker K)).dim r := by
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext x
    rw [mem_kernel_sol, mem_inf_sol, mem_ker_sol]
  have h₂ : (map K φ).dim r ≤ r.rankOn K := by
    rw [← dim_map_top r K]
    refine dim_le_of_implies r fun M _ _ x hx => ?_
    obtain ⟨y, -, hy⟩ := (mem_map_sol _ _ _).1 hx
    exact (mem_map_sol _ _ _).2 ⟨y, mem_top_sol y, hy⟩
  linarith

theorem dim_map_le_sub {φ ψ : PPFormula U ν} (P : Matrix ν ν U) (h : ψ.Implies φ)
    (hP : ∀ (M : Type u) [AddCommGroup M] [Module U M] (x : ν → M), x ∈ ψ.sol M →
      smulVec P x = 0) :
    (map P φ).dim r ≤ φ.dim r - ψ.dim r := by
  have e := dim_eq_kernel_add_map r P φ
  have h₁ : ψ.dim r ≤ (graph P φ).zeroFiber.dim r :=
    dim_le_of_implies r fun M _ _ x hx => (mem_kernel_sol _ _ _).2 ⟨h M hx, hP M x hx⟩
  linarith

theorem rankOn_le_of_mapsTo (X : Matrix ν ν U) (φ ψ : PPFormula U ν)
    (h : ∀ (M : Type u) [AddCommGroup M] [Module U M] (x : ν → M), x ∈ φ.sol M →
      smulVec X x ∈ ψ.sol M) :
    r.rankOn X ≤ Fintype.card ν - φ.dim r + ψ.dim r := by
  have e := dim_eq_kernel_add_map r X φ
  have h₁ : (graph X φ).zeroFiber.dim r ≤ (ker X).dim r :=
    dim_le_of_implies r fun M _ _ x hx => (mem_ker_sol _ _).2 ((mem_kernel_sol _ _ _).1 hx).2
  have h₂ : (map X φ).dim r ≤ ψ.dim r := dim_le_of_implies r fun M _ _ x hx => by
    obtain ⟨y, hy, rfl⟩ := (mem_map_sol _ _ _).1 hx
    exact h M y hy
  rw [dim_ker] at h₁
  linarith

theorem dim_range (A : Matrix ν ν U) : (range A).dim r = r.rankOn A := dim_map_top r A

theorem range_mul_implies (A B : Matrix ν ν U) : (range (A * B)).Implies (range A) :=
  fun M _ _ x hx => by
    obtain ⟨z, rfl⟩ := (mem_range_sol _ _).1 hx
    exact (mem_range_sol _ _).2 ⟨_, (mul_smulVec A B z).symm⟩

theorem rankOn_mul_le_sub (O g : Matrix ν ν U) (Z : PPFormula U ν)
    (hO : ∀ (M : Type u) [AddCommGroup M] [Module U M] (x : ν → M), x ∈ Z.sol M →
      smulVec O x = 0) :
    r.rankOn (O * g) ≤ ((range g).sup Z).dim r - Z.dim r := by
  have h₁ : r.rankOn (O * g) = (map O (range g)).dim r := by
    rw [← dim_range r]
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext x
    rw [mem_range_sol, mem_map_sol]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨smulVec g z, (mem_range_sol _ _).2 ⟨z, rfl⟩, (mul_smulVec O g z).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, rfl⟩ := (mem_range_sol _ _).1 hy
      exact ⟨z, mul_smulVec O g z⟩
  have h₂ := dim_map_le_sub r O (φ := range g) (ψ := (range g).inf Z)
    (fun M _ _ x hx => ((mem_inf_sol _ _ _).1 hx).1)
    (fun M _ _ x hx => hO M x ((mem_inf_sol _ _ _).1 hx).2)
  linarith [dim_sup_add_dim_inf r (range g) Z]

end PPFormula

section Slope

variable {M : Type*} [AddCommGroup M] [Module U M]

def slope (ps pt g Q : Matrix ν ν U) : Matrix ν ν U := pt * g * Q * ps

def slopeDomain (ps pt g Q : Matrix ν ν U) : PPFormula U ν :=
  ((range ps).inf (range (ps * g))).inf (ker ((1 - ps - pt) * g * Q))

theorem slope_point {ps pt g Q : Matrix ν ν U} (hps : ps * ps = ps)
    (hQ : ps * g * Q * (ps * g) = ps * g) {u : ν → M} (hu : u ∈ (slopeDomain ps pt g Q).sol M) :
    smulVec g (smulVec Q u) = u + smulVec (slope ps pt g Q) u := by
  rw [slopeDomain, mem_inf_sol, mem_inf_sol, mem_ker_sol] at hu
  obtain ⟨⟨hu₁, hu₂⟩, hu₃⟩ := hu
  have h₁ : smulVec ps u = u := by
    obtain ⟨z, rfl⟩ := (mem_range_sol _ _).1 hu₁
    exact smulVec_idempotent hps z
  have h₂ : smulVec (ps * g * Q) u = u := by
    obtain ⟨z, rfl⟩ := (mem_range_sol _ _).1 hu₂
    rw [← mul_smulVec, hQ]
  have h₃ : smulVec (pt * g * Q) u = smulVec (slope ps pt g Q) u := by
    rw [slope, mul_smulVec (pt * g * Q) ps, h₁]
  have e : (1 - ps - pt) * g * Q = g * Q - ps * g * Q - pt * g * Q := by
    simp only [Matrix.sub_mul, Matrix.one_mul]
  rw [e, sub_matrix_smulVec, sub_matrix_smulVec, h₂, h₃, sub_sub, sub_eq_zero] at hu₃
  rw [← mul_smulVec, hu₃]

theorem slope_mem {ps pt g Q : Matrix ν ν U} (hps : ps * ps = ps)
    (hQ : ps * g * Q * (ps * g) = ps * g) {u : ν → M} (hu : u ∈ (slopeDomain ps pt g Q).sol M) :
    u + smulVec (slope ps pt g Q) u ∈ (range g).sol M := by
  rw [← slope_point hps hQ hu]
  exact (mem_range_sol _ _).2 ⟨_, rfl⟩

theorem mem_range_of_slopeDomain {ps pt g Q : Matrix ν ν U}
    {u : ν → M} (hu : u ∈ (slopeDomain ps pt g Q).sol M) : u ∈ (range ps).sol M := by
  rw [slopeDomain, mem_inf_sol, mem_inf_sol] at hu
  exact hu.1.1

omit [DecidableEq ν] in
theorem slope_mul_left (ps pt g Q : Matrix ν ν U) (hpt : pt * pt = pt) :
    pt * slope ps pt g Q = slope ps pt g Q := by
  simp only [slope, ← Matrix.mul_assoc, hpt]

omit [DecidableEq ν] in
theorem slope_mul_right (ps pt g Q : Matrix ν ν U) (hps : ps * ps = ps) :
    slope ps pt g Q * ps = slope ps pt g Q := by
  simp only [slope, Matrix.mul_assoc, hps]

theorem dim_slopeDomain (r : SylvesterRank U) {ps pt g Q : Matrix ν ν U}
    (hps : ps * ps = ps) (hpt : pt * pt = pt) (hst : ps * pt = 0) (hts : pt * ps = 0) :
    r.rankOn ps - (((range ps).sup (range pt)).sup ((range g).sup (range pt))).dim r +
        ((range g).sup (range pt)).dim r -
        (((range g).sup ((range ps).sup (range pt))).dim r -
          ((range ps).sup (range pt)).dim r) ≤
      (slopeDomain ps pt g Q).dim r := by
  set Z := (range ps).sup (range pt)
  set Y := (range g).sup (range pt)
  have hsub : ((range ps).inf Y).Implies (range (ps * g)) := fun M _ _ x hx => by
    rw [mem_inf_sol] at hx
    obtain ⟨⟨z, rfl⟩, hy⟩ := And.imp_left (mem_range_sol _ _).1 hx
    obtain ⟨a, ha, b, hb, hab⟩ := (mem_sup_sol _ _ _).1 hy
    obtain ⟨a', rfl⟩ := (mem_range_sol _ _).1 ha
    obtain ⟨b', rfl⟩ := (mem_range_sol _ _).1 hb
    refine (mem_range_sol _ _).2 ⟨a', ?_⟩
    have := congrArg (smulVec ps) hab
    rw [smulVec_add, ← mul_smulVec ps pt, hst, zero_smulVec, add_zero, smulVec_idempotent hps,
      ← mul_smulVec] at this
    exact this
  have hpsZ : (range ps).Implies Z := fun M _ _ x hx =>
    (mem_sup_sol _ _ _).2 ⟨x, hx, 0, zero_mem_sol _, add_zero x⟩
  have h₁ := dim_inf_ge_of_implies r Y hpsZ
  have h₂ : ((range ps).inf Y).dim r ≤ ((range ps).inf (range (ps * g))).dim r :=
    dim_le_of_implies r fun M _ _ x hx =>
      (mem_inf_sol _ _ _).2 ⟨((mem_inf_sol _ _ _).1 hx).1, hsub M hx⟩
  have h₃ := dim_inf_ker_ge r ((range ps).inf (range (ps * g))) ((1 - ps - pt) * g * Q)
  have hO : ∀ (M : Type u) [AddCommGroup M] [Module U M] (x : ν → M), x ∈ Z.sol M →
      smulVec (1 - ps - pt) x = 0 := by
    intro M _ _ x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sup_sol _ _ _).1 hx
    obtain ⟨a', rfl⟩ := (mem_range_sol _ _).1 ha
    obtain ⟨b', rfl⟩ := (mem_range_sol _ _).1 hb
    rw [smulVec_add, ← mul_smulVec, ← mul_smulVec]
    have e₁ : (1 - ps - pt) * ps = 0 := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, hps, hts, sub_self, sub_zero]
    have e₂ : (1 - ps - pt) * pt = 0 := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, hpt, hst, sub_zero, sub_self]
    rw [e₁, e₂, zero_smulVec, zero_smulVec, add_zero]
  have h₄ := rankOn_mul_le_sub r (1 - ps - pt) g Z hO
  have h₅ : r.rankOn ((1 - ps - pt) * g * Q) ≤ r.rankOn ((1 - ps - pt) * g) :=
    r.rankOn_mul_le_left _ _
  rw [dim_range] at h₁
  show _ ≤ (((range ps).inf (range (ps * g))).inf (ker ((1 - ps - pt) * g * Q))).dim r
  linarith

theorem slope_unique {ps pt g Q : Matrix ν ν U} (hps : ps * ps = ps)
    (hQ : ps * g * Q * (ps * g) = ps * g) {u y : ν → M}
    (hu : u ∈ (slopeDomain ps pt g Q).sol M) (hy : u + y ∈ (range g).sol M) :
    y - smulVec (slope ps pt g Q) u ∈ (range g).sol M := by
  have h := sub_mem_sol _ hy (slope_mem hps hQ hu)
  rwa [add_sub_add_left_eq_sub] at h

end Slope

end B0179
