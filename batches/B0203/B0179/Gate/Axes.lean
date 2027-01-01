module

public import B0179.Gate.Bound

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix PPFormula

universe u

variable {U : Type u} [Ring U] {ν : Type} [Fintype ν] [DecidableEq ν]

namespace PPFormula

open B0177.PPFormula

variable (r : SylvesterRank U)

theorem dim_sup_comm (φ ψ : PPFormula U ν) : (φ.sup ψ).dim r = (ψ.sup φ).dim r :=
  dim_eq_of_sol_eq r fun M _ _ => by
    ext x
    rw [mem_sup_sol, mem_sup_sol]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨b, hb, a, ha, add_comm b a⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨b, hb, a, ha, add_comm b a⟩

theorem implies_sup_left (φ ψ : PPFormula U ν) : φ.Implies (φ.sup ψ) := fun _ _ _ x hx =>
  (mem_sup_sol _ _ _).2 ⟨x, hx, 0, zero_mem_sol _, add_zero x⟩

theorem implies_sup_right (φ ψ : PPFormula U ν) : ψ.Implies (φ.sup ψ) := fun _ _ _ x hx =>
  (mem_sup_sol _ _ _).2 ⟨0, zero_mem_sol _, x, hx, zero_add x⟩

theorem sup_implies {φ ψ χ : PPFormula U ν} (h : φ.Implies χ) (h' : ψ.Implies χ) :
    (φ.sup ψ).Implies χ := fun M _ _ x hx => by
  obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sup_sol _ _ _).1 hx
  exact add_mem_sol _ (h M ha) (h' M hb)

theorem dim_mono_sup {φ ψ φ' ψ' : PPFormula U ν} (h : φ.Implies φ') (h' : ψ.Implies ψ') :
    (φ.sup ψ).dim r ≤ (φ'.sup ψ').dim r :=
  dim_le_of_implies r (sup_implies_sup h h')

theorem conditional_nonneg {φ ψ : PPFormula U ν} : 0 ≤ (φ.sup ψ).dim r - ψ.dim r := by
  linarith [dim_le_of_implies r (implies_sup_right φ ψ)]

theorem mutual_nonneg (φ ψ : PPFormula U ν) : 0 ≤ φ.dim r + ψ.dim r - (φ.sup ψ).dim r := by
  linarith [dim_sup_add_dim_inf r φ ψ, dim_nonneg r (φ.inf ψ)]

theorem complement_dims {G Z E : PPFormula U ν} (hE : E.Implies Z) {κ : ℝ}
    (hκ : ((G.sup Z).dim r - Z.dim r) + (G.dim r + E.dim r - (G.sup E).dim r) +
      ((Z.sup (G.sup E)).dim r - (G.sup E).dim r) ≤ κ) :
    Z.dim r - E.dim r ≤ G.dim r + κ ∧ G.dim r ≤ Z.dim r - E.dim r + κ := by
  have h₁ := dim_le_of_implies r (implies_sup_left Z (G.sup E))
  have h₂ := dim_sup_le r G E
  have h₃ := dim_mono_sup r (fun _ _ _ _ h => h : G.Implies G) hE
  have n₁ := conditional_nonneg r (φ := G) (ψ := Z)
  have n₂ := mutual_nonneg r G E
  have n₃ := conditional_nonneg r (φ := Z) (ψ := G.sup E)
  constructor <;> linarith

end PPFormula

theorem graphBound_of_complement (hU : IsVonNeumannRegular U) (r : SylvesterRank U)
    {ps pt g : Matrix ν ν U} (hps : ps * ps = ps) (hpt : pt * pt = pt) (hst : ps * pt = 0)
    (hts : pt * ps = 0) {Ds Dt : PPFormula U ν} (hs : (range ps).Implies Ds)
    (ht : (range pt).Implies Dt) {κ δs δt : ℝ}
    (hκ : (((range g).sup (Ds.sup Dt)).dim r - (Ds.sup Dt).dim r) +
      ((range g).dim r + Dt.dim r - ((range g).sup Dt).dim r) +
      (((Ds.sup Dt).sup ((range g).sup Dt)).dim r - ((range g).sup Dt).dim r) ≤ κ)
    (hδs : Ds.dim r - r.rankOn ps ≤ δs) (hδt : Dt.dim r - r.rankOn pt ≤ δt) :
    ∃ T W, GraphBound r ps pt T W (range g) (κ + 2 * (δs + δt)) := by
  obtain ⟨Q, hQ⟩ := IsVonNeumannRegular.inner_inverse hU (ps * g)
  have hZ' : ((range ps).sup (range pt)).Implies (Ds.sup Dt) := sup_implies_sup hs ht
  have hZ'dim : ((range ps).sup (range pt)).dim r = r.rankOn ps + r.rankOn pt := by
    have := dim_sup_add_dim_inf r (range ps) (range pt)
    rw [dim_inf_range_eq_zero r hps hst, dim_range, dim_range] at this
    linarith
  have hZdim := dim_sup_le r Ds Dt
  have a₁ : (((range ps).sup (range pt)).sup ((range g).sup (range pt))).dim r ≤
      ((Ds.sup Dt).sup ((range g).sup Dt)).dim r :=
    dim_mono_sup r hZ' (sup_implies_sup (fun _ _ _ _ h => h) ht)
  have a₂ := dim_sup_sub_le r (range g) ht
  rw [dim_sup_comm r Dt, dim_sup_comm r (range pt), dim_range] at a₂
  have a₃ : ((range g).sup ((range ps).sup (range pt))).dim r ≤
      ((range g).sup (Ds.sup Dt)).dim r :=
    dim_mono_sup r (fun _ _ _ _ h => h) hZ'
  have a₄ : ((range g).inf (range pt)).dim r ≤ ((range g).inf Dt).dim r :=
    dim_le_of_implies r (inf_implies_inf (fun _ _ _ _ h => h) ht)
  have a₅ := dim_sup_add_dim_inf r (range g) Dt
  have n₁ := conditional_nonneg r (φ := range g) (ψ := Ds.sup Dt)
  have n₂ := mutual_nonneg r (range g) Dt
  have n₃ := conditional_nonneg r (φ := Ds.sup Dt) (ψ := (range g).sup Dt)
  have hd := dim_slopeDomain r (g := g) (Q := Q) hps hpt hst hts
  have hk := dim_inf_ker_le r hps hpt hst hts (range g)
  have hrs := dim_le_of_implies r hs
  have hrt := dim_le_of_implies r ht
  rw [dim_range] at hrs hrt
  refine ⟨slope ps pt g Q, slopeDomain ps pt g Q, fun M _ _ x hx => mem_range_of_slopeDomain hx,
    fun M _ _ x hx => slope_mem hps hQ hx, slope_mul_left ps pt g Q hpt,
    slope_mul_right ps pt g Q hps, ?_, ?_⟩
  · linarith
  · linarith

end B0179
