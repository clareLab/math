module

public import B0198.Cohomology.Defs
import Mathlib.Tactic.Abel

public section

namespace B0198.Cohomology.DiscreteModule

variable {X : DiscreteModule} {H : Subgroup X.G} {c : X.Two}

open scoped Classical in
theorem cosetChoice {A : Type} (ho : IsOpen (H : Set X.G)) (x y : A) :
    IsLocallyConstant (fun g : X.G => if g ∈ H then x else y) := by
  classical
  have : DiscreteTopology (X.G ⧸ H) := QuotientGroup.discreteTopology ho
  have h := (IsLocallyConstant.iff_continuous _).mpr
    (QuotientGroup.continuous_mk (N := H))
  have e : (fun g : X.G => if g ∈ H then x else y) =
      (fun q : X.G ⧸ H => if q = ↑(1 : X.G) then x else y) ∘ QuotientGroup.mk := by
    funext g
    simp [QuotientGroup.eq]
  rw [e]
  exact h.comp _

theorem subtract_boundary (hc : IsTwoCocycle c) {a : X.One} (ha : IsLocallyConstant a) :
    IsTwoCocycle (c - X.d₁ a) := by
  constructor
  · have horb : IsLocallyConstant (fun p : X.G × X.G => p.1 • a p.2) := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro p
      filter_upwards [(ha.comp_continuous continuous_snd).eventually_eq p,
        ((X.orbit (a p.2)).comp_continuous continuous_fst).eventually_eq p] with q e f
      change a q.2 = a p.2 at e
      rw [e]
      exact f
    exact hc.1.sub (((ha.comp_continuous continuous_fst).add horb).sub
      (ha.comp_continuous continuous_mul))
  · intro g h k
    simp only [Pi.sub_apply, d₁, smul_sub, smul_add, mul_smul, mul_assoc]
    have := hc.2 g h k
    grind

theorem normalize (ho : IsOpen (H : Set X.G)) (hi : H.index = 2)
    (hc : IsTwoCocycle c) (hs : SplitsOver H c) :
    ∃ a : X.One, IsLocallyConstant a ∧ ∀ g h, h ∈ H → X.d₁ a g h = c g h := by
  classical
  obtain ⟨τ, hτ, _⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hi
  obtain ⟨b, hb, db⟩ := hs
  let r (g : X.G) := if g ∈ H then 1 else τ
  have hr : IsLocallyConstant r := cosetChoice ho _ _
  have mem (g : X.G) : (r g)⁻¹ * g ∈ H := by
    rw [Subgroup.mul_mem_iff_of_index_two hi, H.inv_mem_iff]
    by_cases h : g ∈ H <;> simp [r, h, hτ]
  let t (g : X.G) : H := ⟨_, mem g⟩
  have ht (g : X.G) : r g * (t g : X.G) = g := mul_inv_cancel_left _ _
  have ct : Continuous (fun g => (t g : X.G)) := hr.continuous.inv.mul continuous_id
  let a (g : X.G) := r g • b (t g) - c (r g) (t g) + b 1
  refine ⟨a, ?_, ?_⟩
  · have h₁ := hr.comp₂ (hb.comp_continuous (show Continuous t from ct.subtype_mk _))
      (· • ·)
    exact (h₁.sub (hc.1.comp_continuous (hr.continuous.prodMk ct))).add
      (IsLocallyConstant.const _)
  · intro g h hh
    let l : H := ⟨h, hh⟩
    have rh : r h = 1 := ite_eq_left hh
    have th : t h = l := by
      apply Subtype.ext
      simpa only [rh, one_mul] using ht h
    have ah : a h = b l := by
      have e : b 1 = c 1 l := by simpa using db 1 l
      unfold a
      rw [rh, th, one_smul, ← e, sub_add_cancel]
    have rg : r (g * h) = r g := by
      simp only [r, Subgroup.mul_mem_iff_of_index_two hi, hh, iff_true]
    have tg : t (g * h) = t g * l := by
      apply Subtype.ext
      apply mul_left_cancel (a := r (g * h))
      rw [ht, rg, Subgroup.coe_mul, ← mul_assoc, ht]
    have e := hc.2 (r g) (t g) l
    rw [ht] at e
    have f := congrArg (fun z => r g • z) (db (t g) l)
    rw [smul_sub, smul_add, ← mul_smul, ht] at f
    rw [d₁, ah]
    unfold a
    rw [rg, tg, Subgroup.coe_mul]
    change _ + g • b l - _ = c g l
    grind

end B0198.Cohomology.DiscreteModule
