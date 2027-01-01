module

public import B0177.Length.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Tactic.Abel

@[expose] public section

namespace B0177

open LinearMap Submodule

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

abbrev rangeInfKer (f : Module.End R V) : Submodule R V := range f ⊓ ker f

noncomputable def defectBound (p : ℕ) (T J₁ J₂ : Module.End R V) : ℕ :=
  logCard p ((range T).prod (range T) ⊓ ker (J₁.coprod J₂)) +
    2 * logCard p (range ((T + 1) * J₁ - J₁ * T)) + 2 * logCard p (range ((T + 1) * J₂ - J₂ * T))

theorem shift_apply (T : Module.End R V) (c : R) (x : V) : (T + c • 1) x = T x + c • x := rfl

theorem intertwine_shift_apply {T J : Module.End R V} {x : V}
    (hx : ((T + 1) * J - J * T) x = 0) (c : R) :
    (T + (c + 1) • 1) (J x) = J ((T + c • 1) x) := by
  have h : T (J x) + J x = J (T x) := by
    rw [← sub_eq_zero]
    simpa only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply,
      one_apply_eq_self] using hx
  rw [shift_apply, shift_apply, map_add, map_smul, add_smul, one_smul, ← h]
  abel

theorem prod_le_prod {S S' : Submodule R V} {T T' : Submodule R V} (h : S ≤ S') (h' : T ≤ T') :
    S.prod T ≤ S'.prod T' := fun _ hx =>
  Submodule.mem_prod.2 ⟨h (Submodule.mem_prod.1 hx).1, h' (Submodule.mem_prod.1 hx).2⟩

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_le_rangeInfKer [Finite V] (hV : ∃ k, Nat.card V = p ^ k) (T J : Module.End R V)
    (c : R) :
    ∃ K : Submodule R V, K ≤ rangeInfKer (T + c • 1) ∧
      K.map J ≤ rangeInfKer (T + (c + 1) • 1) ∧
      logCard p (rangeInfKer (T + c • 1)) ≤
        logCard p K + 2 * logCard p (range ((T + 1) * J - J * T)) := by
  obtain ⟨k, hk⟩ := hV
  have h2 := pow_card_prod hk
  let P : Submodule R (V × V) :=
    ker (LinearMap.fst R V V - (T + c • 1) ∘ₗ LinearMap.snd R V V) ⊓
      ker ((T + c • 1) ∘ₗ LinearMap.fst R V V)
  have hP : ∀ x y : V, (x, y) ∈ P ↔ x = (T + c • 1) y ∧ (T + c • 1) x = 0 := by
    intro x y
    simp only [P, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, sub_eq_zero]
  let ψ : V × V →ₗ[R] V × V := ((T + 1) * J - J * T).prodMap ((T + 1) * J - J * T)
  have hmapP : P.map (LinearMap.fst R V V) = rangeInfKer (T + c • 1) := by
    ext x
    constructor
    · rintro ⟨⟨x', y⟩, hxy, rfl⟩
      obtain ⟨h1, h2'⟩ := (hP x' y).1 hxy
      exact Submodule.mem_inf.2 ⟨LinearMap.mem_range.2 ⟨y, h1.symm⟩, LinearMap.mem_ker.2 h2'⟩
    · intro hx
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 hx1
      exact ⟨(x, y), (hP x y).2 ⟨hy.symm, LinearMap.mem_ker.1 hx2⟩, rfl⟩
  refine ⟨(P ⊓ ker ψ).map (LinearMap.fst R V V), (Submodule.map_mono inf_le_left).trans hmapP.le,
    ?_, ?_⟩
  · rintro _ ⟨_, ⟨⟨x, y⟩, hxy, rfl⟩, rfl⟩
    obtain ⟨hxyP, hxyψ⟩ := Submodule.mem_inf.1 hxy
    obtain ⟨h1, h2'⟩ := (hP x y).1 hxyP
    have hq := LinearMap.mem_ker.1 hxyψ
    simp only [ψ, LinearMap.prodMap_apply, Prod.mk_eq_zero] at hq
    simp only [LinearMap.fst_apply]
    refine Submodule.mem_inf.2 ⟨LinearMap.mem_range.2 ⟨J y, ?_⟩, LinearMap.mem_ker.2 ?_⟩
    · rw [intertwine_shift_apply hq.2, h1]
    · rw [intertwine_shift_apply hq.1, h2', map_zero]
  · have L1 := logCard_eq_add h2 ⟨k, hk⟩ (LinearMap.fst R V V) P
    have L2 := logCard_eq_add h2 h2 ψ P
    have L3 : logCard p (P.map ψ) ≤ 2 * logCard p (range ((T + 1) * J - J * T)) := by
      calc logCard p (P.map ψ) ≤ logCard p (range ψ) := logCard_mono h2 LinearMap.map_le_range
        _ = 2 * logCard p (range ((T + 1) * J - J * T)) := by
          rw [LinearMap.range_prodMap, logCard_prod ⟨k, hk⟩ ⟨k, hk⟩, two_mul]
    have L4 := logCard_eq_add h2 ⟨k, hk⟩ (LinearMap.fst R V V) (P ⊓ ker ψ)
    have L5 : logCard p (P ⊓ ker ψ ⊓ ker (LinearMap.fst R V V)) ≤
        logCard p (P ⊓ ker (LinearMap.fst R V V)) :=
      logCard_mono h2 (inf_le_inf_right _ inf_le_left)
    rw [hmapP] at L1
    omega

theorem two_mul_logCard_rangeInfKer_le [Finite V] (hV : ∃ k, Nat.card V = p ^ k)
    (T J₁ J₂ : Module.End R V) (c : R) (hc : rangeInfKer (T + c • 1) ≤ range T) :
    2 * logCard p (rangeInfKer (T + c • 1)) ≤
      logCard p (rangeInfKer (T + (c + 1) • 1)) + defectBound p T J₁ J₂ := by
  obtain ⟨k, hk⟩ := hV
  have h2 := pow_card_prod hk
  obtain ⟨K₁, hK₁, hJ₁, hl₁⟩ := exists_le_rangeInfKer ⟨k, hk⟩ T J₁ c
  obtain ⟨K₂, hK₂, hJ₂, hl₂⟩ := exists_le_rangeInfKer ⟨k, hk⟩ T J₂ c
  have hsub : K₁.prod K₂ ≤ (range T).prod (range T) := prod_le_prod (hK₁.trans hc) (hK₂.trans hc)
  have hmap : (K₁.prod K₂).map (J₁.coprod J₂) ≤ rangeInfKer (T + (c + 1) • 1) := by
    rw [LinearMap.map_coprod_prod]
    exact sup_le hJ₁ hJ₂
  have L := logCard_eq_add h2 ⟨k, hk⟩ (J₁.coprod J₂) (K₁.prod K₂)
  have L1 := logCard_mono h2 (inf_le_inf_right (ker (J₁.coprod J₂)) hsub)
  have L2 := logCard_mono ⟨k, hk⟩ hmap
  rw [logCard_prod ⟨k, hk⟩ ⟨k, hk⟩] at L
  unfold defectBound
  omega

end B0177
