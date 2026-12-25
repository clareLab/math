module

public import B0119.Twisted.Nilspace

@[expose] public section

namespace B0119

open Finset Function B0058 B0063

attribute [local instance] neZero_of_prime

variable {p b : ℕ} [hp : Fact p.Prime]

theorem mem_twistedNilspace_iff {hb : 1 ≤ b} {n : ℕ}
    {c : (Fin n → Fin 2) → ZMod p × ZMod p × ZMod p} :
    c ∈ (twistedNilspace p b hb).cube n ↔ IsTwistedCube p b c :=
  mem_twistedCubes_iff

theorem isStep_twistedNilspace (hb : 1 ≤ b) : (twistedNilspace p b hb).IsStep (p + 1 + b) := by
  classical
  intro c hc c' hc' h
  obtain ⟨q, hq, hcq⟩ := mem_twistedNilspace_iff.1 hc
  obtain ⟨q', hq', hcq'⟩ := mem_twistedNilspace_iff.1 hc'
  obtain ⟨hx, hy, hz⟩ := isHostKraCube_twistFiltration_iff.1 hq
  obtain ⟨hx', hy', hz'⟩ := isHostKraCube_twistFiltration_iff.1 hq'
  have hcomp : ∀ v, v ≠ 1 → (q v).1 = (q' v).1 ∧ reduction p (q v).2.1 = reduction p (q' v).2.1 ∧
      (q v).2.2 - (q v).1 * secondDigit p (q v).2.1 =
        (q' v).2.2 - (q' v).1 * secondDigit p (q' v).2.1 := by
    intro v hv
    have e := h v hv
    simp only [hcq v, hcq' v, twistMap_apply, Prod.mk.injEq] at e
    exact e
  have ex : (fun v => (q v).1) = fun v => (q' v).1 :=
    eq_of_isDegreeLT hx hx' (by rw [Fintype.card_fin]; omega) fun v hv => (hcomp v hv).1
  have hxe : ∀ v, (q v).1 = (q' v).1 := fun v => congrFun ex v
  have eu : (fun v => reduction p (q v).2.1) = fun v => reduction p (q' v).2.1 :=
    eq_of_isDegreeLT (isDegreeLT_reduction hy) (isDegreeLT_reduction hy')
      (by rw [Fintype.card_fin]; omega) fun v hv => (hcomp v hv).2.1
  have hue : ∀ v, reduction p (q v).2.1 = reduction p (q' v).2.1 := fun v => congrFun eu v
  obtain ⟨t, ht, hst⟩ := exists_secondDigit_eq_add hy hy' hue
  have hz'' : IsDegreeLT (Fin (p + 1 + b + 1)) (p + 1 + b + 1)
      (fun v => (q' v).2.2 - (q v).1 * t v) :=
    hz'.sub ((isDegreeLT_mul hx ht).mono (by omega))
  have ez : (fun v => (q v).2.2) = fun v => (q' v).2.2 - (q v).1 * t v :=
    eq_of_isDegreeLT hz hz'' (le_of_eq (Fintype.card_fin _).symm) fun v hv => by
      have e := (hcomp v hv).2.2
      rw [← hxe v, hst v] at e
      show (q v).2.2 = (q' v).2.2 - (q v).1 * t v
      linear_combination e
  funext v
  have hze : (q v).2.2 = (q' v).2.2 - (q v).1 * t v := congrFun ez v
  rw [hcq v, hcq' v, twistMap_apply, twistMap_apply]
  refine Prod.ext (hxe v) (Prod.ext (hue v) ?_)
  show (q v).2.2 - (q v).1 * secondDigit p (q v).2.1 =
    (q' v).2.2 - (q' v).1 * secondDigit p (q' v).2.1
  rw [hze, ← hxe v, hst v]
  ring

theorem not_isStep_twistedNilspace (hb : 1 ≤ b) : ¬ (twistedNilspace p b hb).IsStep (p + b) := by
  classical
  intro hs
  have h0 : (fun _ : Fin (p + b + 1) → Fin 2 => ((0 : ZMod p), (0 : ZMod p), (0 : ZMod p))) ∈
      (twistedNilspace p b hb).cube (p + b + 1) :=
    mem_twistedNilspace_iff.2 ⟨fun _ => 0, IsHostKraCube.zero, fun v => by simp [twistMap_apply]⟩
  have h1 : (fun v : Fin (p + b + 1) → Fin 2 =>
      ((0 : ZMod p), (0 : ZMod p), if v = 1 then (1 : ZMod p) else 0)) ∈
      (twistedNilspace p b hb).cube (p + b + 1) := by
    refine mem_twistedNilspace_iff.2 ⟨fun v => (0, 0, if v = 1 then 1 else 0),
      isHostKraCube_twistFiltration_iff.2 ⟨IsDegreeLT.zero _, IsHostKraCube.zero,
        IsDegreeLT.of_card_lt (by rw [Fintype.card_fin]; omega) _⟩, fun v => ?_⟩
    simp [twistMap_apply]
  have e := congrFun (hs _ h0 _ h1 fun v hv => by simp [hv]) 1
  simp at e

end B0119
