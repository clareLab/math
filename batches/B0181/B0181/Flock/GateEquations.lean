module

public import B0181.Flock.AdditionFrame
public import B0181.Flock.FiniteField
public import B0181.Flock.Multiplication
public import B0181.Flock.Relabel

@[expose] public section

open B0178

namespace B0181

open GatePoint

variable {α β K : Type} [Field K]

theorem mem_map_funCongrLeft_iff (e : α ≃ β) (W : Submodule K (β → K)) (w : α → K) :
    w ∈ W.map (LinearEquiv.funCongrLeft K K e).toLinearMap ↔ w ∘ e.symm ∈ W := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    change v ∘ e ∘ e.symm ∈ W
    rwa [Equiv.self_comp_symm, Function.comp_id]
  · intro h
    refine ⟨_, h, ?_⟩
    change (w ∘ e.symm) ∘ e = w
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

theorem exists_finite_isFlock_of_mapEquiv [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {N : Matroid α} {p : ℕ} (e : α ≃ β)
    (h : p ∈ flockCharacteristicSet (N.mapEquiv e)) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p) (σ : L ≃+* L)
      (r : ℕ) (V : (α → ℤ) → Submodule L (α → L)), IsFlock L r V ∧
      (∀ a w, w ∈ V a ↔ σ ∘ w ∈ V (a + 1)) ∧
      ∀ B : Set α, N.IsBase B ↔ ∃ a, Function.Bijective (restrictTo (V a) B) := by
  have : Fact p.Prime := ⟨h.1⟩
  obtain ⟨L, _, _, _, σ, ν, c, hν, hc, h⟩ := mem_flockCharacteristicSet_iff_finite.mp h
  obtain ⟨r, V, hV, hσ, hN⟩ := (exists_isFlock_iff_matrixCriterion _ σ).mpr ⟨ν, c, hν, hc, h⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, σ, r, _, IsFlock.relabel e hV,
    fun a w => ?_, isBase_iff_exists_relabel e hN⟩
  simp only [mem_map_funCongrLeft_iff]
  exact hσ (a ∘ e.symm) (w ∘ e.symm)

namespace GateSystem

variable {Λ A M : Type} {S : GateSystem Λ A M}

structure SatisfiesEquations (S : GateSystem Λ A M) (σ : K ≃+* K) (w : Λ → ℤ)
    (c : Λ → K) : Prop where
  ne_zero : ∀ s, c s ≠ 0
  one : c S.one = 1
  weight_one : w S.one = 0
  weight_product : ∀ g, w (S.product g) = w (S.factor₁ g) + w (S.factor₂ g)
  product : ∀ g, c (S.product g) = c (S.factor₁ g) * (σ ^ w (S.factor₁ g)) (c (S.factor₂ g))
  sum : ∀ g, w (S.summand₁ g) = 0 → w (S.summand₂ g) = 0 → w (S.sum g) = 0 →
    c (S.sum g) = c (S.summand₁ g) + c (S.summand₂ g)

variable [Finite Λ] [Finite A] [Finite M] {hS : S.IsAdmissible}

local notation "P" => GatePoint Λ A M

theorem exists_satisfiesEquations_of_isFlock [Fintype P] [DecidableEq P]
    {V : (P → ℤ) → Submodule K (P → K)} {r : ℕ} {σ : K ≃+* K}
    (hV : IsFlock K r V)
    (hM : ∀ B : Set P, (S.matroid hS).IsBase B ↔
      ∃ a, Function.Bijective (restrictTo (V a) B))
    (hσ : ∀ a w, w ∈ V a ↔ σ ∘ w ∈ V (a + 1)) {d : P} (hd : ¬ IsLinePoint d) :
    ∃ (w : Λ → ℤ) (c : Λ → K), S.SatisfiesEquations σ w c := by
  let ν := flockValuation V r
  let e := lineDifference ν d S.one
  have dep (x : Λ) : ¬ (S.matroid hS).Indep {zero, infinity, name x} :=
    not_indep_triple (by simp) (by simp) (by simp) (ℓ := commonLine)
      (.inl rfl) trivial trivial trivial
  choose f hf using fun x => exists_isFlockSlope hV hM hσ (dep x) (by simp)
    (lineDifference ν d x) (ν {name x, d, infinity} - ν {d, zero, infinity})
  have hν := isMatroidValuation_flockValuation hV hM
  refine ⟨fun x => e - lineDifference ν d x, fun x => f x / f S.one,
    fun x => div_ne_zero (hf x).1 (hf _).1, div_self (hf _).1, sub_self _, fun g => ?_,
    slope_product hV hM hσ hd ν rfl hf, fun g hx hy hz => ?_⟩
  · have H := lineDifference_product hν hd g
    unfold e ν
    omega
  · have H (s : Λ) (h : e - lineDifference ν d s = 0) : lineDifference ν d s = e :=
      (sub_eq_zero.mp h).symm
    obtain ⟨a, F, hb, hu, hv, hl, hs⟩ := exists_additionFrame hV hM hd e g
      (H _ hx) (H _ hy) (H _ hz)
    have hF (x : Λ) (h : e - lineDifference ν d x = 0) :
        F (name x) 2 / F (name x) 1 = (σ ^ e) (f x) := by
      obtain ⟨hc, h₁, h₂, he⟩ := hl x (H _ h)
      rw [← hu]
      exact (hf x).2 a _ hb (by rw [hu, hv, sub_zero, H _ h])
        (by rw [hc, hu, add_sub_cancel_right]) _ _ h₁ h₂ he
    rw [hF _ hz, hF _ hx, hF _ hy, ← map_add] at hs
    rw [(σ ^ e).injective hs, add_div]

theorem exists_satisfiesEquations [Fintype β] [DecidableEq β] {p : ℕ}
    (e : P ≃ β) (h : p ∈ flockCharacteristicSet ((S.matroid hS).mapEquiv e))
    {d : P} (hd : ¬ IsLinePoint d) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L p) (σ : L ≃+* L)
      (w : Λ → ℤ) (c : Λ → L), S.SatisfiesEquations σ w c := by
  classical
  let : Fintype P := Fintype.ofFinite _
  obtain ⟨L, _, _, _, σ, r, V, hV, hσ, hM⟩ := exists_finite_isFlock_of_mapEquiv e h
  exact ⟨L, inferInstance, inferInstance, inferInstance, σ,
    exists_satisfiesEquations_of_isFlock hV hM hσ hd⟩

end GateSystem

end B0181
