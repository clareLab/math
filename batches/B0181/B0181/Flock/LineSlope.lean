module

public import B0181.Flock.LineProjection
public import B0181.Flock.UniformShift

@[expose] public section

open B0178

namespace B0181

variable {α K : Type} [Fintype α] [DecidableEq α] [Field K]
  {V : (α → ℤ) → Submodule K (α → K)} {r : ℕ} {a b : α → ℤ} {M : Matroid α}
  {o d u v x : α} {s t : K}

omit [Fintype α] [DecidableEq α] in
theorem line_apply_shift {σ : K ≃+* K}
    (hσ : ∀ a w, w ∈ V a ↔ σ ∘ w ∈ V (a + 1))
    (h : ∀ w ∈ V a, w x = w u * s + w v * t) (m : ℤ) :
    ∀ w ∈ V (a + fun _ => m), w x = w u * (σ ^ m) s + w v * (σ ^ m) t := by
  intro w hw
  let z := (σ ^ m).symm ∘ w
  have he : (σ ^ m) ∘ z = w := by ext; simp [z]
  have hz := (mem_shift_iff σ hσ a z m).mpr (by rwa [he])
  have H := congrArg (σ ^ m) (h z hz)
  rw [← he]
  simpa only [map_add, map_mul, Function.comp_apply] using H

def IsFlockSlope (V : (α → ℤ) → Submodule K (α → K)) (σ : K ≃+* K)
    (u v x : α) (e f : ℤ) (c : K) : Prop :=
  c ≠ 0 ∧ ∀ (a : α → ℤ) (o : α), Function.Bijective (restrictTo (V a) {o, u, v}) →
    a u - a v = e → a x - a u = f →
    ∀ s t : K, s ≠ 0 → t ≠ 0 → (∀ w ∈ V a, w x = w u * s + w v * t) → t / s = (σ ^ a u) c

theorem exists_isFlockSlope (hV : IsFlock K r V)
    (hM : ∀ B : Set α, M.IsBase B ↔ ∃ a, Function.Bijective (restrictTo (V a) B))
    {σ : K ≃+* K} (hσ : ∀ a w, w ∈ V a ↔ σ ∘ w ∈ V (a + 1))
    (hx : ¬ M.Indep {u, v, x}) (huv : u ≠ v) (e f : ℤ) :
    ∃ c : K, IsFlockSlope V σ u v x e f c := by
  by_cases H : ∃ (a : α → ℤ) (o : α), Function.Bijective (restrictTo (V a) {o, u, v}) ∧
      a u - a v = e ∧ a x - a u = f ∧ ∃ s t : K, s ≠ 0 ∧ t ≠ 0 ∧
        ∀ w ∈ V a, w x = w u * s + w v * t
  · obtain ⟨a, o, ha, he, hf, s, t, hs, ht, h⟩ := H
    refine ⟨(σ ^ (-a u)) (t / s), (map_ne_zero_iff _ (σ ^ _).injective).mpr
      (div_ne_zero ht hs), fun b d hb he' hf' s' t' _ _ h' => ?_⟩
    let m := b u - a u
    have hu : (a + fun _ => m : α → ℤ) u = b u := by simp [m]
    have hv : (a + fun _ => m : α → ℤ) v = b v := by simp only [Pi.add_apply, m]; omega
    have hx' : (a + fun _ => m : α → ℤ) x = b x := by simp only [Pi.add_apply, m]; omega
    have hB : Function.Bijective (restrictTo (V (a + fun _ => m)) {o, u, v}) := by
      have hh : Function.Bijective (restrictTo (V a) ↑({o, u, v} : Finset α)) := by
        rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
        exact ha
      have h' := bijective_restrictTo_shift hV hh m
      rwa [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at h'
    obtain ⟨h₁, h₂⟩ := line_apply_eq hV hM hx huv hB hb hu hv hx' (line_apply_shift hσ h m) h'
    rw [← h₁, ← h₂, ← map_div₀, ← RingAut.mul_apply, ← zpow_add, ← sub_eq_add_neg]
  · refine ⟨1, one_ne_zero, fun a o ha he hf s t hs ht h => ?_⟩
    exact (H ⟨a, o, ha, he, hf, s, t, hs, ht, h⟩).elim

end B0181
