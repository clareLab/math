module

public import B0177.Realization.Characteristic
public import B0177.Realization.Primary

@[expose] public noncomputable section

namespace B0177

open Filter Topology PPFormula

universe u

namespace SylvesterRank

variable {R : Type u} [Ring R]

theorem IsRegular.convexComb {r s : SylvesterRank R} (hr : r.IsRegular) (hs : s.IsRegular)
    (c : ℝ) (h₀ : 0 ≤ c) (h₁ : c ≤ 1) : (r.convexComb s c h₀ h₁).IsRegular := by
  obtain ⟨U, _, t, f, hU, hf⟩ := hr
  obtain ⟨V, _, u, g, hV, hg⟩ := hs
  refine ⟨U × V, inferInstance, (t.comap (RingHom.fst U V)).convexComb
    (u.comap (RingHom.snd U V)) c h₀ h₁, f.prod g, ?_, ?_⟩
  · rintro ⟨a, b⟩
    obtain ⟨x, hx⟩ := hU a
    obtain ⟨y, hy⟩ := hV b
    exact ⟨(x, y), Prod.ext hx hy⟩
  · intro m n A
    rw [convexComb_rank, convexComb_rank, ← hf A, ← hg A]
    rfl

theorem isRegular_of_tendsto {r : SylvesterRank R} (s : ℕ → SylvesterRank R)
    (hs : ∀ i, (s i).IsRegular) (𝒰 : Ultrafilter ℕ)
    (h : ∀ {m n} (A : RM R m n), Tendsto (fun i => (s i).rank A) 𝒰 (𝓝 (r.rank A))) :
    r.IsRegular := by
  choose B inst t f hB hf using hs
  let : ∀ i, Ring (B i) := inst
  refine ⟨∀ i, B i, inferInstance, ultraRank 𝒰 t, RingHom.pi f, ?_, ?_⟩
  · intro x
    choose y hy using fun i => hB i (x i)
    exact ⟨y, funext hy⟩
  · intro m n A
    refine tendsto_nhds_unique (tendsto_piRankValue 𝒰 t _) ((h A).congr fun i => ?_)
    exact (hf i A).symm

def IsRegularMultiple (w : ℝ) (F : ∀ {m n}, RM R m n → ℝ) : Prop :=
  0 ≤ w ∧ ∃ s : SylvesterRank R, (0 < w → s.IsRegular) ∧
    ∀ {m n} (A : RM R m n), F A = w * s.rank A

theorem IsRegularMultiple.add {a b : ℝ} {F G : ∀ {m n}, RM R m n → ℝ}
    (h : IsRegularMultiple a F) (k : IsRegularMultiple b G) :
    IsRegularMultiple (R := R) (a + b) (fun A => F A + G A) := by
  obtain ⟨ha, r, hr, hF⟩ := h
  obtain ⟨hb, s, hs, hG⟩ := k
  refine ⟨add_nonneg ha hb, ?_⟩
  rcases ha.eq_or_lt with h0 | h0
  · subst a
    exact ⟨s, by simpa using hs, fun A => (congrArg₂ (· + ·) (hF A) (hG A)).trans (by ring)⟩
  rcases hb.eq_or_lt with h1 | h1
  · subst b
    exact ⟨r, by simpa using hr, fun A => (congrArg₂ (· + ·) (hF A) (hG A)).trans (by ring)⟩
  have hp := add_pos h0 h1
  have h₂ := div_nonneg ha hp.le
  have h₃ : a / (a + b) ≤ 1 := (div_le_one hp).2 (le_add_of_nonneg_right hb)
  refine ⟨r.convexComb s _ h₂ h₃, fun _ => (hr h0).convexComb (hs h1) _ _ _, fun A => ?_⟩
  refine (congrArg₂ (· + ·) (hF A) (hG A)).trans ?_
  rw [convexComb_rank]
  field_simp
  ring

variable (r : SylvesterRank R)

theorem restrictedRank_le_cols (L : PPFormula R Unit) {m n : ℕ} (A : RM R m n) :
    r.restrictedRank L A ≤ n * L.dim r := by
  rw [← dim_pow]
  exact dim_map_le r _ _

theorem isRegularMultiple_restrictedRank (L : PPFormula R Unit) (hL : L.SMulClosed)
    (h : ∀ hp : 0 < L.dim r, (r.restriction L hL hp).IsRegular) :
    IsRegularMultiple (L.dim r) (r.restrictedRank L) := by
  refine ⟨dim_nonneg r L, ?_⟩
  rcases (dim_nonneg r L).eq_or_lt with h0 | h0
  · refine ⟨r, fun hp => (hp.ne h0).elim, fun A => ?_⟩
    have := r.restrictedRank_le_cols L A
    rw [← h0, zero_mul]
    rw [← h0, mul_zero] at this
    exact le_antisymm this (r.restrictedRank_nonneg _ _)
  exact ⟨_, fun _ => h h0, fun A => by rw [restriction_rank, mul_div_cancel₀ _ h0.ne']⟩

theorem isRegularMultiple_kerSmul {p : ℕ} (hp : p.Prime) :
    IsRegularMultiple ((kerSmul p).dim r) (r.restrictedRank (kerSmul p)) := by
  refine r.isRegularMultiple_restrictedRank _ (kerSmul_sMulClosed p) fun h => ?_
  apply isRegular_of_prime_zero _ hp
  rw [rankOf, restriction_rank, restrictedRank, ← zero_div ((kerSmul p).dim r)]
  congr 1
  rw [← dim_bot r (ν := Fin 1)]
  refine dim_eq_of_sol_eq r fun M _ _ => ?_
  ext z
  rw [mem_map_sol, mem_bot_sol]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [smulVec_fin_one]
    ext j
    exact (mem_kerSmul_sol p (x j)).1 ((mem_pow_sol _ x).1 hx j)
  · rintro rfl
    exact ⟨0, zero_mem_sol _, smulVec_zero _⟩

end SylvesterRank

end B0177
