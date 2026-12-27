module

public import B0038.Seq.Split

@[expose] public section

namespace B0038

open Module Polynomial Filter

universe u

noncomputable section

section Finite

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem finrank_le_inf_ker_add_rk [FiniteDimensional k V] (W : Submodule k V)
    (E : Module.End k V) : finrank k W ≤ finrank k ↥(W ⊓ LinearMap.ker E) + rk E := by
  have h := finrank_map_add_finrank_inf_ker E W
  have h2 : finrank k ↥(W.map E) ≤ rk E := Submodule.finrank_mono LinearMap.map_le_range
  rw [inf_comm] at h
  omega

theorem finrank_add_le_of_disjoint [FiniteDimensional k V] {K₁ K₂ K : Submodule k V}
    (h₁ : K₁ ≤ K) (h₂ : K₂ ≤ K) (hd : Disjoint K₁ K₂) :
    finrank k K₁ + finrank k K₂ ≤ finrank k K := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq K₁ K₂
  rw [disjoint_iff.1 hd, finrank_bot, add_zero] at e
  rw [← e]
  exact Submodule.finrank_mono (sup_le h₁ h₂)

theorem boxLE_C {N : ℕ} {p : k[X]} (hp : p.natDegree ≤ N) : BoxLE N (C p : k[X][X]) := by
  refine ⟨by simp, fun b => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact hp
  · simp

theorem rk_aeval_sub_aeval_le [FiniteDimensional k V] (T T' : Module.End k V) {N : ℕ} {p : k[X]}
    (hp : p.natDegree ≤ N) :
    rk (aeval T p - aeval T' p) ≤ (N + 1) * ((N + 1) * (N * rk (T - T'))) := by
  have := rk_ev2_sub_ev2_le T T' T (boxLE_C hp)
  rwa [ev2_C, ev2_C] at this

theorem finrank_ker_ev2_mul_ge [FiniteDimensional k V] (A B : Module.End k V) {N : ℕ}
    {f g : k[X][X]} (hf : BoxLE N f) (hg : BoxLE N g) {Z C : Submodule k V} (h : IsCompl Z C)
    (hdisj : Disjoint (LinearMap.ker (ev2 A B f)) Z) :
    finrank k (LinearMap.ker (ev2 A B f)) +
        finrank k (LinearMap.ker (ev2 (compress h A) (compress h B) g)) ≤
      finrank k (LinearMap.ker (ev2 A B (f * g))) + (2 * (N * (N + 1) ^ 4 * rk (comm A B)) +
        ((N + 1) * ((N + 1) * ((N + 1) * defect A Z) + N * defect B Z) +
          (N + 1) * (2 * N * defect B Z + (N + 1) * ((N + 1) * defect A Z)))) := by
  have hE₁ : rk (ev2 A B (f * g) - ev2 A B g * ev2 A B f) ≤ N * (N + 1) ^ 4 * rk (comm A B) := by
    rw [rk_sub_comm]; exact rk_ev2_mul_sub_le_swap A B hf hg
  have hE₂ : rk (ev2 A B (f * g) - ev2 A B f * ev2 A B g) ≤ N * (N + 1) ^ 4 * rk (comm A B) := by
    rw [rk_sub_comm]; exact rk_ev2_mul_sub_le A B hf hg
  have h1 := finrank_le_inf_ker_add_rk (LinearMap.ker (ev2 A B f))
    (ev2 A B (f * g) - ev2 A B g * ev2 A B f)
  have h2 := finrank_le_inf_ker_add_rk (LinearMap.ker (ev2 A B g) ⊓ Z)
    (ev2 A B (f * g) - ev2 A B f * ev2 A B g)
  have h3 := finrank_ker_ev2_compress_le h A B hg
  have hK := finrank_add_le_of_disjoint
    (K₁ := LinearMap.ker (ev2 A B f) ⊓ LinearMap.ker (ev2 A B (f * g) - ev2 A B g * ev2 A B f))
    (K₂ := LinearMap.ker (ev2 A B g) ⊓ Z ⊓
      LinearMap.ker (ev2 A B (f * g) - ev2 A B f * ev2 A B g))
    (K := LinearMap.ker (ev2 A B (f * g)))
    (fun z hz => by
      rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hz
      rw [LinearMap.mem_ker]
      have := hz.2
      rwa [LinearMap.sub_apply, mul_apply_eq_comp, hz.1, map_zero, sub_zero] at this)
    (fun z hz => by
      rw [Submodule.mem_inf, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hz
      rw [LinearMap.mem_ker]
      have := hz.2
      rwa [LinearMap.sub_apply, mul_apply_eq_comp, hz.1.1, map_zero, sub_zero] at this)
    (hdisj.mono inf_le_left (inf_le_left.trans inf_le_right))
  omega

theorem finrank_ker_aeval_mul_ge [FiniteDimensional k V] (A B : Module.End k V) (D : ℕ) {N : ℕ}
    {g h : k[X]} (hh : h.natDegree ≤ N) {Z C : Submodule k V} (hZC : IsCompl Z C)
    (hdisj : Disjoint (LinearMap.ker (aeval (A - B ^ D) g)) Z) :
    finrank k (LinearMap.ker (aeval (A - B ^ D) g)) +
        finrank k (LinearMap.ker (aeval (compress hZC A - compress hZC B ^ D) h)) ≤
      finrank k (LinearMap.ker (aeval (A - B ^ D) (g * h))) +
        ((N + 1) * ((N + 1) * (N * (D * defect B Z))) +
          2 * ((N + 1) * ((N + 1) * (defect A Z + D * defect B Z)))) := by
  have h1 := finrank_ker_le_add_rk_sub (aeval (compress hZC A - compress hZC B ^ D) h)
    (aeval (compress hZC (A - B ^ D)) h)
  have h2 := (rk_aeval_sub_aeval_le (compress hZC A - compress hZC B ^ D)
    (compress hZC (A - B ^ D)) hh).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (rk_shear_compress_le hZC A B D))))
  have h3 := finrank_ker_aeval_compress_le hZC (A - B ^ D) h (n := N + 1) (by omega)
  have h4 := defect_shear_le A B D Z
  have h4' : 2 * ((N + 1) * ((N + 1) * defect (A - B ^ D) Z)) ≤
      2 * ((N + 1) * ((N + 1) * (defect A Z + D * defect B Z))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4))
  have hK := finrank_add_le_of_disjoint
    (K₁ := LinearMap.ker (aeval (A - B ^ D) g))
    (K₂ := LinearMap.ker (aeval (A - B ^ D) h) ⊓ Z)
    (K := LinearMap.ker (aeval (A - B ^ D) (g * h)))
    (fun z hz => by
      rw [LinearMap.mem_ker] at hz ⊢
      rw [mul_comm g h, map_mul, mul_apply_eq_comp, hz, map_zero])
    (fun z hz => by
      rw [Submodule.mem_inf, LinearMap.mem_ker] at hz
      rw [LinearMap.mem_ker, map_mul, mul_apply_eq_comp, hz.1, map_zero])
    (hdisj.mono_right inf_le_right)
  omega

end Finite

namespace System

variable {σ : Setting.{u}} (S : System σ)

theorem bivariate_selection (f : σ.PolySeq) (η : ℝ)
    (hf : sSup (Set.range S.kerDensity) - η < S.kerDensity f)
    (V C : ∀ i, Submodule (σ.k i) (S.X i)) (hVC : ∀ i, IsCompl (V i) (C i))
    (hA : σ.Negl fun i => (defect (S.A i) (V i) : ℝ))
    (hB : σ.Negl fun i => (defect (S.B i) (V i) : ℝ))
    (hdisj : ∀ᶠ i in (σ.ω : Filter ℕ),
      Disjoint (LinearMap.ker (ev2 (S.A i) (S.B i) (f.1 i))) (V i)) :
    ∀ g : σ.PolySeq, (S.restrict V C hVC hA hB).kerDensity g < η := by
  intro g
  obtain ⟨N, hN⟩ := f.exists_boxLE₂ g
  have hneg : σ.Negl fun i => ((2 * (N * (N + 1) ^ 4 * rk (comm (S.A i) (S.B i))) +
      ((N + 1) * ((N + 1) * ((N + 1) * defect (S.A i) (V i)) + N * defect (S.B i) (V i)) +
        (N + 1) * (2 * N * defect (S.B i) (V i) + (N + 1) * ((N + 1) * defect (S.A i) (V i)))) :
          ℕ) : ℝ) := by
    refine (((S.comm_negl.const_mul (2 * (N * (N + 1) ^ 4) : ℝ) (by positivity)).add_fun
      (hA.const_mul (2 * (N + 1) ^ 3 : ℝ) (by positivity))).add_fun
      (hB.const_mul (3 * N * (N + 1) : ℝ) (by positivity))).mono
        (Eventually.of_forall fun i => le_of_eq ?_)
    push_cast
    ring
  have key : S.kerDensity f + (S.restrict V C hVC hA hB).kerDensity g ≤ S.kerDensity (f.mul g) := by
    refine Setting.add_limUnder_ratio_le
      (x := fun i => finrank (σ.k i) (LinearMap.ker (ev2 (S.A i) (S.B i) ((f.mul g).1 i))))
      (y := fun i => finrank (σ.k i) (LinearMap.ker (ev2 (S.A i) (S.B i) (f.1 i))))
      (z := fun i => finrank (σ.k i) (LinearMap.ker
        (ev2 (compress (hVC i) (S.A i)) (compress (hVC i) (S.B i)) (g.1 i))))
      (fun i => S.finrank_le_n i _) (fun i => S.finrank_le_n i _)
      (fun i => (Submodule.finrank_le _).trans ((Submodule.finrank_le _).trans (S.dim_le i)))
      hneg ?_
    filter_upwards [hN, hdisj] with i hi hd
    have h1 := finrank_ker_ev2_mul_ge (S.A i) (S.B i) hi.1 hi.2 (hVC i) hd
    exact_mod_cast h1
  have hs : S.kerDensity (f.mul g) ≤ sSup (Set.range S.kerDensity) :=
    le_csSup S.bddAbove_kerDensity ⟨_, rfl⟩
  linarith

theorem univariate_selection (D : ℕ) (g : σ.PolySeq1) (γ : ℝ)
    (hg : sSup (Set.range (S.kerDensity1 D)) - γ < S.kerDensity1 D g)
    (V C : ∀ i, Submodule (σ.k i) (S.X i)) (hVC : ∀ i, IsCompl (V i) (C i))
    (hA : σ.Negl fun i => (defect (S.A i) (V i) : ℝ))
    (hB : σ.Negl fun i => (defect (S.B i) (V i) : ℝ))
    (hdisj : ∀ᶠ i in (σ.ω : Filter ℕ),
      Disjoint (LinearMap.ker (Polynomial.aeval (S.A i - S.B i ^ D) (g.1 i))) (V i)) :
    ∀ h : σ.PolySeq1, (S.restrict V C hVC hA hB).kerDensity1 D h < γ := by
  intro h
  obtain ⟨N, hN⟩ := g.exists_natDegree_le₂ h
  have hneg : σ.Negl fun i => (((N + 1) * ((N + 1) * (N * (D * defect (S.B i) (V i)))) +
      2 * ((N + 1) * ((N + 1) * (defect (S.A i) (V i) + D * defect (S.B i) (V i)))) : ℕ) : ℝ) := by
    refine ((hA.const_mul (2 * (N + 1) ^ 2 : ℝ) (by positivity)).add_fun
      (hB.const_mul ((N + 1) ^ 2 * N * D + 2 * (N + 1) ^ 2 * D : ℝ) (by positivity))).mono
        (Eventually.of_forall fun i => le_of_eq ?_)
    push_cast
    ring
  have key : S.kerDensity1 D g + (S.restrict V C hVC hA hB).kerDensity1 D h ≤
      S.kerDensity1 D (g.mul h) := by
    refine Setting.add_limUnder_ratio_le
      (x := fun i => finrank (σ.k i) (LinearMap.ker (aeval (S.A i - S.B i ^ D) ((g.mul h).1 i))))
      (y := fun i => finrank (σ.k i) (LinearMap.ker (aeval (S.A i - S.B i ^ D) (g.1 i))))
      (z := fun i => finrank (σ.k i) (LinearMap.ker
        (aeval (compress (hVC i) (S.A i) - compress (hVC i) (S.B i) ^ D) (h.1 i))))
      (fun i => S.finrank_le_n i _) (fun i => S.finrank_le_n i _)
      (fun i => (Submodule.finrank_le _).trans ((Submodule.finrank_le _).trans (S.dim_le i)))
      hneg ?_
    filter_upwards [hN, hdisj] with i hi hd
    have h1 := finrank_ker_aeval_mul_ge (S.A i) (S.B i) D hi.2 (hVC i) hd
    exact_mod_cast h1
  have hs : S.kerDensity1 D (g.mul h) ≤ sSup (Set.range (S.kerDensity1 D)) :=
    le_csSup (S.bddAbove_kerDensity1 D) ⟨_, rfl⟩
  linarith

end System

end

end B0038
