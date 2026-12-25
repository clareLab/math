module

public import B0039.Action.Displacement
public import B0039.Embedding.Gibbs
public import B0039.Hadamard.Hull
public import B0039.Hadamard.Ultralimit

@[expose] public section

namespace B0039

open Topology Filter Set Real

noncomputable section

instance countable_freeGroup {ι : Type*} [Countable ι] : Countable (FreeGroup ι) :=
  Function.Surjective.countable (f := FreeGroup.mk) fun x =>
    Quot.inductionOn x fun L => ⟨L, rfl⟩

theorem l2_gen_bound {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {X : Type}
    [MetricSpace X] (σ : Equiv.Perm V) (f : V → X) {a : ℝ}
    (h : ∀ x, dist (f x) (f (σ.symm x)) ^ 2 ≤ a) :
    dist (L2Fin.of f) (L2Fin.permHom σ (L2Fin.of f)) ^ 2 ≤ a := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  rw [L2Fin.dist_sq, div_le_iff₀ hcard]
  calc ∑ v, dist ((L2Fin.of f).val v) ((L2Fin.permHom σ (L2Fin.of f)).val v) ^ 2
      ≤ ∑ _v : V, a := Finset.sum_le_sum fun v _ => by
        rw [L2Fin.permHom_val, L2Fin.of_val, L2Fin.of_val]
        exact h v
    _ = a * Fintype.card V := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

abbrev ApproxSpace (m : ℕ → ℕ) (X : ℕ → HadamardSpace) (n : ℕ) : Type :=
  L2Fin (Fin (m n + 1)) (X n)

theorem sofic_action_of_entropyEnergyComparison {C : ℝ} (hCpos : 0 < C)
    (hC : EntropyEnergyComparison C)
    (Γ : Type) [Group Γ] [Countable Γ] (hΓ : IsSofic Γ) (ι : Type) [Countable ι] (s : ι → Γ)
    (c : ι → ℝ) (hgen : Subgroup.closure (Set.range s) = ⊤) (hc1 : ∀ i, 1 ≤ c i)
    (hsum : Summable fun i => (2 : ℝ) ^ (1 - c i)) (hsum' : ∑' i, (2 : ℝ) ^ (1 - c i) ≤ 1 / 2) :
    ∃ (X : HadamardSpace) (_ : TopologicalSpace.SeparableSpace X) (ρ : Γ →* (X ≃ᵢ X)) (o : X),
      (∀ i, dist o (ρ (s i) o) ^ 2 ≤ c i) ∧
      Summable (fun g => (2 : ℝ) ^ (-(4 * C) * dist o (ρ g o) ^ 2)) ∧
      ∑' g, (2 : ℝ) ^ (-(4 * C) * dist o (ρ g o) ^ 2) ≤ (2 : ℝ) ^ (4 * C) := by
  classical
  set K := 4 * C with hKdef
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨m, σ, I, hinact, hker, hnonker⟩ := exists_sofic_approximations hΓ s
  have hplace : ∀ n, ∃ (X : HadamardSpace) (f : Fin (m n + 1) → X),
      (∀ i x, dist (f x) (f (σ n (FreeGroup.of i) x)) ^ 2 ≤ c i) ∧
      ∀ x, ∑ y, (2 : ℝ) ^ (-K * dist (f x) (f y) ^ 2) ≤ (2 : ℝ) ^ K := by
    intro n
    let τ : ι → Equiv.Perm (Fin (m n + 1)) := fun i => σ n (FreeGroup.of i)
    have hI : ∑ i ∈ I n, (2 : ℝ) ^ (1 - c i) ≤ 1 / 2 :=
      (hsum.sum_le_tsum _ fun i _ => (Real.rpow_pos_of_pos two_pos _).le).trans hsum'
    obtain ⟨X, f, hf1, hf2⟩ := exists_hadamard_map_of_kraft hCpos hC (edgeLength (I n) τ c)
      (edgeLength_symm _ _ _) (fun x y h => one_le_edgeLength _ _ hc1 h)
      (fun x => le_of_eq (edgeLength_diag _ _ _ x).symm)
      (kraft_edgeLength _ _ _ hI)
    refine ⟨X, f, fun i x => ?_, hf2⟩
    by_cases hx : x = τ i x
    · show dist (f x) (f (τ i x)) ^ 2 ≤ c i
      rw [← hx, dist_self]
      linarith [hc1 i]
    · by_cases hi : i ∈ I n
      · exact (hf1 x (τ i x) hx).trans (edgeLength_le _ _ _ hi hx)
      · exfalso
        apply hx
        show x = σ n (FreeGroup.of i) x
        rw [hinact n i hi]
        rfl
  choose X f hgenf hrow using hplace
  let ρY : ∀ n, FreeGroup ι →* (ApproxSpace m X n ≃ᵢ ApproxSpace m X n) := fun n =>
    L2Fin.permHom.comp (σ n)
  let p : ∀ n, ApproxSpace m X n := fun n => L2Fin.of (f n)
  have hpath : ∀ w, ∃ L, 0 ≤ L ∧ ∀ n x, dist (f n x) (f n ((σ n w).symm x)) ≤ L := by
    intro w
    obtain ⟨L, hL0, hL⟩ := path_bound c w
    exact ⟨L, hL0, fun n x => hL (Fin (m n + 1)) (σ n) (X n) (f n) (hgenf n) x⟩
  have hdisp : ∀ w, ∃ L, 0 ≤ L ∧ ∀ n,
      dist (ρY n w (p n)) (p n) ^ 2 ≤ L ^ 2 * permDist (σ n w) 1 := by
    intro w
    obtain ⟨L, hL0, hL⟩ := hpath w
    exact ⟨L, hL0, fun n => l2_displacement (σ n w) (f n) (hL n)⟩
  have hρ : ∀ w, ∃ B, ∀ n, dist (ρY n w (p n)) (p n) ≤ B := by
    intro w
    obtain ⟨L, hL0, hL⟩ := hdisp w
    refine ⟨L, fun n => ?_⟩
    have h1 := hL n
    have h2 := permDist_le_one (σ n w) 1
    have h3 : dist (ρY n w (p n)) (p n) ^ 2 ≤ L ^ 2 := by nlinarith [sq_nonneg L]
    exact (sq_le_sq₀ dist_nonneg hL0).1 h3
  let act : FreeGroup ι →* (ULim p ≃ᵢ ULim p) := ULim.actHom ρY hρ
  let b : BSeq p := ⟨p, ⟨0, fun n => by simp⟩⟩
  let o : ULim p := ULim.mk b
  have hact : ∀ w, dist (act w o) o = dist (ULim.actSeq ρY hρ w b) b := by
    intro w
    show dist (ULim.actHom ρY hρ w (ULim.mk b)) (ULim.mk b) = _
    rw [ULim.actHom_mk, ULim.dist_mk]
  have hactlim : ∀ w, Tendsto (fun n => dist (ρY n w (p n)) (p n)) uf (𝓝 (dist (act w o) o)) := by
    intro w
    rw [hact]
    exact BSeq.tendsto_dist _ _
  have hfix : ∀ w, FreeGroup.lift s w = 1 → act w o = o := by
    intro w hw
    obtain ⟨L, hL0, hL⟩ := hdisp w
    have hsq : Tendsto (fun n => √(L ^ 2 * permDist (σ n w) 1)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto _).comp ((hker w hw).const_mul (L ^ 2))
      rw [mul_zero, Real.sqrt_zero] at h
      exact h
    have hlim : Tendsto (fun n => dist (ρY n w (p n)) (p n)) uf (𝓝 0) := by
      refine tendsto_uf_of_tendsto (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hsq)
      exact dist_le_of_sq_le (hL n)
    exact dist_eq_zero.1 (tendsto_nhds_unique (hactlim w) hlim)
  set S : Set (ULim p) := Set.range fun g : FreeGroup ι => act g o with hSdef
  have hS : S.Countable := Set.countable_range _
  have hSmaps : ∀ g, MapsTo (act g) S S := by
    rintro g _ ⟨g', rfl⟩
    exact ⟨g * g', by
      show act (g * g') o = act g (act g' o)
      rw [map_mul, IsometryEquiv.mul_apply]⟩
  have hZmaps : ∀ g, MapsTo (act g) (hull S) (hull S) := fun g =>
    mapsTo_hull (act g).isometry (hSmaps g)
  have hNfix : ∀ w, FreeGroup.lift s w = 1 → ∀ z ∈ hull S, act w z = z := by
    intro w hw
    refine fixes_hull (act w).isometry ?_
    rintro _ ⟨g, rfl⟩
    have hconj : FreeGroup.lift s (g⁻¹ * w * g) = 1 := by
      rw [map_mul, map_mul, hw, mul_one, map_inv, inv_mul_cancel]
    show act w (act g o) = act g o
    rw [← IsometryEquiv.mul_apply, ← map_mul,
      show w * g = g * (g⁻¹ * w * g) by group, map_mul, IsometryEquiv.mul_apply,
      hfix _ hconj]
  let ρZ : FreeGroup ι →* (hull S ≃ᵢ hull S) := restrictHom act (hull S) hZmaps
  have hπ : Function.Surjective (FreeGroup.lift s) :=
    FreeGroup.lift_surjective_iff_closure_range_eq_top.2 hgen
  have hkerle : (FreeGroup.lift s).ker ≤ ρZ.ker := by
    intro w hw
    rw [MonoidHom.mem_ker] at hw ⊢
    exact IsometryEquiv.ext fun z => Subtype.ext (hNfix w hw z z.2)
  let ρΓ : Γ →* (hull S ≃ᵢ hull S) :=
    (FreeGroup.lift s).liftOfSurjective hπ ⟨ρZ, hkerle⟩
  have hρΓ : ∀ w, ρΓ (FreeGroup.lift s w) = ρZ w := fun w =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ w
  have ho : o ∈ hull S :=
    subset_hull S ⟨1, (congrArg (fun e : ULim p ≃ᵢ ULim p => e o) (map_one act)).trans rfl⟩
  let o' : hull S := ⟨o, ho⟩
  have hdist : ∀ w, dist o' (ρΓ (FreeGroup.lift s w) o') = dist o (act w o) := by
    intro w
    rw [hρΓ]
    rfl
  obtain ⟨wl, hwl⟩ : ∃ wl : Γ → FreeGroup ι, ∀ g, FreeGroup.lift s (wl g) = g :=
    ⟨Function.surjInv hπ, Function.surjInv_eq hπ⟩
  have hdistg : ∀ g, dist o' (ρΓ g o') = dist o (act (wl g) o) := by
    intro g
    rw [← hdist, hwl]
  have hgenb : ∀ i, dist o' (ρΓ (s i) o') ^ 2 ≤ c i := by
    intro i
    rw [← FreeGroup.lift_apply_of (f := s), hdist, dist_comm]
    have hlim := (hactlim (FreeGroup.of i)).pow 2
    refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    rw [dist_comm]
    refine l2_gen_bound (σ n (FreeGroup.of i)) (f n) fun x => ?_
    have h := hgenf n i ((σ n (FreeGroup.of i)).symm x)
    rwa [Equiv.apply_symm_apply, dist_comm] at h
  have hfinite : ∀ E : Finset Γ, ∑ g ∈ E, (2 : ℝ) ^ (-K * dist o' (ρΓ g o') ^ 2) ≤
      (2 : ℝ) ^ K := by
    intro E
    simp only [hdistg, dist_comm o]
    have hlim : Tendsto (fun n => ∑ g ∈ E, (2 : ℝ) ^ (-K * dist (ρY n (wl g) (p n)) (p n) ^ 2))
        uf (𝓝 (∑ g ∈ E, (2 : ℝ) ^ (-K * dist (act (wl g) o) o ^ 2))) := by
      refine tendsto_finsetSum _ fun g _ => ?_
      refine ((continuous_const.rpow continuous_id fun _ => Or.inl two_ne_zero).tendsto _).comp ?_
      exact ((hactlim (wl g)).pow 2).const_mul (-K)
    have hbad : Tendsto (fun n => (2 : ℝ) ^ K + E.card * ∑ g ∈ E, ∑ g' ∈ E,
        if g ≠ g' then 1 - permDist (σ n (wl g) * (σ n (wl g'))⁻¹) 1 else 0) atTop
        (𝓝 ((2 : ℝ) ^ K + E.card * ∑ g ∈ E, ∑ g' ∈ E, if g ≠ g' then (0 : ℝ) else 0)) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_finsetSum _ fun g _ =>
        tendsto_finsetSum _ fun g' _ => ?_))
      split_ifs with hne
      · have hw : FreeGroup.lift s (wl g * (wl g')⁻¹) ≠ 1 := by
          rw [map_mul, map_inv, hwl, hwl]
          intro h
          exact hne (mul_inv_eq_one.1 h)
        have h := (hnonker _ hw).const_sub 1
        simp only [sub_self] at h
        refine h.congr fun n => ?_
        rw [map_mul, map_inv]
      · exact tendsto_const_nhds
    simp only [ite_self, Finset.sum_const_zero, mul_zero, add_zero] at hbad
    refine le_of_tendsto_of_tendsto hlim (tendsto_uf_of_tendsto hbad)
      (Eventually.of_forall fun n => ?_)
    beta_reduce
    have h1 := orbit_sum_le hK0 (f n) (hrow n) E fun g => σ n (wl g)
    have h2 := bad_card_le E fun g => σ n (wl g)
    have h3 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
    have h4 : ∑ g ∈ E, (2 : ℝ) ^ (-K * dist (ρY n (wl g) (p n)) (p n) ^ 2) =
        ∑ g ∈ E, (2 : ℝ) ^ (-K * dist (L2Fin.of (f n))
          (L2Fin.permHom (σ n (wl g)) (L2Fin.of (f n))) ^ 2) :=
      Finset.sum_congr rfl fun g _ => by
        show _ = (2 : ℝ) ^ (-K * dist (p n) (ρY n (wl g) (p n)) ^ 2)
        rw [dist_comm]
    rw [h4]
    nlinarith
  have hnn : ∀ g, 0 ≤ (2 : ℝ) ^ (-K * dist o' (ρΓ g o') ^ 2) := fun g =>
    (Real.rpow_pos_of_pos two_pos _).le
  have hsumm : Summable fun g => (2 : ℝ) ^ (-K * dist o' (ρΓ g o') ^ 2) :=
    summable_of_sum_le hnn hfinite
  exact ⟨hullSpace S, separableSpace_hullSpace hS, ρΓ, o', hgenb, hsumm,
    hsumm.tsum_le_of_sum_le hfinite⟩

end

end B0039
