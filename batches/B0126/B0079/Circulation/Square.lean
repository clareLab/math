module

public import B0079.Matrix.Grouped
public import B0073.Matrix.Normalization

@[expose] public section

namespace B0079

open B0073 Finset Matrix Module
open scoped ComplexOrder

def HasPotentialProperty {V A : Type*} (ends : A → V × V) (d : ℝ) : Prop :=
  ∀ e, ∃ π : V → ℝ, π (ends e).1 - π (ends e).2 = d - 1 ∧
    ∀ a, a ≠ e → |π (ends a).2 - π (ends a).1| ≤ 1

theorem hasPotentialProperty_of_girth {V A : Type*} {ends : A → V × V} {g : ℕ} (hg : 2 ≤ g)
    (h : ∀ (n : ℕ) (c : Fin (n + 1) → A) (v : Fin (n + 1) → V), IsCycle ends c v → g ≤ n + 1) :
    HasPotentialProperty ends g := by
  intro e
  have hcyc : ∀ (n : ℕ) (c : Fin (n + 1) → A) (v : Fin (n + 1) → V), IsCycle ends c v →
      ∀ _i : Fin (n + 1), (g : ℝ) ≤ ∑ _k : Fin (n + 1), (1 : ℝ) := by
    intro n c v hc i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast h n c v hc
  obtain ⟨π, hπe, hπ⟩ := exists_potential (l := fun _ => (1 : ℝ)) (γ := fun _ => (g : ℝ))
    (fun _ => one_pos) hcyc e (by exact_mod_cast (by omega : 1 < g))
  exact ⟨π, hπe, hπ⟩

theorem sum_comp_le_of_injOn {α β : Type*} [Fintype β] (s : Finset α) (g : α → β)
    (hg : Set.InjOn g s) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) : ∑ a ∈ s, f (g a) ≤ ∑ b, f b := by
  classical
  rw [← Finset.sum_image fun x hx y hy h => hg hx hy h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hf b

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {Vg Seg Left Gr : Type*} [Fintype Vg] [DecidableEq Vg] [Fintype Seg] [DecidableEq Seg]
  [Fintype Left] [DecidableEq Left] [Fintype Gr] [DecidableEq Gr]

omit [DecidableEq Gr] in
theorem hermitianForm_le_of_potential {ends : Seg → Vg × Vg} {d : ℝ} (hd : 1 < d)
    (hpot : HasPotentialProperty ends d) (B : Seg → Matrix n n ℂ) (hB : IsCirculation ends B)
    (g : Seg → Gr) (hg : Function.Injective g) (R L : Gr → Matrix n n ℂ)
    (hL : ∀ w, (L w).PosSemidef) (hLs : ∑ w, L w = 1)
    (hRL : ∀ σ, IsFeasiblePair (B σ) (R (g σ)) (L (g σ))) (σ : Seg) (x : n → ℂ) :
    hermitianForm 1 ((B σ)ᴴ *ᵥ x) ≤
      ((d - 1)⁻¹) ^ 2 * ∑ τ ∈ univ.erase σ, hermitianForm (R (g τ)) x := by
  set y := (B σ)ᴴ *ᵥ x
  set s := hermitianForm 1 y
  set ρ := ∑ τ ∈ univ.erase σ, hermitianForm (R (g τ)) x
  obtain ⟨π, hπσ, hπ⟩ := hpot σ
  let φ : Matrix n n ℂ →+ ℂ :=
    { toFun := fun X => star x ⬝ᵥ (X *ᵥ y)
      map_zero' := by simp
      map_add' := fun X Y => by simp [add_mulVec, dotProduct_add] }
  have h1 := norm_le_of_potential (hB.map φ) (fun _ => 1) π σ
    (fun a ha => hπ a (Finset.ne_of_mem_erase ha)) (by rw [hπσ]; linarith)
  rw [hπσ] at h1
  have hρ0 : 0 ≤ ρ := Finset.sum_nonneg fun τ _ => hermitianForm_nonneg (hRL τ).1 x
  have hs0 : 0 ≤ s := hermitianForm_one_nonneg y
  have h2 : ∑ τ ∈ univ.erase σ, 1 * ‖φ (B τ)‖ ≤ √ρ * √s := by
    have hl : ∑ τ ∈ univ.erase σ, hermitianForm (L (g τ)) y ≤ s := by
      have := sum_comp_le_of_injOn (univ.erase σ) g hg.injOn (fun w => hermitianForm (L w) y)
        fun w => hermitianForm_nonneg (hL w) y
      rwa [← hermitianForm_sum univ L y, hLs] at this
    calc ∑ τ ∈ univ.erase σ, 1 * ‖φ (B τ)‖ ≤
          ∑ τ ∈ univ.erase σ, √(hermitianForm (R (g τ)) x) * √(hermitianForm (L (g τ)) y) :=
          Finset.sum_le_sum fun τ _ => by rw [one_mul]; exact (hRL τ).norm_le x y
      _ ≤ √ρ * √(∑ τ ∈ univ.erase σ, hermitianForm (L (g τ)) y) :=
          Real.sum_sqrt_mul_sqrt_le _ (fun τ => hermitianForm_nonneg (hRL τ).1 x)
            fun τ => hermitianForm_nonneg (hRL τ).2.1 y
      _ ≤ √ρ * √s := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) (Real.sqrt_nonneg _)
  have h3 : s ≤ ‖φ (B σ)‖ := by
    have e : φ (B σ) = star y ⬝ᵥ y := dotProduct_mulVec_eq_conjTranspose (B σ) x y
    rw [e]
    have : s = (star y ⬝ᵥ (1 *ᵥ y)).re := rfl
    rw [this, one_mulVec]
    exact Complex.re_le_norm _
  have hd1 : 0 < d - 1 := by linarith
  have h4 : (d - 1) * s ≤ √ρ * √s :=
    (mul_le_mul_of_nonneg_left h3 hd1.le).trans (h1.trans h2)
  rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hd1 2)]
  rcases hs0.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact hρ0
  · have hss := Real.sqrt_pos.2 h
    have e1 := Real.mul_self_sqrt hs0
    have e2 := Real.mul_self_sqrt hρ0
    have h5 : (d - 1) * √s ≤ √ρ := by
      have : (d - 1) * √s * √s ≤ √ρ * √s := by rw [mul_assoc, e1]; exact h4
      exact le_of_mul_le_mul_right this hss
    have h6 := mul_le_mul h5 h5 (mul_nonneg hd1.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have h7 : (d - 1) * √s * ((d - 1) * √s) = s * (d - 1) ^ 2 := by
      rw [show (d - 1) * √s * ((d - 1) * √s) = (d - 1) ^ 2 * (√s * √s) by ring, e1]
      ring
    linarith

theorem sum_hermitianForm_le_of_grouped {ends : Seg → Vg × Vg} {d : ℝ} (hd : 1 < d)
    (hpot : HasPotentialProperty ends d) (B : Left → Seg → Matrix n n ℂ)
    (hB : ∀ u, IsCirculation ends (B u)) (grp : Left → Seg → Gr)
    (hG1 : ∀ u, Function.Injective (grp u))
    (hG2 : ∀ u u' σ σ' τ τ', u ≠ u' → grp u σ = grp u' σ' → grp u τ = grp u' τ' →
      grp u σ = grp u τ)
    (R L : Gr → Matrix n n ℂ) (hR : ∀ w, (R w).PosSemidef) (hL : ∀ w, (L w).PosSemidef)
    (hRs : ∑ w, R w = 1) (hLs : ∑ w, L w = 1)
    (hRL : ∀ u σ, IsFeasiblePair (B u σ) (R (grp u σ)) (L (grp u σ))) (w : Gr) (x : n → ℂ) :
    ∑ p : {p : Left × Seg // grp p.1 p.2 = w}, hermitianForm 1 ((B p.1.1 p.1.2)ᴴ *ᵥ x) ≤
      ((d - 1)⁻¹) ^ 2 * hermitianForm 1 x := by
  set S := univ.filter fun p : Left × Seg => grp p.1 p.2 = w
  have e : ∑ p : {p : Left × Seg // grp p.1 p.2 = w},
      hermitianForm 1 ((B p.1.1 p.1.2)ᴴ *ᵥ x) = ∑ p ∈ S, hermitianForm 1 ((B p.1 p.2)ᴴ *ᵥ x) :=
    (Finset.sum_subtype S (fun p => by simp [S])
      (fun p : Left × Seg => hermitianForm 1 ((B p.1 p.2)ᴴ *ᵥ x))).symm
  rw [e]
  have hp : ∀ p ∈ S, hermitianForm 1 ((B p.1 p.2)ᴴ *ᵥ x) ≤
      ((d - 1)⁻¹) ^ 2 * ∑ τ ∈ univ.erase p.2, hermitianForm (R (grp p.1 τ)) x := fun p _ =>
    hermitianForm_le_of_potential hd hpot (B p.1) (hB p.1) (grp p.1) (hG1 p.1) R L hL hLs
      (hRL p.1) p.2 x
  refine (Finset.sum_le_sum hp).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [Finset.sum_sigma' S (fun p => univ.erase p.2)
    (fun p τ => hermitianForm (R (grp p.1 τ)) x)]
  have hinj : Set.InjOn (fun q : (_ : Left × Seg) × Seg => grp q.1.1 q.2)
      (S.sigma fun p => univ.erase p.2) := by
    rintro ⟨⟨u, σ⟩, τ⟩ hq ⟨⟨u', σ'⟩, τ'⟩ hq' heq
    rw [Finset.mem_coe, Finset.mem_sigma] at hq hq'
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true] at hq hq'
    simp only at heq
    by_cases hu : u = u'
    · subst hu
      have hσ : σ = σ' := hG1 u (hq.1.trans hq'.1.symm)
      have hτ : τ = τ' := hG1 u heq
      subst hσ hτ
      rfl
    · exact absurd (hG1 u (hG2 u u' σ σ' τ τ' hu (hq.1.trans hq'.1.symm) heq)) (Ne.symm hq.2)
  have := sum_comp_le_of_injOn _ _ hinj (fun w => hermitianForm (R w) x)
    fun w => hermitianForm_nonneg (hR w) x
  rwa [← hermitianForm_sum univ R x, hRs] at this

theorem det_conj_sum_le (K : Matrix n n ℂ) {ι : Type*} [Fintype ι] (Q : ι → Matrix n n ℂ)
    (hQ : ∀ a, (Q a).PosSemidef) {W : ℝ} (hW : ∑ a, (Q a).trace.re ≤ W) :
    (∑ a, K * Q a * Kᴴ).det.re ≤ (W / Fintype.card n) ^ Fintype.card n * (K * Kᴴ).det.re := by
  have hY : (∑ a, Q a).PosSemidef := posSemidef_sum univ fun a _ => hQ a
  rw [← Finset.sum_mul, ← Matrix.mul_sum, B0073.det_conj]
  have hKp : (K * Kᴴ).PosSemidef := posSemidef_self_mul_conjTranspose K
  rw [(re_mul_of_im_eq_zero (det_im_of_posSemidef hY) (det_im_of_posSemidef hKp)).1]
  refine mul_le_mul_of_nonneg_right ((det_re_le_of_posSemidef hY).trans ?_)
    (det_re_nonneg_of_posSemidef hKp)
  have htr : (∑ a, Q a).trace.re ≤ W := by
    rw [trace_sum, Complex.re_sum]
    exact hW
  have h0 : 0 ≤ (∑ a, Q a).trace.re := (Complex.nonneg_iff.1 hY.trace_nonneg).1
  exact pow_le_pow_left₀ (div_nonneg h0 (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right htr (Nat.cast_nonneg _)) _

theorem exists_grouped_step {ends : Seg → Vg × Vg} {d : ℝ} (hd : 1 < d)
    (hpot : HasPotentialProperty ends d) (A : Left → Seg → Matrix n n ℂ)
    (hA : ∀ u, IsCirculation ends (A u)) (grp : Left → Seg → Gr)
    (hG1 : ∀ u, Function.Injective (grp u))
    (hG2 : ∀ u u' σ σ' τ τ', u ≠ u' → grp u σ = grp u' σ' → grp u τ = grp u' τ' →
      grp u σ = grp u τ)
    (R L : Gr → Matrix n n ℂ) (hR : ∀ w, (R w).PosSemidef) (hL : ∀ w, (L w).PosSemidef)
    (hRL : ∀ u σ, IsFeasiblePair (A u σ) (R (grp u σ)) (L (grp u σ)))
    (hdR : (∑ w, R w).det ≠ 0) (hdL : (∑ w, L w).det ≠ 0) :
    ∃ R' L' : Gr → Matrix n n ℂ, (∀ w, (R' w).PosSemidef) ∧ (∀ w, (L' w).PosSemidef) ∧
      (∀ u σ, IsFeasiblePair (A u σ) (R' (grp u σ)) (L' (grp u σ))) ∧
      (∑ w, R' w).det.re ≤ (((d - 1)⁻¹ * ∑ w, (ncRank (fun p : {p : Left × Seg //
        grp p.1 p.2 = w} => Matrix.toLin' (A p.1.1 p.1.2)) : ℝ)) / Fintype.card n) ^
          Fintype.card n * (∑ w, R w).det.re ∧
      (∑ w, L' w).det.re ≤ (((d - 1)⁻¹ * ∑ w, (ncRank (fun p : {p : Left × Seg //
        grp p.1 p.2 = w} => Matrix.toLin' (A p.1.1 p.1.2)) : ℝ)) / Fintype.card n) ^
          Fintype.card n * (∑ w, L w).det.re := by
  set ν : Gr → ℝ := fun w => (ncRank (fun p : {p : Left × Seg // grp p.1 p.2 = w} =>
    Matrix.toLin' (A p.1.1 p.1.2)) : ℝ)
  have hRp : (∑ w, R w).PosSemidef := posSemidef_sum univ fun w _ => hR w
  have hLp : (∑ w, L w).PosSemidef := posSemidef_sum univ fun w _ => hL w
  obtain ⟨G, hRG, hG⟩ := exists_mul_conjTranspose_of_posSemidef hRp hdR
  obtain ⟨H, hLH, hH⟩ := exists_mul_conjTranspose_of_posSemidef hLp hdL
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have hHu : IsUnit H.det := isUnit_iff_ne_zero.2 hH
  have hHu' : IsUnit Hᴴ.det := by
    rw [det_conjTranspose, isUnit_iff_ne_zero]
    exact star_ne_zero.2 hH
  set B : Left → Seg → Matrix n n ℂ := fun u σ => G⁻¹ * A u σ * H⁻¹ᴴ
  set R₁ : Gr → Matrix n n ℂ := fun w => G⁻¹ * R w * G⁻¹ᴴ
  set L₁ : Gr → Matrix n n ℂ := fun w => H⁻¹ * L w * H⁻¹ᴴ
  have hRL₁ : ∀ u σ, IsFeasiblePair (B u σ) (R₁ (grp u σ)) (L₁ (grp u σ)) := fun u σ =>
    (hRL u σ).conj G⁻¹ H⁻¹
  have hinvsum : ∀ (K : Matrix n n ℂ) (X : Gr → Matrix n n ℂ), IsUnit K.det →
      ∑ w, X w = K * Kᴴ → ∑ w, K⁻¹ * X w * K⁻¹ᴴ = 1 := by
    intro K X hK hX
    rw [← Finset.sum_mul, ← Matrix.mul_sum, hX, ← Matrix.mul_assoc, nonsing_inv_mul K hK,
      Matrix.one_mul, ← conjTranspose_mul, nonsing_inv_mul K hK, conjTranspose_one]
  have hR₁s : ∑ w, R₁ w = 1 := hinvsum G R hGu hRG
  have hL₁s : ∑ w, L₁ w = 1 := hinvsum H L hHu hLH
  have hR₁ : ∀ w, (R₁ w).PosSemidef := fun w => (hR w).mul_mul_conjTranspose_same G⁻¹
  have hL₁ : ∀ w, (L₁ w).PosSemidef := fun w => (hL w).mul_mul_conjTranspose_same H⁻¹
  have hB : ∀ u, IsCirculation ends (B u) := fun u =>
    (hA u).map ((AddMonoidHom.mulRight H⁻¹ᴴ).comp (AddMonoidHom.mulLeft G⁻¹))
  have hBc : ∀ u, IsCirculation ends (fun σ => (B u σ)ᴴ) := fun u =>
    (hB u).map (conjTransposeAddEquiv n n ℂ).toAddMonoidHom
  set t : ℝ := (d - 1)⁻¹
  have ht : 0 < t := inv_pos.2 (by linarith)
  have h1 : ∀ w x, ∑ p : {p : Left × Seg // grp p.1 p.2 = w},
      hermitianForm 1 ((B p.1.1 p.1.2)ᴴ *ᵥ x) ≤ t ^ 2 * hermitianForm 1 x :=
    sum_hermitianForm_le_of_grouped hd hpot B hB grp hG1 hG2 R₁ L₁ hR₁ hL₁ hR₁s hL₁s hRL₁
  have h2 : ∀ w y, ∑ p : {p : Left × Seg // grp p.1 p.2 = w},
      hermitianForm 1 (B p.1.1 p.1.2 *ᵥ y) ≤ t ^ 2 * hermitianForm 1 y := fun w y => by
    have := sum_hermitianForm_le_of_grouped hd hpot (fun u σ => (B u σ)ᴴ) hBc grp hG1 hG2 L₁ R₁
      hL₁ hR₁ hL₁s hR₁s (fun u σ => IsFeasiblePair.conjTranspose (hRL₁ u σ)) w y
    simpa only [conjTranspose_conjTranspose] using this
  choose R₂ L₂ hR₂ hL₂ hpair hRtr hLtr using fun w =>
    exists_pair_of_bound (fun p : {p : Left × Seg // grp p.1 p.2 = w} => B p.1.1 p.1.2) ht
      (h1 w) (h2 w)
  have hνB : ∀ w, (ncRank (fun p : {p : Left × Seg // grp p.1 p.2 = w} =>
      Matrix.toLin' (B p.1.1 p.1.2)) : ℝ) ≤ ν w := fun w => by
    have := ncRank_comp_le (fun p : {p : Left × Seg // grp p.1 p.2 = w} =>
      Matrix.toLin' (A p.1.1 p.1.2)) (Matrix.toLin' H⁻¹ᴴ) (Matrix.toLin' G⁻¹)
    refine Nat.cast_le.2 (le_trans (le_of_eq ?_) this)
    congr 1
    funext p
    simp only [B, Matrix.toLin'_mul, LinearMap.comp_assoc]
  have hHH : H⁻¹ᴴ = Hᴴ⁻¹ := conjTranspose_nonsing_inv H
  have hGB : ∀ u σ, G * B u σ * Hᴴ = A u σ := fun u σ => by
    simp only [B]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv G hGu, Matrix.one_mul,
      Matrix.mul_assoc, hHH, nonsing_inv_mul _ hHu', Matrix.mul_one]
  refine ⟨fun w => G * R₂ w * Gᴴ, fun w => H * L₂ w * Hᴴ,
    fun w => (hR₂ w).mul_mul_conjTranspose_same G, fun w => (hL₂ w).mul_mul_conjTranspose_same H,
    fun u σ => (hGB u σ) ▸ (hpair (grp u σ) ⟨(u, σ), rfl⟩).conj G H, ?_, ?_⟩
  · rw [hRG]
    refine det_conj_sum_le G R₂ hR₂ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => (hRtr w).trans (mul_le_mul_of_nonneg_left (hνB w) ht.le)
  · rw [hLH]
    refine det_conj_sum_le H L₂ hL₂ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => (hLtr w).trans (mul_le_mul_of_nonneg_left (hνB w) ht.le)

omit [DecidableEq Vg] [Fintype Vg] [Fintype Seg] [DecidableEq Seg] [Fintype Left]
  [DecidableEq Left] [Fintype Gr] [DecidableEq Gr] in
theorem isFeasiblePair_gram_sum {ι : Type*} (X : ι → Matrix n n ℂ) (s : Finset ι) {a : ι}
    (ha : a ∈ s) : IsFeasiblePair (X a) (∑ b ∈ s, X b * (X b)ᴴ) 1 := by
  refine ⟨posSemidef_sum _ fun b _ => posSemidef_self_mul_conjTranspose _, PosSemidef.one,
    fun x y => ?_⟩
  rw [dotProduct_mulVec_eq_conjTranspose]
  refine (norm_dotProduct_sq_le _ y).trans
    (mul_le_mul_of_nonneg_right ?_ (hermitianForm_one_nonneg y))
  rw [← hermitianForm_mul_conjTranspose, hermitianForm_sum]
  exact Finset.single_le_sum
    (fun b _ => hermitianForm_nonneg (posSemidef_self_mul_conjTranspose (X b)) x) ha

theorem card_le_sum_ncRank_of_grouped {ends : Seg → Vg × Vg} {d : ℝ} (hd : 1 < d)
    (hpot : HasPotentialProperty ends d) (A : Left → Seg → Matrix n n ℂ)
    (hA : ∀ u, IsCirculation ends (A u)) (grp : Left → Seg → Gr)
    (hG1 : ∀ u, Function.Injective (grp u))
    (hG2 : ∀ u u' σ σ' τ τ', u ≠ u' → grp u σ = grp u' σ' → grp u τ = grp u' τ' →
      grp u σ = grp u τ)
    (hinj : ncRank (fun p : Left × Seg => Matrix.toLin' (A p.1 p.2)) = Fintype.card n) :
    (d - 1) * Fintype.card n ≤ ∑ w, (ncRank (fun p : {p : Left × Seg // grp p.1 p.2 = w} =>
      Matrix.toLin' (A p.1.1 p.1.2)) : ℝ) := by
  have hWν0 : 0 ≤ ∑ w, (ncRank (fun p : {p : Left × Seg // grp p.1 p.2 = w} =>
      Matrix.toLin' (A p.1.1 p.1.2)) : ℝ) := Finset.sum_nonneg fun w _ => Nat.cast_nonneg _
  generalize hWν : ∑ w, (ncRank (fun p : {p : Left × Seg // grp p.1 p.2 = w} =>
      Matrix.toLin' (A p.1.1 p.1.2)) : ℝ) = Wν at hWν0 ⊢
  generalize hm' : Fintype.card n = m
  have hd1 : 0 < d - 1 := by linarith
  have hW0 : 0 ≤ (d - 1)⁻¹ * Wν := mul_nonneg (inv_nonneg.2 hd1.le) hWν0
  suffices h : (m : ℝ) ≤ (d - 1)⁻¹ * Wν by
    calc (d - 1) * m ≤ (d - 1) * ((d - 1)⁻¹ * Wν) := mul_le_mul_of_nonneg_left h hd1.le
      _ = Wν := by rw [← mul_assoc, mul_inv_cancel₀ hd1.ne', one_mul]
  by_contra hlt
  rw [not_le] at hlt
  have hm : (0 : ℝ) < m := hW0.trans_lt hlt
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero] at hm
    exact lt_irrefl _ hm
  obtain ⟨q, hq⟩ : ∃ q : ℝ, (((d - 1)⁻¹ * Wν) / m) ^ m = q := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ pow_nonneg (div_nonneg hW0 hm.le) m
  have hq1 : q < 1 := hq ▸ pow_lt_one₀ (div_nonneg hW0 hm.le) ((div_lt_one hm).2 hlt) hm0
  have hr1 : q * q < 1 := by nlinarith
  obtain ⟨κ, hκ, hlow⟩ := exists_det_lower_bound (fun p : Left × Seg => A p.1 p.2)
    (fun p => grp p.1 p.2) hinj
  let Feas : (Gr → Matrix n n ℂ) → (Gr → Matrix n n ℂ) → Prop := fun R L =>
    (∀ w, (R w).PosSemidef) ∧ (∀ w, (L w).PosSemidef) ∧
      ∀ u σ, IsFeasiblePair (A u σ) (R (grp u σ)) (L (grp u σ))
  let val : (Gr → Matrix n n ℂ) → (Gr → Matrix n n ℂ) → ℝ := fun R L =>
    (∑ w, R w).det.re * (∑ w, L w).det.re
  have hval : ∀ R L, Feas R L → κ ≤ val R L := fun R L hF =>
    hlow R L hF.1 hF.2.1 fun p => hF.2.2 p.1 p.2
  obtain ⟨R₀, hR₀d⟩ : ∃ R₀ : Gr → Matrix n n ℂ, ∀ w, R₀ w =
      ∑ p ∈ univ.filter (fun p : Left × Seg => grp p.1 p.2 = w), A p.1 p.2 * (A p.1 p.2)ᴴ :=
    ⟨_, fun w => rfl⟩
  obtain ⟨L₀, hL₀d⟩ : ∃ L₀ : Gr → Matrix n n ℂ, ∀ w, L₀ w = 1 := ⟨_, fun w => rfl⟩
  have hF₀ : Feas R₀ L₀ := by
    refine ⟨fun w => ?_, fun w => ?_, fun u σ => ?_⟩
    · rw [hR₀d]
      exact posSemidef_sum _ fun p _ => posSemidef_self_mul_conjTranspose _
    · rw [hL₀d]
      exact PosSemidef.one
    · rw [hR₀d, hL₀d]
      have hmem : (u, σ) ∈ univ.filter (fun p : Left × Seg => grp p.1 p.2 = grp u σ) := by
        simp
      exact isFeasiblePair_gram_sum (a := (u, σ)) (fun p : Left × Seg => A p.1 p.2) _ hmem
  have hiter : ∀ k : ℕ, ∃ R L, Feas R L ∧ val R L ≤ (q * q) ^ k * val R₀ L₀ := by
    intro k
    induction k with
    | zero => exact ⟨R₀, L₀, hF₀, by rw [pow_zero, one_mul]⟩
    | succ k ih =>
      obtain ⟨R, L, hF, hFv⟩ := ih
      have hpos := hκ.trans_le (hval R L hF)
      have hdR : (∑ w, R w).det ≠ 0 := by
        intro h0
        simp only [val, h0, Complex.zero_re, zero_mul] at hpos
        exact lt_irrefl _ hpos
      have hdL : (∑ w, L w).det ≠ 0 := by
        intro h0
        simp only [val, h0, Complex.zero_re, mul_zero] at hpos
        exact lt_irrefl _ hpos
      obtain ⟨R', L', hR', hL', hRL', hdR', hdL'⟩ := exists_grouped_step hd hpot A hA grp hG1
        hG2 R L hF.1 hF.2.1 hF.2.2 hdR hdL
      rw [hWν, hm', hq] at hdR' hdL'
      have e1 : (∑ w, R' w).det.re ≤ q * (∑ w, R w).det.re := hdR'
      have e2 : (∑ w, L' w).det.re ≤ q * (∑ w, L w).det.re := hdL'
      refine ⟨R', L', ⟨hR', hL', hRL'⟩, ?_⟩
      have hRn := det_re_nonneg_of_posSemidef (posSemidef_sum univ fun w _ => hF.1 w)
      have hL'n := det_re_nonneg_of_posSemidef (posSemidef_sum univ fun w _ => hL' w)
      have h1 : val R' L' ≤ q * q * val R L := by
        calc val R' L' ≤ q * (∑ w, R w).det.re * (q * (∑ w, L w).det.re) :=
              mul_le_mul e1 e2 hL'n (mul_nonneg hq0 hRn)
          _ = q * q * val R L := by simp only [val]; ring
      calc val R' L' ≤ q * q * val R L := h1
        _ ≤ q * q * ((q * q) ^ k * val R₀ L₀) := mul_le_mul_of_nonneg_left hFv
            (mul_nonneg hq0 hq0)
        _ = (q * q) ^ (k + 1) * val R₀ L₀ := by ring
  have hv0 : 0 < val R₀ L₀ := hκ.trans_le (hval R₀ L₀ hF₀)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hκ hv0) hr1
  obtain ⟨R, L, hF, hFv⟩ := hiter k
  have := (hval R L hF).trans hFv
  rw [lt_div_iff₀ hv0] at hk
  exact absurd this (not_le.2 hk)

end B0079
