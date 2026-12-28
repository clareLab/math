module

public import B0174.Integer.Complex
public import B0174.Integer.Entries

@[expose] public section

namespace B0174

open Matrix Module B0038 Polynomial Statements

noncomputable section

universe u

variable {p : ℕ} [Fact p.Prime] {s h e : ℕ} [NeZero s]

theorem finrank_ker_shiftPerm_le (μ : ℂ) :
    finrank ℂ ↥(LinearMap.ker (toLin' (pmat ℂ fun v => some (shiftPerm s (planeCard p) v)) -
      algebraMap ℂ _ μ)) ≤ planeCard p := by
  set A := toLin' (pmat ℂ fun v => some (shiftPerm s (planeCard p) v)) with hAdef
  set W := LinearMap.ker (A - algebraMap ℂ _ μ) with hW
  have hpos : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have hA : ∀ (w : Fin s × Fin (planeCard p) → ℂ) x, A w x = w ((shiftPerm s _).symm x) := by
    intro w x
    rw [hAdef, Matrix.toLin'_apply, mulVec_pmat_equiv]
    rfl
  have hrel : ∀ v ∈ W, ∀ x, v ((shiftPerm s (planeCard p)).symm x) = μ * v x := by
    intro v hv x
    have := congrFun (LinearMap.mem_ker.mp hv) x
    simp only [LinearMap.sub_apply, Pi.sub_apply, Module.algebraMap_end_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, sub_eq_zero] at this
    rw [← this, hA]
  set φ : W →ₗ[ℂ] (Fin (planeCard p) → ℂ) :=
    LinearMap.funLeft ℂ ℂ (fun l : Fin (planeCard p) => ((⟨0, hpos⟩ : Fin s), l)) ∘ₗ W.subtype
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨v, hv⟩ hφ
    rw [LinearMap.mem_ker] at hφ
    have h0 : ∀ l, v (⟨0, hpos⟩, l) = 0 := fun l => congrFun hφ l
    rw [Submodule.mem_bot, Submodule.mk_eq_zero]
    by_cases hμ : μ = 0
    · funext y
      have := hrel v hv (shiftPerm s _ y)
      rwa [Equiv.symm_apply_apply, hμ, zero_mul] at this
    · have key : ∀ n (hn : n < s) l, v (⟨n, hn⟩, l) = 0 := by
        intro n
        induction n with
        | zero => intro hn l; exact h0 l
        | succ n ih =>
          intro hn l
          have hx : shiftPerm s (planeCard p) (⟨n, by omega⟩, l) = (⟨n + 1, hn⟩, l) :=
            Prod.ext (Fin.ext (by rw [shiftPerm_fst_val]; exact Nat.mod_eq_of_lt hn)) rfl
          have := hrel v hv (⟨n + 1, hn⟩, l)
          rw [← hx, Equiv.symm_apply_apply, ih (by omega) l, hx] at this
          exact (mul_eq_zero.mp this.symm).resolve_left hμ
      funext y
      exact key y.1 y.1.isLt y.2
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

theorem integer_graded_bound (hs : s = 2 * h) (hm : 2 * s ≤ planeCard p) {K : ℕ}
    (ω : Fin K ≃ gradedIndexType p s e) {M : ℕ} (hKM : K ≤ M)
    (T' X' Y' : Matrix (Fin M) (Fin M) ℂ) (h₁ : T' * X' = X' * T') (h₂ : T' * Y' = Y' * T')
    (r : ℕ)
    (hrT : (pad M (((intT p s e).map (Int.castRingHom ℂ)).submatrix ω ω) - T').rank ≤ r)
    (hrX : (pad M (((intX p s h e).map (Int.castRingHom ℂ)).submatrix ω ω) - X').rank ≤ r)
    (hrY : (pad M (((intY p s h e).map (Int.castRingHom ℂ)).submatrix ω ω) - Y').rank ≤ r) :
    ((s * planeCard p : ℕ) : ℝ) / 4 - 1 * (planeCard p : ℕ) / 2 - 1 * (3 * (675 * (s : ℝ) ^ 2)) ≤
      (6 * r : ℕ) * (54.5 + 144 * (6 * (27 * 39600 ^ 2))) := by
  have hTc : (intT p s e).map (Int.castRingHom ℂ) =
      pmat ℂ fun j => some (degreeShift (E := Fin e) (shiftPerm s (planeCard p)) j) :=
    pmat_map _
  have hXc : (intX p s h e).map (Int.castRingHom ℂ) =
      1 + pmat ℂ (gradedMap (E := Fin e) xStep (baseMap p s h)) := by
    have h1 : (1 : Matrix (gradedIndexType p s e) (gradedIndexType p s e) ℤ).map
        (Int.castRingHom ℂ) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    rw [intX, Matrix.map_add _ (map_add (Int.castRingHom ℂ)), h1, pmat_map]
    rfl
  have hYc : (intY p s h e).map (Int.castRingHom ℂ) =
      1 + pmat ℂ (gradedMap (E := Fin e) yStep (baseMap p s h)) := by
    have h1 : (1 : Matrix (gradedIndexType p s e) (gradedIndexType p s e) ℤ).map
        (Int.castRingHom ℂ) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    rw [intY, Matrix.map_add _ (map_add (Int.castRingHom ℂ)), h1, pmat_map]
    rfl
  set j : (Fin 1 → Monomial → Fin s × Fin (planeCard p) → ℂ) →ₗ[ℂ] (Fin M → ℂ) :=
    embedGraded ω hKM ∘ₗ LinearMap.proj 0 with hj
  set q : (Fin M → ℂ) →ₗ[ℂ] (Fin 1 → Monomial → Fin s × Fin (planeCard p) → ℂ) :=
    LinearMap.pi fun _ => projectGraded ω hKM with hq
  have hqj : q ∘ₗ j = LinearMap.id := by
    refine LinearMap.ext fun w => funext fun c => ?_
    have hc : c = 0 := Subsingleton.elim _ _
    subst hc
    have := LinearMap.congr_fun (projectGraded_embedGraded ω hKM) (w 0)
    simpa [hq, hj] using this
  have hconj : ∀ G : Module.End ℂ (Monomial → Fin s × Fin (planeCard p) → ℂ),
      j ∘ₗ piMap 1 G ∘ₗ q = embedGraded ω hKM ∘ₗ G ∘ₗ projectGraded ω hKM := fun G => rfl
  set B : Fin 5 → Module.End ℂ (Fin s × Fin (planeCard p) → ℂ) :=
    fun i => toLin' (pmat ℂ (baseMap p s h i)) with hBdef
  have hB0 : B 0 = 1 := by
    show toLin' (pmat ℂ some) = 1
    rw [pmat_some, Matrix.toLin'_one]
    rfl
  have hT : toLin' (pad M (((intT p s e).map (Int.castRingHom ℂ)).submatrix ω ω)) ∘ₗ j =
      j ∘ₗ piMap 1 (diagMap (toLin' (pmat ℂ fun v => some (shiftPerm s (planeCard p) v)))) := by
    rw [hTc]
    refine LinearMap.ext fun w => ?_
    have := LinearMap.congr_fun (toLin'_pad_shift_comp ω hKM (E := Fin e)
      (shiftPerm s (planeCard p))) (w 0)
    simp only [hj, LinearMap.comp_apply, LinearMap.proj_apply, piMap_apply] at this ⊢
    exact this
  have hZQ : ∀ S : Module.End ℂ (Monomial → Fin s × Fin (planeCard p) → ℂ),
      (embedGraded ω hKM ∘ₗ (1 + S) ∘ₗ projectGraded ω hKM) * padPart ω hKM = 0 := by
    intro S
    refine LinearMap.ext fun u => ?_
    have := LinearMap.congr_fun (projectGraded_padPart ω hKM) u
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
    simp [this]
  have hQZ : ∀ S : Module.End ℂ (Monomial → Fin s × Fin (planeCard p) → ℂ),
      padPart ω hKM * (embedGraded ω hKM ∘ₗ (1 + S) ∘ₗ projectGraded ω hKM) = 0 := by
    intro S
    refine LinearMap.ext fun u => ?_
    have := LinearMap.congr_fun (padPart_embedGraded ω hKM) ((1 + S) (projectGraded ω hKM u))
    simpa [mul_apply_eq_comp] using this
  have h0 : (unipotentToNilpotent ℂ).eval 0 = 0 := by
    rw [unipotentToNilpotent_eq]
    simp
    norm_num
  have h1 : (unipotentToNilpotent ℂ).eval 1 = 0 := by
    rw [unipotentToNilpotent_eq]
    simp
  have haeval : ∀ S : Module.End ℂ (Monomial → Fin s × Fin (planeCard p) → ℂ), S ^ 5 = 0 →
      aeval (embedGraded ω hKM ∘ₗ (1 + S) ∘ₗ projectGraded ω hKM + padPart ω hKM)
        (unipotentToNilpotent ℂ) = j ∘ₗ piMap 1 S ∘ₗ q := by
    intro S hS
    rw [aeval_add_idempotent _ _ (hZQ S) (hQZ S) (padPart_padPart ω hKM) _ h0 h1, hconj,
      unipotentToNilpotent, aeval_conj_X_mul _ _ (projectGraded_embedGraded ω hKM),
      ← unipotentToNilpotent, aeval_one_add_unipotentToNilpotent _ hS]
  have hX : aeval (toLin' (pad M (((intX p s h e).map (Int.castRingHom ℂ)).submatrix ω ω)))
      (unipotentToNilpotent ℂ) = j ∘ₗ piMap 1 (shiftX B) ∘ₗ q := by
    rw [hXc, toLin'_pad_one_add_pmat ω hKM xStep (baseMap p s h) (shiftX B)
      (fun g t' => shiftXFun_eq_stepSum B hB0 g t')]
    exact haeval _ (shiftX_pow_five B)
  have hY : aeval (toLin' (pad M (((intY p s h e).map (Int.castRingHom ℂ)).submatrix ω ω)))
      (unipotentToNilpotent ℂ) = j ∘ₗ piMap 1 (shiftY B) ∘ₗ q := by
    rw [hYc, toLin'_pad_one_add_pmat ω hKM yStep (baseMap p s h) (shiftY B)
      (fun g t' => shiftYFun_eq_stepSum B hB0 g t')]
    exact haeval _ (shiftY_pow_five B)
  have hcomm : ∀ P Q : Matrix (Fin M) (Fin M) ℂ, P * Q = Q * P →
      toLin' P * toLin' Q = toLin' Q * toLin' P := by
    intro P Q hPQ
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
      ← Matrix.toLin'_mul, hPQ]
  have hrk : ∀ P Q : Matrix (Fin M) (Fin M) ℂ, (P - Q).rank ≤ r →
      rk (toLin' Q - toLin' P) ≤ r := by
    intro P Q hPQ
    rw [rk_sub_comm]
    have e : toLin' P - toLin' Q = toLin' (P - Q) := (map_sub _ _ _).symm
    rw [e]
    exact hPQ
  have key := graded_shift_bound_aeval 1 le_rfl j q hqj
    (toLin' (pmat ℂ fun v => some (shiftPerm s (planeCard p) v))) B hB0
    (6 * (27 * 39600 ^ 2)) (3 * (675 * (s : ℝ) ^ 2)) (by positivity)
    (fun W => baseMap_hypothesis hs hm W) (planeCard p) finrank_ker_shiftPerm_le
    _ _ _ hT (unipotentToNilpotent ℂ) 6 (by norm_num) (natDegree_unipotentToNilpotent ℂ) hX hY
    (toLin' T') (toLin' X') (toLin' Y') (hcomm _ _ h₁) (hcomm _ _ h₂) r (hrk _ _ hrT)
    (hrk _ _ hrX) (hrk _ _ hrY)
  have hd : finrank ℂ (Fin s × Fin (planeCard p) → ℂ) = s * planeCard p := by simp
  rw [hd] at key
  exact_mod_cast key

theorem card_filter_submatrix_row {ι : Type*} [Fintype ι] {K : ℕ} (ω : Fin K ≃ ι)
    (Z : Matrix ι ι ℤ) (i : Fin K) :
    (Finset.univ.filter fun j => Z.submatrix ω ω i j ≠ 0).card =
      (Finset.univ.filter fun j => Z (ω i) j ≠ 0).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp ω (fun j => if Z (ω i) j ≠ 0 then 1 else 0)

theorem card_filter_submatrix_col {ι : Type*} [Fintype ι] {K : ℕ} (ω : Fin K ≃ ι)
    (Z : Matrix ι ι ℤ) (j : Fin K) :
    (Finset.univ.filter fun i => Z.submatrix ω ω i j ≠ 0).card =
      (Finset.univ.filter fun i => Z i (ω j) ≠ 0).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp ω (fun i => if Z i (ω j) ≠ 0 then 1 else 0)

omit [NeZero s] in
theorem card_gradedIndexType : Fintype.card (gradedIndexType p s e) = 11 * s * planeCard p + e := by
  simp [gradedIndexType, card_monomial, mul_assoc]

end

end B0174
