module

public import B0078.Twist.Obstruction
public import B0078.Main

@[expose] public section

open Module Matrix

namespace B0078

noncomputable section

namespace KMod

variable {d₀ d₁ : ℕ}

def twistCoord (d₀ d₁ : ℕ) :
    ((Fin 3 → Fin d₀ → ℂ) × (Fin 3 → Fin d₁ → ℂ)) ≃ₗ[ℂ] (Fin (3 * d₀ + 3 * d₁) → ℂ) where
  toFun x a := Sum.elim (fun p => x.1 p.1 p.2) (fun p => x.2 p.1 p.2)
    (twistIdx d₀ d₁ a)
  invFun v := (fun i r => v ((twistIdx d₀ d₁).symm (Sum.inl (i, r))),
    fun i r => v ((twistIdx d₀ d₁).symm (Sum.inr (i, r))))
  map_add' x y := by
    funext a
    simp only [Pi.add_apply]
    cases twistIdx d₀ d₁ a <;> rfl
  map_smul' c x := by
    funext a
    simp only [Pi.smul_apply, RingHom.id_apply]
    cases twistIdx d₀ d₁ a <;> rfl
  left_inv x := by
    refine Prod.ext (funext fun i => funext fun r => ?_) (funext fun i => funext fun r => ?_)
    · simp [Equiv.apply_symm_apply]
    · simp [Equiv.apply_symm_apply]
  right_inv v := by
    funext a
    rcases h : twistIdx d₀ d₁ a with ⟨i, r⟩ | ⟨i, r⟩
    · simp only [h, Sum.elim_inl]
      rw [← h, Equiv.symm_apply_apply]
    · simp only [h, Sum.elim_inr]
      rw [← h, Equiv.symm_apply_apply]

lemma twistCoord_comp_symm (x : (Fin 3 → Fin d₀ → ℂ) × (Fin 3 → Fin d₁ → ℂ)) :
    twistCoord d₀ d₁ x ∘ (twistIdx d₀ d₁).symm =
      Sum.elim (fun p => x.1 p.1 p.2) (fun p => x.2 p.1 p.2) := by
  funext b
  simp [twistCoord, Equiv.apply_symm_apply]

lemma kron_one_mulVec {d : ℕ} (Q : Matrix (Fin 3) (Fin 3) ℂ) (f : Fin 3 × Fin d → ℂ)
    (p : Fin 3 × Fin d) :
    (kroneckerMap (· * ·) Q (1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ f) p = ∑ j, Q p.1 j * f (j, p.2) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single p.2]
  · simp
  · intro b _ hb
    simp [Matrix.one_apply_ne (Ne.symm hb)]
  · simp

lemma glue_mulVec {e₀ e₁ : ℕ} (Y : Rep ℂ e₀ e₁) (f : Fin 3 × Fin e₀ → ℂ) (p : Fin 3 × Fin e₁) :
    ((Matrix.of fun p q => if p.1 = q.1 then Y p.1 p.2 q.2 else 0 :
        Matrix (Fin 3 × Fin e₁) (Fin 3 × Fin e₀) ℂ) *ᵥ f) p = ∑ s, Y p.1 p.2 s * f (p.1, s) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, of_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma twistCoord_arr (Q : Matrix (Fin 3) (Fin 3) ℂ) (Y : Rep ℂ d₀ d₁) (j : Fin 3)
    (x : (twist Q (Rep.toKMod Y)).V₀) :
    twistCoord d₀ d₁ ((twist Q (Rep.toKMod Y)).arr j x) =
      Rep.twist Q Y j *ᵥ twistCoord d₀ d₁ x := by
  funext a
  simp only [Rep.twist, submatrix_mulVec_equiv, twistCoord_comp_symm,
    Function.comp_apply]
  change Sum.elim _ _ (twistIdx d₀ d₁ a) = _
  generalize twistIdx d₀ d₁ a = b
  rcases fin3_cases j with rfl | rfl | rfl
  · rw [show twistBlock Q Y 0 = 1 from rfl, one_mulVec]
    rfl
  · rw [show twistBlock Q Y 1 = fromBlocks (diagonal fun p => ((p.1 : ℕ) : ℂ)) 0 0
      (diagonal fun p => ((p.1 : ℕ) : ℂ)) from rfl, fromBlocks_mulVec]
    rcases b with ⟨i, r⟩ | ⟨i, r⟩
    · change ((i : ℕ) : ℂ) • x.1 i r = _
      simp [mulVec_diagonal]
    · change ((i : ℕ) : ℂ) • x.2 i r = _
      simp [mulVec_diagonal]
  · rw [show twistBlock Q Y 2 = fromBlocks (kroneckerMap (· * ·) Q 1) 0
      (Matrix.of fun p q => if p.1 = q.1 then Y p.1 p.2 q.2 else 0)
      (kroneckerMap (· * ·) Q 1) from rfl, fromBlocks_mulVec]
    rcases b with ⟨i, r⟩ | ⟨i, r⟩
    · change qm Q _ x.1 i r = _
      rw [qm_apply]
      simp only [Sum.elim_inl, zero_mulVec, add_zero, kron_one_mulVec,
        Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    · change (qm Q _ x.2 i + Matrix.toLin' (Y i) (x.1 i)) r = _
      rw [qm_apply]
      simp only [Sum.elim_inr, Pi.add_apply, kron_one_mulVec, glue_mulVec, Function.comp_apply,
        Sum.elim_inl, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.toLin'_apply]
      simp only [mulVec, dotProduct]
      rw [add_comm]

def isoTwistRep (Q : Matrix (Fin 3) (Fin 3) ℂ) (Y : Rep ℂ d₀ d₁) :
    Iso (Rep.toKMod (Rep.twist Q Y)) (twist Q (Rep.toKMod Y)) where
  e₀ := (twistCoord d₀ d₁).symm
  e₁ := (twistCoord d₀ d₁).symm
  comm j := LinearMap.ext fun v => by
    apply (twistCoord d₀ d₁).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [twistCoord_arr, LinearEquiv.apply_symm_apply]
    rfl

end KMod

open KMod Curve

variable {d₀ d₁ e₀ e₁ : ℕ}

def isoTwistM (Q : Matrix (Fin 3) (Fin 3) ℂ) :
    Iso (Rep.toKMod (Rep.twist Q M)) (twist Q Mk) :=
  (isoTwistRep Q M).trans (twistIso Q isoM)

def isoTwistN (Q : Matrix (Fin 3) (Fin 3) ℂ) :
    Iso (Rep.toKMod (Rep.twist Q N)) (twist Q Nk) :=
  (isoTwistRep Q N).trans (twistIso Q isoN)

def isoTwistMZ (Q : Matrix (Fin 3) (Fin 3) ℂ) (k : ℕ) {z₀ z₁ : ℕ} (Z : Rep ℂ z₀ z₁) :
    Iso (Rep.toKMod (Rep.sum (Rep.copies k (Rep.twist Q M)) Z))
      (sum (copies k (twist Q Mk)) (Rep.toKMod Z)) :=
  (Rep.isoSum _ _).trans (((Rep.isoCopies _ k).trans ((isoTwistM Q).copiesCongr k)).sumCongr
    (Iso.refl _))

def isoTwistNZ (Q : Matrix (Fin 3) (Fin 3) ℂ) (k : ℕ) {z₀ z₁ : ℕ} (Z : Rep ℂ z₀ z₁) :
    Iso (Rep.toKMod (Rep.sum (Rep.copies k (Rep.twist Q N)) Z))
      (sum (copies k (twist Q Nk)) (Rep.toKMod Z)) :=
  (Rep.isoSum _ _).trans (((Rep.isoCopies _ k).trans ((isoTwistN Q).copiesCongr k)).sumCongr
    (Iso.refl _))

theorem kroneckerAgreeOnFiniteTests : Statements.KroneckerAgreeOnFiniteTests := by
  intro m t T
  obtain ⟨Q, hQ, hC⟩ := exists_parameter (fun l => Rep.toKMod (T l)) Mk.V₀ Nk.V₀
  refine ⟨Q, hQ, fun X => ?_, fun X => ?_, fun l => ?_, fun k hk {z₀ z₁} Z h => ?_⟩
  · rw [Rep.finrank_hom, Rep.finrank_hom,
      (isoTwistM Q).hdim_right, (isoTwistN Q).hdim_right]
    exact twist_hom_order_in Q _
  · rw [Rep.finrank_hom, Rep.finrank_hom,
      (isoTwistM Q).hdim_left, (isoTwistN Q).hdim_left]
    exact twist_hom_order_out Q _
  · obtain ⟨h1, h2⟩ := twist_hom_dims (Rep.toKMod (T l)) Q (hC l).1 (hC l).2
    refine ⟨?_, ?_⟩
    · rw [Rep.finrank_hom, Rep.finrank_hom,
        (isoTwistM Q).hdim_right, (isoTwistN Q).hdim_right]
      exact h1
    · rw [Rep.finrank_hom, Rep.finrank_hom,
        (isoTwistM Q).hdim_left, (isoTwistN Q).hdim_left]
      exact h2
  · obtain ⟨W', ⟨s⟩⟩ := OrbitClosure.exists_ses_of_degenerates h
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    exact (twist_no_ses hQ n (Rep.toKMod Z) W').false
      (s.ofIso (isoTwistNZ Q (n + 1) Z) ((isoTwistMZ Q (n + 1) Z).sumCongr (Iso.refl _))
        (Iso.refl _))

end

end B0078
