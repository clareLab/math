module

public import B0169.TranscendenceDegree
public import B0169.PencilSpecialisation
public import B0169.RankFactorisation

@[expose] public section

namespace B0169

open MvPolynomial Module Matrix

universe u

variable {F : Type u} {Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] {m : ℕ}

noncomputable def directionalDerivative (u w : Fin m → Ω) (g : MvPolynomial (Fin m) F) : Ω :=
  ∑ k, w k * aeval u (pderiv k g)

theorem directionalDerivative_add (u w : Fin m → Ω) (g h : MvPolynomial (Fin m) F) :
    directionalDerivative u w (g + h) =
      directionalDerivative u w g + directionalDerivative u w h := by
  simp [directionalDerivative, mul_add, Finset.sum_add_distrib]

theorem directionalDerivative_sub (u w : Fin m → Ω) (g h : MvPolynomial (Fin m) F) :
    directionalDerivative u w (g - h) =
      directionalDerivative u w g - directionalDerivative u w h := by
  simp [directionalDerivative, mul_sub, Finset.sum_sub_distrib]

theorem directionalDerivative_sum {ι : Type*} (s : Finset ι) (u w : Fin m → Ω)
    (g : ι → MvPolynomial (Fin m) F) :
    directionalDerivative u w (∑ i ∈ s, g i) = ∑ i ∈ s, directionalDerivative u w (g i) := by
  simp only [directionalDerivative, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem directionalDerivative_mul (u w : Fin m → Ω) (g h : MvPolynomial (Fin m) F) :
    directionalDerivative u w (g * h) =
      aeval u g * directionalDerivative u w h + aeval u h * directionalDerivative u w g := by
  simp only [directionalDerivative, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem directionalDerivative_C (u w : Fin m → Ω) (c : F) :
    directionalDerivative u w (C c : MvPolynomial (Fin m) F) = 0 := by
  simp [directionalDerivative]

theorem directionalDerivative_X (u w : Fin m → Ω) (l : Fin m) :
    directionalDerivative u w (X l : MvPolynomial (Fin m) F) = w l := by
  classical
  simp [directionalDerivative, pderiv_X, Pi.single_apply]

variable {τ : Type*} [Fintype τ]

theorem map_directionalDerivative_mul {a b c : Type*} [Fintype b] (u w : Fin m → Ω)
    (Y : Matrix a b (MvPolynomial (Fin m) F)) (Z : Matrix b c (MvPolynomial (Fin m) F)) :
    (Y * Z).map (directionalDerivative u w) =
      Y.map (directionalDerivative u w) * Z.map (aeval u) +
        Y.map (aeval u) * Z.map (directionalDerivative u w) := by
  ext i k
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, directionalDerivative_sum,
    directionalDerivative_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem map_directionalDerivative_smul {a b : Type*} (u w : Fin m → Ω)
    (g : MvPolynomial (Fin m) F) (Z : Matrix a b (MvPolynomial (Fin m) F)) :
    (g • Z).map (directionalDerivative u w) =
      directionalDerivative u w g • Z.map (aeval u) +
        aeval u g • Z.map (directionalDerivative u w) := by
  ext i k
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    directionalDerivative_mul]
  ring

theorem map_directionalDerivative_sub {a b : Type*} (u w : Fin m → Ω)
    (Y Z : Matrix a b (MvPolynomial (Fin m) F)) :
    (Y - Z).map (directionalDerivative u w) =
      Y.map (directionalDerivative u w) - Z.map (directionalDerivative u w) := by
  ext i k
  simp [directionalDerivative_sub]

theorem map_aeval_mul {a b c : Type*} [Fintype b] (u : Fin m → Ω)
    (Y : Matrix a b (MvPolynomial (Fin m) F)) (Z : Matrix b c (MvPolynomial (Fin m) F)) :
    (Y * Z).map (aeval u) = Y.map (aeval u) * Z.map (aeval u) := by
  ext i k
  simp [Matrix.mul_apply]

omit [Fintype τ] in
theorem map_aeval_pencil (M : Fin m → Matrix τ τ F) (u : Fin m → Ω) :
    (∑ k, (X k : MvPolynomial (Fin m) F) • (M k).map (C : F →+* MvPolynomial (Fin m) F)).map
        (aeval u) =
      ∑ k, u k • (M k).map (algebraMap F Ω) := by
  ext i j
  simp [Matrix.sum_apply]

omit [Fintype τ] in
theorem map_directionalDerivative_pencil (M : Fin m → Matrix τ τ F) (u w : Fin m → Ω) :
    (∑ k, (X k : MvPolynomial (Fin m) F) • (M k).map (C : F →+* MvPolynomial (Fin m) F)).map
        (directionalDerivative u w) = ∑ k, w k • (M k).map (algebraMap F Ω) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    directionalDerivative_sum, directionalDerivative_mul, directionalDerivative_C,
    directionalDerivative_X, aeval_C]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem rank_le_two_mul_of_directionalDerivative [DecidableEq τ] (M : Fin m → Matrix τ τ F)
    (u w : Fin m → Ω)
    (hw : ∀ g : MvPolynomial (Fin m) F, aeval u g = 0 → directionalDerivative u w g = 0) :
    (∑ k, w k • (M k).map (algebraMap F Ω)).rank ≤
      2 * (∑ k, u k • (M k).map (algebraMap F Ω)).rank := by
  classical
  set Nu := ∑ k, u k • (M k).map (algebraMap F Ω) with hNu
  set Nw := ∑ k, w k • (M k).map (algebraMap F Ω) with hNw
  set G : Matrix τ τ (MvPolynomial (Fin m) F) :=
    ∑ k, (X k : MvPolynomial (Fin m) F) • (M k).map (C : F →+* MvPolynomial (Fin m) F) with hG
  have hGu : G.map (aeval u) = Nu := map_aeval_pencil M u
  have hGw : G.map (directionalDerivative u w) = Nw := map_directionalDerivative_pencil M u w
  obtain ⟨I, J, hdet⟩ := exists_submatrix_det_ne_zero Nu
  set Gs := G.submatrix I J with hGs
  set U := G.submatrix id J * adjugate Gs with hU
  set V := G.submatrix I id with hV
  set d := Gs.det with hd
  have hGsu : Gs.map (aeval u) = Nu.submatrix I J := by
    ext a b
    exact congrFun (congrFun hGu (I a)) (J b)
  have hCu : (G.submatrix id J).map (aeval u) = Nu.submatrix id J := by
    ext a b
    exact congrFun (congrFun hGu a) (J b)
  have hVu : V.map (aeval u) = Nu.submatrix I id := by
    ext a b
    exact congrFun (congrFun hGu (I a)) b
  have hdu : aeval u d = (Nu.submatrix I J).det := by
    rw [← hGsu]
    exact RingHom.map_det (aeval u).toRingHom Gs
  have hd0 : aeval u d ≠ 0 := by
    rw [hdu]
    exact hdet
  have hadj : (adjugate Gs).map (aeval u) = adjugate (Nu.submatrix I J) := by
    rw [← hGsu]
    exact RingHom.map_adjugate (aeval u).toRingHom Gs
  have hUu : U.map (aeval u) = Nu.submatrix id J * adjugate (Nu.submatrix I J) := by
    rw [hU, map_aeval_mul, hCu, hadj]
  have hfac : aeval u d • Nu = U.map (aeval u) * V.map (aeval u) := by
    rw [hdu, hUu, hVu]
    exact det_smul_eq_mul_adjugate_mul Nu I J hdet
  have hZ : (d • G - U * V).map (aeval u) = 0 := by
    have e : (d • G - U * V).map (aeval u) =
        aeval u d • G.map (aeval u) - U.map (aeval u) * V.map (aeval u) := by
      ext i k
      simp [Matrix.mul_apply]
    rw [e, hGu, hfac, sub_self]
  have hZw : (d • G - U * V).map (directionalDerivative u w) = 0 := by
    ext i k
    exact hw _ (congrFun (congrFun hZ i) k)
  rw [map_directionalDerivative_sub, map_directionalDerivative_smul,
    map_directionalDerivative_mul, hGu, hGw, sub_eq_zero] at hZw
  set Ud := U.map (directionalDerivative u w)
  set Vd := V.map (directionalDerivative u w)
  set Ue := U.map (aeval u)
  set Ve := V.map (aeval u)
  have key : aeval u d • Nw =
      (Ud - (directionalDerivative u w d / aeval u d) • Ue) * Ve + Ue * Vd := by
    have h1 : aeval u d • Nw = Ud * Ve + Ue * Vd - directionalDerivative u w d • Nu := by
      rw [← hZw]
      abel
    rw [h1, Matrix.sub_mul, Matrix.smul_mul, ← hfac, smul_smul, div_mul_cancel₀ _ hd0]
    abel
  rw [← rank_smul_of_ne_zero hd0 Nw, key]
  refine (rank_add_le_add _ _).trans ?_
  have r1 := (rank_mul_le_right (Ud - (directionalDerivative u w d / aeval u d) • Ue) Ve).trans
    (rank_le_card_height Ve)
  have r2 := (rank_mul_le_left Ue Vd).trans (rank_le_card_width Ue)
  rw [Fintype.card_fin] at r1 r2
  omega

theorem exists_trdeg_le_finrank_tangent (u : Fin m → Ω) :
    ∃ s : ℕ, Algebra.trdeg F (Algebra.adjoin F (Set.range u)) = s ∧
      ∃ T : Submodule Ω (Fin m → Ω), s ≤ finrank Ω T ∧
        ∀ w ∈ T, ∀ g : MvPolynomial (Fin m) F, aeval u g = 0 →
          directionalDerivative u w g = 0 := by
  classical
  let grad : {g : MvPolynomial (Fin m) F // aeval u g = 0} → (Fin m → Ω) :=
    fun g k => aeval u (pderiv k g.1)
  obtain ⟨κ, a, -, hspan, hli⟩ := exists_linearIndependent' Ω grad
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  set r := Fintype.card κ
  let g : Fin r → MvPolynomial (Fin m) F := fun i => (a (e.symm i)).1
  have hg : ∀ i, aeval u (g i) = 0 := fun i => (a (e.symm i)).2
  have hind : LinearIndependent Ω fun i k => aeval u (pderiv k (g i)) :=
    hli.comp e.symm e.symm.injective
  obtain ⟨s, hs, hsr⟩ := trdeg_add_card_le (F := F) u g hg hind
  refine ⟨s, hs, ?_⟩
  let L : Matrix (Fin r) (Fin m) Ω := Matrix.of fun i k => aeval u (pderiv k (g i))
  refine ⟨LinearMap.ker L.mulVecLin, ?_, ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
    have h2 : finrank Ω (LinearMap.range L.mulVecLin) ≤ r :=
      (Submodule.finrank_le _).trans_eq (by simp)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    rw [Fintype.card_fin] at hsr
    omega
  · intro w hw f hf
    have hmem : grad ⟨f, hf⟩ ∈ Submodule.span Ω (Set.range fun i => grad (a (e.symm i))) := by
      have h1 : Set.range (fun i => grad (a (e.symm i))) = Set.range (grad ∘ a) :=
        (e.symm.surjective.range_comp (grad ∘ a))
      rw [h1, hspan]
      exact Submodule.subset_span ⟨⟨f, hf⟩, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hmem
    have hw' : ∀ i, ∑ k, aeval u (pderiv k (g i)) * w k = 0 := by
      intro i
      have := congrFun (LinearMap.mem_ker.1 hw) i
      simpa [L, Matrix.mulVec, dotProduct] using this
    have hcoord : ∀ k, aeval u (pderiv k f) = ∑ i, c i * aeval u (pderiv k (g i)) := by
      intro k
      have := congrFun hc k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      exact this.symm
    simp only [directionalDerivative, hcoord, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hw' i
    calc ∑ k, w k * (c i * aeval u (pderiv k (g i)))
        = c i * ∑ k, aeval u (pderiv k (g i)) * w k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [this, mul_zero]

theorem exists_trdeg_eq_four_mul_lt_rank [DecidableEq τ] (M : Fin m → Matrix τ τ F)
    (hM : HasPencilSlopeGT (fun k => (M k).map (algebraMap F Ω)) 8) {u : Fin m → Ω}
    (hu : u ≠ 0) : ∃ s : ℕ, Algebra.trdeg F (Algebra.adjoin F (Set.range u)) = s ∧
      4 * s < (∑ k, u k • (M k).map (algebraMap F Ω)).rank := by
  obtain ⟨s, hs, T, hsT, hT⟩ := exists_trdeg_le_finrank_tangent (F := F) u
  refine ⟨s, hs, ?_⟩
  by_cases hT0 : T = ⊥
  · rw [hT0, finrank_bot] at hsT
    have hs0 : s = 0 := by omega
    have hspan : Submodule.span Ω {u} ≠ ⊥ := by
      rw [Ne, Submodule.span_singleton_eq_bot]
      exact hu
    obtain ⟨v, hv, hlt⟩ := hM _ hspan
    beta_reduce at hlt
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have e : ∑ k, (c • u) k • (M k).map (algebraMap F Ω) =
        c • ∑ k, u k • (M k).map (algebraMap F Ω) := by
      simp [Finset.smul_sum, smul_smul]
    rw [e, finrank_span_singleton hu] at hlt
    have := rank_smul_le c (∑ k, u k • (M k).map (algebraMap F Ω))
    omega
  · obtain ⟨w, hw, hlt⟩ := hM T hT0
    beta_reduce at hlt
    have h2 := rank_le_two_mul_of_directionalDerivative M u w (hT w hw)
    omega

end B0169
