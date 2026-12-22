module

public import B0038.Blocks.CurveLevel
public import B0038.Algebra.ShearEval

@[expose] public section

namespace B0038

open Module Polynomial Filter

universe u

noncomputable section

section Finite

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem genBound_mono {J L d d' N N' : ℕ} (hd : d ≤ d') (hN : N ≤ N') :
    genBound J L d N ≤ genBound J L d' N' := by
  unfold genBound
  gcongr

theorem ev2_shearX [FiniteDimensional k V] (T U : Module.End k V) (D : ℕ) :
    ev2 T U (C X + X ^ D : k[X][X]) = T + U ^ D := by
  rw [ev2_add, ev2_C, aeval_X, ev2_X_pow]

theorem curve_commApprox_level [FiniteDimensional k V] (A B : Module.End k V) (D : ℕ) (hD : 1 ≤ D)
    (P : k[X][X]) (hP : P.Monic) (hd : 0 < P.natDegree) (H : ℕ)
    (hH : ∀ b, (P.coeff b).natDegree ≤ H) (J : ℕ) (G : k[X]) (hG : G.Monic)
    (hHL : H + 1 ≤ G.natDegree) (κ : ℕ)
    (hK : ∀ f : k[X][X], f ≠ 0 → f.natDegree < P.natDegree →
      (∀ b, (f.coeff b).natDegree < G.natDegree) →
      finrank k ↥(LinearMap.ker (ev2 (A - B ^ D) B f) ⊓
        LinearMap.ker (ev2 (A - B ^ D) B P)) ≤ κ)
    (α β : Prop)
    (hα : α → ∀ j, 1 ≤ j → j ≤ J → IsUnit (AdjoinRoot.mk ((P.map (AdjoinRoot.mk G)) ^ j)
      ((C X + X ^ D : k[X][X]).map (AdjoinRoot.mk G))))
    (hβ : β → ∀ j, 1 ≤ j → j ≤ J → IsUnit (AdjoinRoot.mk ((P.map (AdjoinRoot.mk G)) ^ j)
      ((X : k[X][X]).map (AdjoinRoot.mk G)))) :
    ∃ A' B' : Module.End k V, A' * B' = B' * A' ∧ (α → IsUnit A') ∧ (β → IsUnit B') ∧
      G.natDegree * rk (A - A') ≤ (1 + D * H) * finrank k V + G.natDegree *
        (rk (ev2 (A - B ^ D) B P ^ J) + J * (genBound J G.natDegree P.natDegree (H + P.natDegree) *
          rk (comm A B) + κ + G.natDegree * P.natDegree)) ∧
      G.natDegree * rk (B - B') ≤ (1 + D * H) * finrank k V + G.natDegree *
        (rk (ev2 (A - B ^ D) B P ^ J) + J * (genBound J G.natDegree P.natDegree (H + P.natDegree) *
          rk (comm A B) + κ + G.natDegree * P.natDegree)) := by
  classical
  obtain ⟨Bs, T', U', hc, hT', hU', hdim, hunit⟩ :=
    curve_one_level (A - B ^ D) B P hP hd H hH J G hG hHL κ hK
  rw [comm_shear] at hdim
  obtain ⟨C₀, hBC⟩ := Submodule.exists_isCompl Bs
  have hdimC := Submodule.finrank_add_eq_of_isCompl hBC
  have h₁ : IsCompl Bs (⊥ ⊔ C₀) := by rwa [bot_sup_eq]
  have h₂ : IsCompl (⊥ : Submodule k V) (Bs ⊔ C₀) := by
    rw [hBC.sup_eq_top]; exact isCompl_bot_top
  have hC : IsCompl C₀ (Bs ⊔ ⊥) := by rw [sup_bot_eq]; exact hBC.symm
  have hcomm : (T' + U' ^ D) * U' = U' * (T' + U' ^ D) := by
    rw [add_mul, mul_add, hc, ← pow_succ, ← pow_succ']
  have g2 : ∀ F : Module.End k V, rk (F ∘ₗ (⊥ : Submodule k V).subtype -
      (⊥ : Submodule k V).subtype ∘ₗ (1 : Module.End k (⊥ : Submodule k V))) = 0 :=
    fun F => Nat.le_zero.1 ((rk_le_finrank_dom _).trans_eq (finrank_bot k V))
  refine ⟨dsum h₁ h₂ hC (T' + U' ^ D) 1, dsum h₁ h₂ hC U' 1, dsum_mul_comm h₁ h₂ hC hcomm rfl,
    fun h => isUnit_dsum h₁ h₂ hC (by
      have := hunit _ (hα h)
      rwa [ev2_shearX] at this) isUnit_one,
    fun h => isUnit_dsum h₁ h₂ hC (by
      have := hunit _ (hβ h)
      rwa [ev2_X] at this) isUnit_one, ?_, ?_⟩
  · have g1 := rk_sub_dsum_le_comp h₁ h₂ hC A (T' + U' ^ D) 1
    have e1 : A ∘ₗ Bs.subtype - Bs.subtype ∘ₗ (T' + U' ^ D) =
        ((A - B ^ D) ∘ₗ Bs.subtype - Bs.subtype ∘ₗ T') +
          ((B ^ D) ∘ₗ Bs.subtype - Bs.subtype ∘ₗ U' ^ D) :=
      LinearMap.ext fun x => by
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add]
        abel
    have g3 := rk_add_le ((A - B ^ D) ∘ₗ Bs.subtype - Bs.subtype ∘ₗ T')
      ((B ^ D) ∘ₗ Bs.subtype - Bs.subtype ∘ₗ U' ^ D)
    rw [← e1] at g3
    have g4 := rk_pow_comp_sub_le Bs.subtype B U' D
    have g5 := g2 A
    have g6 : G.natDegree * rk (A ∘ₗ (⊥ : Submodule k V).subtype - (⊥ : Submodule k V).subtype ∘ₗ
        (1 : Module.End k (⊥ : Submodule k V))) = 0 := by rw [g5, mul_zero]
    have hU'' : rk (B ∘ₗ Bs.subtype - Bs.subtype ∘ₗ U') * G.natDegree ≤ H * finrank k Bs :=
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hd)).trans hU'
    have m1 := Nat.mul_le_mul_left D hU''
    have m2 := Nat.mul_le_mul_left G.natDegree g4
    have hBs := Submodule.finrank_le Bs
    have m3 := Nat.mul_le_mul_left (D * H) hBs
    have m4 := Nat.mul_le_mul_left G.natDegree (show finrank k C₀ ≤
        rk (ev2 (A - B ^ D) B P ^ J) + J * (genBound J G.natDegree P.natDegree (H + P.natDegree) *
          rk (comm A B) + κ + G.natDegree * P.natDegree) by omega)
    have m5 := Nat.mul_le_mul_left G.natDegree (g1.trans (Nat.add_le_add_right
      (Nat.add_le_add_right g3 _) _))
    have e2 : G.natDegree * (rk ((A - B ^ D) ∘ₗ Bs.subtype - Bs.subtype ∘ₗ T') +
        rk ((B ^ D) ∘ₗ Bs.subtype - Bs.subtype ∘ₗ U' ^ D) +
          rk (A ∘ₗ (⊥ : Submodule k V).subtype - (⊥ : Submodule k V).subtype ∘ₗ
            (1 : Module.End k (⊥ : Submodule k V))) + finrank k C₀) =
        rk ((A - B ^ D) ∘ₗ Bs.subtype - Bs.subtype ∘ₗ T') * G.natDegree +
          G.natDegree * rk ((B ^ D) ∘ₗ Bs.subtype - Bs.subtype ∘ₗ U' ^ D) +
          G.natDegree * rk (A ∘ₗ (⊥ : Submodule k V).subtype - (⊥ : Submodule k V).subtype ∘ₗ
            (1 : Module.End k (⊥ : Submodule k V))) + G.natDegree * finrank k C₀ := by ring
    have e3 : G.natDegree * (D * rk (B ∘ₗ Bs.subtype - Bs.subtype ∘ₗ U')) =
        D * (rk (B ∘ₗ Bs.subtype - Bs.subtype ∘ₗ U') * G.natDegree) := by ring
    have e4 : (1 + D * H) * finrank k V = finrank k V + D * H * finrank k V := by ring
    have e5 : D * (H * finrank k Bs) = D * H * finrank k Bs := by ring
    omega
  · have g1 := rk_sub_dsum_le_comp h₁ h₂ hC B U' 1
    have g5 := g2 B
    have g6 : G.natDegree * rk (B ∘ₗ (⊥ : Submodule k V).subtype - (⊥ : Submodule k V).subtype ∘ₗ
        (1 : Module.End k (⊥ : Submodule k V))) = 0 := by rw [g5, mul_zero]
    have hU'' : rk (B ∘ₗ Bs.subtype - Bs.subtype ∘ₗ U') * G.natDegree ≤ H * finrank k Bs :=
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hd)).trans hU'
    have hBs := Submodule.finrank_le Bs
    have m3 := Nat.mul_le_mul_left H hBs
    have m3' : H * finrank k V ≤ (1 + D * H) * finrank k V := Nat.mul_le_mul_right _ (by nlinarith)
    have m4 := Nat.mul_le_mul_left G.natDegree (show finrank k C₀ ≤
        rk (ev2 (A - B ^ D) B P ^ J) + J * (genBound J G.natDegree P.natDegree (H + P.natDegree) *
          rk (comm A B) + κ + G.natDegree * P.natDegree) by omega)
    have m5 := Nat.mul_le_mul_left G.natDegree g1
    have e2 : G.natDegree * (rk (B ∘ₗ Bs.subtype - Bs.subtype ∘ₗ U') +
          rk (B ∘ₗ (⊥ : Submodule k V).subtype - (⊥ : Submodule k V).subtype ∘ₗ
            (1 : Module.End k (⊥ : Submodule k V))) + finrank k C₀) =
        rk (B ∘ₗ Bs.subtype - Bs.subtype ∘ₗ U') * G.natDegree +
          G.natDegree * rk (B ∘ₗ (⊥ : Submodule k V).subtype - (⊥ : Submodule k V).subtype ∘ₗ
            (1 : Module.End k (⊥ : Submodule k V))) + G.natDegree * finrank k C₀ := by ring
    omega

end Finite

namespace System

variable {σ : Setting.{u}} (S : System σ)

theorem curve_blocks (D H Nd J : ℕ) (hD : 1 ≤ D) (γ : ℝ) (P : ∀ i, (σ.k i)[X][X])
    (hP : ∀ᶠ i in (σ.ω : Filter ℕ), (P i).Monic ∧ 1 ≤ (P i).natDegree ∧ (P i).natDegree ≤ Nd ∧
      (∀ b, ((P i).coeff b).natDegree ≤ H) ∧ Irreducible (P i) ∧
      (σ.α → ¬ P i ∣ C Polynomial.X + Polynomial.X ^ D) ∧ (σ.β → ¬ P i ∣ Polynomial.X))
    (hPJ : σ.Negl fun i => (rk (ev2 (S.A i - S.B i ^ D) (S.B i) (P i) ^ J) : ℝ))
    (hγ : ∀ h : σ.PolySeq1, S.kerDensity1 D h ≤ γ) (L : ℕ)
    (hL : (2 * Nd + D + 1) * (H + 1) + 1 ≤ L) (ε : ℝ) (hε : 0 < ε) :
    S.HasCommApprox ((1 + D * H) / L + J * γ + (J + 1) * ε) := by
  classical
  have hγ0 : 0 ≤ γ := by
    obtain ⟨one, -⟩ : ∃ one : σ.PolySeq1, ∀ i, one.1 i = 1 :=
      ⟨⟨fun _ => 1, ⟨0, Eventually.of_forall fun _ => ⟨by simp, one_ne_zero⟩⟩⟩, fun _ => rfl⟩
    exact (S.kerDensity1_mem_Icc D one).1.trans (hγ one)
  have hkersmall : ∀ᶠ i in (σ.ω : Filter ℕ), ∀ f : (σ.k i)[X][X], f ≠ 0 →
      f.natDegree < (P i).natDegree → (∀ b, (f.coeff b).natDegree < L) →
      (finrank (σ.k i) ↥(LinearMap.ker (ev2 (S.A i - S.B i ^ D) (S.B i) f) ⊓
        LinearMap.ker (ev2 (S.A i - S.B i ^ D) (S.B i) (P i))) : ℝ) ≤ (γ + ε) * σ.n i := by
    by_contra hcon
    obtain ⟨f, hf⟩ := Setting.exists_seq_of_not_eventually
      (fun i (f : (σ.k i)[X][X]) => f ≠ 0 ∧ f.natDegree < (P i).natDegree ∧
        (∀ b, (f.coeff b).natDegree < L) ∧ (γ + ε) * σ.n i <
          finrank (σ.k i) ↥(LinearMap.ker (ev2 (S.A i - S.B i ^ D) (S.B i) f) ⊓
            LinearMap.ker (ev2 (S.A i - S.B i ^ D) (S.B i) (P i)))) (fun _ => 0)
      (fun h => hcon (by
        filter_upwards [h] with i hi f h1 h2 h3
        exact not_lt.1 fun h4 => hi f ⟨h1, h2, h3, h4⟩))
    obtain ⟨hh, hhdef⟩ : ∃ hh : σ.PolySeq1, ∀ i, hh.1 i = (P i).resultant (f i) :=
      ⟨⟨fun i => (P i).resultant (f i), ⟨(Nd + Nd) * (L + H), by
        filter_upwards [hP, hf] with i hPi hfi
        obtain ⟨hm, -, hdN, hH, hirr, -, -⟩ := hPi
        obtain ⟨hf0, hfd, hfc, -⟩ := hfi
        exact ⟨(natDegree_resultant_le (P i) (f i) (L + H) (fun b => (hH b).trans (by omega))
          (fun b => (hfc b).le.trans (by omega))).trans (Nat.mul_le_mul_right _ (by omega)),
          resultant_ne_zero_of_irreducible (P i) (f i) hm hirr
            (not_dvd_of_natDegree_lt (P i) (f i) hm hf0 hfd)⟩⟩⟩, fun _ => rfl⟩
    have hlt : S.kerDensity1 D hh < γ + ε / 2 := by linarith [hγ hh]
    have hev := Setting.eventually_lt_of_limUnder_ratio_lt
      (x := fun i => finrank (σ.k i) (LinearMap.ker (aeval (S.A i - S.B i ^ D) (hh.1 i))))
      (fun i => S.finrank_le_n i _) hlt
    have hneg := (S.comm_negl.const_mul (((Nd + Nd) * (Nd * ((L + H + Nd + 1) *
      ((L + H + Nd + 1) * (L + H + Nd + 1))))) : ℕ) (Nat.cast_nonneg _)) (ε / 4) (by positivity)
    obtain ⟨i, hi⟩ := (hf.and (hev.and (hneg.and (hP.and Setting.eventually_pos)))).exists
    obtain ⟨⟨hf0, hfd, hfc, hbad⟩, hev_i, hneg_i, hPi, hpos⟩ := hi
    obtain ⟨hm, hd1, hdN, hH, hirr, -, -⟩ := hPi
    have hres := finrank_ker_inf_le_resultant (S.A i - S.B i ^ D) (S.B i) (P i) (f i)
      (Or.inl (by omega))
    have hBf : BoxLE (L + H + Nd) (f i) := ⟨by omega, fun b => (hfc b).le.trans (by omega)⟩
    have hBP : BoxLE (L + H + Nd) (P i) := ⟨by omega, fun b => (hH b).trans (by omega)⟩
    have s1 := sum_le_of_le (Finset.range (P i).natDegree)
      (fun j => rk (comm (ev2 (S.A i - S.B i ^ D) (S.B i) (f i)) (S.B i ^ j)))
      (Nd * ((L + H + Nd + 1) * ((L + H + Nd + 1) * ((L + H + Nd + 1) *
        rk (comm (S.A i - S.B i ^ D) (S.B i))))))
      (fun j hj => (rk_comm_ev2_pow_le _ _ hBf j).trans
        (Nat.mul_le_mul_right _ ((Finset.mem_range.1 hj).le.trans hdN)))
    have s2 := sum_le_of_le (Finset.range (f i).natDegree)
      (fun j => rk (comm (ev2 (S.A i - S.B i ^ D) (S.B i) (P i)) (S.B i ^ j)))
      (Nd * ((L + H + Nd + 1) * ((L + H + Nd + 1) * ((L + H + Nd + 1) *
        rk (comm (S.A i - S.B i ^ D) (S.B i))))))
      (fun j hj => (rk_comm_ev2_pow_le _ _ hBP j).trans
        (Nat.mul_le_mul_right _ ((Finset.mem_range.1 hj).le.trans (by omega))))
    rw [Finset.card_range, comm_shear] at s1 s2
    have s1' := s1.trans (Nat.mul_le_mul_right _ hdN)
    have s2' := s2.trans (Nat.mul_le_mul_right _ (show (f i).natDegree ≤ Nd by omega))
    have hsum : ∑ j ∈ Finset.range (P i).natDegree,
        rk (comm (ev2 (S.A i - S.B i ^ D) (S.B i) (f i)) (S.B i ^ j)) +
        ∑ j ∈ Finset.range (f i).natDegree,
          rk (comm (ev2 (S.A i - S.B i ^ D) (S.B i) (P i)) (S.B i ^ j)) ≤
        (Nd + Nd) * (Nd * ((L + H + Nd + 1) * ((L + H + Nd + 1) * (L + H + Nd + 1)))) *
          rk (comm (S.A i) (S.B i)) := by
      have e : (Nd + Nd) * (Nd * ((L + H + Nd + 1) * ((L + H + Nd + 1) * (L + H + Nd + 1)))) *
          rk (comm (S.A i) (S.B i)) = Nd * (Nd * ((L + H + Nd + 1) * ((L + H + Nd + 1) *
            ((L + H + Nd + 1) * rk (comm (S.A i) (S.B i)))))) + Nd * (Nd * ((L + H + Nd + 1) *
              ((L + H + Nd + 1) * ((L + H + Nd + 1) * rk (comm (S.A i) (S.B i)))))) := by ring
      omega
    have hdim : (finrank (σ.k i) ↥(LinearMap.ker (ev2 (S.A i - S.B i ^ D) (S.B i) (f i)) ⊓
        LinearMap.ker (ev2 (S.A i - S.B i ^ D) (S.B i) (P i))) : ℝ) ≤
        finrank (σ.k i) (LinearMap.ker (aeval (S.A i - S.B i ^ D) ((P i).resultant (f i)))) +
        (((Nd + Nd) * (Nd * ((L + H + Nd + 1) * ((L + H + Nd + 1) * (L + H + Nd + 1)))) : ℕ) :
          ℝ) * rk (comm (S.A i) (S.B i)) := by
      have := hres.trans (by omega : _ ≤ finrank (σ.k i) (LinearMap.ker (aeval
        (S.A i - S.B i ^ D) ((P i).resultant (f i)))) + (Nd + Nd) * (Nd * ((L + H + Nd + 1) *
          ((L + H + Nd + 1) * (L + H + Nd + 1)))) * rk (comm (S.A i) (S.B i)))
      rw [inf_comm] at this
      exact_mod_cast this
    have hevi : (finrank (σ.k i) (LinearMap.ker (aeval (S.A i - S.B i ^ D)
        ((P i).resultant (f i)))) : ℝ) ≤ (γ + ε / 2) * σ.n i := by
      rw [← hhdef i]
      exact hev_i
    have hn : (0 : ℝ) < σ.n i := by exact_mod_cast hpos
    have : 0 < ε * σ.n i := mul_pos hε hn
    linarith
  obtain ⟨hb, hbdef⟩ : ∃ hb : ∀ i, (σ.k i)[X], ∀ i, hb i =
      (if σ.α then (P i).resultant (C Polynomial.X + Polynomial.X ^ D) else 1) *
        (if σ.β then (P i).resultant Polynomial.X else 1) :=
    ⟨_, fun _ => rfl⟩
  have hbdeg : ∀ᶠ i in (σ.ω : Filter ℕ), hb i ≠ 0 ∧ (hb i).natDegree < L := by
    filter_upwards [hP] with i hPi
    obtain ⟨hm, hd1, hdN, hH, hirr, hα', hβ'⟩ := hPi
    have hcX : ∀ b, ((Polynomial.X : (σ.k i)[X][X]).coeff b).natDegree ≤ H + 1 := fun b => by
      rw [coeff_X]
      split_ifs <;> simp
    have hcS : ∀ b, ((C Polynomial.X + Polynomial.X ^ D : (σ.k i)[X][X]).coeff b).natDegree ≤
        H + 1 := fun b =>
      (coeffDegLE_shearX D b).trans (by omega)
    have hA : (if σ.α then (P i).resultant (C Polynomial.X + Polynomial.X ^ D) else 1) ≠ 0 ∧
        (if σ.α then (P i).resultant (C Polynomial.X + Polynomial.X ^ D) else 1).natDegree ≤
          (Nd + D) * (H + 1) := by
      by_cases hα : σ.α
      · rw [ite_eq_left hα]
        refine ⟨resultant_ne_zero_of_irreducible _ _ hm hirr (hα' hα), ?_⟩
        refine (natDegree_resultant_le _ _ (H + 1) (fun b => (hH b).trans (by omega)) hcS).trans ?_
        rw [natDegree_shearX]
        exact Nat.mul_le_mul_right _ (by omega)
      · rw [ite_eq_right hα]
        exact ⟨one_ne_zero, by simp⟩
    have hB : (if σ.β then (P i).resultant Polynomial.X else 1) ≠ 0 ∧
        (if σ.β then (P i).resultant Polynomial.X else 1).natDegree ≤ (Nd + 1) * (H + 1) := by
      by_cases hβ : σ.β
      · rw [ite_eq_left hβ]
        refine ⟨resultant_ne_zero_of_irreducible _ _ hm hirr (hβ' hβ), ?_⟩
        refine (natDegree_resultant_le _ _ (H + 1) (fun b => (hH b).trans (by omega)) hcX).trans ?_
        rw [natDegree_X]
        exact Nat.mul_le_mul_right _ (by omega)
      · rw [ite_eq_right hβ]
        exact ⟨one_ne_zero, by simp⟩
    rw [hbdef]
    refine ⟨mul_ne_zero hA.1 hB.1, natDegree_mul_le.trans_lt ?_⟩
    have := Nat.add_le_add hA.2 hB.2
    have e : (Nd + D) * (H + 1) + (Nd + 1) * (H + 1) = (2 * Nd + D + 1) * (H + 1) := by ring
    omega
  have hsmall := ((hPJ.add_fun (S.comm_negl.const_mul
    ((J * genBound J L Nd (H + Nd) : ℕ) : ℝ) (Nat.cast_nonneg _))).add_fun
      (Setting.negl_const ((J * (L * Nd) : ℕ) : ℝ))) ε hε
  filter_upwards [hP, hkersmall, hbdeg, hsmall] with i hPi hKi h2i hsm
  obtain ⟨hm, hd1, hdN, hH, hirr, hα', hβ'⟩ := hPi
  obtain ⟨hb0, hbL⟩ := h2i
  obtain ⟨hGm, hGd⟩ := padMonic_monic_natDegree (hb i) hb0 L hbL
  have hn : (0 : ℝ) ≤ σ.n i := Nat.cast_nonneg _
  have hκ : (⌊(γ + ε) * σ.n i⌋₊ : ℝ) ≤ (γ + ε) * σ.n i :=
    Nat.floor_le (mul_nonneg (by linarith) hn)
  obtain ⟨A', B', hc, uA, uB, hA', hB'⟩ :=
    curve_commApprox_level (S.A i) (S.B i) D hD (P i) hm hd1 H hH J (padMonic (hb i) L) hGm
      (by rw [hGd]; nlinarith) ⌊(γ + ε) * σ.n i⌋₊
      (fun f hf0 hfd hfc => Nat.le_floor (hKi f hf0 hfd (by rwa [hGd] at hfc))) σ.α σ.β
      (fun hα j _ _ => isUnit_adjoinRootPow (hb i) L (P i) _ (by omega)
        (by rw [hbdef, ite_eq_left hα]; exact dvd_mul_right _ _) j)
      (fun hβ j _ _ => isUnit_adjoinRootPow (hb i) L (P i) _ (by omega)
        (by rw [hbdef, ite_eq_left hβ]; exact dvd_mul_left _ _) j)
  rw [hGd] at hA' hB'
  have hsbound := genBound_mono (J := J) (L := L) hdN (Nat.add_le_add_left hdN H)
  have hLd : L * (P i).natDegree ≤ L * Nd := Nat.mul_le_mul_left _ hdN
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hdim : (finrank (σ.k i) (S.X i) : ℝ) ≤ σ.n i := by exact_mod_cast S.dim_le i
  have key : ∀ r : ℕ, L * r ≤ (1 + D * H) * finrank (σ.k i) (S.X i) +
      L * (rk (ev2 (S.A i - S.B i ^ D) (S.B i) (P i) ^ J) + J * (genBound J L (P i).natDegree
        (H + (P i).natDegree) * rk (comm (S.A i) (S.B i)) + ⌊(γ + ε) * σ.n i⌋₊ +
          L * (P i).natDegree)) →
      (r : ℝ) ≤ ((1 + D * H) / L + J * γ + (J + 1) * ε) * σ.n i := by
    intro r hr
    have hc1 : rk (ev2 (S.A i - S.B i ^ D) (S.B i) (P i) ^ J) + J * (genBound J L (P i).natDegree
        (H + (P i).natDegree) * rk (comm (S.A i) (S.B i)) + ⌊(γ + ε) * σ.n i⌋₊ +
          L * (P i).natDegree) ≤ rk (ev2 (S.A i - S.B i ^ D) (S.B i) (P i) ^ J) +
        J * genBound J L Nd (H + Nd) * rk (comm (S.A i) (S.B i)) + J * (L * Nd) +
          J * ⌊(γ + ε) * σ.n i⌋₊ := by
      have m1 := Nat.mul_le_mul_right (rk (comm (S.A i) (S.B i))) hsbound
      have m2 := Nat.mul_le_mul_left J (Nat.add_le_add (Nat.add_le_add_right m1
        ⌊(γ + ε) * σ.n i⌋₊) hLd)
      have e : J * (genBound J L Nd (H + Nd) * rk (comm (S.A i) (S.B i)) + ⌊(γ + ε) * σ.n i⌋₊ +
          L * Nd) = J * genBound J L Nd (H + Nd) * rk (comm (S.A i) (S.B i)) + J * (L * Nd) +
            J * ⌊(γ + ε) * σ.n i⌋₊ := by ring
      omega
    have hr2 := hr.trans (Nat.add_le_add_left (Nat.mul_le_mul_left L hc1) _)
    have hr' : (L : ℝ) * r ≤ (1 + D * H) * finrank (σ.k i) (S.X i) + L *
        (rk (ev2 (S.A i - S.B i ^ D) (S.B i) (P i) ^ J) +
          J * genBound J L Nd (H + Nd) * rk (comm (S.A i) (S.B i)) + J * (L * Nd) +
            J * ⌊(γ + ε) * σ.n i⌋₊ : ℕ) := by exact_mod_cast hr2
    push_cast at hr' hsm
    have hX : (rk (ev2 (S.A i - S.B i ^ D) (S.B i) (P i) ^ J) : ℝ) +
        J * genBound J L Nd (H + Nd) * rk (comm (S.A i) (S.B i)) + J * (L * Nd) +
          J * (⌊(γ + ε) * σ.n i⌋₊ : ℝ) ≤ ε * σ.n i + J * ((γ + ε) * σ.n i) := by
      have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hκ hJ0
      linarith
    have hY := mul_le_mul_of_nonneg_left hX hLpos.le
    have hDH : (0 : ℝ) ≤ 1 + D * H := by positivity
    have hZ := mul_le_mul_of_nonneg_left hdim hDH
    have hinv : (L : ℝ) * (1 / L) = 1 := mul_one_div_cancel hLpos.ne'
    have e : (L : ℝ) * (((1 + D * H) / L + J * γ + (J + 1) * ε) * σ.n i) =
        (L * (1 / L)) * ((1 + D * H) * σ.n i) + L * (ε * σ.n i + J * ((γ + ε) * σ.n i)) := by
      ring
    rw [hinv, one_mul] at e
    refine le_of_mul_le_mul_left ?_ hLpos
    rw [e]
    linarith
  exact ⟨A', B', hc, key _ hA', key _ hB', uA, uB⟩

end System

end

end B0038
