module

public import B0014.Reduction
public import B0014.Approx
public import B0014.RankBound

@[expose] public section

namespace B0014

open Finset Module Statements

section

variable {n b m : ℕ} (S : Scopes n b m) (σ : Signing n m) {s B : ℕ} {c : ℝ}

theorem degree_sum_le {ι : Type} (t : Finset ι) (F : ι → BoolFun n) {d : ℕ}
    (h : ∀ i ∈ t, degree (F i) ≤ d) : degree (∑ i ∈ t, F i) ≤ d := by
  classical
  revert h
  refine Finset.induction_on t ?_ ?_
  · intro _
    rw [sum_empty, degree_zero]
    exact Nat.zero_le d
  · intro i t hi ih h
    rw [sum_insert hi]
    exact (degree_add_le _ _).trans (max_le (h i (mem_insert_self i t))
      (ih fun j hj => h j (mem_insert_of_mem hj)))

theorem degree_axioms_le (i : Fin m) : degree (axioms S σ i) ≤ b := by
  have h := degree_clauseAxiom (S i).1 (σ i)
  rw [(S i).2] at h
  exact h

theorem reduce_of_cover (hexp : Expanding S s c) (hB : (B + 1 : ℝ) ≤ c * s / 2)
    {ι : Type} [DecidableEq ι] (W : ι → BoolFun n) (J : Finset ι) :
    ∀ V : BoolFun n, (∀ j ∈ J, reduce S σ s B (W j) = 0) →
      (∀ x, V x ≠ 0 → ∃ j ∈ J, W j x ≠ 0) →
        degree V + ∑ j ∈ J, degree (W j) ≤ B → reduce S σ s B V = 0 := by
  refine Finset.induction_on J ?_ ?_
  · intro V _ hV _
    have hV0 : V = 0 := by
      funext x
      by_contra hx
      obtain ⟨j, hj, -⟩ := hV x hx
      simp at hj
    rw [hV0, reduce_zero]
  · intro i J hi ih V hred hV hdeg
    rw [sum_insert hi] at hdeg
    have hsplit : V = V * W i + (1 + W i) * V := by
      funext x
      exact zmod_two_split (V x) (W i x)
    have h1 := degree_mul_le (1 + W i) V
    have h2 := degree_one_add_le (le_refl (degree (W i)))
    rw [hsplit, reduce_add,
      reduce_mul_zero S σ hexp hB (by omega) (hred i (mem_insert_self i J)), zero_add]
    refine ih _ (fun j hj => hred j (mem_insert_of_mem hj)) (fun x hx => ?_) (by omega)
    have hx' : (1 + W i x) * V x ≠ 0 := hx
    have hVx : V x ≠ 0 := right_ne_zero_of_mul hx'
    have hWx : W i x = 0 := zmod_two_eq_zero_of_one_add_ne_zero _ (left_ne_zero_of_mul hx')
    obtain ⟨j, hj, hjx⟩ := hV x hVx
    rcases mem_insert.1 hj with rfl | hj'
    · exact absurd hWx hjx
    · exact ⟨j, hj', hjx⟩

theorem mask_refutes (hexp : Expanding S s c) (hB : (B + 1 : ℝ) ≤ c * s / 2)
    (hbB : b ≤ B) {a t D : ℕ} {Rep : BoolFun n → Prop} {f : BoolFun n}
    (hax : ∀ i, degree (f * axioms S σ i) ≤ D ∧ reduce S σ s B (f * axioms S σ i) = 0)
    (hrep : ∀ g, Rep g → degree (f * g) ≤ D) (hD : (a + 1) * D + b * t ≤ B)
    (h : Refutes (axioms S σ) a t Rep) : reduce S σ s B f = 0 := by
  obtain ⟨len, L, hlast, hL⟩ := h
  have key : ∀ l : Fin (len + 1),
      degree (f * L l) ≤ D ∧ reduce S σ s B (f * L l) = 0 := by
    intro l
    induction l using WellFoundedLT.induction with
    | _ l ih =>
      rcases hL l with ⟨i, hi⟩ | ⟨hrl, P, Q, hP, hQ, hPl, himp⟩
      · rw [hi]
        exact hax i
      · have hdl := hrep (L l) hrl
        refine ⟨hdl, ?_⟩
        let W : Fin (len + 1) ⊕ Fin m → BoolFun n := Sum.elim (fun p => f * L p) (axioms S σ)
        refine reduce_of_cover S σ hexp hB W (P.disjSum Q) (f * L l) ?_ ?_ ?_
        · rintro (p | q) hj
          · exact (ih p (hPl p (inl_mem_disjSum.1 hj))).2
          · exact reduce_axiom S σ hexp hB hbB q
        · intro x hx
          have hx' : f x * L l x ≠ 0 := hx
          have hfx : f x ≠ 0 := left_ne_zero_of_mul hx'
          have hLx : L l x ≠ 0 := right_ne_zero_of_mul hx'
          by_contra hno
          push Not at hno
          refine hLx (himp x (fun p hp => ?_) (fun q hq => ?_))
          · have hp' : f x * L p x = 0 := hno (Sum.inl p) (inl_mem_disjSum.2 hp)
            exact (mul_eq_zero.1 hp').resolve_left hfx
          · exact hno (Sum.inr q) (inr_mem_disjSum.2 hq)
        · rw [sum_disjSum]
          have hsP : ∑ p ∈ P, degree (W (Sum.inl p)) ≤ a * D := by
            refine (sum_le_card_nsmul P _ D fun p hp => (ih p (hPl p hp)).1).trans ?_
            rw [smul_eq_mul]
            exact Nat.mul_le_mul_right D hP
          have hsQ : ∑ q ∈ Q, degree (W (Sum.inr q)) ≤ t * b := by
            refine (sum_le_card_nsmul Q _ b fun q _ => degree_axioms_le S σ q).trans ?_
            rw [smul_eq_mul]
            exact Nat.mul_le_mul_right b hQ
          have e1 : (a + 1) * D = a * D + D := by ring
          have e2 : b * t = t * b := mul_comm b t
          omega
  have hend := (key (Fin.last len)).2
  rwa [hlast, mul_one] at hend

theorem boundaryFamily_card_pos (hexp : Expanding S s c) (hc : 0 < c) :
    ∀ e ∈ boundaryFamily S s, 0 < e.card := by
  intro e he
  simp only [boundaryFamily, mem_image, mem_filter, mem_univ, true_and] at he
  obtain ⟨J, ⟨hcon, hJs⟩, rfl⟩ := he
  have h1 : 1 ≤ J.card := Finset.card_pos.2 hcon.1
  have h2 := hexp J h1 hJs
  have h3 : (1 : ℝ) ≤ J.card := by exact_mod_cast h1
  have h4 : (0 : ℝ) < (boundary S J).card := by nlinarith
  exact_mod_cast h4

end

theorem finite_inequality {n b m : ℕ} (S : Scopes n b m) (σ : Signing n m)
    {s B k r w u a t : ℕ} {c : ℝ} (hexp : Expanding S s c) (hc : 0 < c)
    (hB : (B + 1 : ℝ) ≤ c * s / 2) (hbB : b ≤ B) (hw : 2 * w ≤ k) (hk : 4 * k ≤ n)
    (hk0 : 0 < k) (hD : (a + 1) * max (k + b) (k + u + r * w) + b * t ≤ B)
    (hW : LayerDeletion.weight (boundaryFamily S s) (4 * k / n) ≤ k / 2)
    (products : Finset (BoolFun n)) (hR : CoefficientSpanRefutation (axioms S σ) a t w u products) :
    (r : ℝ) / 4 * ((k : ℝ) / (2 * n)) ^ w - LayerDeletion.weight (boundaryFamily S s) (4 * k / n) ≤
      Real.log (2 * productCount products) := by
  obtain ⟨hprod, hrefute⟩ := hR
  have happrox : ∀ T ∈ products, ∃ A : BoolFun n, degree A ≤ r * w ∧
      (restrictRank (T + A) k : ℝ) ≤
        2 * n.choose k * Real.exp (-((r : ℝ) / 4 * ((k : ℝ) / (2 * n)) ^ w)) := by
    intro T hT
    obtain ⟨gs, hgs, rfl⟩ := hprod T hT
    exact product_approx r hw (by omega) gs hgs
  choose! Ap hAdeg hArank using happrox
  set D := max (k + b) (k + u + r * w) with hDdef
  have hkD : k + b ≤ D := le_max_left _ _
  have hD2 : k + u + r * w ≤ D := le_max_right _ _
  have hDa : D ≤ (a + 1) * D := Nat.le_mul_of_pos_left D (Nat.succ_pos a)
  have hkB : k ≤ B := by omega
  let E : (products.filter fun T => T ≠ 0) → degLE n k →ₗ[ZMod 2] BoolFun n := fun T =>
    (LinearMap.mulLeft (ZMod 2) (T.1 + Ap T.1)).comp (degLE n k).subtype
  have hrangeE : ∀ T, finrank (ZMod 2) (LinearMap.range (E T)) =
      restrictRank (T.1 + Ap T.1) k := by
    intro T
    have h : LinearMap.range (E T) =
        (degLE n k).map (LinearMap.mulLeft (ZMod 2) (T.1 + Ap T.1)) := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [h]
    rfl
  have hmask : ∀ f : degLE n k, (∀ T, E T f = 0) → reduceLin S σ s B k f = 0 := by
    intro f hf
    rw [reduceLin_apply]
    have hfk : degree (f : BoolFun n) ≤ k := mem_degLE.1 f.2
    refine mask_refutes S σ hexp hB hbB (D := D) (fun i => ⟨?_, ?_⟩) (fun g hg => ?_) hD
      hrefute
    · have h1 := degree_mul_le (f : BoolFun n) (axioms S σ i)
      have h2 := degree_axioms_le S σ i
      omega
    · have h2 := degree_axioms_le S σ i
      exact reduce_mul_zero S σ hexp hB (by omega) (reduce_axiom S σ hexp hB hbB i)
    · obtain ⟨H, hH, rfl⟩ := hg
      rw [mul_sum]
      refine degree_sum_le _ _ fun T hT => ?_
      by_cases hT0 : T = 0
      · rw [hT0, mul_zero, mul_zero, degree_zero]
        exact Nat.zero_le D
      · have hET := hf ⟨T, mem_filter.2 ⟨hT, hT0⟩⟩
        have hfT : (f : BoolFun n) * T = f * Ap T := by
          funext x
          exact zmod_two_mul_eq_of_add_mul_eq_zero _ _ _ (congrFun hET x)
        rw [mul_left_comm, hfT]
        have h1 := degree_mul_le (H T) ((f : BoolFun n) * Ap T)
        have h2 := degree_mul_le (f : BoolFun n) (Ap T)
        have h3 := hH T hT
        have h4 := hAdeg T hT
        omega
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hV : (univ : Finset (Fin n)).card = n := card_fin n
  have hcount := LayerDeletion.weighted univ (boundaryFamily S s)
    (boundaryFamily_card_pos S hexp hc) k (by rw [hV]; exact hk) hk0 (4 * k / n)
    (by positivity) (by rw [hV]; field_simp) hW
  rw [hV] at hcount
  have hrank := count_le_rank S σ (s := s) hkB
  have hchoose : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hexpo := RankBound.exponent (reduceLin S σ s B k) E hmask (n.choose k)
    (LayerDeletion.weight (boundaryFamily S s) (4 * k / n))
    ((r : ℝ) / 4 * ((k : ℝ) / (2 * n)) ^ w) hchoose (hcount.trans hrank)
    (fun T => by
      rw [hrangeE]
      exact hArank T.1 (mem_filter.1 T.2).1)
  have hcard : Fintype.card (products.filter fun T => T ≠ 0) = productCount products :=
    Fintype.card_coe _
  rw [hcard] at hexpo
  rw [← Real.log_exp ((r : ℝ) / 4 * ((k : ℝ) / (2 * n)) ^ w -
    LayerDeletion.weight (boundaryFamily S s) (4 * k / n))]
  exact Real.log_le_log (Real.exp_pos _) hexpo

end B0014
