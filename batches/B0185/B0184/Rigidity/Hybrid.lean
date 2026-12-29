module

public import B0184.Rigidity.Thinning

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B V S : Type} [Fintype A] [Fintype B] [Fintype V] [Fintype S] {P : Table A B}

structure ThinningData (P : Table A B) (proj : A × B → S) (K Kv : A × B → V → ℝ)
    (s : S → V → ℝ) (p : ℝ) : Prop where
  channel : IsChannel K
  perturbed : IsChannel Kv
  side : ∀ a, IsLaw (s a)
  weight : p ∈ Set.Icc (0 : ℝ) 1
  mix : ∀ z, 0 < P z → ∀ w, K z w = p * Kv z w + (1 - p) * s (proj z) w

variable {m : ℕ} (r : Extension (power P (m + 1))) (proj : A × B → S) (C : r.Ω → ℕ)
variable {K Kv : A × B → V → ℝ} {s : S → V → ℝ} {p : ℝ}
variable {κ : Fin (m + 1) → A × B → V → ℝ}

omit [Fintype S] in
theorem ThinningData.attach_mix (hP : IsLaw P) (h : ThinningData P proj K Kv s p)
    (j : Fin (m + 1)) :
    attach r.μ (source r) (Function.update κ j K) = fun ω =>
      p * attach r.μ (source r) (Function.update κ j Kv) ω +
        (1 - p) * attach r.μ (source r) (Function.update κ j fun z => s (proj z)) ω :=
  funext (attach_update_mix r.isLaw.1 fun _ hω w => h.mix _ (source_pos r hP hω j) w)

omit [Fintype A] [Fintype B] in
theorem law_update_comp {j : Fin (m + 1)} {κ₁ κ₂ : A × B → V → ℝ} (h₁ : ∀ a, IsLaw (κ₁ a))
    (h₂ : ∀ a, IsLaw (κ₂ a)) (hκ : ∀ i a, IsLaw (κ i a)) (v₀ : V) {γ δ ε : Type}
    (F : r.Ω → γ) (Φ : (Fin (m + 1) → V) → δ) (hΦ : Ignores j Φ) (φ : γ × δ → ε) (x : ε) :
    law (attach r.μ (source r) (Function.update κ j κ₁)) (fun ω => φ (F ω.1, Φ ω.2)) x =
      law (attach r.μ (source r) (Function.update κ j κ₂)) (fun ω => φ (F ω.1, Φ ω.2)) x :=
  law_comp_eq (attach_nonneg r.isLaw.1 (isLaw_update hκ h₁))
    (attach_nonneg r.isLaw.1 (isLaw_update hκ h₂)) (law_attach_update j h₁ h₂ v₀ F Φ hΦ) φ x

omit [Fintype A] [Fintype B] [Fintype S] in
theorem coordInfo_side_zero (h : ThinningData P proj K Kv s p) (hκ : ∀ i a, IsLaw (κ i a))
    (j : Fin (m + 1)) (v₀ : V) :
    coordInfo r proj C (Function.update κ j fun z => s (proj z)) j = 0 :=
  attach_markov r.isLaw.1 (isLaw_update hκ fun a => h.side (proj a)) j v₀ (sideOf r proj)
    (fun t w => s (t j) w) (fun ω _ => by rw [Function.update_self]; rfl) C (rest j)
    (ignores_rest j)

theorem blockInfo_step (hP : IsLaw P) (h : ThinningData P proj K Kv s p)
    (hκ : ∀ i a, IsLaw (κ i a)) (j : Fin (m + 1)) (hj : κ j = Kv) (b₀ : (A × B) × V) :
    blockInfo r proj C (Function.update κ j K) ≤
      blockInfo r proj C κ - (1 - p) * coordInfo r proj C κ j := by
  have hu : Function.update κ j Kv = κ := by
    rw [← hj]
    exact Function.update_eq_self j κ
  have h1 := isLaw_update hκ (j := j) h.channel
  have h2 := isLaw_update hκ (j := j) h.perturbed
  have h3 := isLaw_update hκ (j := j) fun a => h.side (proj a)
  rw [blockInfo_split r proj C h1 j]
  have eA : condMutualInfo (attach r.μ (source r) (Function.update κ j K))
      (fun ω => rest j ω.2) (fun ω => C ω.1) (fun ω => sideOf r proj ω.1) =
      condMutualInfo (attach r.μ (source r) (Function.update κ j Kv))
      (fun ω => rest j ω.2) (fun ω => C ω.1) (fun ω => sideOf r proj ω.1) :=
    condMutualInfo_eq_of_law (attach_nonneg r.isLaw.1 h1) (attach_nonneg r.isLaw.1 h2)
      fun x => law_update_comp r h.channel h.perturbed hκ b₀.2
        (fun ω => (C ω, sideOf r proj ω)) (rest j) (ignores_rest j)
        (fun y => (y.2, y.1.1, y.1.2)) x
  have mix := condMutualInfo_mixture_le h.weight (isLaw_attach r.isLaw h2)
    (isLaw_attach r.isLaw h3) (fun ω => ω.2 j) (fun ω => C ω.1)
    (fun ω => (sideOf r proj ω.1, rest j ω.2)) fun x =>
      law_update_comp r h.perturbed (fun a => h.side (proj a)) hκ b₀.2
        (fun ω => (C ω, sideOf r proj ω)) (rest j) (ignores_rest j)
        (fun y => (y.1.1, y.1.2, y.2)) x
  rw [← h.attach_mix r proj hP j] at mix
  have z3 := coordInfo_eq r proj C hP h3 j b₀
  rw [coordInfo_side_zero r proj C h hκ j b₀.2] at z3
  have cJ := coordInfo_eq r proj C hP hκ j b₀
  have sp := blockInfo_split r proj C hκ j
  rw [hu] at eA mix
  rw [← z3] at mix
  rw [cJ]
  linarith

omit [Fintype A] [Fintype B] in
theorem coordInfo_split (hκ : ∀ i a, IsLaw (κ i a)) {j k : Fin (m + 1)}
    (hjk : j ≠ k) :
    coordInfo r proj C κ k =
      condMutualInfo (attach r.μ (source r) κ) (fun ω => ω.2 k)
        (fun ω => (C ω.1, restTwo k j ω.2)) (fun ω => sideOf r proj ω.1) +
      condMutualInfo (attach r.μ (source r) κ) (fun ω => ω.2 j) (fun ω => ω.2 k)
        (fun ω => ((C ω.1, restTwo k j ω.2), sideOf r proj ω.1)) ∧
    condMutualInfo (attach r.μ (source r) κ) (fun ω => ω.2 j) (fun ω => ω.2 k)
        (fun ω => ((C ω.1, restTwo k j ω.2), sideOf r proj ω.1)) ≤
      condMutualInfo (attach r.μ (source r) κ) (fun ω => ω.2 j)
        (fun ω => (C ω.1, (ω.2 k, restTwo k j ω.2))) (fun ω => sideOf r proj ω.1) := by
  have hL := isLaw_attach (G := source r) r.isLaw hκ
  let v : Fin 5 → r.Ω × (Fin (m + 1) → V) → ℕ :=
    ![fun ω => code (ω.2 k), fun ω => code (ω.2 j), fun ω => C ω.1,
      fun ω => code (restTwo k j ω.2), fun ω => code (sideOf r proj ω.1)]
  have d0 : Determines v {0} (fun ω => ω.2 k) := determines_code fun _ => rfl
  have d1 : Determines v {1} (fun ω => ω.2 j) := determines_code fun _ => rfl
  have d2 : Determines v {2} (fun ω => C ω.1) := determines_eq fun _ => rfl
  have d3 : Determines v {3} (fun ω => restTwo k j ω.2) := determines_code fun _ => rfl
  have d4 : Determines v {4} (fun ω => sideOf r proj ω.1) := determines_code fun _ => rfl
  have d23 : Determines v {2, 3} (fun ω => (C ω.1, restTwo k j ω.2)) :=
    determines_congr (determines_pair d2 d3) (by decide)
  have d123 : Determines v {1, 2, 3} (fun ω => (C ω.1, rest k ω.2)) :=
    determines_of_iff (determines_congr (determines_pair d2 (determines_pair d1 d3))
      (by decide)) fun ω ω' => by simp only [Prod.mk.injEq, rest_iff_restTwo hjk]
  have d234 : Determines v {2, 3, 4} (fun ω => ((C ω.1, restTwo k j ω.2), sideOf r proj ω.1)) :=
    determines_congr (determines_pair d23 d4) (by decide)
  have d023 : Determines v {0, 2, 3} (fun ω => (C ω.1, (ω.2 k, restTwo k j ω.2))) :=
    determines_congr (determines_pair d2 (determines_pair d0 d3)) (by decide)
  have hn := cmi_sets_nonneg hL v {1} {2, 3} {4} {1, 4} {2, 3, 4} {1, 2, 3, 4}
  unfold coordInfo
  rw [cmi_sets hL.1 d0 d123 d4 {0, 4} {1, 2, 3, 4} {0, 1, 2, 3, 4},
    cmi_sets hL.1 d0 d23 d4 {0, 4} {2, 3, 4} {0, 2, 3, 4},
    cmi_sets hL.1 d1 d0 d234 {1, 2, 3, 4} {0, 2, 3, 4} {0, 1, 2, 3, 4},
    cmi_sets hL.1 d1 d023 d4 {1, 4} {0, 2, 3, 4} {0, 1, 2, 3, 4}]
  constructor
  · ring
  · linarith

theorem coordInfo_mono (hP : IsLaw P) (h : ThinningData P proj K Kv s p)
    (hκ : ∀ i a, IsLaw (κ i a)) (j k : Fin (m + 1)) (hj : κ j = Kv) (b₀ : (A × B) × V) :
    coordInfo r proj C (Function.update κ j K) k ≤ coordInfo r proj C κ k := by
  have hu : Function.update κ j Kv = κ := by
    rw [← hj]
    exact Function.update_eq_self j κ
  have h1 := isLaw_update hκ (j := j) h.channel
  have h2 := isLaw_update hκ (j := j) h.perturbed
  have h3 := isLaw_update hκ (j := j) fun a => h.side (proj a)
  have hp := h.weight
  rcases eq_or_ne j k with rfl | hjk
  · have mix := condMutualInfo_mixture_le h.weight (isLaw_attach r.isLaw h2)
      (isLaw_attach r.isLaw h3) (fun ω => ω.2 j) (fun ω => (C ω.1, rest j ω.2))
      (fun ω => sideOf r proj ω.1) fun x =>
        law_update_comp r h.perturbed (fun a => h.side (proj a)) hκ b₀.2
          (fun ω => (C ω, sideOf r proj ω)) (rest j) (ignores_rest j)
          (fun y => ((y.1.1, y.2), y.1.2)) x
    rw [← h.attach_mix r proj hP j, hu] at mix
    have z := coordInfo_side_zero r proj C h hκ j b₀.2
    have n := condMutualInfo_nonneg (isLaw_attach (G := source r) r.isLaw hκ)
      (fun ω => ω.2 j) (fun ω => (C ω.1, rest j ω.2)) (fun ω => sideOf r proj ω.1)
    unfold coordInfo at z ⊢
    rw [z] at mix
    have t := mul_nonneg (sub_nonneg.2 h.weight.2) n
    linarith
  · obtain ⟨sK, -⟩ := coordInfo_split r proj C h1 hjk
    obtain ⟨sκ, -⟩ := coordInfo_split r proj C hκ hjk
    obtain ⟨-, bs⟩ := coordInfo_split r proj C h3 hjk
    have ignores_pair : Ignores j (fun w : Fin (m + 1) → V => (w k, restTwo k j w)) :=
      fun w b => by simp only [ignores_restTwo k j w b, Function.update_of_ne hjk.symm]
    have eB : condMutualInfo (attach r.μ (source r) (Function.update κ j K)) (fun ω => ω.2 k)
        (fun ω => (C ω.1, restTwo k j ω.2)) (fun ω => sideOf r proj ω.1) =
        condMutualInfo (attach r.μ (source r) (Function.update κ j Kv)) (fun ω => ω.2 k)
        (fun ω => (C ω.1, restTwo k j ω.2)) (fun ω => sideOf r proj ω.1) :=
      condMutualInfo_eq_of_law (attach_nonneg r.isLaw.1 h1) (attach_nonneg r.isLaw.1 h2)
        fun x => law_update_comp r h.channel h.perturbed hκ b₀.2
          (fun ω => (C ω, sideOf r proj ω)) (fun w => (w k, restTwo k j w)) ignores_pair
          (fun y => (y.2.1, (y.1.1, y.2.2), y.1.2)) x
    have mix := condMutualInfo_mixture_le h.weight (isLaw_attach r.isLaw h2)
      (isLaw_attach r.isLaw h3) (fun ω => ω.2 j) (fun ω => ω.2 k)
      (fun ω => ((C ω.1, restTwo k j ω.2), sideOf r proj ω.1)) fun x =>
        law_update_comp r h.perturbed (fun a => h.side (proj a)) hκ b₀.2
          (fun ω => (C ω, sideOf r proj ω)) (fun w => (w k, restTwo k j w)) ignores_pair
          (fun y => (y.2.1, (y.1.1, y.2.2), y.1.2)) x
    rw [← h.attach_mix r proj hP j, hu] at mix
    rw [hu] at eB
    have z : condMutualInfo (attach r.μ (source r) (Function.update κ j fun z => s (proj z)))
        (fun ω => ω.2 j) (fun ω => (C ω.1, (ω.2 k, restTwo k j ω.2)))
        (fun ω => sideOf r proj ω.1) = 0 :=
      attach_markov r.isLaw.1 h3 j b₀.2 (sideOf r proj) (fun t w => s (t j) w)
        (fun ω _ => by rw [Function.update_self]; rfl) C (fun w => (w k, restTwo k j w))
        ignores_pair
    have n1 := condMutualInfo_nonneg (isLaw_attach (G := source r) r.isLaw hκ)
      (fun ω => ω.2 j) (fun ω => ω.2 k) (fun ω => ((C ω.1, restTwo k j ω.2), sideOf r proj ω.1))
    rw [z] at bs
    rw [sK, sκ, eB]
    have t1 := mul_nonneg (sub_nonneg.2 h.weight.2) n1
    have t2 := mul_nonneg (sub_nonneg.2 h.weight.2) (neg_nonneg.2 bs)
    linarith

def hybrid (Kv K : A × B → V → ℝ) (T : Finset (Fin (m + 1))) : Fin (m + 1) → A × B → V → ℝ :=
  fun i => if i ∈ T then Kv else K

omit [Fintype A] [Fintype B] [Fintype V] in
theorem hybrid_insert {T : Finset (Fin (m + 1))} {j : Fin (m + 1)} (hj : j ∉ T) :
    Function.update (hybrid Kv K (insert j T)) j K = hybrid Kv K T := by
  funext i
  by_cases h : i = j
  · subst h
    rw [Function.update_self]
    simp [hybrid, hj]
  · rw [Function.update_of_ne h]
    simp [hybrid, h]

omit [Fintype A] [Fintype B] [Fintype S] in
theorem isLaw_hybrid (h : ThinningData P proj K Kv s p) (T : Finset (Fin (m + 1))) :
    ∀ i a, IsLaw (hybrid Kv K T i a) := by
  intro i a
  unfold hybrid
  split_ifs
  · exact h.perturbed a
  · exact h.channel a

theorem coordInfo_hybrid (hP : IsLaw P) (h : ThinningData P proj K Kv s p) (b₀ : (A × B) × V)
    (k : Fin (m + 1)) (T : Finset (Fin (m + 1))) :
    coordInfo r proj C (hybrid Kv K ∅) k ≤ coordInfo r proj C (hybrid Kv K T) k := by
  refine Finset.induction_on T le_rfl ?_
  intro j T hj ih
  refine ih.trans ?_
  rw [← hybrid_insert (Kv := Kv) (K := K) hj]
  exact coordInfo_mono r proj C hP h (isLaw_hybrid proj h _) j k (by simp [hybrid]) b₀

theorem blockInfo_hybrid (hP : IsLaw P) (h : ThinningData P proj K Kv s p) (b₀ : (A × B) × V)
    (T : Finset (Fin (m + 1))) :
    blockInfo r proj C (hybrid Kv K ∅) +
        (1 - p) * ∑ k ∈ T, coordInfo r proj C (hybrid Kv K ∅) k ≤
      blockInfo r proj C (hybrid Kv K T) := by
  have hp := h.weight
  refine Finset.induction_on T (by simp) ?_
  intro j T hj ih
  have st := blockInfo_step r proj C hP h (isLaw_hybrid proj h (insert j T)) j (by simp [hybrid]) b₀
  rw [hybrid_insert hj] at st
  have lo := coordInfo_hybrid r proj C hP h b₀ j (insert j T)
  have lo' := mul_le_mul_of_nonneg_left lo (sub_nonneg.2 hp.2)
  rw [sum_insert hj]
  linarith

theorem thinning (hP : IsLaw P) (h : ThinningData P proj K Kv s p) (b₀ : (A × B) × V) :
    (1 - p) * ∑ k, localInfo r proj C (fun _ => K) k ≤ blockInfo r proj C (fun _ => Kv) := by
  have hp := h.weight
  have hb := blockInfo_hybrid r proj C hP h b₀ univ
  have e1 : hybrid Kv K (∅ : Finset (Fin (m + 1))) = fun _ => K := by
    funext i
    simp [hybrid]
  have e2 : hybrid Kv K (univ : Finset (Fin (m + 1))) = fun _ => Kv := by
    funext i
    simp [hybrid]
  rw [e1, e2] at hb
  have n0 : 0 ≤ blockInfo r proj C (fun _ => K) :=
    condMutualInfo_nonneg (isLaw_attach r.isLaw fun _ a => h.channel a) _ _ _
  have hl : ∑ k, localInfo r proj C (fun _ => K) k ≤ ∑ k, coordInfo r proj C (fun _ => K) k :=
    sum_le_sum fun k _ => localInfo_le r proj C hP (fun _ a => h.channel a) k b₀
  have hl' := mul_le_mul_of_nonneg_left hl (sub_nonneg.2 hp.2)
  linarith

end B0184
