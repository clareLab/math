module

public import B0060.Basic.Models
public import B0060.CommGap.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

namespace B0060

open Statements
open scoped Classical

variable {σ : Signature} {X A : Struct σ} {orac : Bool}

section SplitProj

variable {𝒟 : Type*} [CStarAlgebra 𝒟]

noncomputable def splitProj (P : 𝒟) (u v : Prop) : 𝒟 :=
  (if u then P else 0) + (if v then 1 - P else 0)

noncomputable def ind (u : Prop) : ℂ := if u then 1 else 0

theorem splitProj_eq_smul (P : 𝒟) (u v : Prop) :
    splitProj P u v = ind v • (1 : 𝒟) + (ind u - ind v) • P := by
  unfold splitProj ind
  split_ifs <;> simp
  abel

theorem splitProj_proj {P : 𝒟} (hP : IsStarProjection P) (u v : Prop) :
    IsStarProjection (splitProj P u v) := by
  unfold splitProj
  split_ifs
  · rw [show P + (1 - P) = 1 by abel]
    exact IsStarProjection.one 𝒟
  · rw [add_zero]
    exact hP
  · rw [zero_add]
    exact hP.one_sub
  · rw [add_zero]
    exact IsStarProjection.zero 𝒟

theorem splitProj_self (P Q : 𝒟) (u : Prop) : splitProj P u u = splitProj Q u u := by
  unfold splitProj
  split_ifs
  · abel
  · rfl

theorem splitProj_false (P : 𝒟) : splitProj P False False = 0 := by
  simp [splitProj]

theorem splitProj_mul {P : 𝒟} (hP : P * P = P) (u v u' v' : Prop) :
    splitProj P u v * splitProj P u' v' = splitProj P (u ∧ u') (v ∧ v') := by
  have h1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have h2 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have h3 : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hP, sub_self, sub_zero]
  unfold splitProj
  by_cases hu : u <;> by_cases hv : v <;> by_cases hu' : u' <;> by_cases hv' : v' <;>
    simp [hu, hv, hu', hv', hP, h1, h2, h3]

theorem splitProj_list_prod {P : 𝒟} (hP : P * P = P) :
    ∀ {n : ℕ} (u v : Fin n → Prop),
      (List.ofFn fun k => splitProj P (u k) (v k)).prod = splitProj P (∀ k, u k) (∀ k, v k)
  | 0, u, v => by
    simp only [List.ofFn_zero, List.prod_nil, IsEmpty.forall_iff]
    unfold splitProj
    simp only [↓reduceIte]
    abel
  | n + 1, u, v => by
    rw [List.ofFn_succ, List.prod_cons,
      splitProj_list_prod hP (fun k => u k.succ) (fun k => v k.succ), splitProj_mul hP]
    congr 1 <;> simp [Fin.forall_fin_succ]

theorem splitProj_mul_eq_zero (P Q : 𝒟) (u v u' v' : Prop) (h1 : ¬ (u ∧ u')) (h2 : ¬ (u ∧ v'))
    (h3 : ¬ (v ∧ u')) (h4 : ¬ (v ∧ v')) : splitProj P u v * splitProj Q u' v' = 0 := by
  unfold splitProj
  by_cases hu : u <;> by_cases hv : v <;> by_cases hu' : u' <;> by_cases hv' : v' <;>
    simp_all

theorem splitProj_comm (P Q : 𝒟) (u v u' v' : Prop) :
    splitProj P u v * splitProj Q u' v' - splitProj Q u' v' * splitProj P u v =
      ((ind u - ind v) * (ind u' - ind v')) • (P * Q - Q * P) := by
  rw [splitProj_eq_smul, splitProj_eq_smul]
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, smul_sub]
  module

theorem norm_ind_sub_le (u v : Prop) : ‖ind u - ind v‖ ≤ 1 := by
  unfold ind
  split_ifs <;> simp

end SplitProj

section Family

variable {𝒟 : Type*} [CStarAlgebra 𝒟]

noncomputable def famP (U : Set X.Dom) (P Q : 𝒟) (α β : X.Dom → A.Dom) (x : X.Dom)
    (a : A.Dom) : 𝒟 :=
  if x ∈ U then splitProj P (α x = a) (β x = a) else splitProj Q (α x = a) (β x = a)

theorem famP_eq (U : Set X.Dom) (P Q : 𝒟) (α β : X.Dom → A.Dom) (x : X.Dom) (a : A.Dom) :
    famP U P Q α β x a = splitProj (if x ∈ U then P else Q) (α x = a) (β x = a) := by
  unfold famP
  split_ifs <;> rfl

theorem famP_of_mem {U : Set X.Dom} (P Q : 𝒟) {α β : X.Dom → A.Dom} {x : X.Dom}
    (hx : x ∈ U ∨ α x = β x) (a : A.Dom) :
    famP U P Q α β x a = splitProj P (α x = a) (β x = a) := by
  unfold famP
  split_ifs with h
  · rfl
  · rcases hx with hx | hx
    · exact absurd hx h
    · rw [hx]
      exact splitProj_self Q P _

theorem famP_of_not_mem {U : Set X.Dom} (P Q : 𝒟) {α β : X.Dom → A.Dom} {x : X.Dom}
    (hx : x ∉ U ∨ α x = β x) (a : A.Dom) :
    famP U P Q α β x a = splitProj Q (α x = a) (β x = a) := by
  unfold famP
  split_ifs with h
  · rcases hx with hx | hx
    · exact absurd h hx
    · rw [hx]
      exact splitProj_self P Q _
  · rfl

theorem famP_sum (U : Set X.Dom) (P Q : 𝒟) (α β : X.Dom → A.Dom) (x : X.Dom) :
    ∑ a, famP U P Q α β x a = 1 := by
  simp only [famP_eq, splitProj]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  abel

theorem famP_same_side {U : Set X.Dom} {P Q : 𝒟} (hP : P * P = P) {α β : X.Dom → A.Dom}
    {R : σ.Sym} {t : Fin (σ.arity R) → X.Dom} (ht : t ∈ X.rel R) (hα : IsHom X A α)
    (hβ : IsHom X A β) {s : Fin (σ.arity R) → A.Dom} (hs : s ∉ A.rel R)
    (hside : ∀ k, t k ∈ U ∨ α (t k) = β (t k)) :
    (List.ofFn fun k => famP U P Q α β (t k) (s k)).prod = 0 := by
  have h : (fun k => famP U P Q α β (t k) (s k)) =
      fun k => splitProj P (α (t k) = s k) (β (t k) = s k) :=
    funext fun k => famP_of_mem P Q (hside k) (s k)
  rw [h, splitProj_list_prod hP (fun k => α (t k) = s k) (fun k => β (t k) = s k)]
  have hu : ¬ ∀ k, α (t k) = s k := fun hk => hs (by
    have : α ∘ t = s := funext hk
    exact this ▸ hα R t ht)
  have hv : ¬ ∀ k, β (t k) = s k := fun hk => hs (by
    have : β ∘ t = s := funext hk
    exact this ▸ hβ R t ht)
  rw [show (∀ k, α (t k) = s k) = False from propext ⟨hu, False.elim⟩,
    show (∀ k, β (t k) = s k) = False from propext ⟨hv, False.elim⟩, splitProj_false]

theorem famP_compl (U : Set X.Dom) (P Q : 𝒟) (α β : X.Dom → A.Dom) :
    famP U P Q α β = famP Uᶜ Q P α β := by
  funext x a
  unfold famP
  by_cases hx : x ∈ U <;> simp [hx]

theorem famP_comm (U : Set X.Dom) (P Q : 𝒟) (α β : X.Dom → A.Dom) (x : X.Dom) (a : A.Dom)
    (y : X.Dom) (b : A.Dom) :
    famP U P Q α β x a * famP U P Q α β y b - famP U P Q α β y b * famP U P Q α β x a =
      ((ind (α x = a) - ind (β x = a)) * (ind (α y = b) - ind (β y = b))) •
        ((if x ∈ U then P else Q) * (if y ∈ U then P else Q) -
          (if y ∈ U then P else Q) * (if x ∈ U then P else Q)) := by
  rw [famP_eq, famP_eq, splitProj_comm]

theorem ind_sub_of_eq {α β : X.Dom → A.Dom} {x : X.Dom} (hx : α x = β x) (a : A.Dom) :
    ind (α x = a) - ind (β x = a) = 0 := by
  rw [hx, sub_self]

end Family

theorem family_of_splits {α β : X.Dom → A.Dom} (hα : IsHom X A α) (hβ : IsHom X A β)
    (hsp : Splits orac X A α β) (har : orac = false → ∀ R, σ.arity R ≤ 2) {𝒟 : Type*}
    [CStarAlgebra 𝒟] [Nontrivial 𝒟] (μ : M₂ →⋆ₐ[ℂ] 𝒟) (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    ∃ p : X.Dom → A.Dom → 𝒟, IsQHom orac X A p ∧ maxComm p = t := by
  obtain ⟨U, ⟨x₀, hx₀U, hx₀⟩, ⟨y₀, hy₀U, hy₀⟩, hU⟩ := hsp
  have hcs : Real.cos (Real.arcsin (2 * t) / 2) * Real.sin (Real.arcsin (2 * t) / 2) = t := by
    have h1 : Real.sin (2 * (Real.arcsin (2 * t) / 2)) = 2 * t := by
      rw [mul_div_cancel₀ _ two_ne_zero, Real.sin_arcsin (by linarith) (by linarith)]
    rw [Real.sin_two_mul] at h1
    linarith
  have hP : IsStarProjection (μ E₂) := E₂_proj.map μ
  have hQ : IsStarProjection (μ (Fθ (Real.arcsin (2 * t) / 2))) := (Fθ_proj _).map μ
  have hPQ : ‖μ E₂ * μ (Fθ (Real.arcsin (2 * t) / 2)) -
      μ (Fθ (Real.arcsin (2 * t) / 2)) * μ E₂‖ = t := by
    rw [norm_map_comm μ, hcs, abs_of_nonneg ht0]
  set P := μ E₂ with hPdef
  set Q := μ (Fθ (Real.arcsin (2 * t) / 2)) with hQdef
  have hnormPQ : ∀ x y : X.Dom, ‖(if x ∈ U then P else Q) * (if y ∈ U then P else Q) -
      (if y ∈ U then P else Q) * (if x ∈ U then P else Q)‖ ≤ t := by
    intro x y
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp only [hx, hy, ↓reduceIte, sub_self,
      norm_zero, ht0, hPQ, le_refl]
    rw [← neg_sub, norm_neg, hPQ]
  refine ⟨famP U P Q α β, ⟨fun x a => ?_, fun x => famP_sum U P Q α β x,
    fun R tt htt s hss => ?_, fun ho R tt htt i j a b => ?_⟩, ?_⟩
  · rw [famP_eq]
    exact splitProj_proj (by split_ifs <;> assumption) _ _
  · by_cases hall : ∀ k, tt k ∈ U ∨ α (tt k) = β (tt k)
    · exact famP_same_side hP.isIdempotentElem.eq htt hα hβ hss hall
    by_cases hall' : ∀ k, tt k ∉ U ∨ α (tt k) = β (tt k)
    · rw [famP_compl]
      exact famP_same_side hQ.isIdempotentElem.eq htt hα hβ hss
        (fun k => by simpa [Set.mem_compl_iff] using hall' k)
    push Not at hall hall'
    obtain ⟨k₂, hk₂U, hk₂⟩ := hall
    obtain ⟨k₁, hk₁U, hk₁⟩ := hall'
    cases orac with
    | true => exact absurd ⟨R, tt, htt, k₁, k₂, rfl, rfl, Or.inl rfl⟩ (hU _ hk₁U _ hk₂U hk₁ hk₂).1
    | false =>
      have hn := har rfl R
      have hk : k₁ ≠ k₂ := fun h => hk₂U (h ▸ hk₁U)
      have hc1 : (fun k => if k = k₁ then α (tt k) else β (tt k)) ∈ A.rel R := by
        by_contra hc
        exact (hU _ hk₁U _ hk₂U hk₁ hk₂).1 ⟨R, tt, htt, k₁, k₂, rfl, rfl, Or.inr ⟨hk, hc⟩⟩
      have hc2 : (fun k => if k = k₂ then α (tt k) else β (tt k)) ∈ A.rel R := by
        by_contra hc
        exact (hU _ hk₁U _ hk₂U hk₁ hk₂).2 ⟨R, tt, htt, k₂, k₁, rfl, rfl, Or.inr ⟨hk.symm, hc⟩⟩
      have hall2 : ∀ k, k = k₁ ∨ k = k₂ := by
        intro k
        have h1 := k.isLt
        have h4 : k₁.val ≠ k₂.val := fun h => hk (Fin.ext h)
        rw [Fin.ext_iff, Fin.ext_iff]
        omega
      have hext : ∀ g : Fin (σ.arity R) → A.Dom, g k₁ = s k₁ → g k₂ = s k₂ → s ∉ A.rel R →
          g ∉ A.rel R := by
        intro g h1 h2 hs' hg
        apply hs'
        have : g = s := funext fun k => by
          rcases hall2 k with rfl | rfl
          · exact h1
          · exact h2
        exact this ▸ hg
      have n1 : ¬ (α (tt k₁) = s k₁ ∧ α (tt k₂) = s k₂) := fun h =>
        hext (α ∘ tt) h.1 h.2 hss (hα R tt htt)
      have n2 : ¬ (α (tt k₁) = s k₁ ∧ β (tt k₂) = s k₂) := fun h =>
        hext _ (by simpa using h.1) (by simpa [hk.symm] using h.2) hss hc1
      have n3 : ¬ (β (tt k₁) = s k₁ ∧ α (tt k₂) = s k₂) := fun h =>
        hext _ (by simpa [hk] using h.1) (by simpa using h.2) hss hc2
      have n4 : ¬ (β (tt k₁) = s k₁ ∧ β (tt k₂) = s k₂) := fun h =>
        hext (β ∘ tt) h.1 h.2 hss (hβ R tt htt)
      rcases lt_or_gt_of_ne hk with hlt | hlt
      · rw [(ofFn_prod_two hn (fun k => famP U P Q α β (tt k) (s k)) hlt).1,
          famP_of_mem P Q (Or.inl hk₁U), famP_of_not_mem P Q (Or.inl hk₂U)]
        exact splitProj_mul_eq_zero P Q _ _ _ _ n1 n2 n3 n4
      · rw [(ofFn_prod_two hn (fun k => famP U P Q α β (tt k) (s k)) hlt).1,
          famP_of_mem P Q (Or.inl hk₁U), famP_of_not_mem P Q (Or.inl hk₂U)]
        exact splitProj_mul_eq_zero Q P _ _ _ _ (fun h => n1 ⟨h.2, h.1⟩) (fun h => n3 ⟨h.2, h.1⟩)
          (fun h => n2 ⟨h.2, h.1⟩) (fun h => n4 ⟨h.2, h.1⟩)
  · rw [Commute, SemiconjBy, ← sub_eq_zero, famP_comm]
    by_cases hxi : α (tt i) = β (tt i)
    · rw [ind_sub_of_eq hxi, zero_mul, zero_smul]
    by_cases hyj : α (tt j) = β (tt j)
    · rw [ind_sub_of_eq hyj, mul_zero, zero_smul]
    by_cases hside : (tt i ∈ U ↔ tt j ∈ U)
    · by_cases hi : tt i ∈ U
      · rw [ite_eq_left hi, ite_eq_left (hside.mp hi), sub_self, smul_zero]
      · rw [ite_eq_right hi, ite_eq_right (fun h => hi (hside.mpr h)), sub_self, smul_zero]
    exfalso
    by_cases hi : tt i ∈ U
    · have hj : tt j ∉ U := fun h => hside ⟨fun _ => h, fun _ => hi⟩
      exact (hU _ hi _ hj hxi hyj).1 ⟨R, tt, htt, i, j, rfl, rfl, Or.inl ho⟩
    · have hj : tt j ∈ U := by
        by_contra h
        exact hside ⟨fun h' => absurd h' hi, fun h' => absurd h' h⟩
      exact (hU _ hj _ hi hyj hxi).1 ⟨R, tt, htt, j, i, rfl, rfl, Or.inl ho⟩
  · refine le_antisymm (maxComm_le _ ht0 fun x a y b => ?_) ?_
    · rw [famP_comm, norm_smul, norm_mul]
      calc ‖ind (α x = a) - ind (β x = a)‖ * ‖ind (α y = b) - ind (β y = b)‖ *
            ‖(if x ∈ U then P else Q) * (if y ∈ U then P else Q) -
              (if y ∈ U then P else Q) * (if x ∈ U then P else Q)‖ ≤ 1 * 1 * t := by
            gcongr
            · exact norm_ind_sub_le _ _
            · exact norm_ind_sub_le _ _
            · exact hnormPQ x y
        _ = t := by ring
    · have h := norm_comm_le_maxComm (famP U P Q α β) x₀ (α x₀) y₀ (α y₀)
      rw [famP_comm, ite_eq_left hx₀U, ite_eq_right hy₀U, norm_smul, hPQ] at h
      have h1 : ind (α x₀ = α x₀) - ind (β x₀ = α x₀) = 1 := by
        simp [ind, Ne.symm hx₀]
      have h2 : ind (α y₀ = α y₀) - ind (β y₀ = α y₀) = 1 := by
        simp [ind, Ne.symm hy₀]
      rw [h1, h2, mul_one, norm_one, one_mul] at h
      exact h

end B0060
