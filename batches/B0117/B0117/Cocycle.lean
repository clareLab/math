module

public import B0117.TwoBlockSum

@[expose] public section

namespace B0117

open B0055

open Finset Function B0055.Statements

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

def IsCocycleForm (a b c : Fin d) (T : (Fin d → V) → K) : Prop :=
  (∀ u : Equiv.Perm (Fin d), u a = a → u b = b → ∀ h, T (h ∘ u) = T h) ∧
    (∀ h, T h + T (h ∘ Equiv.swap a b) = 0) ∧
    ∀ h, T h + T (h ∘ ⇑(Equiv.swap a c * Equiv.swap a b)) = T (h ∘ Equiv.swap b c)

omit [Field K] [AddCommGroup V] [Module K V] in
theorem comp_perm_mul (h : Fin d → V) (g u : Equiv.Perm (Fin d)) :
    h ∘ ⇑(g * u) = (h ∘ ⇑g) ∘ ⇑u := by
  rw [Equiv.Perm.coe_mul]; rfl

omit [Field K] [AddCommGroup V] [Module K V] in
theorem comp_perm_inv_mul (h : Fin d → V) (g g' : Equiv.Perm (Fin d)) :
    h ∘ ⇑g' = (h ∘ ⇑g) ∘ ⇑(g⁻¹ * g') := by
  funext x; simp

omit [Field K] [AddCommGroup V] [Module K V] in
theorem comp_conj (h : Fin d → V) (v g : Equiv.Perm (Fin d)) :
    (h ∘ ⇑v) ∘ ⇑g = (h ∘ ⇑g) ∘ ⇑(g⁻¹ * v * g) := by
  rw [← comp_perm_mul, mul_assoc]; exact comp_perm_inv_mul _ _ _

omit [Field K] [AddCommGroup V] [Module K V] in
theorem perm_apply_inv (g : Equiv.Perm (Fin d)) (x : Fin d) : g (g⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

omit [Field K] [AddCommGroup V] [Module K V] in
theorem perm_inv_apply (g : Equiv.Perm (Fin d)) (x : Fin d) : g⁻¹ (g x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

theorem exists_perm_triple {a b c i j l : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ g : Equiv.Perm (Fin d), g a = i ∧ g b = j ∧ g c = l := by
  have inj : ∀ {x y z : Fin d}, x ≠ y → x ≠ z → y ≠ z → Injective ![x, y, z] := by
    intro x y z hxy hxz hyz p q hpq
    fin_cases p <;> fin_cases q <;> simp_all [eq_comm]
  obtain ⟨g, hg⟩ := exists_perm_comp_eq' (inj hab hac hbc) (inj hij hil hjl)
  exact ⟨g, hg 0, hg 1, hg 2⟩

theorem exists_perm_pair {a b i j : Fin d} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ g : Equiv.Perm (Fin d), g a = i ∧ g b = j := by
  have inj : ∀ {x y : Fin d}, x ≠ y → Injective ![x, y] := by
    intro x y hxy p q hpq
    fin_cases p <;> fin_cases q <;> simp_all [eq_comm]
  obtain ⟨g, hg⟩ := exists_perm_comp_eq' (inj hab) (inj hij)
  exact ⟨g, hg 0, hg 1⟩

namespace IsCocycleForm

variable {a b c : Fin d} {T : (Fin d → V) → K}

omit [AddCommGroup V] [Module K V] in
theorem comp_eq (hT : IsCocycleForm a b c T) {g g' : Equiv.Perm (Fin d)} (ha : g a = g' a)
    (hb : g b = g' b) (h : Fin d → V) : T (h ∘ g') = T (h ∘ g) := by
  rw [comp_perm_inv_mul h g g', hT.1 _ (by simp [Equiv.Perm.mul_apply, ← ha])
    (by simp [Equiv.Perm.mul_apply, ← hb])]

omit [AddCommGroup V] [Module K V] in
theorem comp_add_comp (hT : IsCocycleForm a b c T) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {g₁ g₂ g₃ : Equiv.Perm (Fin d)} (h13 : g₁ a = g₃ a) (h12 : g₁ b = g₂ a)
    (h23 : g₂ b = g₃ b) (hne : g₂ b ≠ g₁ a) (h : Fin d → V) :
    T (h ∘ g₁) + T (h ∘ g₂) = T (h ∘ g₃) := by
  have h1 : g₁ a ≠ g₁ b := fun e => hab (g₁.injective e)
  have h2 : g₁ b ≠ g₂ b := by rw [h12]; exact fun e => hab (g₂.injective e)
  obtain ⟨g, hga, hgb, hgc⟩ := exists_perm_triple hab hac hbc h1 (Ne.symm hne) h2
  have key := hT.2.2 (h ∘ g)
  rw [← comp_perm_mul, ← comp_perm_mul] at key
  have e2a : (g * (Equiv.swap a c * Equiv.swap a b)) a = g₂ a := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab.symm, hbc, hgb, h12]
  have e2b : (g * (Equiv.swap a c * Equiv.swap a b)) b = g₂ b := by
    simp [Equiv.Perm.mul_apply, hgc]
  have e3a : (g * Equiv.swap b c) a = g₃ a := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab, hac, hga, h13]
  have e3b : (g * Equiv.swap b c) b = g₃ b := by
    simp [Equiv.Perm.mul_apply, hgc, h23]
  rw [hT.comp_eq (g := g) (g' := g₁) hga hgb,
    hT.comp_eq (g := g * (Equiv.swap a c * Equiv.swap a b)) (g' := g₂) e2a e2b,
    hT.comp_eq (g := g * Equiv.swap b c) (g' := g₃) e3a e3b]
  exact key

omit [AddCommGroup V] [Module K V] in
theorem comp_add_comp_swap (hT : IsCocycleForm a b c T) {g₁ g₂ : Equiv.Perm (Fin d)}
    (h1 : g₁ a = g₂ b) (h2 : g₁ b = g₂ a) (h : Fin d → V) : T (h ∘ g₁) + T (h ∘ g₂) = 0 := by
  have key := hT.2.1 (h ∘ g₁)
  rw [← comp_perm_mul] at key
  have ea : (g₁ * Equiv.swap a b) a = g₂ a := by simp [Equiv.Perm.mul_apply, h2]
  have eb : (g₁ * Equiv.swap a b) b = g₂ b := by simp [Equiv.Perm.mul_apply, h1]
  rwa [← hT.comp_eq (g := g₁ * Equiv.swap a b) (g' := g₂) ea eb] at key

omit [AddCommGroup V] [Module K V] in
theorem add {T' : (Fin d → V) → K} (hT : IsCocycleForm a b c T)
    (hT' : IsCocycleForm a b c T') : IsCocycleForm a b c (fun h => T h + T' h) := by
  refine ⟨fun u ha hb h => ?_, fun h => ?_, fun h => ?_⟩
  · show T (h ∘ u) + T' (h ∘ u) = T h + T' h
    rw [hT.1 u ha hb, hT'.1 u ha hb]
  · show T h + T' h + (T (h ∘ _) + T' (h ∘ _)) = 0
    linear_combination hT.2.1 h + hT'.2.1 h
  · show T h + T' h + (T (h ∘ _) + T' (h ∘ _)) = T (h ∘ _) + T' (h ∘ _)
    linear_combination hT.2.2 h + hT'.2.2 h

omit [AddCommGroup V] [Module K V] in
theorem const_mul (hT : IsCocycleForm a b c T) (r : K) :
    IsCocycleForm a b c (fun h => r * T h) := by
  refine ⟨fun u ha hb h => ?_, fun h => ?_, fun h => ?_⟩
  · show r * T (h ∘ u) = r * T h
    rw [hT.1 u ha hb]
  · show r * T h + r * T (h ∘ _) = 0
    linear_combination r * hT.2.1 h
  · show r * T h + r * T (h ∘ _) = r * T (h ∘ _)
    linear_combination r * hT.2.2 h

omit [AddCommGroup V] [Module K V] in
theorem sub {T' : (Fin d → V) → K} (hT : IsCocycleForm a b c T)
    (hT' : IsCocycleForm a b c T') : IsCocycleForm a b c (fun h => T h - T' h) := by
  refine ⟨fun u ha hb h => ?_, fun h => ?_, fun h => ?_⟩
  · show T (h ∘ u) - T' (h ∘ u) = T h - T' h
    rw [hT.1 u ha hb, hT'.1 u ha hb]
  · show T h - T' h + (T (h ∘ _) - T' (h ∘ _)) = 0
    linear_combination hT.2.1 h - hT'.2.1 h
  · show T h - T' h + (T (h ∘ _) - T' (h ∘ _)) = T (h ∘ _) - T' (h ∘ _)
    linear_combination hT.2.2 h - hT'.2.2 h

omit [AddCommGroup V] [Module K V] in
theorem zero : IsCocycleForm a b c (fun _ : Fin d → V => (0 : K)) :=
  ⟨fun _ _ _ _ => rfl, fun _ => add_zero 0, fun _ => add_zero 0⟩

omit [AddCommGroup V] [Module K V] in
theorem sum {ι : Type*} (s : Finset ι) {F : ι → (Fin d → V) → K}
    (hF : ∀ x ∈ s, IsCocycleForm a b c (F x)) :
    IsCocycleForm a b c (fun h => ∑ x ∈ s, F x h) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero : IsCocycleForm a b c (fun _ : Fin d → V => (0 : K)))
  | insert x s hx ih =>
    have h1 := (hF x (mem_insert_self x s)).add (ih fun y hy => hF y (mem_insert_of_mem hy))
    refine ⟨fun u ha hb h => ?_, fun h => ?_, fun h => ?_⟩
    · simp only [sum_insert hx]; exact h1.1 u ha hb h
    · simp only [sum_insert hx]; exact h1.2.1 h
    · simp only [sum_insert hx]; exact h1.2.2 h

end IsCocycleForm

omit [AddCommGroup V] [Module K V] in
theorem isCocycleForm_of_invariant {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {B : (Fin d → V) → K} (hB : ∀ u : Equiv.Perm (Fin d), u a = a → ∀ h, B (h ∘ u) = B h) :
    IsCocycleForm a b c (fun h => B h - B (h ∘ Equiv.swap a b)) := by
  have key : ∀ (g g' : Equiv.Perm (Fin d)), g a = g' a → ∀ h, B (h ∘ g') = B (h ∘ g) := by
    intro g g' hg h
    rw [comp_perm_inv_mul h g g', hB _ (by simp [Equiv.Perm.mul_apply, ← hg])]
  have hone : ∀ h : Fin d → V, B (h ∘ ⇑(1 : Equiv.Perm (Fin d))) = B h := fun h => rfl
  refine ⟨fun u ha hb h => ?_, fun h => ?_, fun h => ?_⟩
  · show B (h ∘ u) - B ((h ∘ u) ∘ Equiv.swap a b) = B h - B (h ∘ Equiv.swap a b)
    rw [← comp_perm_mul, key (Equiv.swap a b) (u * Equiv.swap a b)
      (by simp [Equiv.Perm.mul_apply, hb]), key 1 u (by simp [ha]) h, hone]
  · show B h - B (h ∘ Equiv.swap a b) + (B (h ∘ Equiv.swap a b) -
      B ((h ∘ Equiv.swap a b) ∘ Equiv.swap a b)) = 0
    rw [← comp_perm_mul, Equiv.swap_mul_self, hone]
    ring
  · show B h - B (h ∘ Equiv.swap a b) + (B (h ∘ ⇑(Equiv.swap a c * Equiv.swap a b)) -
      B ((h ∘ ⇑(Equiv.swap a c * Equiv.swap a b)) ∘ Equiv.swap a b)) =
      B (h ∘ Equiv.swap b c) - B ((h ∘ Equiv.swap b c) ∘ Equiv.swap a b)
    rw [← comp_perm_mul, ← comp_perm_mul,
      key (Equiv.swap a b) (Equiv.swap a c * Equiv.swap a b)
        (by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab.symm, hbc]),
      key (Equiv.swap b c * Equiv.swap a b) (Equiv.swap a c * Equiv.swap a b * Equiv.swap a b)
        (by simp [Equiv.Perm.mul_apply]),
      key 1 (Equiv.swap b c) (by simp [Equiv.swap_apply_of_ne_of_ne, hab, hac]) h, hone]
    ring

theorem twoBlockSum_comm [CharP K 2] {m : ℕ} (σ : (Fin (m + 1) → V) →ₘₗ[K] K)
    (i j : Fin (2 * m + 2)) (h : Fin (2 * m + 2) → V) :
    twoBlockSum σ i j h = twoBlockSum σ j i h := by
  unfold twoBlockSum
  refine Finset.sum_nbij' (fun J => Jᶜ) (fun J => Jᶜ) ?_ ?_ (fun J _ => compl_compl J)
    (fun J _ => compl_compl J) (fun J _ => ?_)
  · intro J hJ
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_compl] at hJ ⊢
    exact ⟨card_compl_half hJ.1, hJ.2.2, fun h => h hJ.2.1⟩
  · intro J hJ
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_compl] at hJ ⊢
    exact ⟨card_compl_half hJ.1, hJ.2.2, fun h => h hJ.2.1⟩
  · simp only [compl_compl]; ring

theorem isCocycleForm_twoBlockSum [CharP K 2] {m : ℕ} {σ : (Fin (m + 1) → V) →ₘₗ[K] K}
    (hσ : ∀ (π : Equiv.Perm (Fin (m + 1))) h, σ (h ∘ π) = σ h) {a b c : Fin (2 * m + 2)}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : IsCocycleForm a b c (twoBlockSum σ a b) := by
  refine ⟨fun u ha hb h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [twoBlockSum_comp_perm hσ, ha, hb]
  · rw [twoBlockSum_comp_perm hσ, Equiv.swap_apply_left, Equiv.swap_apply_right,
      twoBlockSum_comm σ b a]
    exact CharTwo.add_self_eq_zero _
  · rw [twoBlockSum_comp_perm hσ, twoBlockSum_comp_perm hσ]
    have e1 : (Equiv.swap a c * Equiv.swap a b) a = b := by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab.symm, hbc]
    have e2 : (Equiv.swap a c * Equiv.swap a b) b = c := by simp [Equiv.Perm.mul_apply]
    have e3 : (Equiv.swap b c) a = a := Equiv.swap_apply_of_ne_of_ne hab hac
    rw [e1, e2, e3, Equiv.swap_apply_left, ← sub_eq_zero, CharTwo.sub_eq_add]
    let f : Finset (Fin (2 * m + 2)) → K := fun J => blockVal σ J h * blockVal σ Jᶜ h
    have hf : ∀ J, f Jᶜ = f J := fun J => by simp only [f, compl_compl]; ring
    let S := (univ : Finset (Fin (2 * m + 2))).powersetCard (m + 1)
    have hsum : ∀ i j, twoBlockSum σ i j h = ∑ J ∈ S, if i ∈ J ∧ j ∉ J then f J else 0 := by
      intro i j
      unfold twoBlockSum
      rw [Finset.sum_filter]
    rw [hsum, hsum, hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    let F : Finset (Fin (2 * m + 2)) → K := fun J => (if a ∈ J ∧ b ∉ J then f J else 0) +
      (if b ∈ J ∧ c ∉ J then f J else 0) + (if a ∈ J ∧ c ∉ J then f J else 0)
    show ∑ J ∈ S, F J = 0
    rw [← Finset.sum_filter_add_sum_filter_not S (fun J => a ∈ J)]
    have hre : ∑ J ∈ S.filter (fun J => a ∉ J), F J =
        ∑ J ∈ S.filter (fun J => a ∈ J), F Jᶜ := by
      refine Finset.sum_nbij' (fun J => Jᶜ) (fun J => Jᶜ) ?_ ?_ (fun J _ => compl_compl J)
        (fun J _ => compl_compl J) (fun J _ => by rw [compl_compl])
      · intro J hJ
        simp only [S, mem_filter, mem_powersetCard, subset_univ, true_and, mem_compl] at hJ ⊢
        exact ⟨card_compl_half hJ.1, hJ.2⟩
      · intro J hJ
        simp only [S, mem_filter, mem_powersetCard, subset_univ, true_and, mem_compl,
          not_not] at hJ ⊢
        exact ⟨card_compl_half hJ.1, hJ.2⟩
    rw [hre, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun J hJ => ?_
    have haJ : a ∈ J := (mem_filter.1 hJ).2
    by_cases hbJ : b ∈ J <;> by_cases hcJ : c ∈ J <;> simp [F, hf, haJ, hbJ, hcJ] <;>
      exact CharTwo.add_self_eq_zero _

end B0117
