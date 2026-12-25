module

public import B0117.Cocycle

@[expose] public section

namespace B0117

open B0055

open Finset Function

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

theorem exists_perm_comp_eq_of_finite {α : Type} [Finite α] {s : ℕ} {e e' : Fin s → α}
    (he : Injective e) (he' : Injective e') : ∃ σ : Equiv.Perm α, ∀ j, σ (e j) = e' j := by
  let e₀ : {x // x ∈ Set.range e} ≃ {x // x ∈ Set.range e'} :=
    (Equiv.ofInjective e he).symm.trans (Equiv.ofInjective e' he')
  refine ⟨e₀.extendSubtype, fun j => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e₀ (e j) ⟨j, rfl⟩]
  have : (Equiv.ofInjective e he).symm ⟨e j, ⟨j, rfl⟩⟩ = j :=
    (Equiv.ofInjective e he).symm_apply_eq.2 (Subtype.ext rfl)
  simp [e₀, this]

theorem exists_perm_fix_comp_eq {S : Finset (Fin d)} {s : ℕ} {e e' : Fin s → Fin d}
    (he : Injective e) (he' : Injective e') (hS : ∀ j, e j ∈ S) (hS' : ∀ j, e' j ∈ S) :
    ∃ σ : Equiv.Perm (Fin d), (∀ i, i ∉ S → σ i = i) ∧ ∀ j, σ (e j) = e' j := by
  obtain ⟨τ, hτ⟩ := exists_perm_comp_eq_of_finite (α := {x // x ∈ S})
    (e := fun j => ⟨e j, hS j⟩) (e' := fun j => ⟨e' j, hS' j⟩)
    (fun i j h => he (congrArg Subtype.val h)) (fun i j h => he' (congrArg Subtype.val h))
  refine ⟨Equiv.Perm.ofSubtype τ, fun i hi => Equiv.Perm.ofSubtype_apply_of_not_mem τ hi,
    fun j => ?_⟩
  rw [Equiv.Perm.ofSubtype_apply_of_mem τ (hS j), hτ j]

theorem exists_perm_fix_triple {S : Finset (Fin d)} {a b c i j l : Fin d} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (hi : i ∈ S) (hj : j ∈ S) (hl : l ∈ S) :
    ∃ g : Equiv.Perm (Fin d), (∀ x, x ∉ S → g x = x) ∧ g a = i ∧ g b = j ∧ g c = l := by
  have inj : ∀ {x y z : Fin d}, x ≠ y → x ≠ z → y ≠ z → Injective ![x, y, z] := by
    intro x y z hxy hxz hyz p q hpq
    fin_cases p <;> fin_cases q <;> simp_all [eq_comm]
  have mem : ∀ {x y z : Fin d}, x ∈ S → y ∈ S → z ∈ S → ∀ p, ![x, y, z] p ∈ S := by
    intro x y z hx hy hz p
    fin_cases p <;> simpa
  obtain ⟨g, hfix, hg⟩ := exists_perm_fix_comp_eq (inj hab hac hbc) (inj hij hil hjl)
    (mem ha hb hc) (mem hi hj hl)
  exact ⟨g, hfix, hg 0, hg 1, hg 2⟩

theorem perm_mem_of_fix {S : Finset (Fin d)} {g : Equiv.Perm (Fin d)}
    (hg : ∀ x, x ∉ S → g x = x) {i : Fin d} (hi : i ∈ S) : g i ∈ S := by
  by_contra h
  have h1 : g (g i) = g i := hg _ h
  exact h (by rw [g.injective h1]; exact hi)

theorem fix_mul {S : Finset (Fin d)} {g g' : Equiv.Perm (Fin d)} (hg : ∀ x, x ∉ S → g x = x)
    (hg' : ∀ x, x ∉ S → g' x = x) : ∀ x, x ∉ S → (g * g') x = x := fun x hx => by
  rw [Equiv.Perm.mul_apply, hg' x hx, hg x hx]

theorem fix_inv {S : Finset (Fin d)} {g : Equiv.Perm (Fin d)} (hg : ∀ x, x ∉ S → g x = x) :
    ∀ x, x ∉ S → g⁻¹ x = x := fun x hx => by
  rw [Equiv.Perm.inv_eq_iff_eq]; exact (hg x hx).symm

theorem fix_swap {S : Finset (Fin d)} {a b : Fin d} (ha : a ∈ S) (hb : b ∈ S) :
    ∀ x, x ∉ S → Equiv.swap a b x = x := fun _ hx =>
  Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ ha)) (fun h => hx (h ▸ hb))

def IsPartialCocycleForm (S : Finset (Fin d)) (a b c : Fin d) (T : (Fin d → V) → K) : Prop :=
  (∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a → u b = b →
      ∀ h, T (h ∘ u) = T h) ∧
    (∀ h, T h + T (h ∘ Equiv.swap a b) = 0) ∧
    ∀ h, T h + T (h ∘ ⇑(Equiv.swap a c * Equiv.swap a b)) = T (h ∘ Equiv.swap b c)

namespace IsPartialCocycleForm

variable {S : Finset (Fin d)} {a b c : Fin d} {T : (Fin d → V) → K}

omit [AddCommGroup V] [Module K V] in
theorem comp_eq (hT : IsPartialCocycleForm S a b c T) {g g' : Equiv.Perm (Fin d)}
    (hg : ∀ x, x ∉ S → g x = x) (hg' : ∀ x, x ∉ S → g' x = x) (ha : g a = g' a)
    (hb : g b = g' b) (h : Fin d → V) : T (h ∘ g') = T (h ∘ g) := by
  rw [comp_perm_inv_mul h g g', hT.1 _ (fix_mul (fix_inv hg) hg')
    (by simp [Equiv.Perm.mul_apply, ← ha]) (by simp [Equiv.Perm.mul_apply, ← hb])]

omit [AddCommGroup V] [Module K V] in
theorem comp_add_comp (hT : IsPartialCocycleForm S a b c T) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) {g₁ g₂ g₃ : Equiv.Perm (Fin d)}
    (hg₁ : ∀ x, x ∉ S → g₁ x = x) (hg₂ : ∀ x, x ∉ S → g₂ x = x)
    (hg₃ : ∀ x, x ∉ S → g₃ x = x) (h13 : g₁ a = g₃ a) (h12 : g₁ b = g₂ a)
    (h23 : g₂ b = g₃ b) (hne : g₂ b ≠ g₁ a) (h : Fin d → V) :
    T (h ∘ g₁) + T (h ∘ g₂) = T (h ∘ g₃) := by
  have h1 : g₁ a ≠ g₁ b := fun e => hab (g₁.injective e)
  have h2 : g₁ b ≠ g₂ b := by rw [h12]; exact fun e => hab (g₂.injective e)
  obtain ⟨g, hg, hga, hgb, hgc⟩ := exists_perm_fix_triple hab hac hbc h1 (Ne.symm hne) h2
    haS hbS hcS (perm_mem_of_fix hg₁ haS) (perm_mem_of_fix hg₁ hbS) (perm_mem_of_fix hg₂ hbS)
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
  have f2 := fix_mul hg (fix_mul (fix_swap haS hcS) (fix_swap haS hbS))
  have f3 := fix_mul hg (fix_swap hbS hcS)
  rw [hT.comp_eq (g := g) (g' := g₁) hg hg₁ hga hgb,
    hT.comp_eq (g := g * (Equiv.swap a c * Equiv.swap a b)) (g' := g₂) f2 hg₂ e2a e2b,
    hT.comp_eq (g := g * Equiv.swap b c) (g' := g₃) f3 hg₃ e3a e3b]
  exact key

omit [AddCommGroup V] [Module K V] in
theorem comp_add_comp_swap (hT : IsPartialCocycleForm S a b c T) (haS : a ∈ S) (hbS : b ∈ S)
    {g₁ g₂ : Equiv.Perm (Fin d)} (hg₁ : ∀ x, x ∉ S → g₁ x = x)
    (hg₂ : ∀ x, x ∉ S → g₂ x = x) (h1 : g₁ a = g₂ b) (h2 : g₁ b = g₂ a) (h : Fin d → V) :
    T (h ∘ g₁) + T (h ∘ g₂) = 0 := by
  have key := hT.2.1 (h ∘ g₁)
  rw [← comp_perm_mul] at key
  have ea : (g₁ * Equiv.swap a b) a = g₂ a := by simp [Equiv.Perm.mul_apply, h2]
  have eb : (g₁ * Equiv.swap a b) b = g₂ b := by simp [Equiv.Perm.mul_apply, h1]
  rwa [← hT.comp_eq (g := g₁ * Equiv.swap a b) (g' := g₂)
    (fix_mul hg₁ (fix_swap haS hbS)) hg₂ ea eb] at key

omit [AddCommGroup V] [Module K V] in
theorem add {T' : (Fin d → V) → K} (hT : IsPartialCocycleForm S a b c T)
    (hT' : IsPartialCocycleForm S a b c T') :
    IsPartialCocycleForm S a b c (fun h => T h + T' h) := by
  refine ⟨fun u hu ha hb h => ?_, fun h => ?_, fun h => ?_⟩
  · show T (h ∘ u) + T' (h ∘ u) = T h + T' h
    rw [hT.1 u hu ha hb, hT'.1 u hu ha hb]
  · show T h + T' h + (T (h ∘ _) + T' (h ∘ _)) = 0
    linear_combination hT.2.1 h + hT'.2.1 h
  · show T h + T' h + (T (h ∘ _) + T' (h ∘ _)) = T (h ∘ _) + T' (h ∘ _)
    linear_combination hT.2.2 h + hT'.2.2 h

omit [AddCommGroup V] [Module K V] in
theorem const_mul (hT : IsPartialCocycleForm S a b c T) (r : K) :
    IsPartialCocycleForm S a b c (fun h => r * T h) := by
  refine ⟨fun u hu ha hb h => ?_, fun h => ?_, fun h => ?_⟩
  · show r * T (h ∘ u) = r * T h
    rw [hT.1 u hu ha hb]
  · show r * T h + r * T (h ∘ _) = 0
    linear_combination r * hT.2.1 h
  · show r * T h + r * T (h ∘ _) = r * T (h ∘ _)
    linear_combination r * hT.2.2 h

omit [AddCommGroup V] [Module K V] in
theorem sub {T' : (Fin d → V) → K} (hT : IsPartialCocycleForm S a b c T)
    (hT' : IsPartialCocycleForm S a b c T') :
    IsPartialCocycleForm S a b c (fun h => T h - T' h) := by
  refine ⟨fun u hu ha hb h => ?_, fun h => ?_, fun h => ?_⟩
  · show T (h ∘ u) - T' (h ∘ u) = T h - T' h
    rw [hT.1 u hu ha hb, hT'.1 u hu ha hb]
  · show T h - T' h + (T (h ∘ _) - T' (h ∘ _)) = 0
    linear_combination hT.2.1 h - hT'.2.1 h
  · show T h - T' h + (T (h ∘ _) - T' (h ∘ _)) = T (h ∘ _) - T' (h ∘ _)
    linear_combination hT.2.2 h - hT'.2.2 h

omit [AddCommGroup V] [Module K V] in
theorem zero : IsPartialCocycleForm S a b c (fun _ : Fin d → V => (0 : K)) :=
  ⟨fun _ _ _ _ _ => rfl, fun _ => add_zero 0, fun _ => add_zero 0⟩

end IsPartialCocycleForm

omit [AddCommGroup V] [Module K V] in
theorem isPartialCocycleForm_of_invariant {S : Finset (Fin d)} {a b c : Fin d} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S)
    {B : (Fin d → V) → K}
    (hB : ∀ u : Equiv.Perm (Fin d), (∀ x, x ∉ S → u x = x) → u a = a → ∀ h, B (h ∘ u) = B h) :
    IsPartialCocycleForm S a b c (fun h => B h - B (h ∘ Equiv.swap a b)) := by
  have key : ∀ (g g' : Equiv.Perm (Fin d)), (∀ x, x ∉ S → g x = x) →
      (∀ x, x ∉ S → g' x = x) → g a = g' a → ∀ h, B (h ∘ g') = B (h ∘ g) := by
    intro g g' hgS hg'S hg h
    rw [comp_perm_inv_mul h g g', hB _ (fix_mul (fix_inv hgS) hg'S)
      (by simp [Equiv.Perm.mul_apply, ← hg])]
  have hone : ∀ h : Fin d → V, B (h ∘ ⇑(1 : Equiv.Perm (Fin d))) = B h := fun h => rfl
  have f1 : ∀ x, x ∉ S → (1 : Equiv.Perm (Fin d)) x = x := fun x _ => rfl
  have fab := fix_swap haS hbS
  have fac := fix_swap haS hcS
  have fbc := fix_swap hbS hcS
  refine ⟨fun u hu ha hb h => ?_, fun h => ?_, fun h => ?_⟩
  · show B (h ∘ u) - B ((h ∘ u) ∘ Equiv.swap a b) = B h - B (h ∘ Equiv.swap a b)
    rw [← comp_perm_mul, key (Equiv.swap a b) (u * Equiv.swap a b) fab (fix_mul hu fab)
      (by simp [Equiv.Perm.mul_apply, hb]), key 1 u f1 hu (by simp [ha]) h, hone]
  · show B h - B (h ∘ Equiv.swap a b) + (B (h ∘ Equiv.swap a b) -
      B ((h ∘ Equiv.swap a b) ∘ Equiv.swap a b)) = 0
    rw [← comp_perm_mul, Equiv.swap_mul_self, hone]
    ring
  · show B h - B (h ∘ Equiv.swap a b) + (B (h ∘ ⇑(Equiv.swap a c * Equiv.swap a b)) -
      B ((h ∘ ⇑(Equiv.swap a c * Equiv.swap a b)) ∘ Equiv.swap a b)) =
      B (h ∘ Equiv.swap b c) - B ((h ∘ Equiv.swap b c) ∘ Equiv.swap a b)
    rw [← comp_perm_mul, ← comp_perm_mul,
      key (Equiv.swap a b) (Equiv.swap a c * Equiv.swap a b) fab (fix_mul fac fab)
        (by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hab.symm, hbc]),
      key (Equiv.swap b c * Equiv.swap a b) (Equiv.swap a c * Equiv.swap a b * Equiv.swap a b)
        (fix_mul fbc fab) (fix_mul (fix_mul fac fab) fab) (by simp [Equiv.Perm.mul_apply]),
      key 1 (Equiv.swap b c) f1 fbc (by simp [Equiv.swap_apply_of_ne_of_ne, hab, hac]) h, hone]
    ring

end B0117
