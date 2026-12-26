module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.PrincipalIdealDomain
public import B0134.Linear.Dimension

@[expose] public section

namespace B0134

open Module Polynomial

universe u

noncomputable section

variable {K : Type u} [Field K] {A : Type*} [AddCommGroup A] [Module K A]

def IsCyclicVector (t : Module.End K A) (v : A) : Prop :=
  Submodule.span K (Set.range fun i : ℕ => (t ^ i) v) = ⊤

theorem aeval_mem_of_mem {B : Type*} [Ring B] [Algebra K B] (S : Subalgebra K B) {t : B}
    (ht : t ∈ S) (p : K[X]) : aeval t p ∈ S := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact S.add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial]
    exact S.mul_mem (S.algebraMap_mem c) (S.pow_mem ht n)

theorem aeval_apply_mem {t : Module.End K A} {U : Submodule K A} (hU : ∀ x ∈ U, t x ∈ U)
    (p : K[X]) {x : A} (hx : x ∈ U) : aeval t p x ∈ U := by
  let S : Subalgebra K (Module.End K A) :=
    { carrier := {f | ∀ x ∈ U, f x ∈ U}
      mul_mem' := by
        intro f g hf hg x hx
        exact hf _ (hg x hx)
      one_mem' := by
        intro x hx
        exact hx
      add_mem' := by
        intro f g hf hg x hx
        exact U.add_mem (hf x hx) (hg x hx)
      zero_mem' := by
        intro x _
        exact U.zero_mem
      algebraMap_mem' := by
        intro c x hx
        rw [Module.algebraMap_end_apply]
        exact U.smul_mem c hx }
  have h := aeval_mem_of_mem S (t := t) hU p
  exact h x hx

theorem aeval_prod_mem {t : Module.End K A} {W : Submodule K (A × A)}
    (hW : ∀ a b, (a, b) ∈ W → (t a, t b) ∈ W) (p : K[X]) {a b : A} (h : (a, b) ∈ W) :
    (aeval t p a, aeval t p b) ∈ W := by
  let S : Subalgebra K (Module.End K A) :=
    { carrier := {f | ∀ a b, (a, b) ∈ W → (f a, f b) ∈ W}
      mul_mem' := by
        intro f g hf hg a b hab
        exact hf _ _ (hg a b hab)
      one_mem' := by
        intro a b hab
        exact hab
      add_mem' := by
        intro f g hf hg a b hab
        have h' := W.add_mem (hf a b hab) (hg a b hab)
        rwa [Prod.mk_add_mk] at h'
      zero_mem' := by
        intro a b _
        exact W.zero_mem
      algebraMap_mem' := by
        intro c a b hab
        rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply]
        have h' := W.smul_mem c hab
        rwa [Prod.smul_mk] at h' }
  have h' := aeval_mem_of_mem S (t := t) hW p
  exact h' a b h

theorem aeval_apply_comm (t : Module.End K A) (p q : K[X]) (x : A) :
    aeval t p (aeval t q x) = aeval t q (aeval t p x) :=
  LinearMap.congr_fun ((Commute.all p q).map (aeval t)).eq x

theorem IsCyclicVector.exists_aeval_eq {t : Module.End K A} {v : A} (h : IsCyclicVector t v)
    (x : A) : ∃ p : K[X], aeval t p v = x := by
  let S : Submodule K A :=
    { carrier := {x | ∃ p : K[X], aeval t p v = x}
      add_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨p + q, by rw [map_add, LinearMap.add_apply]⟩
      zero_mem' := ⟨0, by rw [map_zero, LinearMap.zero_apply]⟩
      smul_mem' := by
        rintro c _ ⟨p, rfl⟩
        exact ⟨c • p, by rw [map_smul, LinearMap.smul_apply]⟩ }
  have hle : Submodule.span K (Set.range fun i : ℕ => (t ^ i) v) ≤ S := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨X ^ i, by rw [map_pow, aeval_X]⟩
  rw [h] at hle
  obtain ⟨p, hp⟩ := hle (Submodule.mem_top (x := x))
  exact ⟨p, hp⟩

theorem IsCyclicVector.exists_generator {t : Module.End K A} {v : A} (h : IsCyclicVector t v)
    {U : Submodule K A} (hU : ∀ x ∈ U, t x ∈ U) :
    ∃ x ∈ U, ∀ u ∈ U, ∃ p : K[X], aeval t p x = u := by
  let J : Ideal K[X] :=
    { carrier := {p | aeval t p v ∈ U}
      add_mem' := by
        intro p q hp hq
        simp only [Set.mem_ofPred_eq, map_add, LinearMap.add_apply] at hp hq ⊢
        exact U.add_mem hp hq
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero, LinearMap.zero_apply]
        exact U.zero_mem
      smul_mem' := by
        intro c p hp
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, mul_apply_eq_comp] at hp ⊢
        exact aeval_apply_mem hU c hp }
  have hg : aeval t (Submodule.IsPrincipal.generator J) v ∈ U :=
    Submodule.IsPrincipal.generator_mem J
  refine ⟨_, hg, fun u hu => ?_⟩
  obtain ⟨p, rfl⟩ := h.exists_aeval_eq u
  have hp : p ∈ J := hu
  obtain ⟨c, hc⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator J).1 hp
  refine ⟨c, ?_⟩
  rw [hc, smul_eq_mul, map_mul, mul_apply_eq_comp]

theorem IsCyclicVector.finrank_le [FiniteDimensional K A] {t : Module.End K A} {v : A}
    (h : IsCyclicVector t v) (W : Submodule K (A × A))
    (hW : ∀ a b, (a, b) ∈ W → (t a, t b) ∈ W) :
    finrank K W ≤ finrank K A +
      finrank K ↥(W.comap (LinearMap.inl K A A) ⊓ W.comap (LinearMap.inr K A A)) := by
  set W₁ := W.comap (LinearMap.inl K A A)
  set W₂ := W.comap (LinearMap.inr K A A)
  have hmem₁ : ∀ a, a ∈ W₁ ↔ (a, 0) ∈ W := fun a => Iff.rfl
  have hmem₂ : ∀ b, b ∈ W₂ ↔ (0, b) ∈ W := fun b => Iff.rfl
  have hP : ∀ x ∈ W.map (LinearMap.fst K A A), t x ∈ W.map (LinearMap.fst K A A) := by
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    exact ⟨(t a, t b), hW a b hab, rfl⟩
  obtain ⟨x, ⟨⟨x₁, x₂⟩, hx, hfx⟩, hgen⟩ := h.exists_generator hP
  have hx₁ : x₁ = x := hfx
  rw [hx₁] at hx
  obtain ⟨r₁, hr₁⟩ := h.exists_aeval_eq x
  obtain ⟨r₂, hr₂⟩ := h.exists_aeval_eq x₂
  have hR : ∀ a, (aeval t r₁ a, aeval t r₂ a) ∈ W := by
    intro a
    obtain ⟨p, rfl⟩ := h.exists_aeval_eq a
    rw [aeval_apply_comm t r₁ p, aeval_apply_comm t r₂ p, hr₁, hr₂]
    exact aeval_prod_mem hW p hx
  have hR₁ : ∀ a ∈ W₁, (aeval t r₁ a, 0) ∈ W := by
    intro a ha
    have h' := aeval_prod_mem hW r₁ ((hmem₁ a).1 ha)
    rwa [map_zero] at h'
  have hR₂ : ∀ b ∈ W₂, (0, aeval t r₂ b) ∈ W := by
    intro b hb
    have h' := aeval_prod_mem hW r₂ ((hmem₂ b).1 hb)
    rwa [map_zero] at h'
  let Λ : A × (↥W₁ × ↥W₂) →ₗ[K] A × A :=
    LinearMap.coprod (LinearMap.prod (aeval t r₁) (aeval t r₂))
      (LinearMap.coprod (LinearMap.inl K A A ∘ₗ W₁.subtype) (LinearMap.inr K A A ∘ₗ W₂.subtype))
  have hΛ : ∀ a (c₁ : W₁) (c₂ : W₂),
      Λ (a, (c₁, c₂)) = (aeval t r₁ a + c₁, aeval t r₂ a + c₂) := by
    intro a c₁ c₂
    refine Prod.ext ?_ ?_ <;> simp [Λ]
  have hrange : W ≤ LinearMap.range Λ := by
    rintro ⟨u, w⟩ huw
    obtain ⟨p, hp⟩ := hgen u ⟨(u, w), huw, rfl⟩
    have h₁ : (u, aeval t p x₂) ∈ W := by
      rw [← hp]
      exact aeval_prod_mem hW p hx
    have h₂ : w - aeval t r₂ (aeval t p v) ∈ W₂ := by
      rw [hmem₂]
      have e : ((0 : A), w - aeval t r₂ (aeval t p v)) = (u, w) - (u, aeval t p x₂) := by
        rw [aeval_apply_comm t r₂ p, hr₂, Prod.mk_sub_mk, sub_self]
      rw [e]
      exact W.sub_mem huw h₁
    refine ⟨(aeval t p v, (0, ⟨_, h₂⟩)), ?_⟩
    rw [hΛ]
    refine Prod.ext ?_ ?_
    · simp only [Submodule.coe_zero, add_zero]
      rw [aeval_apply_comm t r₁ p, hr₁, hp]
    · simp
  have hG : W₁ ⊔ W₂ ≤ W₁.comap (aeval t r₁) ⊓ W₂.comap (aeval t r₂) := by
    refine sup_le (fun a ha => Submodule.mem_inf.2 ⟨?_, ?_⟩)
      (fun b hb => Submodule.mem_inf.2 ⟨?_, ?_⟩)
    · exact (hmem₁ _).2 (hR₁ a ha)
    · rw [Submodule.mem_comap, hmem₂]
      have h' := W.sub_mem (hR a) (hR₁ a ha)
      rwa [Prod.mk_sub_mk, sub_self, sub_zero] at h'
    · rw [Submodule.mem_comap, hmem₁]
      have h' := W.sub_mem (hR b) (hR₂ b hb)
      rwa [Prod.mk_sub_mk, sub_self, sub_zero] at h'
    · exact (hmem₂ _).2 (hR₂ b hb)
  have hκ₁ : ∀ c : ↥(W₁ ⊔ W₂), (-(aeval t r₁ ∘ₗ (W₁ ⊔ W₂).subtype)) c ∈ W₁ :=
    fun c => W₁.neg_mem (Submodule.mem_inf.1 (hG c.2)).1
  have hκ₂ : ∀ c : ↥(W₁ ⊔ W₂), (-(aeval t r₂ ∘ₗ (W₁ ⊔ W₂).subtype)) c ∈ W₂ :=
    fun c => W₂.neg_mem (Submodule.mem_inf.1 (hG c.2)).2
  let κ : ↥(W₁ ⊔ W₂) →ₗ[K] A × (↥W₁ × ↥W₂) :=
    LinearMap.prod (W₁ ⊔ W₂).subtype
      (LinearMap.prod (LinearMap.codRestrict W₁ _ hκ₁) (LinearMap.codRestrict W₂ _ hκ₂))
  have hκinj : Function.Injective κ := fun c d hcd => Subtype.ext (congrArg Prod.fst hcd)
  have hκker : LinearMap.range κ ≤ LinearMap.ker Λ := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    show Λ ((c : A), (⟨_, hκ₁ c⟩, ⟨_, hκ₂ c⟩)) = 0
    rw [hΛ]
    simp
  have h₁ := LinearMap.finrank_range_add_finrank_ker Λ
  have h₂ : finrank K ↥(W₁ ⊔ W₂) ≤ finrank K (LinearMap.ker Λ) := by
    rw [← LinearMap.finrank_range_of_inj hκinj]
    exact Submodule.finrank_mono hκker
  have h₃ := Submodule.finrank_mono hrange
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  rw [Module.finrank_prod, Module.finrank_prod] at h₁
  omega

theorem dualMap_pow_apply (t : Module.End K A) (i : ℕ) (ψ : Module.Dual K A) (x : A) :
    ((t.dualMap ^ i) ψ) x = ψ ((t ^ i) x) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.dualMap_apply, ih, ← mul_apply_eq_comp, ← pow_succ]

theorem IsCyclicVector.exists_dualMap [FiniteDimensional K A] {t : Module.End K A} {v : A}
    (h : IsCyclicVector t v) : ∃ φ : Module.Dual K A, IsCyclicVector t.dualMap φ := by
  classical
  set e := finrank K A with he_def
  have htt : ∀ j n : ℕ, (t ^ j) ((t ^ n) v) = (t ^ (j + n)) v := by
    intro j n
    rw [pow_add, mul_apply_eq_comp]
  rcases Nat.eq_zero_or_pos e with he | he
  · refine ⟨0, eq_top_iff.2 fun ψ _ => ?_⟩
    have hψ : ψ = 0 := by
      have h₁ : finrank K (Module.Dual K A) = 0 := by rw [Subspace.dual_finrank_eq, ← he_def, he]
      have : Subsingleton (Module.Dual K A) := Module.finrank_zero_iff.1 h₁
      exact Subsingleton.elim _ _
    rw [hψ]
    exact Submodule.zero_mem _
  let S : ℕ → Submodule K A := fun k =>
    Submodule.span K (((Finset.range k).image fun i => (t ^ i) v : Finset A) : Set A)
  have hgen : ∀ {k i : ℕ}, i < k → (t ^ i) v ∈ S k := fun hi =>
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)))
  have hdim : ∀ k, finrank K (S k) ≤ k := by
    intro k
    have h₁ := finrank_span_finset_le_card (R := K) ((Finset.range k).image fun i => (t ^ i) v)
    rw [Set.finrank] at h₁
    exact h₁.trans (Finset.card_image_le.trans (Finset.card_range k).le)
  have hnot : (t ^ (e - 1)) v ∉ S (e - 1) := by
    intro hmem
    have hinv : S (e - 1) ≤ (S (e - 1)).comap t := by
      refine Submodule.span_le.2 ?_
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      have hi' := Finset.mem_range.1 hi
      show t ((t ^ i) v) ∈ S (e - 1)
      rw [← mul_apply_eq_comp, ← pow_succ']
      rcases Nat.lt_or_ge (i + 1) (e - 1) with h' | h'
      · exact hgen h'
      · have h'' : i + 1 = e - 1 := by omega
        rw [h'']
        exact hmem
    have hall : ∀ i, (t ^ i) v ∈ S (e - 1) := by
      intro i
      induction i with
      | zero =>
        rcases Nat.lt_or_ge 0 (e - 1) with h' | h'
        · exact hgen h'
        · have h'' : e - 1 = 0 := by omega
          rw [h''] at hmem ⊢
          exact hmem
      | succ i ih =>
        rw [pow_succ', mul_apply_eq_comp]
        exact hinv ih
    have htop : S (e - 1) = ⊤ := by
      refine eq_top_iff.2 ?_
      rw [← h]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact hall i
    have h₁ := hdim (e - 1)
    rw [htop, finrank_top] at h₁
    omega
  obtain ⟨φ, hφ, hφS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hval : ∀ k, k < e - 1 → φ ((t ^ k) v) = 0 := by
    intro k hk
    have h₁ : φ ((t ^ k) v) ∈ (S (e - 1)).map φ := Submodule.mem_map_of_mem (hgen hk)
    rw [hφS, Submodule.mem_bot] at h₁
    exact h₁
  have hli : LinearIndependent K (fun j : Fin e => (t.dualMap ^ (j : ℕ)) φ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hev : ∀ n : ℕ, ∑ j : Fin e, g j * φ ((t ^ (j : ℕ)) ((t ^ n) v)) = 0 := by
      intro n
      have h₁ := LinearMap.congr_fun hg ((t ^ n) v)
      rw [LinearMap.sum_apply, LinearMap.zero_apply] at h₁
      rw [← h₁]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.smul_apply, dualMap_pow_apply, smul_eq_mul]
    have key : ∀ n, (hn : n < e) → g ⟨e - 1 - n, by omega⟩ = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        have h₁ := hev n
        rw [Finset.sum_eq_single ⟨e - 1 - n, by omega⟩] at h₁
        · rw [htt, Fin.val_mk, show e - 1 - n + n = e - 1 by omega] at h₁
          exact (mul_eq_zero.1 h₁).resolve_right hφ
        · intro j _ hj
          have hjl := j.2
          rcases Nat.lt_or_ge ((j : ℕ) + n) (e - 1) with hlt | hge
          · rw [htt, hval _ hlt, mul_zero]
          · have hj' : (j : ℕ) ≠ e - 1 - n := fun h' => hj (Fin.ext h')
            have hgj : g j = 0 := by
              have h₂ := ih (e - 1 - j) (by omega) (by omega)
              have e' : (⟨e - 1 - (e - 1 - j), by omega⟩ : Fin e) = j :=
                Fin.ext (by rw [Fin.val_mk]; omega)
              rwa [e'] at h₂
            rw [hgj, zero_mul]
        · intro h'
          exact absurd (Finset.mem_univ _) h'
    intro j
    have hjl := j.2
    have h₁ := key (e - 1 - j) (by omega)
    have e' : (⟨e - 1 - (e - 1 - j), by omega⟩ : Fin e) = j := Fin.ext (by rw [Fin.val_mk]; omega)
    rwa [e'] at h₁
  have : Nonempty (Fin e) := ⟨⟨0, he⟩⟩
  have hspan := hli.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin, Subspace.dual_finrank_eq])
  refine ⟨φ, eq_top_iff.2 ?_⟩
  rw [← hspan]
  refine Submodule.span_mono ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨j, rfl⟩

theorem IsCyclicVector.finrank_sup_le [FiniteDimensional K A] {t : Module.End K A} {v : A}
    (h : IsCyclicVector t v) (W : Submodule K (A × A))
    (hW : ∀ a b, (a, b) ∈ W → (t a, t b) ∈ W) :
    finrank K ↥(W.map (LinearMap.fst K A A) ⊔ W.map (LinearMap.snd K A A)) ≤ finrank K W := by
  obtain ⟨φ, hφ⟩ := h.exists_dualMap
  let ε := Module.dualProdDualEquivDual K A A
  let W' : Submodule K (Module.Dual K A × Module.Dual K A) :=
    W.dualAnnihilator.comap ε.toLinearMap
  have hmem : ∀ ψ₁ ψ₂, (ψ₁, ψ₂) ∈ W' ↔ ∀ a b, (a, b) ∈ W → ψ₁ a + ψ₂ b = 0 := by
    intro ψ₁ ψ₂
    rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    constructor
    · intro hψ a b hab
      simpa [ε, Module.dualProdDualEquivDual_apply] using hψ (a, b) hab
    · rintro hψ ⟨a, b⟩ hab
      simpa [ε, Module.dualProdDualEquivDual_apply] using hψ a b hab
  have hdim : finrank K W' + finrank K W = 2 * finrank K A := by
    have h₁ : finrank K W' = finrank K W.dualAnnihilator := by
      have h₂ := finrank_comap_eq_add ε.toLinearMap ε.surjective W.dualAnnihilator
      rw [LinearEquiv.ker, finrank_bot, add_zero] at h₂
      exact h₂
    have h₂ := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    rw [Module.finrank_prod] at h₂
    omega
  have hW' : ∀ ψ₁ ψ₂, (ψ₁, ψ₂) ∈ W' → (t.dualMap ψ₁, t.dualMap ψ₂) ∈ W' := by
    intro ψ₁ ψ₂ hψ
    rw [hmem] at hψ ⊢
    intro a b hab
    simp only [LinearMap.dualMap_apply]
    exact hψ _ _ (hW a b hab)
  have h₁ : W'.comap (LinearMap.inl K _ _) = (W.map (LinearMap.fst K A A)).dualAnnihilator := by
    ext ψ
    rw [Submodule.mem_comap, LinearMap.inl_apply, hmem, Submodule.mem_dualAnnihilator]
    constructor
    · rintro hψ _ ⟨⟨a, b⟩, hab, rfl⟩
      simpa using hψ a b hab
    · intro hψ a b hab
      simpa using hψ a ⟨(a, b), hab, rfl⟩
  have h₂ : W'.comap (LinearMap.inr K _ _) = (W.map (LinearMap.snd K A A)).dualAnnihilator := by
    ext ψ
    rw [Submodule.mem_comap, LinearMap.inr_apply, hmem, Submodule.mem_dualAnnihilator]
    constructor
    · rintro hψ _ ⟨⟨a, b⟩, hab, rfl⟩
      simpa using hψ a b hab
    · intro hψ a b hab
      simpa using hψ b ⟨(a, b), hab, rfl⟩
  have hle := hφ.finrank_le W' hW'
  rw [h₁, h₂, ← Submodule.dualAnnihilator_sup_eq, Subspace.dual_finrank_eq] at hle
  have h₃ := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (W.map (LinearMap.fst K A A) ⊔ W.map (LinearMap.snd K A A))
  omega

theorem IsCyclicVector.finrank_le_finrank_inf [FiniteDimensional K A] {t : Module.End K A}
    {v : A} (h : IsCyclicVector t v) (W : Submodule K (A × A))
    (hW : ∀ a b, (a, b) ∈ W → (t a, t b) ∈ W) :
    finrank K W ≤ finrank K ↥(W.comap ((LinearMap.fst K A (A × A)).prod
      (LinearMap.fst K A A ∘ₗ LinearMap.snd K A (A × A))) ⊓
        W.comap (LinearMap.snd K A (A × A))) := by
  set W₁ := W.comap (LinearMap.inl K A A)
  set W₂ := W.comap (LinearMap.inr K A A)
  set W' := W.comap ((LinearMap.fst K A (A × A)).prod
      (LinearMap.fst K A A ∘ₗ LinearMap.snd K A (A × A))) ⊓
        W.comap (LinearMap.snd K A (A × A))
  have hmem : ∀ a₀ a₁ a₂, (a₀, a₁, a₂) ∈ W' ↔ (a₀, a₁) ∈ W ∧ (a₁, a₂) ∈ W := fun _ _ _ =>
    Iff.rfl
  let σ : A × A × A →ₗ[K] A := LinearMap.fst K A A ∘ₗ LinearMap.snd K A (A × A)
  have hσ : W.map (LinearMap.fst K A A) ⊓ W.map (LinearMap.snd K A A) ≤ W'.map σ := by
    intro a ha
    obtain ⟨⟨a', a₂⟩, h₁, ha'⟩ := Submodule.mem_inf.1 ha |>.1
    obtain ⟨⟨a₀, a''⟩, h₂, ha''⟩ := Submodule.mem_inf.1 ha |>.2
    have e₁ : a' = a := ha'
    have e₂ : a'' = a := ha''
    rw [e₁] at h₁
    rw [e₂] at h₂
    exact ⟨(a₀, a, a₂), (hmem _ _ _).2 ⟨h₂, h₁⟩, rfl⟩
  have hker : W₁.map (LinearMap.inl K A (A × A)) ⊔
      W₂.map (LinearMap.inr K A (A × A) ∘ₗ LinearMap.inr K A A) ≤ W' ⊓ LinearMap.ker σ := by
    refine sup_le ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      refine Submodule.mem_inf.2 ⟨(hmem a 0 0).2 ⟨ha, W.zero_mem⟩, ?_⟩
      rw [LinearMap.mem_ker]
      rfl
    · rintro _ ⟨b, hb, rfl⟩
      refine Submodule.mem_inf.2 ⟨(hmem 0 0 b).2 ⟨W.zero_mem, hb⟩, ?_⟩
      rw [LinearMap.mem_ker]
      rfl
  have hdisj : W₁.map (LinearMap.inl K A (A × A)) ⊓
      W₂.map (LinearMap.inr K A (A × A) ∘ₗ LinearMap.inr K A A) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    have ha0 : a = 0 := by
      have h₁ := congrArg Prod.fst hab
      simpa using h₁.symm
    rw [ha0, map_zero]
    exact Submodule.zero_mem _
  have hd₁ := finrank_map_of_injective (LinearMap.inl K A (A × A)) LinearMap.inl_injective W₁
  have hd₂ := finrank_map_of_injective (LinearMap.inr K A (A × A) ∘ₗ LinearMap.inr K A A)
    (LinearMap.inr_injective.comp LinearMap.inr_injective) W₂
  have hd₃ := Submodule.finrank_sup_add_finrank_inf_eq (W₁.map (LinearMap.inl K A (A × A)))
    (W₂.map (LinearMap.inr K A (A × A) ∘ₗ LinearMap.inr K A A))
  rw [hdisj, finrank_bot] at hd₃
  have hd₄ := Submodule.finrank_mono hker
  have hd₅ := Submodule.finrank_mono hσ
  have hd₆ := finrank_map_add_finrank_inf_ker σ W'
  have hfst : finrank K ↥(W ⊓ LinearMap.ker (LinearMap.fst K A A)) = finrank K W₂ := by
    have e : W ⊓ LinearMap.ker (LinearMap.fst K A A) = W₂.map (LinearMap.inr K A A) := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨hab, ha⟩
        have ha' : a = 0 := ha
        subst ha'
        exact ⟨b, hab, rfl⟩
      · rintro ⟨c, hc, hcab⟩
        rw [LinearMap.inr_apply, Prod.mk.injEq] at hcab
        obtain ⟨rfl, rfl⟩ := hcab
        exact Submodule.mem_inf.2 ⟨hc, LinearMap.mem_ker.2 rfl⟩
    rw [e]
    exact finrank_map_of_injective _ LinearMap.inr_injective W₂
  have hsnd : finrank K ↥(W ⊓ LinearMap.ker (LinearMap.snd K A A)) = finrank K W₁ := by
    have e : W ⊓ LinearMap.ker (LinearMap.snd K A A) = W₁.map (LinearMap.inl K A A) := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨hab, hb⟩
        have hb' : b = 0 := hb
        subst hb'
        exact ⟨a, hab, rfl⟩
      · rintro ⟨c, hc, hcab⟩
        rw [LinearMap.inl_apply, Prod.mk.injEq] at hcab
        obtain ⟨rfl, rfl⟩ := hcab
        exact Submodule.mem_inf.2 ⟨hc, LinearMap.mem_ker.2 rfl⟩
    rw [e]
    exact finrank_map_of_injective _ LinearMap.inl_injective W₁
  have hd₇ := finrank_map_add_finrank_inf_ker (LinearMap.fst K A A) W
  have hd₈ := finrank_map_add_finrank_inf_ker (LinearMap.snd K A A) W
  have hd₉ := Submodule.finrank_sup_add_finrank_inf_eq (W.map (LinearMap.fst K A A))
    (W.map (LinearMap.snd K A A))
  have hd₁₀ := h.finrank_sup_le W hW
  omega

end

end B0134
