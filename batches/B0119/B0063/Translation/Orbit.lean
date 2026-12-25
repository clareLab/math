module

public import B0063.Translation.Power

@[expose] public section

namespace B0063

open Finset Function B0058

variable {Y : Type*}

def prodZpow {n : ℕ} (β : Fin n → Equiv.Perm Y) (E : Fin n → ℤ) : Equiv.Perm Y :=
  (List.ofFn fun i => β i ^ E i).prod

theorem prodZpow_zero (β : Fin 0 → Equiv.Perm Y) (E : Fin 0 → ℤ) : prodZpow β E = 1 := by
  simp [prodZpow]

theorem prodZpow_succ {n : ℕ} (β : Fin (n + 1) → Equiv.Perm Y) (E : Fin (n + 1) → ℤ) :
    prodZpow β E = β 0 ^ E 0 * prodZpow (fun i => β i.succ) (fun i => E i.succ) := by
  simp [prodZpow, List.ofFn_succ]

theorem prodZpow_congr {n : ℕ} (β : Fin n → Equiv.Perm Y) {E E' : Fin n → ℤ}
    (h : ∀ i, β i ^ E i = β i ^ E' i) : prodZpow β E = prodZpow β E' := by
  unfold prodZpow
  congr 1
  exact List.ofFn_inj.2 (funext h)

theorem map_zpow_apply {A : Type*} [AddCommGroup A] {P : Y → A} {σ : Equiv.Perm Y} {g : A}
    (hσ : ∀ y, P (σ y) = P y + g) (z : ℤ) (y : Y) : P ((σ ^ z) y) = P y + z • g := by
  induction z using Int.induction_on generalizing y with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hσ, add_smul, one_smul]
    abel
  | pred n ih =>
    have h1 : P (σ⁻¹ y) = P y - g := by
      have := hσ (σ⁻¹ y)
      rw [show σ (σ⁻¹ y) = y from σ.apply_symm_apply y] at this
      rw [this]
      abel
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, h1, sub_smul, one_smul]
    abel

theorem map_prodZpow_apply {A : Type*} [AddCommGroup A] {P : Y → A} :
    ∀ {n : ℕ} (β : Fin n → Equiv.Perm Y) (e : Fin n → A), (∀ i y, P (β i y) = P y + e i) →
      ∀ (E : Fin n → ℤ) (y : Y), P (prodZpow β E y) = P y + ∑ i, E i • e i
  | 0, β, e, _, E, y => by simp [prodZpow_zero]
  | n + 1, β, e, h, E, y => by
    rw [prodZpow_succ, Equiv.Perm.mul_apply, map_zpow_apply (h 0),
      map_prodZpow_apply (fun i => β i.succ) (fun i => e i.succ) (fun i => h i.succ),
      Fin.sum_univ_succ]
    abel

namespace Nilspace

open B0058.Nilspace

variable {N : Nilspace Y}

theorem prodZpow_mem [Finite Y] {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {n : ℕ} (β : Fin n → Equiv.Perm Y) (M : Fin n → Finset ι → ℤ),
      (∀ i S, IsTranslationOfHeight N S.card ⇑(β i ^ M i S)) →
      ∀ {c : (ι → Fin 2) → Y}, c ∈ N.cubeOn ι →
        (fun v => prodZpow β (fun i => monomialSum (M i) v) (c v)) ∈ N.cubeOn ι
  | 0, β, M, _, c, hc => by simpa [prodZpow_zero] using hc
  | n + 1, β, M, hM, c, hc => by
    have ih := prodZpow_mem (fun i => β i.succ) (fun i => M i.succ) (fun i => hM i.succ) hc
    have h := zpow_monomialSum_mem ih (M 0) (hM 0)
    convert h using 1
    funext v
    rw [prodZpow_succ, Equiv.Perm.mul_apply]

variable {k p : ℕ} {A : Type*} [AddCommGroup A] {G : ℕ → AddSubgroup A}

theorem exists_morphism_of_translations [Finite Y] (hk : N.IsStep k) (hp : p.Prime)
    (hY : N.IsHomogeneous p) (hG : IsFiltration G) {n : ℕ}
    (e : Fin n → A) (ℓ : Fin n → ℕ) (hℓ : ∀ i, 1 ≤ ℓ i)
    (h1 : ∀ a, ∃ m : Fin n → ℤ, a = ∑ i, m i • e i)
    (h2 : ∀ (m : Fin n → ℤ) (j : ℕ), ∑ i, m i • e i ∈ G j → ∀ i, m i • e i ∈ G j)
    (h3 : ∀ i (j : ℕ) (m : ℤ), j ≤ k + 1 → m • e i ∈ G j →
      (p : ℤ) ^ ceilExponent p (ℓ i) j ∣ m)
    (P : Y → A) (y₀ : Y) (hy₀ : P y₀ = 0) (β : Fin n → Equiv.Perm Y)
    (hβ : ∀ i, IsTranslationOfHeight N (ℓ i) ⇑(β i)) (hPβ : ∀ i y, P (β i y) = P y + e i) :
    ∃ s : A → Y, (CubeStructure.filtered G).IsMorphism N.toCubeStructure s ∧
      ∀ a, P (s a) = a := by
  classical
  choose m hm using h1
  have hone : ∀ i (z : ℤ), z • e i ∈ G (k + 1) → β i ^ z = 1 := fun i z hz =>
    (hβ i).zpow_eq_one hk hp hY (hℓ i) (h3 i (k + 1) z le_rfl hz)
  have hexp : ∀ (E : Fin n → ℤ), prodZpow β (m (∑ i, E i • e i)) = prodZpow β E := by
    intro E
    refine prodZpow_congr β fun i => ?_
    have hsum : ∑ i, (m (∑ i, E i • e i) i - E i) • e i ∈ G (k + 1) := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← hm]
      rw [sub_self]
      exact zero_mem _
    have := hone i _ (h2 _ _ hsum i)
    rw [zpow_sub, mul_inv_eq_one] at this
    exact this
  refine ⟨fun a => prodZpow β (m a) y₀, fun r c hc => ?_, fun a => ?_⟩
  · have hcH := mem_filtered_iff.1 hc
    set q := mobius c with hq
    have hqG : ∀ S, q S ∈ G S.card := isHostKraCube_iff.1 hcH
    have hrep : ∀ v, c v = ∑ i, monomialSum (fun S => m (q S) i) v • e i := by
      intro v
      rw [← sum_mobius c v, ← hq]
      unfold monomialSum
      simp only [Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs
      · exact hm (q S)
      · simp
    have hM : ∀ i (S : Finset (Fin r)),
        IsTranslationOfHeight N S.card ⇑(β i ^ m (q S) i) := by
      intro i S
      have hS : m (q S) i • e i ∈ G S.card := h2 _ _ (by rw [← hm]; exact hqG S) i
      by_cases hSk : S.card ≤ k + 1
      · exact (hβ i).zpow_of_dvd hk hp hY (hℓ i) (h3 i _ _ hSk hS)
      · rw [hone i _ (hG.antitone (by omega) hS)]
        exact isTranslationOfHeight_id _
    have hcube := prodZpow_mem β (fun i S => m (q S) i) hM
      (const_mem_cubeOn (ι := Fin r) y₀)
    rw [← mem_cubeOn_fin]
    convert hcube using 1
    funext v
    simp only [Function.comp_apply]
    rw [hrep v, hexp]
  · show P (prodZpow β (m a) y₀) = a
    rw [map_prodZpow_apply β e hPβ, hy₀, zero_add, ← hm]

end Nilspace

end B0063
