module

public import B0066.Statements.Main
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0066

open Finset Function

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def pairingPerm : Fin 3 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 1, 2]]

def pairingSum {ι : Type} [Fintype ι] (k : Fin 3) (F G : ι → LinearMap.BilinForm K V)
    (h : Fin 4 → V) : K :=
  ∑ i, F i (h (pairingPerm k 0)) (h (pairingPerm k 1)) *
    G i (h (pairingPerm k 2)) (h (pairingPerm k 3))

def FlatteningRankLE (W : Submodule K V) (k : Fin 3) (X : (Fin 4 → V) → K) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (F G : ι → LinearMap.BilinForm K V), Fintype.card ι ≤ n ∧
    ∀ h : Fin 4 → V, (∀ i, h i ∈ W) → X h = pairingSum k F G h

namespace FlatteningRankLE

variable {W W' : Submodule K V} {k : Fin 3} {X Y : (Fin 4 → V) → K} {n n' : ℕ}

theorem mono (hX : FlatteningRankLE W k X n) (hn : n ≤ n') : FlatteningRankLE W k X n' := by
  obtain ⟨ι, _, F, G, hc, hXh⟩ := hX
  exact ⟨ι, inferInstance, F, G, hc.trans hn, hXh⟩

theorem antitone (hX : FlatteningRankLE W k X n) (hW : W' ≤ W) : FlatteningRankLE W' k X n := by
  obtain ⟨ι, _, F, G, hc, hXh⟩ := hX
  exact ⟨ι, inferInstance, F, G, hc, fun h hh => hXh h fun i => hW (hh i)⟩

theorem add (hX : FlatteningRankLE W k X n) (hY : FlatteningRankLE W k Y n') :
    FlatteningRankLE W k (fun h => X h + Y h) (n + n') := by
  obtain ⟨ι, _, F, G, hc, hXh⟩ := hX
  obtain ⟨ι', _, F', G', hc', hYh⟩ := hY
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim F F', Sum.elim G G', ?_, fun h hh => ?_⟩
  · rw [Fintype.card_sum]
    omega
  · show X h + Y h = _
    rw [hXh h hh, hYh h hh]
    simp only [pairingSum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem neg (hX : FlatteningRankLE W k X n) : FlatteningRankLE W k (fun h => -X h) n := by
  obtain ⟨ι, _, F, G, hc, hXh⟩ := hX
  refine ⟨ι, inferInstance, fun i => -F i, G, hc, fun h hh => ?_⟩
  show -X h = _
  rw [hXh h hh]
  simp only [pairingSum, LinearMap.neg_apply, neg_mul, sum_neg_distrib]

theorem sub (hX : FlatteningRankLE W k X n) (hY : FlatteningRankLE W k Y n') :
    FlatteningRankLE W k (fun h => X h - Y h) (n + n') := by
  have := hX.add hY.neg
  simpa only [sub_eq_add_neg] using this

theorem comp {k' : Fin 3} (τ : Fin 4 → Fin 4) (hX : FlatteningRankLE W k X n)
    (hτ : ∀ F G : LinearMap.BilinForm K V, ∃ F' G' : LinearMap.BilinForm K V, ∀ h : Fin 4 → V,
      F (h (τ (pairingPerm k 0))) (h (τ (pairingPerm k 1))) *
        G (h (τ (pairingPerm k 2))) (h (τ (pairingPerm k 3))) =
      F' (h (pairingPerm k' 0)) (h (pairingPerm k' 1)) *
        G' (h (pairingPerm k' 2)) (h (pairingPerm k' 3))) :
    FlatteningRankLE W k' (fun h => X (h ∘ τ)) n := by
  obtain ⟨ι, _, F, G, hc, hXh⟩ := hX
  choose F' G' hFG using fun i => hτ (F i) (G i)
  refine ⟨ι, inferInstance, F', G', hc, fun h hh => ?_⟩
  show X (h ∘ τ) = _
  rw [hXh (h ∘ τ) fun i => hh (τ i)]
  exact sum_congr rfl fun i _ => hFG i h

end FlatteningRankLE

theorem exists_bilinForm_of_pair {S : Finset (Fin 4)} (a : (S → V) →ₘₗ[K] K) {s₁ s₂ : Fin 4}
    (hs : s₁ ≠ s₂) (hS : S = {s₁, s₂}) :
    ∃ F : LinearMap.BilinForm K V, ∀ h : Fin 4 → V, a (fun i => h i) = F (h s₁) (h s₂) := by
  subst hS
  have h₁ : s₁ ∈ ({s₁, s₂} : Finset (Fin 4)) := by simp
  have h₂ : s₂ ∈ ({s₁, s₂} : Finset (Fin 4)) := by simp
  have hor : ∀ i : ({s₁, s₂} : Finset (Fin 4)), (i : Fin 4) = s₁ ∨ (i : Fin 4) = s₂ :=
    fun i => (mem_insert.1 i.2).imp_right mem_singleton.1
  let f : V → V → K := fun v w => a fun i => if (i : Fin 4) = s₁ then v else w
  have e₁ : ∀ v w : V, (fun i : ({s₁, s₂} : Finset (Fin 4)) => if (i : Fin 4) = s₁ then v else w) =
      update (fun _ => w) ⟨s₁, h₁⟩ v := by
    intro v w
    funext i
    by_cases hi : (i : Fin 4) = s₁
    · have : i = ⟨s₁, h₁⟩ := Subtype.ext hi
      subst this
      simp
    · have : i ≠ ⟨s₁, h₁⟩ := fun h' => hi (congrArg Subtype.val h')
      simp [hi, this]
  have e₂ : ∀ v w : V, (fun i : ({s₁, s₂} : Finset (Fin 4)) => if (i : Fin 4) = s₁ then v else w) =
      update (fun _ => v) ⟨s₂, h₂⟩ w := by
    intro v w
    funext i
    by_cases hi : (i : Fin 4) = s₁
    · have : i ≠ ⟨s₂, h₂⟩ := fun h' => hs (hi.symm.trans (congrArg Subtype.val h'))
      simp [hi, this]
    · have : i = ⟨s₂, h₂⟩ := Subtype.ext ((hor i).resolve_left hi)
      subst this
      simp [hi]
  refine ⟨LinearMap.mk₂ K f (fun v v' w => ?_) (fun c v w => ?_) (fun v w w' => ?_)
    (fun c v w => ?_), fun h => ?_⟩
  · simp only [f, e₁, MultilinearMap.map_update_add]
  · simp only [f, e₁, MultilinearMap.map_update_smul, smul_eq_mul, RingHom.id_apply]
  · simp only [f, e₂, MultilinearMap.map_update_add]
  · simp only [f, e₂, MultilinearMap.map_update_smul, smul_eq_mul, RingHom.id_apply]
  · rw [LinearMap.mk₂_apply]
    congr 1
    funext i
    rcases hor i with hi | hi
    · simp [hi]
    · simp [hi, hs.symm]

theorem card_two_cases (S : Finset (Fin 4)) (hS : S.card = 2) :
    S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3} ∨ S = {1, 2} ∨ S = {1, 3} ∨ S = {2, 3} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hS
  fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | decide

theorem exists_bilinForm_mul {S : Finset (Fin 4)} (a : (S → V) →ₘₗ[K] K)
    (b : (((Sᶜ : Finset (Fin 4))) → V) →ₘₗ[K] K) {s₁ s₂ s₃ s₄ : Fin 4} (h₁₂ : s₁ ≠ s₂)
    (h₃₄ : s₃ ≠ s₄) (hS : S = {s₁, s₂} ∧ Sᶜ = {s₃, s₄} ∨ S = {s₃, s₄} ∧ Sᶜ = {s₁, s₂}) :
    ∃ F G : LinearMap.BilinForm K V, ∀ h : Fin 4 → V,
      a (fun i => h i) * b (fun i => h i) = F (h s₁) (h s₂) * G (h s₃) (h s₄) := by
  rcases hS with ⟨hS, hSc⟩ | ⟨hS, hSc⟩
  · obtain ⟨F, hF⟩ := exists_bilinForm_of_pair a h₁₂ hS
    obtain ⟨G, hG⟩ := exists_bilinForm_of_pair b h₃₄ hSc
    exact ⟨F, G, fun h => by rw [hF, hG]⟩
  · obtain ⟨G, hG⟩ := exists_bilinForm_of_pair a h₃₄ hS
    obtain ⟨F, hF⟩ := exists_bilinForm_of_pair b h₁₂ hSc
    exact ⟨F, G, fun h => by rw [hF, hG, mul_comm]⟩

theorem exists_pairing_term (S : Finset (Fin 4)) (hS : S.card = 2) (a : (S → V) →ₘₗ[K] K)
    (b : (((Sᶜ : Finset (Fin 4))) → V) →ₘₗ[K] K) :
    ∃ (k : Fin 3) (F G : LinearMap.BilinForm K V), ∀ h : Fin 4 → V,
      a (fun i => h i) * b (fun i => h i) =
        F (h (pairingPerm k 0)) (h (pairingPerm k 1)) *
          G (h (pairingPerm k 2)) (h (pairingPerm k 3)) := by
  rcases card_two_cases S hS with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ⟨0, exists_bilinForm_mul a b (s₁ := 0) (s₂ := 1) (s₃ := 2) (s₄ := 3) (by decide)
        (by decide) (by decide)⟩
    | exact ⟨1, exists_bilinForm_mul a b (s₁ := 0) (s₂ := 2) (s₃ := 1) (s₄ := 3) (by decide)
        (by decide) (by decide)⟩
    | exact ⟨2, exists_bilinForm_mul a b (s₁ := 0) (s₂ := 3) (s₃ := 1) (s₄ := 2) (by decide)
        (by decide) (by decide)⟩

theorem exists_dual_of_card_one {S : Finset (Fin 4)} (hS : S.card = 1) (a : (S → V) →ₘₗ[K] K) :
    ∃ (i : Fin 4) (ψ : Module.Dual K V), ∀ h : Fin 4 → V, a (fun j => h j) = ψ (h i) := by
  obtain ⟨i, rfl⟩ := card_eq_one.1 hS
  let i' : ({i} : Finset (Fin 4)) := ⟨i, mem_singleton_self i⟩
  refine ⟨i, a.toLinearMap 0 i', fun h => ?_⟩
  rw [MultilinearMap.toLinearMap_apply]
  congr 1
  funext j
  have hj : j = i' := Subtype.ext (mem_singleton.1 j.2)
  subst hj
  simp [i']

theorem exists_dual_of_odd_term {S : Finset (Fin 4)} (hS : S.Nonempty ∧ Sᶜ.Nonempty)
    (h2 : S.card ≠ 2) (a : (S → V) →ₘₗ[K] K) (b : (((Sᶜ : Finset (Fin 4))) → V) →ₘₗ[K] K) :
    ∃ (i : Fin 4) (ψ : Module.Dual K V), ∀ h : Fin 4 → V, ψ (h i) = 0 →
      a (fun j => h j) * b (fun j => h j) = 0 := by
  have hc := card_compl S
  have h1 := hS.1.card_pos
  have h3 := hS.2.card_pos
  simp only [Fintype.card_fin] at hc
  by_cases hS1 : S.card = 1
  · obtain ⟨i, ψ, hψ⟩ := exists_dual_of_card_one hS1 a
    exact ⟨i, ψ, fun h hh => by rw [hψ, hh, zero_mul]⟩
  · obtain ⟨i, ψ, hψ⟩ := exists_dual_of_card_one (S := Sᶜ) (by omega) b
    exact ⟨i, ψ, fun h hh => by rw [hψ, hh, mul_zero]⟩

end B0066
