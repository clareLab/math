module

public import B0169.OrderFiveSymmetrisedProducts

@[expose] public section

namespace B0169

open Finset Function B0055.Statements

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem exists_bilinForm_of_eq_pair {d : ℕ} {S : Finset (Fin d)} (a : (S → V) →ₘₗ[K] K)
    {s₁ s₂ : Fin d} (hs : s₁ ≠ s₂) (hS : S = {s₁, s₂}) :
    ∃ F : LinearMap.BilinForm K V, ∀ h : Fin d → V, a (fun i => h i) = F (h s₁) (h s₂) := by
  subst hS
  have h₁ : s₁ ∈ ({s₁, s₂} : Finset (Fin d)) := by simp
  have h₂ : s₂ ∈ ({s₁, s₂} : Finset (Fin d)) := by simp
  have hor : ∀ i : ({s₁, s₂} : Finset (Fin d)), (i : Fin d) = s₁ ∨ (i : Fin d) = s₂ :=
    fun i => (mem_insert.1 i.2).imp_right mem_singleton.1
  let f : V → V → K := fun v w => a fun i => if (i : Fin d) = s₁ then v else w
  have e₁ : ∀ v w : V, (fun i : ({s₁, s₂} : Finset (Fin d)) => if (i : Fin d) = s₁ then v else w) =
      update (fun _ => w) ⟨s₁, h₁⟩ v := by
    intro v w
    funext i
    by_cases hi : (i : Fin d) = s₁
    · have : i = ⟨s₁, h₁⟩ := Subtype.ext hi
      subst this
      simp
    · have : i ≠ ⟨s₁, h₁⟩ := fun h' => hi (congrArg Subtype.val h')
      simp [hi, this]
  have e₂ : ∀ v w : V, (fun i : ({s₁, s₂} : Finset (Fin d)) => if (i : Fin d) = s₁ then v else w) =
      update (fun _ => v) ⟨s₂, h₂⟩ w := by
    intro v w
    funext i
    by_cases hi : (i : Fin d) = s₁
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

theorem exists_trilinear_of_eq_compl_pairSet {S : Finset (Fin 5)} (a : (S → V) →ₘₗ[K] K)
    (j : Fin 10) (hS : S = (pairSet j)ᶜ) :
    ∃ G : (Fin 3 → V) →ₘₗ[K] K, ∀ h : Fin 5 → V, a (fun i => h i) = G (h ∘ pairComplement j) := by
  subst hS
  have hmem : ∀ c, pairComplement j c ∈ (pairSet j)ᶜ := fun c => (mem_compl_pairSet j _).2 ⟨c, rfl⟩
  let φ : Fin 3 → ((pairSet j)ᶜ : Finset (Fin 5)) := fun c => ⟨pairComplement j c, hmem c⟩
  have hφ : Bijective φ := by
    refine ⟨fun c c' hc => (pairComplement_strictMono j).injective (congrArg Subtype.val hc),
      fun x => ?_⟩
    obtain ⟨c, hc⟩ := (mem_compl_pairSet j x).1 x.2
    exact ⟨c, Subtype.ext hc⟩
  let e := Equiv.ofBijective φ hφ
  refine ⟨a.domDomCongr e.symm, fun h => ?_⟩
  rw [MultilinearMap.domDomCongr_apply]
  congr 1
  funext x
  show h x = h (pairComplement j (e.symm x))
  have : φ (e.symm x) = x := e.apply_symm_apply x
  rw [← congrArg Subtype.val this]

theorem exists_pairTerm {A : Finset (Fin 5)} (hA : A.Nonempty ∧ Aᶜ.Nonempty)
    (a : (A → V) →ₘₗ[K] K) (b : ((Aᶜ : Finset (Fin 5)) → V) →ₘₗ[K] K) :
    ∃ (i : Fin 5) (ψ : Module.Dual K V) (j : Fin 10) (F : LinearMap.BilinForm K V)
      (G : (Fin 3 → V) →ₘₗ[K] K), ∀ h : Fin 5 → V, ψ (h i) = 0 →
        a (fun x => h x) * b (fun x => h x) =
          F (h (pairFirst j)) (h (pairSecond j)) * G (h ∘ pairComplement j) := by
  have hc := card_compl A
  have h1 := hA.1.card_pos
  have h3 := hA.2.card_pos
  simp only [Fintype.card_fin] at hc
  by_cases hA1 : A.card = 1
  · obtain ⟨i, ψ, hψ⟩ := exists_dual_of_card_eq_one hA1 a
    exact ⟨i, ψ, 0, 0, 0, fun h hh => by simp [hψ, hh]⟩
  by_cases hA4 : A.card = 4
  · obtain ⟨i, ψ, hψ⟩ := exists_dual_of_card_eq_one (A := Aᶜ) (by omega) b
    exact ⟨i, ψ, 0, 0, 0, fun h hh => by simp [hψ, hh]⟩
  by_cases hA2 : A.card = 2
  · obtain ⟨j, hj⟩ := exists_pairSet_of_card_eq_two A hA2
    obtain ⟨F, hF⟩ := exists_bilinForm_of_eq_pair a (ne_of_lt (pairFirst_lt_pairSecond j)) hj
    obtain ⟨G, hG⟩ := exists_trilinear_of_eq_compl_pairSet b j (by rw [hj])
    exact ⟨0, 0, j, F, G, fun h _ => by rw [hF, hG]⟩
  · have hA3 : Aᶜ.card = 2 := by omega
    obtain ⟨j, hj⟩ := exists_pairSet_of_card_eq_two Aᶜ hA3
    obtain ⟨F, hF⟩ := exists_bilinForm_of_eq_pair b (ne_of_lt (pairFirst_lt_pairSecond j)) hj
    obtain ⟨G, hG⟩ := exists_trilinear_of_eq_compl_pairSet a j (by rw [← hj, compl_compl])
    exact ⟨0, 0, j, F, G, fun h _ => by rw [hF, hG, mul_comm]⟩

theorem exists_pairTerms {T : (Fin 5 → V) → K} {r : ℕ} (hT : PartitionRankLE T r) :
    ∃ (ψ : Fin r → Module.Dual K V) (J : Fin r → Fin 10) (F : Fin r → LinearMap.BilinForm K V)
      (G : Fin r → (Fin 3 → V) →ₘₗ[K] K), ∀ h : Fin 5 → V, (∀ x t, ψ t (h x) = 0) →
        T h = ∑ t, F t (h (pairFirst (J t))) (h (pairSecond (J t))) *
          G t (h ∘ pairComplement (J t)) := by
  obtain ⟨A, a, b, hA, hTe⟩ := hT
  choose i ψ J F G hterm using fun t => exists_pairTerm (hA t) (a t) (b t)
  refine ⟨ψ, J, F, G, fun h hh => ?_⟩
  rw [hTe h]
  exact sum_congr rfl fun t _ => hterm t h (hh (i t) t)

end B0169
