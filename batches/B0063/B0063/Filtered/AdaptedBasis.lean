module

public import B0063.Filtered.Quotient
public import B0063.Filtered.Exponent

@[expose] public section

namespace B0063

open Finset Function B0058

variable {A : Type*} [AddCommGroup A] {G : ℕ → AddSubgroup A}

structure HasAdaptedBasis (p k : ℕ) (G : ℕ → AddSubgroup A) : Prop where
  isFiltration : IsFiltration G
  eq_bot : G (k + 1) = ⊥
  isHomogeneousFiltration : IsHomogeneousFiltration p G
  exists_generators : ∃ (n : ℕ) (e : Fin n → A) (ℓ : Fin n → ℕ), (∀ i, 1 ≤ ℓ i) ∧
    (∀ i, e i ∈ G (ℓ i)) ∧ (∀ a, ∃ m : Fin n → ℤ, a = ∑ i, m i • e i) ∧
    (∀ (m : Fin n → ℤ) (j : ℕ), ∑ i, m i • e i ∈ G j → ∀ i, m i • e i ∈ G j) ∧
    (∀ i (j : ℕ) (m : ℤ), j ≤ k + 1 → m • e i ∈ G j → (p : ℤ) ^ ceilExponent p (ℓ i) j ∣ m)

theorem mk_mem_quotientFiltration_iff {K : AddSubgroup A} {j : ℕ} (hK : K ≤ G j) {x : A} :
    QuotientAddGroup.mk' K x ∈ quotientFiltration G K j ↔ x ∈ G j := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    have h := (QuotientAddGroup.eq).1 hxy
    have : x = y + (-y + x) := by abel
    rw [this]
    exact add_mem hy (hK h)
  · intro hx
    exact AddSubgroup.mem_map_of_mem _ hx

theorem HasAdaptedBasis.quotient {p k : ℕ} (hG : HasAdaptedBasis p k G) {t : ℕ} (ht : t ≤ k) :
    HasAdaptedBasis p t (quotientFiltration G (G (t + 1))) := by
  obtain ⟨n, e, ℓ, hℓ, he, h1, h2, h3⟩ := hG.exists_generators
  have hanti := hG.isFiltration.antitone
  refine ⟨hG.isFiltration.quotient _, QuotientAddGroup.map_mk'_self (G (t + 1)),
    hG.isHomogeneousFiltration.quotient _,
    ⟨n, fun i => QuotientAddGroup.mk' _ (e i), ℓ, hℓ,
      fun i => AddSubgroup.mem_map_of_mem _ (he i), fun a => ?_, fun m j hm i => ?_,
      fun i j m hj hm => ?_⟩⟩
  · obtain ⟨a', rfl⟩ := QuotientAddGroup.mk'_surjective (G (t + 1)) a
    obtain ⟨m, rfl⟩ := h1 a'
    exact ⟨m, by simp [map_sum, map_zsmul]⟩
  · have hs : QuotientAddGroup.mk' (G (t + 1)) (∑ i, m i • e i) ∈
        quotientFiltration G (G (t + 1)) (min j (t + 1)) :=
      AddSubgroup.map_mono (hanti (min_le_left j (t + 1))) (by
        rw [map_sum]
        simp only [map_zsmul]
        exact hm)
    rw [mk_mem_quotientFiltration_iff (hanti (min_le_right j (t + 1)))] at hs
    have hi := h2 m _ hs i
    rw [← map_zsmul]
    by_cases hj : j ≤ t + 1
    · rw [min_eq_left hj] at hi
      exact AddSubgroup.mem_map_of_mem _ hi
    · rw [min_eq_right (by omega)] at hi
      have h0 : QuotientAddGroup.mk' (G (t + 1)) (m i • e i) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).2 hi
      rw [h0]
      exact zero_mem _
  · rw [← map_zsmul, mk_mem_quotientFiltration_iff (hanti hj)] at hm
    exact h3 i j m (by omega) hm

theorem IsHostKraCube.arrow_add (hG : Antitone G) {α β : Type*} [Fintype α] [Fintype β]
    {c : (β → Fin 2) → A} (hc : IsHostKraCube G c) {g : A} (hg : g ∈ G (Fintype.card α)) :
    IsHostKraCube G (Nilspace.arrow (α := α) c (fun y => c y + g)) := by
  classical
  have h1 : IsHostKraCube G (fun v : α ⊕ β → Fin 2 => c (fun b => v (Sum.inr b))) :=
    hc.comp hG (IsDiscreteCubeMorphism.reindex Sum.inr)
  have h2 : IsHostKraCube G (fun v : α ⊕ β → Fin 2 => (∏ a, ((v (Sum.inl a) : ℕ) : ℤ)) • g) :=
    IsHostKraCube.smul_const hG isDegreeLT_prod_inl hg
  convert h1.add h2 using 1
  funext v
  by_cases hv : ∀ a, v (Sum.inl a) = 1
  · rw [Nilspace.arrow_of_forall hv, Finset.prod_eq_one (fun a _ => by simp [hv a]), one_smul]
  · rw [Nilspace.arrow_of_not hv]
    obtain ⟨a, ha⟩ := not_forall.1 hv
    rw [Finset.prod_eq_zero (Finset.mem_univ a)
      (by rw [(fin_two_cases _).resolve_right ha]; rfl), zero_smul, add_zero]

end B0063
