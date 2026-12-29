module

public import B0063.Filtered.Cyclic

@[expose] public section

namespace B0063

open Finset Function B0058

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def prodFiltration (G : ℕ → AddSubgroup A) (H : ℕ → AddSubgroup B) :
    ℕ → AddSubgroup (A × B) :=
  fun i => (G i).prod (H i)

variable {G : ℕ → AddSubgroup A} {H : ℕ → AddSubgroup B}

theorem mem_prodFiltration_iff {i : ℕ} {x : A × B} :
    x ∈ prodFiltration G H i ↔ x.1 ∈ G i ∧ x.2 ∈ H i :=
  AddSubgroup.mem_prod

theorem IsFiltration.prod (hG : IsFiltration G) (hH : IsFiltration H) :
    IsFiltration (prodFiltration G H) := by
  refine ⟨?_, ?_, fun i => AddSubgroup.prod_mono (hG.2.2 i) (hH.2.2 i)⟩
  · simp [prodFiltration, hG.1, hH.1]
  · simp [prodFiltration, hG.2.1, hH.2.1]

theorem IsHomogeneousFiltration.prod {p : ℕ} (hG : IsHomogeneousFiltration p G)
    (hH : IsHomogeneousFiltration p H) : IsHomogeneousFiltration p (prodFiltration G H) :=
  fun i _ hx => mem_prodFiltration_iff.2
    ⟨hG i _ (mem_prodFiltration_iff.1 hx).1, hH i _ (mem_prodFiltration_iff.1 hx).2⟩

theorem prodFiltration_eq_bot {k : ℕ} (hG : G k = ⊥) (hH : H k = ⊥) :
    prodFiltration G H k = ⊥ := by
  simp [prodFiltration, hG, hH]

theorem isHostKraCube_prod_iff {ι : Type*} [Fintype ι] {c : (ι → Fin 2) → A × B} :
    IsHostKraCube (prodFiltration G H) c ↔
      IsHostKraCube G (fun v => (c v).1) ∧ IsHostKraCube H (fun v => (c v).2) := by
  classical
  simp only [isHostKraCube_iff, mem_prodFiltration_iff]
  have h1 : ∀ S, (mobius c S).1 = mobius (fun v => (c v).1) S := fun S =>
    (mobius_map (AddMonoidHom.fst A B) c S).symm
  have h2 : ∀ S, (mobius c S).2 = mobius (fun v => (c v).2) S := fun S =>
    (mobius_map (AddMonoidHom.snd A B) c S).symm
  simp only [h1, h2]
  exact ⟨fun h => ⟨fun S => (h S).1, fun S => (h S).2⟩, fun h S => ⟨h.1 S, h.2 S⟩⟩

theorem HasAdaptedBasis.prod {p k : ℕ} (hG : HasAdaptedBasis p k G) (hH : HasAdaptedBasis p k H) :
    HasAdaptedBasis p k (prodFiltration G H) := by
  obtain ⟨n₁, e₁, ℓ₁, hℓ₁, he₁, h1₁, h2₁, h3₁⟩ := hG.exists_generators
  obtain ⟨n₂, e₂, ℓ₂, hℓ₂, he₂, h1₂, h2₂, h3₂⟩ := hH.exists_generators
  have hsum : ∀ m : Fin (n₁ + n₂) → ℤ,
      ∑ i, m i • (Fin.append (fun i => ((e₁ i, 0) : A × B)) (fun i => (0, e₂ i)) i) =
        (∑ i, m (Fin.castAdd n₂ i) • e₁ i, ∑ i, m (Fin.natAdd n₁ i) • e₂ i) := by
    intro m
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  refine ⟨hG.isFiltration.prod hH.isFiltration, prodFiltration_eq_bot hG.eq_bot hH.eq_bot,
    hG.isHomogeneousFiltration.prod hH.isHomogeneousFiltration, n₁ + n₂,
    Fin.append (fun i => (e₁ i, 0)) (fun i => (0, e₂ i)), Fin.append ℓ₁ ℓ₂,
    fun i => ?_, fun i => ?_, fun a => ?_, fun m j hm i => ?_, fun i j m hj hm => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hℓ₁ i
    · simpa using hℓ₂ i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact mem_prodFiltration_iff.2 ⟨he₁ i, zero_mem _⟩
    · simp only [Fin.append_right]
      exact mem_prodFiltration_iff.2 ⟨zero_mem _, he₂ i⟩
  · obtain ⟨m₁, hm₁⟩ := h1₁ a.1
    obtain ⟨m₂, hm₂⟩ := h1₂ a.2
    refine ⟨Fin.append m₁ m₂, ?_⟩
    rw [hsum]
    ext
    · simp [hm₁]
    · simp [hm₂]
  · rw [hsum, mem_prodFiltration_iff] at hm
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact mem_prodFiltration_iff.2 ⟨by simpa using h2₁ _ j hm.1 i, by simp⟩
    · simp only [Fin.append_right]
      exact mem_prodFiltration_iff.2 ⟨by simp, by simpa using h2₂ _ j hm.2 i⟩
  · revert hm
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · intro hm
      simp only [Fin.append_left] at hm ⊢
      exact h3₁ i j m hj (by simpa using (mem_prodFiltration_iff.1 hm).1)
    · intro hm
      simp only [Fin.append_right] at hm ⊢
      exact h3₂ i j m hj (by simpa using (mem_prodFiltration_iff.1 hm).2)

end B0063
