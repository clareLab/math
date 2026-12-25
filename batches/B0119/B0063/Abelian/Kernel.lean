module

public import B0063.Abelian.Section

@[expose] public section

namespace B0063

open Finset Function B0058 B0058.Nilspace Nilspace

variable {X Q B : Type*} [AddCommGroup Q] {N : Nilspace X} {m : ℕ}
  {G₀ : ℕ → AddSubgroup Q}

theorem mem_cubeOn_of_isHostKraCube (hG₀ : IsFiltration G₀) {s : Q → X}
    (hs : (CubeStructure.filtered G₀).IsMorphism N.toCubeStructure s) {ι : Type*} [Fintype ι]
    {c : (ι → Fin 2) → Q} (hc : IsHostKraCube G₀ c) : (fun v => s (c v)) ∈ N.cubeOn ι := by
  rw [Nilspace.mem_cubeOn_iff_equivFin]
  exact hs _ _ (mem_filtered_iff.2 (hc.comp hG₀.antitone
    (IsDiscreteCubeMorphism.reindex (Fintype.equivFin ι))))

variable (hX : N.IsStep (m + 1)) (s : Q → X)

noncomputable def kernelCocycle (u : Q) (q : Q) : N.StructureGroup m hX :=
  actionDifference (N.StructureGroup m hX) (s q) (s (q + u))

variable {e : N.Factor m ≃ B} {ι : Q → B} (hsπ : ∀ q, e (N.factorMap m (s q)) = ι q)
  {K : AddSubgroup Q} (hK : ∀ q, ∀ u ∈ K, ι (q + u) = ι q)

include hsπ hK

theorem factorMap_add_eq {q u : Q} (hu : u ∈ K) :
    N.factorMap m (s q) = N.factorMap m (s (q + u)) :=
  e.injective (by rw [hsπ, hsπ, hK q u hu])

theorem kernelCocycle_vadd {u : Q} (hu : u ∈ K) (q : Q) :
    kernelCocycle hX s u q +ᵥ s q = s (q + u) :=
  (isExtension_factorMap hX).vadd_actionDifference (factorMap_add_eq s hsπ hK hu)

theorem kernelCocycle_add {u u' : Q} (hu : u ∈ K) (hu' : u' ∈ K) (q : Q) :
    kernelCocycle hX s (u + u') q = kernelCocycle hX s u (q + u') + kernelCocycle hX s u' q := by
  have hP := isExtension_factorMap hX
  unfold kernelCocycle
  rw [hP.actionDifference_trans (factorMap_add_eq s hsπ hK hu')
    (factorMap_add_eq s hsπ hK hu), add_assoc, add_comm u u']

theorem isDegreeLT_kernelCocycle (hG₀ : IsFiltration G₀)
    (hs : (CubeStructure.filtered G₀).IsMorphism N.toCubeStructure s) {j : ℕ} {u : Q}
    (hu : u ∈ K) (huj : u ∈ G₀ j) {d : ℕ} {γ : (Fin d → Fin 2) → Q}
    (hγ : IsHostKraCube G₀ γ) :
    IsDegreeLT (Fin d) (m + 1 + 1 - j) (fun v => kernelCocycle hX s u (γ v)) := by
  classical
  have hP := isExtension_factorMap hX
  have h1 : IsHostKraCube G₀ (fun w : Fin j ⊕ Fin d → Fin 2 => γ (fun i => w (Sum.inr i))) :=
    hγ.comp hG₀.antitone (IsDiscreteCubeMorphism.reindex Sum.inr)
  have h2 : IsHostKraCube G₀ (arrow (α := Fin j) γ (fun v => γ v + u)) :=
    hγ.arrow_add hG₀.antitone (by rwa [Fintype.card_fin])
  have hc1 := mem_cubeOn_of_isHostKraCube hG₀ hs h1
  have hc2 := mem_cubeOn_of_isHostKraCube hG₀ hs h2
  have hdeg := hP.isDegreeLT_actionDifference hc1 hc2 (fun w => by
    by_cases hw : ∀ a, w (Sum.inl a) = 1
    · rw [arrow_of_forall hw]
      exact factorMap_add_eq s hsπ hK hu
    · rw [arrow_of_not hw])
  have hite := isDegreeLT_of_ite_block (α := Fin j) (β := Fin d)
    (h := fun v => kernelCocycle hX s u (γ v)) (r := m + 1 + 1) (by
      convert hdeg using 1
      funext w
      by_cases hw : ∀ a, w (Sum.inl a) = 1
      · rw [ite_eq_left hw, arrow_of_forall hw]
        rfl
      · rw [ite_eq_right hw, arrow_of_not hw]
        exact (hP.actionDifference_eq (zero_vadd _ _)).symm)
  rwa [Fintype.card_fin] at hite

end B0063
