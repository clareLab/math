module

public import B0063.Extension.Block
public import B0063.Subabelian.Affine

@[expose] public section

namespace B0119

open Finset Function B0058 B0063

variable {ι : Type*} [Fintype ι] {A : Type*} [AddCommGroup A]

theorem isDegreeLT_mul {R : Type*} [CommRing R] {r r' : ℕ} {f g : (ι → Fin 2) → R}
    (hf : IsDegreeLT ι r f) (hg : IsDegreeLT ι r' g) :
    IsDegreeLT ι (r + r' - 1) (fun v => f v * g v) := by
  classical
  obtain ⟨a, ha, hfa⟩ := hf
  have hterm : ∀ S : Finset ι, IsDegreeLT ι (r + r' - 1)
      (fun v => a S * (if ∀ i ∈ S, v i = 1 then g v else 0)) := by
    intro S
    by_cases hS : r ≤ S.card
    · simpa [ha S hS] using IsDegreeLT.zero (ι := ι) (A := R) (r + r' - 1)
    · have h := (IsDegreeLT.map (IsDegreeLT.monomial_mul S hg) (AddMonoidHom.mulLeft (a S))).mono
        (show S.card + r' ≤ r + r' - 1 by omega)
      exact h
  convert IsDegreeLT.sum (Finset.univ : Finset (Finset ι)) fun S _ => hterm S using 1
  funext v
  rw [hfa]
  unfold monomialSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : ∀ i ∈ S, v i = 1
  · rw [ite_eq_left hS, ite_eq_left hS]
  · rw [ite_eq_right hS, ite_eq_right hS, zero_mul, mul_zero]

theorem eq_of_isDegreeLT [DecidableEq ι] {r : ℕ} {f g : (ι → Fin 2) → A}
    (hf : IsDegreeLT ι r f) (hg : IsDegreeLT ι r g) (hr : r ≤ Fintype.card ι)
    (h : ∀ v, v ≠ 1 → f v = g v) : f = g := by
  have hd := mobius_univ_eq_zero (hf.sub hg) hr
  have hsupp : (fun v => f v - g v) = fun v => if v = 1 then f 1 - g 1 else 0 := by
    funext v
    by_cases hv : v = 1
    · subst hv
      simp
    · simp [hv, h v hv]
  rw [hsupp, mobius_univ_single_one, sub_eq_zero] at hd
  funext v
  by_cases hv : v = 1
  · rw [hv, hd]
  · exact h v hv

theorem eq_zero_of_isDegreeLT_zero {f : (Fin 0 → Fin 2) → A} (hf : IsDegreeLT (Fin 0) 0 f)
    (v : Fin 0 → Fin 2) : f v = 0 := by
  have h := isDegreeLT_iff.1 hf ∅ (Nat.zero_le _)
  have hv : v = indicatorVertex ∅ := funext fun i => i.elim0
  calc f v = mobius f ∅ := by
        rw [hv]
        simp [mobius]
    _ = 0 := h

theorem sum_vertexSign {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] :
    ∑ w : κ → Fin 2, vertexSign w = 0 := by
  have h := mobius_univ_eq_zero (IsDegreeLT.const (ι := κ) (1 : ℤ)) Fintype.card_pos
  rw [mobius_univ_eq_sum] at h
  simpa using h

theorem sum_vertexSign_smul_ite {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] (x y : A) :
    ∑ w : κ → Fin 2, vertexSign w • (if ∀ a, w a = 1 then x else y) = x - y := by
  have h1 : ∀ w : κ → Fin 2, vertexSign w • (if ∀ a, w a = 1 then x else y) =
      vertexSign w • y + (if w = 1 then x - y else 0) := by
    intro w
    by_cases hw : w = 1
    · subst hw
      simp [vertexSign]
    · have : ¬ ∀ a, w a = 1 := fun h' => hw (funext h')
      simp [hw, this]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, sum_vertexSign, zero_smul, zero_add]
  simp

theorem mobius_univ_ite_forall {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] (x y : A) :
    mobius (fun w : κ → Fin 2 => if ∀ a, w a = 1 then x else y) univ = x - y := by
  rw [mobius_univ_eq_sum]
  exact sum_vertexSign_smul_ite x y

theorem blockDerivative_ite_forall {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (g₁ g₀ : (β → Fin 2) → A) (y : β → Fin 2) :
    blockDerivative (fun v : α ⊕ β → Fin 2 => if ∀ a, v (Sum.inl a) = 1
      then g₁ (fun b => v (Sum.inr b)) else g₀ (fun b => v (Sum.inr b))) y = g₁ y - g₀ y := by
  unfold blockDerivative
  simp only [Sum.elim_inl, Sum.elim_inr]
  exact sum_vertexSign_smul_ite _ _

theorem mobius_univ_ite_inl {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β]
    [DecidableEq β] (g₁ g₀ : (β → Fin 2) → A) :
    mobius (fun v : α ⊕ β → Fin 2 => if ∀ a, v (Sum.inl a) = 1
      then g₁ (fun b => v (Sum.inr b)) else g₀ (fun b => v (Sum.inr b))) univ =
      mobius (fun y => g₁ y - g₀ y) univ := by
  rw [mobius_univ_eq_mobius_blockDerivative]
  congr 1
  funext y
  exact blockDerivative_ite_forall g₁ g₀ y

theorem isHostKraCube_ite {G : ℕ → AddSubgroup A} (hG : Antitone G) {κ : Type*} [Fintype κ]
    (σ : κ → ι) {g : A} (hg : g ∈ G (Fintype.card κ)) :
    IsHostKraCube G (fun v : ι → Fin 2 => if ∀ a, v (σ a) = 1 then g else 0) := by
  have h1 : IsDegreeLT ι (Fintype.card κ + 1) (fun v => ∏ a, ((v (σ a) : ℕ) : ℤ)) := by
    simpa using IsDegreeLT.prod (univ : Finset κ) fun a _ => IsDegreeLT.coord (ι := ι) (σ a)
  convert IsHostKraCube.smul_const hG h1 hg using 1
  funext v
  by_cases hv : ∀ a, v (σ a) = 1
  · rw [ite_eq_left hv, Finset.prod_eq_one (fun a _ => by simp [hv a]), one_smul]
  · rw [ite_eq_right hv]
    obtain ⟨a, ha⟩ := not_forall.1 hv
    rw [Finset.prod_eq_zero (Finset.mem_univ a)
      (by rw [(fin_two_cases _).resolve_right ha]; rfl), zero_smul]

theorem isHostKraCube_iff_equivFin {G : ℕ → AddSubgroup A} (hG : Antitone G)
    {c : (ι → Fin 2) → A} :
    IsHostKraCube G c ↔ IsHostKraCube G (fun v => c (v ∘ Fintype.equivFin ι)) := by
  constructor
  · intro hc
    exact hc.comp hG (IsDiscreteCubeMorphism.reindex _)
  · intro hc
    have h : IsHostKraCube G
        (fun v : ι → Fin 2 => c ((v ∘ (Fintype.equivFin ι).symm) ∘ Fintype.equivFin ι)) :=
      hc.comp hG (IsDiscreteCubeMorphism.reindex (Fintype.equivFin ι).symm)
    have e : (fun v : ι → Fin 2 => c ((v ∘ (Fintype.equivFin ι).symm) ∘ Fintype.equivFin ι)) =
        c := by
      funext v
      congr 1
      funext i
      simp
    rwa [e] at h

end B0119
