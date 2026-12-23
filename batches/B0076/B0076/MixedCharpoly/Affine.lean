module

public import B0076.Stable.Basic
public import B0076.Stable.Transfer

@[expose] public section

namespace B0076

open Polynomial Matrix Function

variable {n σ : Type} [Fintype n] [DecidableEq n] [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
theorem update_add_mul_single {i₀ i : σ} (hi : i ≠ i₀) (z : σ → ℂ) (s c : ℂ) :
    update (fun k => z k + s * (Pi.single i (1 : ℂ) : σ → ℂ) k) i₀ c =
      fun k => update z i₀ c k + s * (Pi.single i (1 : ℂ) : σ → ℂ) k := by
  funext k
  by_cases hk : k = i₀
  · subst hk
    simp [Ne.symm hi]
  · simp [hk]

theorem evalAt_prodOneSubPderiv_update_zero (H : Matrix n n ℂ) (A : σ → Matrix n n ℂ) (i₀ : σ)
    (B : Matrix n n ℂ) (L : List σ) (hL : i₀ ∉ L) (x : ℂ) (z : σ → ℂ) :
    evalAt (prodOneSubPderiv L (detPoly H (update A i₀ B))) x (update z i₀ 0) =
      evalAt (prodOneSubPderiv L (detPoly H (update A i₀ 0))) x z := by
  have h := evalAt_prodOneSubPderiv_eq_of_mem (F := detPoly H (update A i₀ B))
    (G := detPoly H (update A i₀ 0)) (fun t => t) (fun _ w => update w i₀ 0) id L ?_ ?_ x z
  · simpa using h
  · intro i hi t w s
    exact update_add_mul_single (fun h : i = i₀ => hL (h ▸ hi)) w s 0
  · intro t w
    rw [evalAt_detPoly, evalAt_detPoly]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i₀
    · subst hj
      simp
    · simp [hj]

theorem evalAt_prodOneSubPderiv_update_zero_zero (H : Matrix n n ℂ) (A : σ → Matrix n n ℂ)
    (i₀ : σ) (B : Matrix n n ℂ) (L : List σ) (hL : i₀ ∉ L) (x : ℂ) :
    evalAt (prodOneSubPderiv L (detPoly H (update A i₀ B))) x 0 =
      evalAt (prodOneSubPderiv L (detPoly H (update A i₀ 0))) x 0 := by
  have h := evalAt_prodOneSubPderiv_update_zero H A i₀ B L hL x 0
  rwa [show update (0 : σ → ℂ) i₀ 0 = 0 by simp] at h

theorem evalAt_pderiv_update_smul (H : Matrix n n ℂ) (A : σ → Matrix n n ℂ) (i₀ : σ)
    (B : Matrix n n ℂ) (L : List σ) (hL : i₀ ∉ L) (c : ℂ) (x : ℂ) :
    evalAt (MvPolynomial.pderiv i₀ (prodOneSubPderiv L (detPoly H (update A i₀ (c • B))))) x 0 =
      c * evalAt (MvPolynomial.pderiv i₀ (prodOneSubPderiv L (detPoly H (update A i₀ B)))) x 0 := by
  have hdet : ∀ t w, evalAt (detPoly H (update A i₀ B)) t (update w i₀ (c * w i₀)) =
      evalAt (detPoly H (update A i₀ (c • B))) t w := by
    intro t w
    rw [evalAt_detPoly, evalAt_detPoly]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i₀
    · subst hj
      simp [smul_smul, mul_comm]
    · simp [hj]
  have h1 := evalAt_prodOneSubPderiv_eq_of_mem (F := detPoly H (update A i₀ B))
    (G := detPoly H (update A i₀ (c • B))) (fun t => t) (fun _ w => update w i₀ (c * w i₀)) id L
    (fun i hi t w s => by
      have hne : i ≠ i₀ := fun h : i = i₀ => hL (h ▸ hi)
      rw [show (fun k => w k + s * (Pi.single i (1 : ℂ) : σ → ℂ) k) i₀ = w i₀ by simp [Ne.symm hne]]
      exact update_add_mul_single hne w s _) hdet
  simp only [List.map_id] at h1
  have h2 := evalAt_pderiv_eq_sum (F := prodOneSubPderiv L (detPoly H (update A i₀ B)))
    (G := prodOneSubPderiv L (detPoly H (update A i₀ (c • B)))) (fun t => t)
    (fun _ w => update w i₀ (c * w i₀)) i₀ (fun k => c * (Pi.single i₀ (1 : ℂ) : σ → ℂ) k)
    (fun t w s => by
      funext k
      by_cases hk : k = i₀
      · subst hk
        simp
        ring
      · simp [hk]) h1 x 0
  rw [h2, Finset.sum_eq_single i₀]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

omit [Fintype n] [DecidableEq n] in
theorem sum_smul_update (A : σ → Matrix n n ℂ) (i₀ : σ) (M : Matrix n n ℂ) (z : σ → ℂ) :
    ∑ j, z j • update A i₀ M j = z i₀ • M + ∑ j, update z i₀ 0 j • A j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ _
    (Finset.mem_univ i₀), update_self, update_self, zero_smul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne := Finset.ne_of_mem_erase hj
  rw [update_of_ne hne, update_of_ne hne]

theorem evalAt_pderiv_update_add (H : Matrix n n ℂ) (A : σ → Matrix n n ℂ) (i₀ : σ)
    (B C : Matrix n n ℂ) (L : List σ) (hL : i₀ ∉ L) (x : ℂ) :
    evalAt (MvPolynomial.pderiv i₀ (prodOneSubPderiv L (detPoly H (update A i₀ (B + C))))) x 0 =
      evalAt (MvPolynomial.pderiv i₀ (prodOneSubPderiv L (detPoly H (update A i₀ B)))) x 0 +
        evalAt (MvPolynomial.pderiv i₀ (prodOneSubPderiv L (detPoly H (update A i₀ C)))) x 0 := by
  obtain ⟨F, hF⟩ : ∃ F : MvPolynomial (Option σ) ℂ[X],
      F = detPoly H (fun o => o.elim C (update A i₀ B)) := ⟨_, rfl⟩
  have key : ∀ (G : MvPolynomial σ ℂ[X]) (ψ : (σ → ℂ) → Option σ → ℂ) (w : Option σ → ℂ),
      (∀ t z, evalAt F t (ψ z) = evalAt G t z) →
      (∀ i ∈ L, ∀ z (s : ℂ), ψ (fun k => z k + s * (Pi.single i (1 : ℂ) : σ → ℂ) k) =
        fun k => ψ z k + s * (Pi.single (some i) (1 : ℂ) : Option σ → ℂ) k) →
      (∀ z (s : ℂ), ψ (fun k => z k + s * (Pi.single i₀ (1 : ℂ) : σ → ℂ) k) =
        fun k => ψ z k + s * w k) →
      ψ 0 = 0 →
      evalAt (MvPolynomial.pderiv i₀ (prodOneSubPderiv L G)) x 0 =
        ∑ k, w k * evalAt (MvPolynomial.pderiv k (prodOneSubPderiv (L.map some) F)) x 0 := by
    intro G ψ w hG hψL hψ0 hψz
    have h1 := evalAt_prodOneSubPderiv_eq_of_mem (F := F) (G := G) (fun t => t)
      (fun _ z => ψ z) some L (fun i hi t z s => hψL i hi z s) (fun t z => hG t z)
    have h2 := evalAt_pderiv_eq_sum (F := prodOneSubPderiv (L.map some) F)
      (G := prodOneSubPderiv L G) (fun t => t) (fun _ z => ψ z) i₀ w (fun t z s => hψ0 z s) h1 x 0
    rw [h2, hψz]
  have hne : ∀ i ∈ L, i ≠ i₀ := fun i hi h => hL (h ▸ hi)
  have k1 := key (detPoly H (update A i₀ (B + C))) (fun z o => o.elim (z i₀) z)
    (fun o => o.elim 1 (Pi.single i₀ 1))
    (fun t z => by
      rw [hF, evalAt_detPoly, evalAt_detPoly, Fintype.sum_option]
      simp only [Option.elim]
      rw [sum_smul_update, sum_smul_update, smul_add]
      congr 1
      abel)
    (fun i hi z s => by
      funext o
      cases o with
      | none => simp [Ne.symm (hne i hi)]
      | some j => simp [Pi.single_apply])
    (fun z s => by
      funext o
      cases o with
      | none => simp
      | some j => simp)
    (by funext o; cases o <;> simp)
  have k2 := key (detPoly H (update A i₀ B)) (fun z o => o.elim 0 z)
    (fun o => o.elim 0 (Pi.single i₀ 1))
    (fun t z => by
      rw [hF, evalAt_detPoly, evalAt_detPoly, Fintype.sum_option]
      simp)
    (fun i hi z s => by
      funext o
      cases o with
      | none => simp
      | some j => simp [Pi.single_apply])
    (fun z s => by
      funext o
      cases o with
      | none => simp
      | some j => simp)
    (by funext o; cases o <;> simp)
  have k3 := key (detPoly H (update A i₀ C)) (fun z o => o.elim (z i₀) (update z i₀ 0))
    (fun o => o.elim 1 0)
    (fun t z => by
      rw [hF, evalAt_detPoly, evalAt_detPoly, Fintype.sum_option]
      simp only [Option.elim]
      rw [sum_smul_update, sum_smul_update, update_self, zero_smul, zero_add, update_idem])
    (fun i hi z s => by
      funext o
      cases o with
      | none => simp [Ne.symm (hne i hi)]
      | some j =>
        simp only [Option.elim]
        rw [update_add_mul_single (hne i hi)]
        simp [Pi.single_apply])
    (fun z s => by
      funext o
      cases o with
      | none => simp
      | some j =>
        by_cases hj : j = i₀
        · subst hj
          simp
        · simp [hj])
    (by funext o; cases o <;> simp)
  rw [k1, k2, k3]
  simp [Fintype.sum_option]
  ring

end B0076
