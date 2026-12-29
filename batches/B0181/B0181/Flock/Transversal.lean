module

public import B0181.Flock.LineSlope
public import B0178.Flock.ValuatedMatroid
public import B0178.Representation.Prism
public import B0181.Valuation.ExchangeCosts

@[expose] public section

open B0178

namespace B0181

variable {α K : Type} [Fintype α] [DecidableEq α] [Field K]
  {V : (α → ℤ) → Submodule K (α → K)} {r : ℕ} {M : Matroid α}
  {o u v a b p : α} {σ : K ≃+* K}

omit [Fintype α] [DecidableEq α] in
theorem rowSpace_first_two {f : α → Fin 3 → K} (ho : f o = ![1, 0, 0])
    (hu : f u = ![0, 1, 0]) (ha : f a 2 = 0) {w : α → K} (hw : w ∈ rowSpace f) :
    w a = w o * f a 0 + w u * f a 1 := by
  obtain ⟨c, rfl⟩ := hw
  simp [mulVecLin_of_apply, dotProduct, Fin.sum_univ_succ, ho, hu, ha]

omit [Fintype α] [DecidableEq α] in
theorem rowSpace_first_last {f : α → Fin 3 → K} (ho : f o = ![1, 0, 0])
    (hv : f v = ![0, 0, 1]) (hb : f b 1 = 0) {w : α → K} (hw : w ∈ rowSpace f) :
    w b = w o * f b 0 + w v * f b 2 := by
  obtain ⟨c, rfl⟩ := hw
  simp [mulVecLin_of_apply, dotProduct, Fin.sum_univ_succ, ho, hv, hb]

theorem slope_transversal (hV : IsFlock K r V)
    (hM : ∀ B : Set α, M.IsBase B ↔ ∃ z, Function.Bijective (restrictTo (V z) B))
    (hou : o ≠ u) (hov : o ≠ v) (huv : u ≠ v)
    (hao : a ≠ o) (hau : a ≠ u) (hav : a ≠ v) (hbo : b ≠ o) (hbu : b ≠ u) (hbv : b ≠ v)
    (hpo : p ≠ o) (hpu : p ≠ u) (hpv : p ≠ v) (hab : a ≠ b) (hap : a ≠ p) (hbp : b ≠ p)
    (h₀ : M.IsBase {o, u, v})
    (h₁ : M.IsBase {a, u, v}) (h₂ : M.IsBase {b, u, v}) (h₃ : ¬ M.IsBase {p, u, v})
    (h₄ : M.IsBase {a, o, v}) (h₅ : M.IsBase {p, o, v}) (h₆ : ¬ M.IsBase {b, o, v})
    (h₇ : M.IsBase {b, o, u}) (h₈ : M.IsBase {p, o, u}) (h₉ : ¬ M.IsBase {a, o, u})
    (hc : ¬ M.IsBase {a, b, p})
    {s t : ℤ} {A B P : K} (ν : Finset α → ℤ) (hν : ν = flockValuation V r)
    (hs : ν {a, o, v} - ν {a, u, v} = s) (ht : ν {b, o, u} - ν {b, u, v} = t)
    (hp : ν {p, o, u} - ν {p, o, v} = t - s)
    (hA : IsFlockSlope V σ o u a s (ν {a, u, v} - ν {o, u, v}) A)
    (hB : IsFlockSlope V σ o v b t (ν {b, u, v} - ν {o, u, v}) B)
    (hP : IsFlockSlope V σ u v p (t - s) (ν {p, o, v} - ν {o, u, v}) P) :
    (σ ^ (-s)) P * A = -B := by
  have hval : IsMatroidValuation M ν := hν.symm ▸ isMatroidValuation_flockValuation hV hM
  have coe (i j k : α) : (↑({i, j, k} : Finset α) : Set α) = {i, j, k} := by
    simp only [Finset.coe_insert, Finset.coe_singleton]
  obtain ⟨z, hz, zu, zv, H⟩ := exists_initialBases_triple hval hou hov huv
    (by rwa [coe]) t (t - s)
  have ha := H a hao hau hav (ν {a, u, v} + t) (fun _ => rfl) (fun _ => by omega)
    (by rw [coe]; exact fun h => (h₉ h).elim)
  have hb := H b hbo hbu hbv (ν {b, u, v} + t) (fun _ => rfl)
    (by rw [coe]; exact fun h => (h₆ h).elim) (fun _ => by omega)
  have h := H p hpo hpu hpv (ν {p, o, v} + (t - s))
    (by rw [coe]; exact fun h => (h₃ h).elim) (fun _ => rfl) (fun _ => by omega)
  have ha₀ := ha.1 (by rwa [coe])
  have hb₀ := hb.1 (by rwa [coe])
  obtain ⟨ha₁, za⟩ := ha.2.1 (by rwa [coe])
  obtain ⟨hp₁, zp⟩ := h.2.1 (by rwa [coe])
  have hb₂ := hb.2.2 (by rwa [coe])
  have hp₂ := h.2.2 (by rwa [coe])
  have cost {i : α} (hi : {i, u, v} ∈ initialBases M ν z) (hiu : i ≠ u) (hiv : i ≠ v) :
      z i - z o = ν {i, u, v} - ν {o, u, v} := by
    have H := ((mem_initialBases_iff_of_mem hz).mp hi).2
    rw [Finset.sum_insert (show i ∉ ({u, v} : Finset α) by simp [hiu, hiv]),
      Finset.sum_insert (show o ∉ ({u, v} : Finset α) by simp [hou, hov])] at H
    omega
  have hza := cost ha₀ hau hav
  have hzb := cost hb₀ hbu hbv
  have zo : z o = t := by omega
  have H' (C : Finset α) : C ∈ initialBases M ν z ↔
      Function.Bijective (restrictTo (V z) ↑C) := by
    rw [hν, bijective_iff_mem_initialBases hV hM]
  have hframe := (H' _).mp hz
  rw [coe] at hframe
  obtain ⟨f, hf, fo, fu, fv⟩ := exists_rowSpace_of_frame _ hou hov huv hframe
  have det {i j k : α} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      {i, j, k} ∈ initialBases M ν z ↔ detThree (f i) (f j) (f k) ≠ 0 := by
    rw [H', coe, ← hf]
    exact bijective_restrictTo_triple_iff f hij hik hjk
  have dep {i j k : α} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hn : ¬ M.IsBase {i, j, k}) :
      detThree (f i) (f j) (f k) = 0 := by
    by_contra he
    have H := ((det hij hik hjk).mpr he).1
    rw [coe] at H
    exact hn H
  have fa : f a 2 = 0 := by simpa [detThree_eq, fo, fu] using dep hao hau hou h₉
  have fb : f b 1 = 0 := by simpa [detThree_eq, fo, fv] using dep hbo hbv hov h₆
  have fp : f p 0 = 0 := by simpa [detThree_eq, fu, fv] using dep hpu hpv huv h₃
  have fa₀ : f a 0 ≠ 0 := by simpa [detThree_eq, fu, fv] using (det hau hav huv).mp ha₀
  have fb₀ : f b 0 ≠ 0 := by simpa [detThree_eq, fu, fv] using (det hbu hbv huv).mp hb₀
  have fa₁ : f a 1 ≠ 0 := by simpa [detThree_eq, fo, fv] using (det hao hav hov).mp ha₁
  have fb₂ : f b 2 ≠ 0 := by simpa [detThree_eq, fo, fu] using (det hbo hbu hou).mp hb₂
  have fp₁ : f p 1 ≠ 0 := by simpa [detThree_eq, fo, fv] using (det hpo hpv hov).mp hp₁
  have fp₂ : f p 2 ≠ 0 := by simpa [detThree_eq, fo, fu] using (det hpo hpu hou).mp hp₂
  have hA' := hA.2 z v (by rwa [Set.insert_comm, Set.pair_comm])
    (by omega) hza _ _ fa₀ fa₁ (fun w hw => rowSpace_first_two fo fu fa (hf.symm ▸ hw))
  have hB' := hB.2 z u (by rwa [Set.insert_comm]) (by omega) hzb _ _ fb₀ fb₂
    (fun w hw => rowSpace_first_last fo fv fb (hf.symm ▸ hw))
  have hP' := hP.2 z o hframe (by omega) (by omega) _ _ fp₁ fp₂
    (fun w hw => rowSpace_line_apply fu fv fp (hf.symm ▸ hw))
  have Hc := dep hab hap hbp hc
  simp [detThree_eq, fa, fb, fp] at Hc
  apply (σ ^ z o).injective
  rw [map_mul, map_neg, ← RingAut.mul_apply, ← zpow_add, show z o + -s = z u by omega,
    ← hP', ← hA', ← hB']
  field_simp
  linear_combination -Hc

end B0181
