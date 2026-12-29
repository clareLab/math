module

public import B0176.Series.FactorRelations
public import B0176.Series.Map

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w

variable {k : Type u} [Field k] {K : Type v} [Field K] {X : Type w} {a b l r : ℕ}

theorem exists_fixed_vector (S : Submodule K (Fin l → K)) (h : ∃ c ∈ S, c ≠ 0) :
    ∃ c ∈ S, c ≠ 0 ∧ ∀ φ : K →+* K, (∀ d ∈ S, φ ∘ d ∈ S) → φ ∘ c = c := by
  classical
  let supp := fun d : Fin l → K => Finset.univ.filter fun i => d i ≠ 0
  have hex : ∃ n, ∃ d ∈ S, d ≠ 0 ∧ (supp d).card = n := by
    obtain ⟨d, hd, hn⟩ := h
    exact ⟨_, d, hd, hn, rfl⟩
  obtain ⟨d, hd, hn, he⟩ := Nat.find_spec hex
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  change d i ≠ 0 at hi
  let c := (d i)⁻¹ • d
  have hc : c ∈ S := S.smul_mem _ hd
  have hci : c i = 1 := inv_mul_cancel₀ hi
  refine ⟨c, hc, fun h0 => one_ne_zero (hci.symm.trans (congrFun h0 i)), fun φ hφ => ?_⟩
  by_contra hne
  let z := φ ∘ c - c
  have hz : z ∈ S := S.sub_mem (hφ _ hc) hc
  have hmin := Nat.find_min' hex (m := (supp z).card) ⟨z, hz, sub_ne_zero.mpr hne, rfl⟩
  have hsub : supp z ⊂ supp d := by
    refine ⟨fun j hj => ?_, fun h => ?_⟩
    · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      intro h0
      exact hj (by simp [z, c, h0])
    · have h1 := h (show i ∈ supp d from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      simp [supp, z, hci] at h1
  exact (Finset.card_lt_card hsub).not_ge (he.trans_le hmin)

theorem map_mulVec (φ : k →+* K) (Y : Mat (Series k X) a l) (d : Fin l → Series k X) :
    (fun i => map φ ((Y *ᵥ d) i)) = Y.map (map φ) *ᵥ (fun j => map φ (d j)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← mapRingHom_apply, map_sum, map_mul]

theorem FactorRelation.map_field {A : Mat (Series k X) a b} {Y : Mat (Series k X) a l}
    {d : Fin l → k} (h : FactorRelation A r Y d) (φ : k →+* K) :
    FactorRelation (A.map (map φ)) r (Y.map (map φ)) (φ ∘ d) := by
  obtain ⟨P, ⟨Q, hPQ⟩, f, hf, he⟩ := h
  refine ⟨P.map (map φ), ⟨Q.map (map φ), ?_⟩, fun j => map φ (f j), ?_, ?_⟩
  · rw [hPQ]
    exact Matrix.map_mul (f := mapRingHom φ)
  · funext i
    change φ (coeffVec f [] i) = 0
    rw [hf, Pi.zero_apply, map_zero]
  · have hh := congrArg (fun y : Fin a → Series k X => fun i => map φ (y i)) he
    rw [map_mulVec, map_mulVec] at hh
    simpa only [map_C, Function.comp_apply] using hh

def FixedField (φ : k →+* K) : Prop :=
  ∀ x : K, (∀ σ : K →+* K, (∀ y, σ (φ y) = φ y) → σ x = x) → x ∈ Set.range φ

theorem exists_descended_relation (φ : k →+* K) (hφ : FixedField φ)
    {A : Mat (Series k X) a b} {Y : Mat (Series k X) a l}
    (hr : innerRank (A.map (map φ)) = r)
    (hy : ∀ i, InFactor (A.map (map φ)) r (fun j => map φ (Y j i))) (hl : r < l) :
    ∃ d ≠ (0 : Fin l → k), FactorRelation (A.map (map φ)) r (Y.map (map φ)) (φ ∘ d) := by
  let S := factorRelations hr (Y.map (map φ))
  obtain ⟨d, hd, hrel⟩ := exists_factorRelation hr (Y.map (map φ)) hy hl
  obtain ⟨c, hc, hc0, hfix⟩ := exists_fixed_vector S ⟨d, hrel, hd⟩
  have he : ∀ i, c i ∈ Set.range φ := by
    intro i
    apply hφ
    intro σ hσ
    have hm : ∀ {p q : ℕ} (M : Mat (Series k X) p q), (M.map (map φ)).map (map σ) =
        M.map (map φ) := by
      intro p q M
      ext j t w
      exact hσ _
    apply congrFun (hfix σ ?_) i
    intro z hz
    change FactorRelation (A.map (map φ)) r (Y.map (map φ)) z at hz
    have hz' := hz.map_field σ
    rw [hm, hm] at hz'
    exact hz'
  choose e he using he
  have hce : φ ∘ e = c := funext he
  refine ⟨e, fun h0 => hc0 ?_, by rw [hce]; exact hc⟩
  rw [← hce, h0]
  funext i
  exact map_zero φ

end B0176.Series
