module

public import B0075.Tensor.Degenerate

@[expose] public section

namespace B0075

open Finset Module

variable {α : Type*} [LinearOrder α] [Fintype α]
  {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

theorem isDegenerate_sum [Fintype V] {ι : Type*} (s : Finset ι) {S : Finset α} {e : α} {k : ℕ}
    (f : ι → (α → V) → F) (h : ∀ i ∈ s, IsDegenerate S e k (f i)) :
    IsDegenerate S e (s.card * k) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDegenerate_zero
  | insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    exact ((h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))).mono
      (Nat.le_of_eq (by ring))

theorem isDegenerate_of_mem_iSup_map [Fintype V] {ι : Type*} (s : Finset ι)
    (M : ι → Submodule F ((α → V) → F)) (φ : ((α → V) → F) →ₗ[F] ((α → V) → F))
    {S : Finset α} {e : α} {k : ℕ} (h : ∀ i ∈ s, ∀ x ∈ M i, IsDegenerate S e k (φ x))
    {r : (α → V) → F} (hr : r ∈ ⨆ i ∈ s, M i) : IsDegenerate S e (s.card * k) (φ r) := by
  classical
  obtain ⟨μ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum M r).1 hr
  rw [map_sum]
  exact isDegenerate_sum s _ fun i hi => h i hi _ (μ i).2

noncomputable def fixedPart (S : Finset α) (e : α) (𝒥 : Finset (Finset α))
    (Wt : Submodule F ((α → V) → F)) (Wl Wr : Finset α → Submodule F ((α → V) → F)) :
    Submodule F ((α → V) → F) :=
  Wt ⊔ ⨆ J ∈ (S.erase e).powerset.erase ∅ \ 𝒥, (Wl J * forms (S \ J) ⊔ forms J * Wr J)

def InReducedSpan (S : Finset α) (e : α) (𝒥 : Finset (Finset α))
    (Wt : Submodule F ((α → V) → F)) (Wl Wr : Finset α → Submodule F ((α → V) → F)) (k : ℕ)
    (r : (α → V) → F) : Prop :=
  ∃ H : Finset α → Submodule F ((α → V) → F), (∀ J, H J ≤ forms (S \ J) ∧
    finrank F (H J) ≤ k) ∧ r ∈ fixedPart S e 𝒥 Wt Wl Wr ⊔ ⨆ J ∈ 𝒥, forms J * H J

noncomputable def lowerPart (S I : Finset α) (Wl : Finset α → Submodule F ((α → V) → F)) :
    Submodule F ((α → V) → F) :=
  ⨆ J ∈ (I.powerset.erase ∅).erase I, Wl J * forms (S \ J)

open scoped Classical in
noncomputable def crossPart (S : Finset α) (e : α) (𝒥 : Finset (Finset α)) (I : Finset α)
    (Wl Wr H : Finset α → Submodule F ((α → V) → F)) : Submodule F ((α → V) → F) :=
  ⨆ J ∈ ((S.erase e).powerset.erase ∅).filter (fun J => ¬ J ⊆ I),
    if J ∈ 𝒥 then forms J * H J else Wl J * forms (S \ J) ⊔ forms J * Wr J

noncomputable def upperPart (I : Finset α) (Wt : Submodule F ((α → V) → F))
    (Wr : Finset α → Submodule F ((α → V) → F)) : Submodule F ((α → V) → F) :=
  Wt ⊔ ⨆ J ∈ (I.powerset.erase ∅).erase I, forms J * Wr J

omit [Fintype α] in
theorem mem_proper_powerset {I J : Finset α} (hJI : J ⊆ I) (hJ : J ≠ ∅) (hne : J ≠ I) :
    J ∈ (I.powerset.erase ∅).erase I :=
  mem_erase.2 ⟨hne, mem_erase.2 ⟨hJ, mem_powerset.2 hJI⟩⟩

omit [Fintype α] in
theorem fixedPart_sup_le {S : Finset α} {e : α} {𝒥 : Finset (Finset α)} {I : Finset α}
    (h𝒥 : 𝒥 ⊆ (S.erase e).powerset.erase ∅)
    (hI : I ∈ 𝒥) (hmin : ∀ J ∈ 𝒥, ¬ J ⊂ I) (Wt : Submodule F ((α → V) → F))
    (Wl Wr H : Finset α → Submodule F ((α → V) → F)) :
    fixedPart S e 𝒥 Wt Wl Wr ⊔ ⨆ J ∈ 𝒥, forms J * H J ≤
      lowerPart S I Wl ⊔ crossPart S e 𝒥 I Wl Wr H ⊔ upperPart I Wt Wr ⊔ forms I * H I := by
  classical
  refine sup_le (sup_le ?_ (iSup₂_le fun J hJ => ?_)) (iSup₂_le fun J hJ => ?_)
  · exact le_sup_left.trans (le_sup_right.trans le_sup_left)
  · have hJP := (mem_sdiff.1 hJ).1
    have hJ𝒥 := (mem_sdiff.1 hJ).2
    by_cases hJI : J ⊆ I
    · have hJ' : J ∈ (I.powerset.erase ∅).erase I :=
        mem_proper_powerset hJI (mem_erase.1 hJP).1 fun h => hJ𝒥 (h ▸ hI)
      refine sup_le ?_ ?_
      · exact (le_biSup (fun J => Wl J * forms (S \ J)) (mem_coe.2 hJ')).trans
          (le_sup_left.trans (le_sup_left.trans le_sup_left))
      · exact ((le_biSup (fun J => forms J * Wr J) (mem_coe.2 hJ')).trans le_sup_right).trans
          (le_sup_right.trans le_sup_left)
    · have hJ' : J ∈ ((S.erase e).powerset.erase ∅).filter (fun J => ¬ J ⊆ I) :=
        mem_filter.2 ⟨hJP, hJI⟩
      have h := le_biSup (fun J => if J ∈ 𝒥 then forms J * H J else
        Wl J * forms (S \ J) ⊔ forms J * Wr J) (mem_coe.2 hJ')
      simp only [hJ𝒥, ↓reduceIte] at h
      exact h.trans (le_sup_right.trans (le_sup_left.trans le_sup_left))
  · by_cases hJI : J = I
    · subst hJI
      exact le_sup_right
    · have hJI' : ¬ J ⊆ I := fun h => hmin J hJ (Finset.ssubset_iff_subset_ne.2 ⟨h, hJI⟩)
      have hJ' : J ∈ ((S.erase e).powerset.erase ∅).filter (fun J => ¬ J ⊆ I) :=
        mem_filter.2 ⟨h𝒥 hJ, hJI'⟩
      have h := le_biSup (fun J => if J ∈ 𝒥 then forms J * H J else
        Wl J * forms (S \ J) ⊔ forms J * Wr J) (mem_coe.2 hJ')
      simp only [hJ, ↓reduceIte] at h
      exact h.trans (le_sup_right.trans (le_sup_left.trans le_sup_left))

variable [Fintype V]

omit [Fintype V] in
theorem contract_lowerPart_eq_zero {S I : Finset α} (hIS : I ⊆ S)
    {Wl : Finset α → Submodule F ((α → V) → F)} (hWl : ∀ J, Wl J ≤ forms J) {s : α → V}
    (h1 : ∀ J ∈ I.powerset.erase ∅, ∀ g ∈ Wl J * forms (I \ J), g s = 0)
    {x : (α → V) → F} (hx : x ∈ lowerPart S I Wl) : contract I s x = 0 := by
  classical
  obtain ⟨μ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ x).1 hx
  rw [map_sum]
  refine sum_eq_zero fun J hJ => ?_
  have hJ1 : J ∈ I.powerset.erase ∅ := (mem_erase.1 hJ).2
  have hJI : J ⊆ I := mem_powerset.1 (mem_erase.1 hJ1).2
  refine Submodule.mul_induction_on (μ J).2 (fun p hp y hy => ?_)
    (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
  funext u
  rw [contract_apply, Pi.mul_apply, Pi.zero_apply,
    forms_apply_eq (hWl J hp) (u' := s) fun i hi => Finset.piecewise_eq_of_mem _ _ _ (hJI hi)]
  by_cases hps : p s = 0
  · rw [hps, zero_mul]
  · have hz := contract_compl_mem_forms (I := I \ J) u hy (sdiff_subset_sdiff hIS le_rfl)
    have h2 := h1 J hJ1 _ (Submodule.mul_mem_mul hp hz)
    rw [Pi.mul_apply] at h2
    have h3 := (mul_eq_zero.1 h2).resolve_left hps
    have h4 : y (I.piecewise s u) = y ((I \ J).piecewise s u) := by
      refine forms_apply_eq hy fun i hi => ?_
      by_cases hiI : i ∈ I
      · rw [Finset.piecewise_eq_of_mem _ _ _ hiI, Finset.piecewise_eq_of_mem _ _ _
          (mem_sdiff.2 ⟨hiI, (mem_sdiff.1 hi).2⟩)]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hiI, Finset.piecewise_eq_of_notMem _ _ _
          fun h => hiI (mem_sdiff.1 h).1]
    rw [h4, h3, mul_zero]

theorem isDegenerate_contract_of_mem_mul {S I J : Finset α} {e : α} (he : e ∈ S)
    (hI : I ⊆ S.erase e) (hJ : J ∈ (S.erase e).powerset.erase ∅) (hJI : ¬ J ⊆ I)
    {P Q : Submodule F ((α → V) → F)} (hP : P ≤ forms J) (hQ : Q ≤ forms (S \ J)) {k : ℕ}
    (hk : finrank F P ≤ k ∨ finrank F Q ≤ k) (s : α → V) {z : (α → V) → F}
    (hz : z ∈ P * Q) : IsDegenerate (S \ I) e k (contract I s z) := by
  have hzm : contract I s z ∈
      P.map (contract I s).toLinearMap * Q.map (contract I s).toLinearMap := by
    rw [← Submodule.map_mul]
    exact Submodule.mem_map_of_mem hz
  have hJS : J ⊆ S.erase e := mem_powerset.1 (mem_erase.1 hJ).2
  have hJ'sub : J \ I ⊆ S \ I := fun i hi =>
    mem_sdiff.2 ⟨mem_of_mem_erase (hJS (mem_sdiff.1 hi).1), (mem_sdiff.1 hi).2⟩
  have hJ'ne : (J \ I).Nonempty := by
    obtain ⟨i, hiJ, hiI⟩ := not_subset.1 hJI
    exact ⟨i, mem_sdiff.2 ⟨hiJ, hiI⟩⟩
  have heI : e ∉ I := fun h => (mem_erase.1 (hI h)).1 rfl
  have hJ'S : J \ I ≠ S \ I := by
    intro h
    have he' : e ∈ S \ I := mem_sdiff.2 ⟨he, heI⟩
    rw [← h] at he'
    exact (mem_erase.1 (hJS (mem_sdiff.1 he').1)).1 rfl
  have hset : (S \ J) \ I = (S \ I) \ (J \ I) := by
    ext i
    simp only [mem_sdiff]
    tauto
  refine isDegenerate_of_mem_mul hJ'sub hJ'ne hJ'S (map_contract_le s hP) ?_ ?_ hzm
  · have h := map_contract_le (J := I) s hQ
    rwa [hset] at h
  · rcases hk with hk | hk
    · exact Or.inl ((Submodule.finrank_map_le _ _).trans hk)
    · exact Or.inr ((Submodule.finrank_map_le _ _).trans hk)

theorem isDegenerate_contract_crossPart {S I : Finset α} {e : α} {𝒥 : Finset (Finset α)}
    (he : e ∈ S) (hI : I ⊆ S.erase e) {Wl Wr H : Finset α → Submodule F ((α → V) → F)}
    {k : ℕ} (hWl : ∀ J, Wl J ≤ forms J ∧ finrank F (Wl J) ≤ k)
    (hWr : ∀ J, Wr J ≤ forms (S \ J) ∧ finrank F (Wr J) ≤ k)
    (hH : ∀ J, H J ≤ forms (S \ J) ∧ finrank F (H J) ≤ k) (s : α → V)
    {x : (α → V) → F} (hx : x ∈ crossPart S e 𝒥 I Wl Wr H) :
    IsDegenerate (S \ I) e (2 ^ S.card * (2 * k)) (contract I s x) := by
  classical
  have h := isDegenerate_of_mem_iSup_map _ _ (contract I s).toLinearMap (S := S \ I) (e := e)
    (k := 2 * k)
    (fun J hJ y hy => ?_) hx
  · refine h.mono (Nat.mul_le_mul_right _ ?_)
    calc _ ≤ ((S.erase e).powerset.erase ∅).card := card_filter_le _ _
      _ ≤ (S.erase e).powerset.card := card_erase_le
      _ = 2 ^ (S.erase e).card := card_powerset _
      _ ≤ 2 ^ S.card := Nat.pow_le_pow_right (by norm_num) (card_erase_le)
  · have hJP := (mem_filter.1 hJ).1
    have hJI := (mem_filter.1 hJ).2
    rw [AlgHom.toLinearMap_apply]
    by_cases h𝒥 : J ∈ 𝒥
    · simp only [h𝒥, ↓reduceIte] at hy
      exact (isDegenerate_contract_of_mem_mul he hI hJP hJI le_rfl (hH J).1
        (Or.inr (hH J).2) s hy).mono (by omega)
    · simp only [h𝒥, ↓reduceIte] at hy
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
      rw [map_add]
      exact (isDegenerate_contract_of_mem_mul he hI hJP hJI (hWl J).1 le_rfl
        (Or.inl (hWl J).2) s ha).add (isDegenerate_contract_of_mem_mul he hI hJP hJI le_rfl
        (hWr J).1 (Or.inr (hWr J).2) s hb) |>.mono (by omega)

omit [Fintype α] [Fintype V] in
theorem contract_mem_of_mem_mul_forms {S I : Finset α} {H : Submodule F ((α → V) → F)}
    (hH : H ≤ forms (S \ I)) (s : α → V) {x : (α → V) → F} (hx : x ∈ forms I * H) :
    contract I s x ∈ H := by
  have hm : contract I s x ∈
      (forms I).map (contract I s).toLinearMap * H.map (contract I s).toLinearMap := by
    rw [← Submodule.map_mul]
    exact Submodule.mem_map_of_mem hx
  rw [map_contract_eq_self s hH disjoint_sdiff] at hm
  have h1 := mul_le_mul' (map_contract_le_one (J := I) s (le_refl (forms (F := F) I))
    subset_rfl) (le_refl H) hm
  rwa [one_mul] at h1

omit [Fintype α] [Fintype V] in
theorem contract_upperPart_mem {I : Finset α} {Wt : Submodule F ((α → V) → F)}
    {Wr : Finset α → Submodule F ((α → V) → F)}
    (s : α → V) {x : (α → V) → F} (hx : x ∈ upperPart I Wt Wr) :
    contract I s x ∈ Wt.map (contract I s).toLinearMap ⊔
      ⨆ J ∈ (I.powerset.erase ∅).erase I, (Wr J).map (contract I s).toLinearMap := by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine Submodule.add_mem_sup (Submodule.mem_map_of_mem ha) ?_
  obtain ⟨μ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ b).1 hb
  rw [map_sum]
  refine sum_mem fun J hJ => mem_biSup_of_mem hJ ?_
  have hJI : J ⊆ I := mem_powerset.1 (mem_erase.1 (mem_erase.1 hJ).2).2
  have hm : contract I s (μ J : (α → V) → F) ∈
      (forms J).map (contract I s).toLinearMap * (Wr J).map (contract I s).toLinearMap := by
    rw [← Submodule.map_mul]
    exact Submodule.mem_map_of_mem (μ J).2
  have h1 := mul_le_mul' (map_contract_le_one (J := I) s (le_refl (forms (F := F) J))
    hJI) (le_refl _) hm
  rwa [one_mul] at h1

end B0075
