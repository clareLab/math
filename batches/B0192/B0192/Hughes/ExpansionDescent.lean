module

public import B0192.Hughes.Expansion

@[expose] public section

namespace B0192

noncomputable section

section Reflect

variable {U U' : Type*} [Group U] [Group U']

theorem RationalTerm.hasPrimitiveWord_of_mapUnits (ψ : U →* U') (hψ : Function.Injective ψ)
    {t : RationalTerm U} (h : (t.mapUnits ψ).HasPrimitiveWord) : t.HasPrimitiveWord := by
  obtain ⟨m', hm', h1⟩ := h
  rw [RationalTerm.toMultiset_mapUnits] at hm'
  obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.1 hm'
  refine ⟨m, hm, hψ ?_⟩
  rw [← RationalMonomial.lastUnit_mapUnits, h1, map_one]

mutual

theorem RationalTerm.isNormal_of_mapUnits (ψ : U →* U') (hψ : Function.Injective ψ) :
    ∀ {t : RationalTerm U}, (t.mapUnits ψ).IsNormal → t.IsNormal
  | .mono m, h => RationalMonomial.isNormal_of_mapUnits ψ hψ (m := m) h
  | .add m t, h => ⟨RationalMonomial.isNormal_of_mapUnits ψ hψ (m := m) h.1,
      RationalTerm.isNormal_of_mapUnits ψ hψ (t := t) h.2⟩

theorem RationalMonomial.isNormal_of_mapUnits (ψ : U →* U') (hψ : Function.Injective ψ) :
    ∀ {m : RationalMonomial U}, (m.mapUnits ψ).IsNormal → m.IsNormal
  | .unit _, _ => trivial
  | .atom f m, ⟨h1, h2, h3⟩ => ⟨RationalTerm.isNormal_of_mapUnits ψ hψ (t := f) h1,
      RationalTerm.hasPrimitiveWord_of_mapUnits ψ hψ h2,
      RationalMonomial.isNormal_of_mapUnits ψ hψ (m := m) h3⟩

end

theorem RationalTerm.isPrimitive_of_mapUnits (ψ : U →* U') (hψ : Function.Injective ψ)
    {t : RationalTerm U} (h : (t.mapUnits ψ).IsPrimitive) : t.IsPrimitive :=
  ⟨isNormal_of_mapUnits ψ hψ h.1, hasPrimitiveWord_of_mapUnits ψ hψ h.2⟩

end Reflect

variable {U G : Type*} [Group U] [Group G] (deg : U →* G)

section Minimality

variable {M₀ : Subgroup G} (β : M₀ →* Multiplicative ℤ) {t : U} (hs : deg t ∈ M₀)
  (hβ : β ⟨deg t, hs⟩ = Multiplicative.ofAdd 1) {E : Type*} [DivisionRing E]
  (ψ : (kernelSubgroup β).comap deg →* Eˣ) (ν : (kernelSubgroup β).comap deg)

theorem eq_zero_of_coeffTree_eq {P : RationalTerm (M₀.comap deg)} (hP : P.IsPrimitive)
    {S : RationalLaurentSeries ((kernelSubgroup β).comap deg)}
    (hS : (P.mapUnits (semidirectEmbedding deg β hs hβ)).expansion ψ
      (unitConj deg (mem_kernelSubgroup_iff_conj β hs)) ν = some S) {n : ℤ}
    (hn : coeffTree (S.coeff n) = (P.mapUnits (semidirectEmbedding deg β hs hβ)).tree) :
    n = 0 ∧ ∀ u ∈ P.unitSet, deg (u : U) ∈ kernelSubgroup β := by
  obtain ⟨-, hb⟩ := RationalTerm.expansionBounded
    (unitConj deg (mem_kernelSubgroup_iff_conj β hs)) ψ ν _ S hS n
  obtain ⟨-, c, -, hc⟩ := hb hn
  obtain ⟨H, hH⟩ : ∃ H : Subgroup (KernelProduct deg β hs),
      H = (SemidirectProduct.inl : _ →* KernelProduct deg β hs).range := ⟨_, rfl⟩
  have hq : (liftTerm (unitConj deg (mem_kernelSubgroup_iff_conj β hs)) c).unitSet ⊆ H := by
    rw [hH, liftTerm, RationalTerm.unitSet_mapUnits]
    rintro _ ⟨w, -, rfl⟩
    exact ⟨w, rfl⟩
  obtain ⟨hx, hsub⟩ := RationalTerm.isPrimitive_unitSet_subset
    (RationalTerm.isPrimitive_mapUnits (semidirectEmbedding deg β hs hβ) hP) hq hc
  have hright : ∀ y ∈ H, y.right = 1 := by
    rw [hH]
    rintro _ ⟨w, rfl⟩
    exact SemidirectProduct.right_inl w
  refine ⟨?_, fun u hu => ?_⟩
  · have h4 := hright _ hx
    rw [shiftUnit, SemidirectProduct.right_inr] at h4
    exact ofAdd_eq_one.1 h4
  · rw [RationalTerm.unitSet_mapUnits] at hsub
    have h4 := hright _ (hsub ⟨u, hu, rfl⟩)
    rw [semidirectEmbedding_right] at h4
    exact mem_kernelSubgroup.2 ⟨_, h4⟩

end Minimality

variable {D : Type*} [DivisionRing D] (φ : U →* Dˣ)

theorem value_mapUnits_subtype {N : Subgroup G} (a : RationalTerm (N.comap deg)) :
    (a.mapUnits (N.comap deg).subtype).value φ =
      (a.value (unitClosureHom deg φ N)).map (unitClosure deg φ N).subtype := by
  rw [RationalTerm.value_mapUnits, show φ.comp (N.comap deg).subtype =
    (Units.map (unitClosure deg φ N).subtype.toMonoidHom).comp (unitClosureHom deg φ N) from
      MonoidHom.ext fun _ => Units.ext rfl]
  exact RationalTerm.value_map_ringHom _ _ (fun _ _ h => Subtype.ext h) a

theorem value_subfield_eq {N : Subgroup G} (a : RationalTerm (N.comap deg))
    {y : unitClosure deg φ N}
    (h : (a.mapUnits (N.comap deg).subtype).value φ = some (y : D)) :
    a.value (unitClosureHom deg φ N) = some y := by
  rw [value_mapUnits_subtype] at h
  cases ha : a.value (unitClosureHom deg φ N) with
  | none =>
    rw [ha] at h
    simp at h
  | some z =>
    rw [ha] at h
    exact congrArg some (Subtype.ext (Option.some.inj h))

theorem exists_eq_some_of_optionSeriesValue {V E : Type*} [Group V] [DivisionRing E]
    {σ : RingAut E} {ψ : V →* Eˣ} {o : Option (RationalLaurentSeries V)}
    {X : SkewLaurentSeries E σ} (h : optionSeriesValue σ ψ o = some X) :
    ∃ S, o = some S ∧ seriesValue σ ψ S = some X := by
  cases o with
  | none => exact absurd h (Option.some_ne_none X).symm
  | some S => exact ⟨S, rfl, h⟩

variable {ε : U} (hε : deg ε = 1) (hφε : (φ ε : D) = -1)

include hε hφε in
theorem exists_relation_of_expansion (hdeg : Function.Surjective deg) {M P : Subgroup G}
    {I : Finset ℕ} {q : ℕ → RationalTerm U} {g : ℕ → U}
    (hR : IsLinearRelation deg φ M I q g) {i₀ : ℕ} (hi₀ : i₀ ∈ I) (hg₀ : g i₀ = 1)
    {G₀ : Subgroup G} (hPM : P ≤ M) (hPG : P ≤ G₀) (α : G₀ →* Multiplicative ℤ)
    (hα : Function.Surjective α) (hαI : IsPowerIndependentAlong deg φ α)
    (hg : ∀ i ∈ I, deg (g i) ∈ G₀)
    (hp : ∀ i ∈ I, (q i).IsPrimitive ∧ (q i).unitSet ⊆ P.comap deg)
    (hM : ∃ h, ∃ hh : h ∈ P, α ⟨h, hPG hh⟩ ≠ 1) :
    ∃ (M' : Subgroup G) (I' : Finset ℕ) (q' : ℕ → RationalTerm U) (g' : ℕ → U),
      I' ⊆ I ∧ IsLinearRelation deg φ M' I' q' g' ∧ (∀ i ∈ I', (q' i).tree ≤ (q i).tree) ∧
        ((I' = I ∧ ∀ i ∈ I', (q' i).tree = (q i).tree) →
          ∀ i (hi : i ∈ I), α ⟨deg (g i), hg i hi⟩ = 1 ∧
            (q i).unitSet ⊆ (kernelSubgroup α).comap deg) := by
  classical
  obtain ⟨m, s, hsP, β, hm, hβ, hαβ⟩ := exists_divisor_hom hPG α hM
  obtain ⟨t, rfl⟩ := hdeg s
  obtain ⟨x, hx⟩ := hα (Multiplicative.ofAdd 1)
  obtain ⟨y, hy⟩ := hdeg (x : G)
  have hyG : deg y ∈ G₀ := hy ▸ x.2
  have hαy : α ⟨deg y, hyG⟩ = Multiplicative.ofAdd 1 := by
    have e : (⟨deg y, hyG⟩ : G₀) = x := Subtype.ext hy
    rw [e, hx]
  obtain ⟨j, hjC, hjs⟩ := exists_laurentExpansion deg φ (mem_kernelSubgroup_iff_conj β hsP)
    (kernelSubgroup_le β) hsP (exists_mul_zpow_mem_kernelSubgroup β hsP hβ)
    (hαI P hPG β m hm hαβ t hsP hβ)
  obtain ⟨jG, hjGC, hjGs⟩ := exists_laurentExpansion deg φ (mem_kernelSubgroup_iff_conj α hyG)
    (kernelSubgroup_le α) hyG (exists_mul_zpow_mem_kernelSubgroup α hyG hαy)
    (hαI.self y hyG hαy)
  have hqP : ∀ i ∈ I, (q i).unitSet ⊆ P.comap deg := fun i hi => (hp i hi).2
  have hPr : ∀ i ∈ I, ∃ Q : RationalTerm (P.comap deg),
      Q.mapUnits (P.comap deg).subtype = q i := fun i hi =>
    ⟨(q i).restrict _ (hp i hi).2, RationalTerm.mapUnits_restrict _ _ _⟩
  have : Nonempty (RationalTerm (P.comap deg)) := ⟨RationalTerm.ofUnit 1⟩
  choose! Q hQq using hPr
  have hY : ∀ i ∈ I, ∃ z : unitClosure deg φ P, (z : D) = termValue φ (q i) := fun i hi =>
    ⟨⟨_, value_mem_unitClosure deg φ (q i) (hqP i hi) (hR.value_eq i hi)⟩, rfl⟩
  choose! Y hY using hY
  have hQY : ∀ i ∈ I, (Q i).value (unitClosureHom deg φ P) = some (Y i) := fun i hi =>
    value_subfield_eq deg φ (Q i) (by rw [hQq i hi, hY i hi]; exact hR.value_eq i hi)
  have : Nonempty (RationalLaurentSeries ((kernelSubgroup β).comap deg)) :=
    ⟨RationalLaurentSeries.single (RationalTerm.ofUnit 1) 0⟩
  have hS : ∀ i ∈ I, ∃ S : RationalLaurentSeries ((kernelSubgroup β).comap deg),
      ((Q i).mapUnits (semidirectEmbedding deg β hsP hβ)).expansion
        (unitClosureHom deg φ (kernelSubgroup β))
        (unitConj deg (mem_kernelSubgroup_iff_conj β hsP))
        ⟨ε, mem_comap_of_eq_one deg hε _⟩ = some S ∧
      seriesValue (conjugationAut deg φ (mem_kernelSubgroup_iff_conj β hsP))
        (unitClosureHom deg φ (kernelSubgroup β)) S = some (j (Y i)) := fun i hi =>
    exists_eq_some_of_optionSeriesValue
      ((expansion_value_eq deg φ hε hφε β hsP hβ j hjC hjs (Q i)).trans
        (by rw [hQY i hi]; rfl))
  choose! S hS using hS
  have hgG : ∀ i ∈ I, ∃ z : G₀.comap deg, (z : U) = g i := fun i hi => ⟨⟨g i, hg i hi⟩, rfl⟩
  choose! gG hgG using hgG
  have hY0 : Y i₀ ≠ 0 := fun h => hR.termValue_ne i₀ hi₀ (by rw [← hY i₀ hi₀, h]; rfl)
  have hjY0 : j (Y i₀) ≠ 0 := fun h => hY0 (j.injective (h.trans (map_zero j).symm))
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, (j (Y i₀)).coeff n₁ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hjY0 (SkewLaurentSeries.ext fun n => by rw [hc n, SkewLaurentSeries.coeff_zero])
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = (m : ℤ) * n₁ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, ∀ i, a i = (α ⟨deg (gG i : U), (gG i).2⟩).toAdd :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ → ℤ, ∀ i, n i = (k - a i) / m := ⟨_, fun _ => rfl⟩
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hgG₀ : gG i₀ = 1 := Subtype.ext ((hgG i₀ hi₀).trans hg₀)
  have ha₀ : a i₀ = 0 := by
    have e : (⟨deg (gG i₀ : U), (gG i₀).2⟩ : G₀) = 1 := Subtype.ext (by simp [hgG₀])
    rw [ha, e, map_one, toAdd_one]
  have hn₀ : n i₀ = n₁ := by rw [hn, ha₀, sub_zero, hk, Int.mul_ediv_cancel_left _ hm0]
  set J₀ := I.filter (fun i => (m : ℤ) ∣ k - a i)
  set J := J₀.filter (fun i => (j (Y i)).coeff (n i) ≠ 0)
  have hdiv : ∀ i ∈ J₀, (m : ℤ) * n i + a i = k := fun i hi => by
    have h := Int.mul_ediv_cancel' (Finset.mem_filter.1 hi).2
    rw [hn]
    linarith
  have hc := coefficient_relation deg φ hε hφε β hsP hβ j hjC hjs α hyG hαy hPG hm hαβ jG hjGC
    hjGs I J₀ (Finset.filter_subset _ _) Y gG (by
      rw [← hR.sum_eq]
      exact Finset.sum_congr rfl fun i hi => by rw [hY i hi, hgG i hi]) k n
    (fun i hi => by rw [← ha]; exact hdiv i hi)
    (fun i hi hiJ n' h => hiJ (Finset.mem_filter.2 ⟨hi, ⟨n', by rw [← ha] at h; linarith⟩⟩))
  obtain ⟨g', hg'⟩ : ∃ g' : ℕ → U, ∀ i, g' i = t ^ n i * g i * y ^ (-k) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q' : ℕ → RationalTerm U, ∀ i, q' i = ((S i).coeff (n i)).elim (q i)
      (fun b => b.mapUnits ((kernelSubgroup β).comap deg).subtype) := ⟨_, fun _ => rfl⟩
  have hJI : ∀ i ∈ J, i ∈ I ∧ (m : ℤ) * n i + a i = k ∧ (j (Y i)).coeff (n i) ≠ 0 :=
    fun i hi => by
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      exact ⟨(Finset.mem_filter.1 hi1).1, hdiv i hi1, hi2⟩
  have hcoef : ∀ i ∈ J, ∃ b, (S i).coeff (n i) = some b ∧
      b.value (unitClosureHom deg φ (kernelSubgroup β)) = some ((j (Y i)).coeff (n i)) :=
    fun i hi => by
      have h := seriesValue_coeff _ _ (hS i (hJI i hi).1).2 (n i)
      cases hb : (S i).coeff (n i) with
      | none =>
        rw [hb] at h
        exact absurd (Option.some.inj h).symm (hJI i hi).2.2
      | some b =>
        rw [hb] at h
        exact ⟨b, rfl, h⟩
  have hq'v : ∀ i ∈ J, (q' i).value φ =
      some (((j (Y i)).coeff (n i) : unitClosure deg φ (kernelSubgroup β)) : D) := fun i hi => by
    obtain ⟨b, hb1, hb2⟩ := hcoef i hi
    rw [hq', hb1]
    show (b.mapUnits _).value _ = _
    rw [value_mapUnits_subtype, hb2]
    rfl
  have hq'u : ∀ i ∈ J, (q' i).unitSet ⊆ (kernelSubgroup β).comap deg := fun i hi => by
    obtain ⟨b, hb1, -⟩ := hcoef i hi
    rw [hq', hb1]
    show (b.mapUnits _).unitSet ⊆ _
    rw [RationalTerm.unitSet_mapUnits]
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  have hq't : ∀ i ∈ J, (q' i).tree = coeffTree ((S i).coeff (n i)) := fun i hi => by
    obtain ⟨b, hb1, -⟩ := hcoef i hi
    rw [hq', hb1]
    exact RationalTerm.tree_mapUnits _ b
  have hqt : ∀ i ∈ I, (q i).tree =
      ((Q i).mapUnits (semidirectEmbedding deg β hsP hβ)).tree := fun i hi => by
    rw [← hQq i hi, RationalTerm.tree_mapUnits, RationalTerm.tree_mapUnits]
  have hi₀J : i₀ ∈ J := Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hi₀, ⟨n₁, by
    rw [ha₀, sub_zero, hk]⟩⟩, by rw [hn₀]; exact hn₁⟩
  refine ⟨kernelSubgroup β, J, q', g', fun i hi => (hJI i hi).1,
    ⟨⟨i₀, hi₀J⟩, hq'u, fun i hi => by rw [hq'v i hi, termValue_eq φ (hq'v i hi)],
      fun i hi => by
        rw [termValue_eq φ (hq'v i hi)]
        exact fun h => (hJI i hi).2.2 (Subtype.ext h),
      fun i hi i' hi' h => ?_, ?_⟩, fun i hi => ?_, fun ⟨hJeq, heq⟩ i hi => ?_⟩
  · have hsM : deg t ∈ M := hPM hsP
    have h1 : deg (g i) * (deg (g i'))⁻¹ =
        deg t ^ (-n i) * (deg (g' i) * (deg (g' i'))⁻¹) * deg t ^ n i' := by
      rw [hg', hg']
      simp only [map_mul, map_zpow]
      group
    refine hR.mul_inv_mem i (hJI i hi).1 i' (hJI i' hi').1 ?_
    rw [h1]
    exact M.mul_mem (M.mul_mem (M.zpow_mem hsM _) (hPM (kernelSubgroup_le β h)))
      (M.zpow_mem hsM _)
  · calc ∑ i ∈ J, termValue φ (q' i) * (φ (g' i) : D)
        = ∑ i ∈ J, ((j (Y i)).coeff (n i) : D) * (φ (t ^ n i * gG i * y ^ (-k)) : D) :=
          Finset.sum_congr rfl fun i hi => by
            rw [termValue_eq φ (hq'v i hi), hg', hgG i (hJI i hi).1]
      _ = ∑ i ∈ J₀, ((j (Y i)).coeff (n i) : D) * (φ (t ^ n i * gG i * y ^ (-k)) : D) :=
          Finset.sum_subset (Finset.filter_subset _ _) fun i hi hiJ => by
            have h0 : (j (Y i)).coeff (n i) = 0 := by
              by_contra h
              exact hiJ (Finset.mem_filter.2 ⟨hi, h⟩)
            rw [h0, ZeroMemClass.coe_zero, zero_mul]
      _ = 0 := hc
  · rw [hq't i hi, hqt i (hJI i hi).1]
    exact (RationalTerm.expansionBounded _ _ _ _ _ (hS i (hJI i hi).1).1 (n i)).1
  · have hiJ : ∀ i ∈ I, i ∈ J := fun i hi => by
      rw [hJeq]
      exact hi
    have hmin : ∀ i ∈ I, n i = 0 ∧ ∀ u ∈ (Q i).unitSet, deg (u : U) ∈ kernelSubgroup β := by
      intro i hi
      have hT : coeffTree ((S i).coeff (n i)) =
          ((Q i).mapUnits (semidirectEmbedding deg β hsP hβ)).tree := by
        rw [← hq't i (hiJ i hi), heq i (hiJ i hi), hqt i hi]
      exact eq_zero_of_coeffTree_eq deg β hsP hβ _ _ (RationalTerm.isPrimitive_of_mapUnits _
        (Subgroup.subtype_injective _) (by rw [hQq i hi]; exact (hp i hi).1)) (hS i hi).1 hT
    have hk0 : k = 0 := by
      rw [hk, ← hn₀, (hmin i₀ hi₀).1, mul_zero]
    have hai : a i = 0 := by
      have h := hdiv i (Finset.mem_filter.1 (hiJ i hi)).1
      rw [(hmin i hi).1, hk0, mul_zero, zero_add] at h
      exact h
    refine ⟨?_, ?_⟩
    · have e : (⟨deg (g i), hg i hi⟩ : G₀) = ⟨deg (gG i : U), (gG i).2⟩ :=
        Subtype.ext (show deg (g i) = deg (gG i : U) by rw [hgG i hi])
      rw [e, ← ofAdd_toAdd (α _), ← ha, hai, ofAdd_zero]
    · rw [← hQq i hi, RationalTerm.unitSet_mapUnits]
      rintro _ ⟨w, hw, rfl⟩
      exact kernelSubgroup_le_kernelSubgroup β α hPG hαβ ((hmin i hi).2 w hw)

end

end B0192
