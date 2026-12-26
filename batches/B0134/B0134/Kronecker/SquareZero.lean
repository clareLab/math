module

public import B0134.Kronecker.CyclicOperator

@[expose] public section

namespace B0134

open Module B0038

universe u

noncomputable section

variable {K : Type u} [Field K] {E : Type*} [AddCommGroup E] [Module K E]

def toeplitzMap (y z : Module.End K E) : E × E × E →ₗ[K] E × E :=
  (y ∘ₗ LinearMap.fst K E (E × E) + z ∘ₗ (LinearMap.fst K E E ∘ₗ LinearMap.snd K E (E × E))).prod
    (y ∘ₗ (LinearMap.fst K E E ∘ₗ LinearMap.snd K E (E × E)) +
      z ∘ₗ (LinearMap.snd K E E ∘ₗ LinearMap.snd K E (E × E)))

theorem toeplitzMap_apply (y z : Module.End K E) (c₀ c₁ c₂ : E) :
    toeplitzMap y z (c₀, c₁, c₂) = (y c₀ + z c₁, y c₁ + z c₂) := rfl

theorem left_mul_monomial (a y z : Module.End K E) (i j k : ℕ) :
    a * (a ^ i * y ^ j * z ^ k) = a ^ (i + 1) * y ^ j * z ^ k := by
  rw [← mul_assoc, ← mul_assoc, ← pow_succ']

theorem middle_mul_monomial {a y : Module.End K E} (z : Module.End K E) (hay : Commute a y)
    (i j k : ℕ) : y * (a ^ i * y ^ j * z ^ k) = a ^ i * y ^ (j + 1) * z ^ k := by
  rw [← mul_assoc, ← mul_assoc, ← (hay.pow_left i).eq, mul_assoc (a ^ i) y, ← pow_succ']

theorem right_mul_monomial {a y z : Module.End K E} (haz : Commute a z) (hyz : Commute y z)
    (i j k : ℕ) : z * (a ^ i * y ^ j * z ^ k) = a ^ i * y ^ j * z ^ (k + 1) := by
  rw [← mul_assoc, ← mul_assoc, ← (haz.pow_left i).eq, mul_assoc (a ^ i) z,
    ← (hyz.pow_left j).eq, ← mul_assoc, mul_assoc (a ^ i * y ^ j) z, ← pow_succ']

theorem monomial_eq_mul_rev {a y z : Module.End K E} (hay : Commute a y) (haz : Commute a z)
    (hyz : Commute y z) (i j k : ℕ) : a ^ i * y ^ j * z ^ k = z ^ k * (y ^ j * a ^ i) := by
  rw [(hay.pow_pow i j).eq]
  exact ((hyz.pow_pow j k).mul_left (haz.pow_pow i k)).eq

variable [FiniteDimensional K E]

theorem finrank_le_of_cyclic {a y z : Module.End K E} (hay : Commute a y) (haz : Commute a z)
    (hyz : Commute y z) {v : E}
    (hv : Submodule.span K
      (Set.range fun e : ℕ × ℕ × ℕ => (a ^ e.1 * y ^ e.2.1 * z ^ e.2.2) v) = ⊤) :
    finrank K E ≤ finrank K ↥(LinearMap.range y ⊔ LinearMap.range z) +
        finrank K ↥(LinearMap.ker y ⊓ LinearMap.ker z) +
        finrank K ↥(LinearMap.range (y * y) ⊔ LinearMap.range (y * z) ⊔
          LinearMap.range (z * z)) ∧
      rk (toeplitzMap y z) ≤ finrank K E +
        finrank K ↥(LinearMap.range (y * y) ⊔ LinearMap.range (y * z) ⊔
          LinearMap.range (z * z)) := by
  set B := LinearMap.range y ⊔ LinearMap.range z with hB
  set N := LinearMap.range (y * y) ⊔ LinearMap.range (y * z) ⊔ LinearMap.range (z * z) with hN
  have hN₁ : ∀ c, y (y c) ∈ N := fun c =>
    Submodule.mem_sup_left (Submodule.mem_sup_left (LinearMap.mem_range_self (y * y) c))
  have hN₂ : ∀ c, y (z c) ∈ N := fun c =>
    Submodule.mem_sup_left (Submodule.mem_sup_right (LinearMap.mem_range_self (y * z) c))
  have hN₃ : ∀ c, z (z c) ∈ N := fun c =>
    Submodule.mem_sup_right (LinearMap.mem_range_self (z * z) c)
  have hcy : ∀ c, a (y c) = y (a c) := fun c => LinearMap.congr_fun hay.eq c
  have hcz : ∀ c, a (z c) = z (a c) := fun c => LinearMap.congr_fun haz.eq c
  have hyz' : ∀ c, z (y c) = y (z c) := fun c => (LinearMap.congr_fun hyz.eq c).symm
  have hNa : N ≤ N.comap a := by
    refine sup_le (sup_le ?_ ?_) ?_ <;> rintro _ ⟨c, rfl⟩ <;> rw [Submodule.mem_comap]
    · show a (y (y c)) ∈ N
      rw [hcy, hcy]
      exact hN₁ _
    · show a (y (z c)) ∈ N
      rw [hcy, hcz]
      exact hN₂ _
    · show a (z (z c)) ∈ N
      rw [hcz, hcz]
      exact hN₃ _
  have hBa : B ≤ B.comap a := by
    refine sup_le ?_ ?_ <;> rintro _ ⟨c, rfl⟩ <;> rw [Submodule.mem_comap]
    · rw [hcy]
      exact Submodule.mem_sup_left (LinearMap.mem_range_self y _)
    · rw [hcz]
      exact Submodule.mem_sup_right (LinearMap.mem_range_self z _)
  have hyB : B ≤ N.comap y := by
    refine sup_le ?_ ?_ <;> rintro _ ⟨c, rfl⟩ <;> rw [Submodule.mem_comap]
    · exact hN₁ c
    · exact hN₂ c
  have hzB : B ≤ N.comap z := by
    refine sup_le ?_ ?_ <;> rintro _ ⟨c, rfl⟩ <;> rw [Submodule.mem_comap]
    · rw [hyz']
      exact hN₂ c
    · exact hN₃ c
  have hNB : N ≤ B := by
    refine sup_le (sup_le ?_ ?_) ?_ <;> rintro _ ⟨c, rfl⟩
    · exact Submodule.mem_sup_left (LinearMap.mem_range_self y _)
    · exact Submodule.mem_sup_left (LinearMap.mem_range_self y _)
    · exact Submodule.mem_sup_right (LinearMap.mem_range_self z _)
  let t := B.mapQ B a hBa
  have ht : ∀ c, t (B.mkQ c) = B.mkQ (a c) := fun c => rfl
  have htp : ∀ (i : ℕ) c, (t ^ i) (B.mkQ c) = B.mkQ ((a ^ i) c) := by
    intro i
    induction i with
    | zero => exact fun c => rfl
    | succ i ih =>
      intro c
      rw [pow_succ', mul_apply_eq_comp, ih, ht, ← mul_apply_eq_comp, ← pow_succ']
  have hcyc : IsCyclicVector t (B.mkQ v) := by
    refine eq_top_iff.2 fun p _ => ?_
    obtain ⟨c, rfl⟩ := B.mkQ_surjective p
    have hc : c ∈ Submodule.span K
        (Set.range fun e : ℕ × ℕ × ℕ => (a ^ e.1 * y ^ e.2.1 * z ^ e.2.2) v) := by
      rw [hv]
      exact Submodule.mem_top
    refine (Submodule.span_le.2 ?_ : _ ≤ (Submodule.span K
      (Set.range fun i : ℕ => (t ^ i) (B.mkQ v))).comap B.mkQ) hc
    rintro _ ⟨⟨i, j, k⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    dsimp only
    have h0 : ∀ w ∈ B, B.mkQ w = 0 := fun w hw => (Submodule.Quotient.mk_eq_zero B).2 hw
    rcases j with _ | j
    · rcases k with _ | k
      · rw [pow_zero, pow_zero, mul_one, mul_one, ← htp]
        exact Submodule.subset_span ⟨i, rfl⟩
      · rw [← right_mul_monomial haz hyz, mul_apply_eq_comp,
          h0 _ (Submodule.mem_sup_right (LinearMap.mem_range_self z _))]
        exact Submodule.zero_mem _
    · rw [← middle_mul_monomial z hay, mul_apply_eq_comp,
        h0 _ (Submodule.mem_sup_left (LinearMap.mem_range_self y _))]
      exact Submodule.zero_mem _
  let Y : E ⧸ B →ₗ[K] E ⧸ N := B.liftQ (N.mkQ ∘ₗ y) fun x hx => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact hyB hx
  let Z : E ⧸ B →ₗ[K] E ⧸ N := B.liftQ (N.mkQ ∘ₗ z) fun x hx => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact hzB hx
  let μ := Y.coprod Z
  have hμ : ∀ c d, μ (B.mkQ c, B.mkQ d) = N.mkQ (y c + z d) := by
    intro c d
    rw [map_add]
    rfl
  set W := LinearMap.ker μ with hW
  have hmemW : ∀ c d, (B.mkQ c, B.mkQ d) ∈ W ↔ y c + z d ∈ N := by
    intro c d
    rw [LinearMap.mem_ker, hμ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hWt : ∀ p q, (p, q) ∈ W → (t p, t q) ∈ W := by
    intro p q h
    obtain ⟨c, rfl⟩ := B.mkQ_surjective p
    obtain ⟨d, rfl⟩ := B.mkQ_surjective q
    rw [ht, ht, hmemW]
    rw [hmemW] at h
    have h' := hNa h
    rwa [Submodule.mem_comap, map_add, hcy, hcz] at h'
  have hdA := Submodule.finrank_quotient_add_finrank B
  have hsurj₂ : LinearMap.range (B.mkQ.prodMap B.mkQ) = ⊤ := by
    rw [LinearMap.range_prodMap, Submodule.range_mkQ, Submodule.prod_top]
  have hrange : LinearMap.range μ = B.map N.mkQ := by
    have e : μ ∘ₗ B.mkQ.prodMap B.mkQ = N.mkQ ∘ₗ y.coprod z := by
      refine LinearMap.ext fun x => ?_
      rw [LinearMap.comp_apply, LinearMap.prodMap_apply, hμ]
      rfl
    rw [← LinearMap.range_comp_of_range_eq_top μ hsurj₂, e, LinearMap.range_comp,
      LinearMap.range_coprod]
  have hdμ : finrank K (LinearMap.range μ) + finrank K N = finrank K B := by
    rw [hrange]
    exact finrank_map_add_finrank_of_le B N hNB
  have hdW := LinearMap.finrank_range_add_finrank_ker μ
  rw [Module.finrank_prod, ← hW] at hdW
  have hS : (W.comap (LinearMap.inl K _ _) ⊓ W.comap (LinearMap.inr K _ _)).comap B.mkQ =
      N.comap y ⊓ N.comap z := by
    ext c
    have h₁ := hmemW c 0
    have h₂ := hmemW 0 c
    simp only [map_zero, add_zero, zero_add] at h₁ h₂
    simp only [Submodule.mem_comap, Submodule.mem_inf, LinearMap.inl_apply, LinearMap.inr_apply]
    rw [h₁, h₂]
  have hdS := finrank_comap_eq_add B.mkQ B.mkQ_surjective
    (W.comap (LinearMap.inl K _ _) ⊓ W.comap (LinearMap.inr K _ _))
  rw [hS, Submodule.ker_mkQ] at hdS
  have hdS' : finrank K ↥(N.comap y ⊓ N.comap z) ≤
      finrank K ↥(LinearMap.ker y ⊓ LinearMap.ker z) + (finrank K N + finrank K N) := by
    have h₁ := finrank_le_finrank_inf_ker_add (y.prod z) (N.comap y ⊓ N.comap z) (N.prod N)
      (by
        rintro _ ⟨c, hc, rfl⟩
        exact Submodule.mem_prod.2 ⟨hc.1, hc.2⟩)
    rw [LinearMap.ker_prod, finrank_prod_eq] at h₁
    exact h₁.trans (Nat.add_le_add_right (Submodule.finrank_mono inf_le_right) _)
  have h114 := hcyc.finrank_le W hWt
  refine ⟨by omega, ?_⟩
  let π₀₁ : (E ⧸ B) × (E ⧸ B) × (E ⧸ B) →ₗ[K] (E ⧸ B) × (E ⧸ B) :=
    (LinearMap.fst K (E ⧸ B) ((E ⧸ B) × (E ⧸ B))).prod
      (LinearMap.fst K (E ⧸ B) (E ⧸ B) ∘ₗ LinearMap.snd K (E ⧸ B) ((E ⧸ B) × (E ⧸ B)))
  let π₁₂ := LinearMap.snd K (E ⧸ B) ((E ⧸ B) × (E ⧸ B))
  let Φ := (μ ∘ₗ π₀₁).prod (μ ∘ₗ π₁₂)
  have hker : LinearMap.ker Φ = W.comap π₀₁ ⊓ W.comap π₁₂ := by
    rw [LinearMap.ker_prod, LinearMap.ker_comp, LinearMap.ker_comp]
  have h115 := hcyc.finrank_le_finrank_inf W hWt
  rw [← hker] at h115
  have hdΦ := LinearMap.finrank_range_add_finrank_ker Φ
  rw [Module.finrank_prod, Module.finrank_prod] at hdΦ
  have hsurj₃ : LinearMap.range (B.mkQ.prodMap (B.mkQ.prodMap B.mkQ)) = ⊤ := by
    rw [LinearMap.range_prodMap, hsurj₂, Submodule.range_mkQ, Submodule.prod_top]
  have e : N.mkQ.prodMap N.mkQ ∘ₗ toeplitzMap y z =
      Φ ∘ₗ B.mkQ.prodMap (B.mkQ.prodMap B.mkQ) := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨c₀, c₁, c₂⟩ := x
    show (N.mkQ (y c₀ + z c₁), N.mkQ (y c₁ + z c₂)) =
      (μ (B.mkQ c₀, B.mkQ c₁), μ (B.mkQ c₁, B.mkQ c₂))
    rw [hμ, hμ]
  have hR : LinearMap.range (N.mkQ.prodMap N.mkQ ∘ₗ toeplitzMap y z) = LinearMap.range Φ := by
    rw [e, LinearMap.range_comp_of_range_eq_top Φ hsurj₃]
  have hd₁ := finrank_map_add_finrank_inf_ker (N.mkQ.prodMap N.mkQ)
    (LinearMap.range (toeplitzMap y z))
  rw [← LinearMap.range_comp, hR, LinearMap.ker_prodMap, Submodule.ker_mkQ] at hd₁
  have hd₂ := Submodule.finrank_mono (inf_le_right :
    LinearMap.range (toeplitzMap y z) ⊓ N.prod N ≤ N.prod N)
  rw [finrank_prod_eq] at hd₂
  unfold rk
  omega

omit [FiniteDimensional K E] in
theorem dualMap_commute {f g : Module.End K E} (h : Commute f g) :
    Commute f.dualMap g.dualMap := by
  show f.dualMap ∘ₗ g.dualMap = g.dualMap ∘ₗ f.dualMap
  rw [LinearMap.dualMap_comp_dualMap, LinearMap.dualMap_comp_dualMap]
  exact congrArg LinearMap.dualMap h.eq.symm

omit [FiniteDimensional K E] in
theorem dualMap_mul_eq_zero {f g : Module.End K E} (h : f * g = 0) :
    g.dualMap * f.dualMap = 0 := by
  refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
  show φ ((f * g) x) = 0
  rw [h, LinearMap.zero_apply, map_zero]

theorem finrank_add_finrank_le_of_cocyclic {a y z : Module.End K E} (hay : Commute a y)
    (haz : Commute a z) (hyz : Commute y z) (hyy : y * y = 0) (hyz₀ : y * z = 0)
    (hzz : z * z = 0) (l : Module.Dual K E)
    (hl : ∀ c, (∀ e : ℕ × ℕ × ℕ, l ((a ^ e.1 * y ^ e.2.1 * z ^ e.2.2) c) = 0) → c = 0) :
    finrank K ↥(LinearMap.range y ⊔ LinearMap.range z) +
      finrank K ↥(LinearMap.ker y ⊓ LinearMap.ker z) ≤ finrank K E := by
  have hval : ∀ (e : ℕ × ℕ × ℕ) (c : E),
      ((a.dualMap ^ e.1 * y.dualMap ^ e.2.1 * z.dualMap ^ e.2.2) l) c =
        l ((a ^ e.1 * y ^ e.2.1 * z ^ e.2.2) c) := by
    rintro ⟨i, j, k⟩ c
    rw [monomial_eq_mul_rev hay haz hyz]
    show ((a.dualMap ^ i) ((y.dualMap ^ j) ((z.dualMap ^ k) l))) c =
      l ((z ^ k) ((y ^ j) ((a ^ i) c)))
    rw [dualMap_pow_apply, dualMap_pow_apply, dualMap_pow_apply]
  have hspan : Submodule.span K (Set.range fun e : ℕ × ℕ × ℕ =>
      (a.dualMap ^ e.1 * y.dualMap ^ e.2.1 * z.dualMap ^ e.2.2) l) = ⊤ := by
    set S := Submodule.span K (Set.range fun e : ℕ × ℕ × ℕ =>
      (a.dualMap ^ e.1 * y.dualMap ^ e.2.1 * z.dualMap ^ e.2.2) l)
    have h₁ : S.dualCoannihilator = ⊥ := by
      refine eq_bot_iff.2 fun c hc => ?_
      rw [Submodule.mem_dualCoannihilator] at hc
      rw [Submodule.mem_bot]
      refine hl c fun e => ?_
      rw [← hval]
      exact hc _ (Submodule.subset_span ⟨e, rfl⟩)
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S), h₁,
      Submodule.dualAnnihilator_bot]
  have h := (finrank_le_of_cyclic (dualMap_commute hay) (dualMap_commute haz)
    (dualMap_commute hyz) hspan).1
  have hzy : z * y = 0 := by rw [← hyz.eq, hyz₀]
  rw [dualMap_mul_eq_zero hyy, dualMap_mul_eq_zero hzy, dualMap_mul_eq_zero hzz,
    LinearMap.range_zero, bot_sup_eq, bot_sup_eq, finrank_bot, add_zero,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    ← Subspace.dualAnnihilator_inf_eq, ← Submodule.dualAnnihilator_sup_eq,
    Subspace.dual_finrank_eq] at h
  have h₁ := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (LinearMap.ker y ⊓ LinearMap.ker z)
  have h₂ := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (LinearMap.range y ⊔ LinearMap.range z)
  omega

end

end B0134
