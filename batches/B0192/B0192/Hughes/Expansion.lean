module

public import B0192.Hughes.Relation

@[expose] public section

namespace B0192

noncomputable section

namespace SkewLaurentSeries

theorem coeff_mul_single {S : Type*} [Semiring S] {σ : RingAut S} (f : SkewLaurentSeries S σ)
    (e : S) (i d : ℤ) : (f * single e i).coeff d = f.coeff (d - i) * (σ ^ (d - i)) e := by
  obtain ⟨N, hN⟩ := exists_coeff_eq_zero_of_lt f
  have hs : ∀ j < i, (single e i : SkewLaurentSeries S σ).coeff j = 0 := fun j hj => by
    rw [coeff_single, ite_eq_right hj.ne]
  by_cases hd : d < N + i
  · rw [coeff_mul_eq_zero_of_lt f _ hN hs hd, hN (d - i) (by omega), zero_mul]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = N + i + k := ⟨(d - N - i).toNat, by omega⟩
  rw [coeff_mul_eq_sum_range f _ hN hs k, Finset.sum_eq_single k]
  · rw [Nat.sub_self, Nat.cast_zero, add_zero, coeff_single, ite_eq_left rfl,
      show N + i + (k : ℤ) - i = N + k by ring]
  · intro l hl hlk
    rw [coeff_single, ite_eq_right (by have := Finset.mem_range.1 hl; omega), map_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self k)) h

variable {E E' : Type*} [DivisionRing E] [DivisionRing E'] {σ : RingAut E} {τ : RingAut E'}
  (ε : E →+* E') {m : ℕ} (c : ℤ → E')

theorem transport_single (hm : 0 < m) (e : E) (n : ℤ) :
    transport (τ := τ) ε c hm (single e n : SkewLaurentSeries E σ) =
      single (ε e * c n) (m * n) := by
  refine ext fun k => ?_
  rw [coeff_transport, coeff_single]
  by_cases hd : (m : ℤ) ∣ k
  · obtain ⟨q, rfl⟩ := hd
    rw [transportCoeff_mul_left ε c hm, coeff_single]
    by_cases hq : q = n
    · rw [hq, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hq, ite_eq_right (fun h => hq (Int.eq_of_mul_eq_mul_left
        (by exact_mod_cast hm.ne') h)), map_zero, zero_mul]
  · rw [transportCoeff_of_not_dvd ε c _ hd, ite_eq_right (fun h => hd ⟨n, h⟩)]

end SkewLaurentSeries

section Series

variable {V : Type*} [Group V] {E : Type*} [DivisionRing E] (σ : RingAut E) (φ : V →* Eˣ)

theorem seriesValue_coeff {S : RationalLaurentSeries V} {X : SkewLaurentSeries E σ}
    (h : seriesValue σ φ S = some X) (n : ℤ) : coeffValue φ (S.coeff n) = some (X.coeff n) := by
  classical
  unfold seriesValue at h
  split_ifs at h with hS
  obtain rfl := Option.some.inj h
  exact (eq_some_getD_of_ne_none (hS n)).trans
    (congrArg some (SkewLaurentSeries.coeff_mk (σ := σ)
      (fun n => (coeffValue φ (S.coeff n)).getD 0) _ n).symm)

end Series

variable {U G : Type*} [Group U] [Group G] (deg : U →* G) {D : Type*} [DivisionRing D]
  (φ : U →* Dˣ)

theorem ringHom_of_zpow {L : Subgroup G} {E : Type*} [DivisionRing E] {σ : RingAut E}
    (j : unitClosure deg φ L →+* SkewLaurentSeries E σ) {t : U} (ht : deg t ∈ L)
    (hj : j ⟨φ t, unit_mem_unitClosure deg φ ht⟩ = SkewLaurentSeries.single 1 1)
    (n : ℤ) (hn : deg (t ^ n) ∈ L) :
    j ⟨φ (t ^ n), unit_mem_unitClosure deg φ hn⟩ = SkewLaurentSeries.single 1 n := by
  have hmem : ∀ z : Multiplicative ℤ, zpowOfHom φ t z ∈ unitClosure deg φ L := fun z => by
    rw [show z = Multiplicative.ofAdd z.toAdd from rfl, zpowOfHom_apply]
    refine unit_mem_unitClosure deg φ ?_
    rw [map_zpow]
    exact L.zpow_mem ht _
  let f : Multiplicative ℤ →* SkewLaurentSeries E σ :=
    j.toMonoidHom.comp ((zpowOfHom φ t).codRestrict (unitClosure deg φ L) hmem)
  have h1 : ∀ (z : ℤ) (hz : deg (t ^ z) ∈ L), f (Multiplicative.ofAdd z) =
      j ⟨φ (t ^ z), unit_mem_unitClosure deg φ hz⟩ := fun z _ =>
    congrArg j (Subtype.ext (zpowOfHom_apply φ t z))
  have hf : f = SkewLaurentSeries.zpowHom σ := MonoidHom.ext_mint (by
    rw [h1 1 (by rw [zpow_one]; exact ht), SkewLaurentSeries.zpowHom_apply]
    have e : (⟨φ (t ^ (1 : ℤ)), unit_mem_unitClosure deg φ (by rw [zpow_one]; exact ht)⟩ :
        unitClosure deg φ L) = ⟨φ t, unit_mem_unitClosure deg φ ht⟩ :=
      Subtype.ext (congrArg (fun x => (φ x : D)) (zpow_one t))
    rw [e, hj])
  rw [← h1 n hn, hf, SkewLaurentSeries.zpowHom_apply]

theorem laurentExpansion_unit {L L₁ : Subgroup G} {t : U}
    (hs : ∀ h, h ∈ L₁ ↔ deg t * h * (deg t)⁻¹ ∈ L₁) (hL₁ : L₁ ≤ L) (htL : deg t ∈ L)
    (j : unitClosure deg φ L →+*
      SkewLaurentSeries (unitClosure deg φ L₁) (conjugationAut deg φ hs))
    (hjC : ∀ e : unitClosure deg φ L₁,
      j ⟨e, unitClosure_mono deg φ hL₁ e.2⟩ = SkewLaurentSeries.C _ e)
    (hjs : j ⟨φ t, unit_mem_unitClosure deg φ htL⟩ = SkewLaurentSeries.single 1 1)
    {u : U} (n : ℤ) (hun : deg (u * t ^ (-n)) ∈ L₁) (hu : (φ u : D) ∈ unitClosure deg φ L) :
    j ⟨φ u, hu⟩ = SkewLaurentSeries.single ⟨φ (u * t ^ (-n)),
      unit_mem_unitClosure deg φ hun⟩ n := by
  have hn : deg (t ^ n) ∈ L := by
    rw [map_zpow]
    exact L.zpow_mem htL n
  have e : (⟨φ u, hu⟩ : unitClosure deg φ L) =
      ⟨((⟨_, unit_mem_unitClosure deg φ hun⟩ : unitClosure deg φ L₁) : D),
        unitClosure_mono deg φ hL₁ (unit_mem_unitClosure deg φ hun)⟩ *
        ⟨φ (t ^ n), unit_mem_unitClosure deg φ hn⟩ :=
    Subtype.ext (by
      show (φ u : D) = (φ (u * t ^ (-n)) : D) * (φ (t ^ n) : D)
      rw [← Units.val_mul, ← map_mul, zpow_neg, inv_mul_cancel_right])
  rw [e, map_mul, hjC ⟨_, unit_mem_unitClosure deg φ hun⟩, ringHom_of_zpow deg φ j htL hjs n hn,
    SkewLaurentSeries.C_apply, SkewLaurentSeries.single_mul_single, map_one, mul_one, zero_add]

variable {ε : U} (hε : deg ε = 1) (hφε : (φ ε : D) = -1)

include hε in
theorem mem_comap_of_eq_one (M : Subgroup G) : ε ∈ M.comap deg := by
  show deg ε ∈ M
  rw [hε]
  exact M.one_mem

include hφε in
theorem unitClosureHom_neg_one (M₁ : Subgroup G) (h : ε ∈ M₁.comap deg) :
    (unitClosureHom deg φ M₁ ⟨ε, h⟩ : unitClosure deg φ M₁) = -1 :=
  Subtype.ext (by
    show (φ ε : D) = -1
    exact hφε)

variable {M₀ : Subgroup G} (β : M₀ →* Multiplicative ℤ) {t : U} (hs : deg t ∈ M₀)
  (hβ : β ⟨deg t, hs⟩ = Multiplicative.ofAdd 1)
  (j : unitClosure deg φ M₀ →+* SkewLaurentSeries (unitClosure deg φ (kernelSubgroup β))
    (conjugationAut deg φ (mem_kernelSubgroup_iff_conj β hs)))
  (hjC : ∀ e : unitClosure deg φ (kernelSubgroup β),
    j ⟨e, unitClosure_mono deg φ (kernelSubgroup_le β) e.2⟩ = SkewLaurentSeries.C _ e)
  (hjs : j ⟨φ t, unit_mem_unitClosure deg φ hs⟩ = SkewLaurentSeries.single 1 1)

include hβ in
theorem mul_zpow_mem_kernel (u : M₀.comap deg) :
    deg ((u : U) * t ^ (-(β ⟨deg (u : U), u.2⟩).toAdd)) ∈ kernelSubgroup β := by
  rw [map_mul, map_zpow]
  exact mul_zpow_mem_kernelSubgroup deg β hs hβ _ _

include hjC hjs in
theorem laurentExpansion_unitClosureHom (u : M₀.comap deg) :
    j (unitClosureHom deg φ M₀ u) = SkewLaurentSeries.single
      ⟨φ ((u : U) * t ^ (-(β ⟨deg (u : U), u.2⟩).toAdd)),
        unit_mem_unitClosure deg φ (mul_zpow_mem_kernel deg β hs hβ u)⟩
      (β ⟨deg (u : U), u.2⟩).toAdd :=
  laurentExpansion_unit deg φ (mem_kernelSubgroup_iff_conj β hs) (kernelSubgroup_le β) hs j hjC
    hjs _ (mul_zpow_mem_kernel deg β hs hβ u) _

include hjC hjs in
theorem seriesUnitHom_comp_semidirectEmbedding :
    (seriesUnitHom (unitConj deg (mem_kernelSubgroup_iff_conj β hs))
      (conjugationAut deg φ (mem_kernelSubgroup_iff_conj β hs))
      (unitClosureHom deg φ (kernelSubgroup β))
      (unitClosureHom_conj deg φ (mem_kernelSubgroup_iff_conj β hs))).comp
        (semidirectEmbedding deg β hs hβ) =
      (Units.map j.toMonoidHom).comp (unitClosureHom deg φ M₀) :=
  MonoidHom.ext fun u => Units.ext (by
    show SkewLaurentSeries.single _ _ = j (unitClosureHom deg φ M₀ u)
    rw [laurentExpansion_unitClosureHom deg φ β hs hβ j hjC hjs u]
    rfl)

include hjC hjs hε hφε in
theorem expansion_value_eq (Q : RationalTerm (M₀.comap deg)) :
    optionSeriesValue (conjugationAut deg φ (mem_kernelSubgroup_iff_conj β hs))
        (unitClosureHom deg φ (kernelSubgroup β))
        ((Q.mapUnits (semidirectEmbedding deg β hs hβ)).expansion
          (unitClosureHom deg φ (kernelSubgroup β))
          (unitConj deg (mem_kernelSubgroup_iff_conj β hs))
          ⟨ε, mem_comap_of_eq_one deg hε _⟩) =
      (Q.value (unitClosureHom deg φ M₀)).map j := by
  rw [RationalTerm.expansion_value _ _ _ _
    (unitClosureHom_conj deg φ (mem_kernelSubgroup_iff_conj β hs))
    (unitClosureHom_neg_one deg φ hφε _ _), RationalTerm.value_mapUnits,
    seriesUnitHom_comp_semidirectEmbedding deg φ β hs hβ j hjC hjs,
    RationalTerm.value_map_ringHom j _ j.injective]

variable {G₀ : Subgroup G} (α : G₀ →* Multiplicative ℤ) {y : U} (hy : deg y ∈ G₀)
  (hαy : α ⟨deg y, hy⟩ = Multiplicative.ofAdd 1) (hM₀ : M₀ ≤ G₀) {m : ℕ} (hm : 0 < m)
  (hαβ : ∀ g (hg : g ∈ M₀), Multiplicative.toAdd (α ⟨g, hM₀ hg⟩) =
    m * Multiplicative.toAdd (β ⟨g, hg⟩))

include hαβ in
theorem kernelSubgroup_le_kernelSubgroup : kernelSubgroup β ≤ kernelSubgroup α := fun g hg => by
  obtain ⟨hg0, hg1⟩ := mem_kernelSubgroup.1 hg
  refine mem_kernelSubgroup.2 ⟨hM₀ hg0, ?_⟩
  have h := hαβ g hg0
  rw [hg1, toAdd_one, mul_zero] at h
  rw [← ofAdd_toAdd (α _), h, ofAdd_zero]

include hβ hαy hαβ in
theorem zpow_mul_zpow_mem_kernelSubgroup (n : ℤ) :
    deg (t ^ n * y ^ (-(m * n))) ∈ kernelSubgroup α := by
  rw [map_mul, map_zpow, map_zpow]
  refine mem_kernelSubgroup.2 ⟨G₀.mul_mem (G₀.zpow_mem (hM₀ hs) n) (G₀.zpow_mem hy _), ?_⟩
  have e : (⟨deg t ^ n * deg y ^ (-(m * n)),
      G₀.mul_mem (G₀.zpow_mem (hM₀ hs) n) (G₀.zpow_mem hy _)⟩ : G₀) =
      (⟨deg t, hM₀ hs⟩ : G₀) ^ n * (⟨deg y, hy⟩ : G₀) ^ (-(m * n)) := rfl
  have h1 : α ⟨deg t, hM₀ hs⟩ = Multiplicative.ofAdd (m : ℤ) := by
    rw [← ofAdd_toAdd (α _), hαβ _ hs, hβ, toAdd_ofAdd, mul_one]
  rw [e, map_mul, map_zpow, map_zpow, h1, hαy, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add,
    ← ofAdd_zero]
  exact congrArg Multiplicative.ofAdd (by rw [smul_eq_mul, smul_eq_mul]; ring)

def transportFactor (n : ℤ) : unitClosure deg φ (kernelSubgroup α) :=
  ⟨φ (t ^ n * y ^ (-(m * n))), unit_mem_unitClosure deg φ
    (zpow_mul_zpow_mem_kernelSubgroup deg β hs hβ α hy hαy hM₀ hαβ n)⟩

theorem transportFactor_zero : transportFactor deg φ β hs hβ α hy hαy hM₀ hαβ 0 = 1 :=
  Subtype.ext (by
    show (φ (t ^ (0 : ℤ) * y ^ (-((m : ℤ) * 0))) : D) = 1
    rw [mul_zero, neg_zero, zpow_zero, zpow_zero, mul_one, map_one, Units.val_one])

theorem unit_form {a a' b b' : U} (e : D) (ha : a = a') (hb : b = b') :
    (φ a : D) * (e * (φ b : D)) = (φ a' : D) * (e * (φ b' : D)) := by
  rw [ha, hb]

theorem transportFactor_cond (a b : ℤ) (e : unitClosure deg φ (kernelSubgroup β)) :
    Subfield.inclusion (unitClosure_mono deg φ
      (kernelSubgroup_le_kernelSubgroup β α hM₀ hαβ))
        ((conjugationAut deg φ (mem_kernelSubgroup_iff_conj β hs) ^ a) e) *
      transportFactor deg φ β hs hβ α hy hαy hM₀ hαβ (a + b) =
    transportFactor deg φ β hs hβ α hy hαy hM₀ hαβ a *
      (conjugationAut deg φ (mem_kernelSubgroup_iff_conj α hy) ^ ((m : ℤ) * a))
        (Subfield.inclusion (unitClosure_mono deg φ
          (kernelSubgroup_le_kernelSubgroup β α hM₀ hαβ)) e *
            transportFactor deg φ β hs hβ α hy hαy hM₀ hαβ b) := by
  refine Subtype.ext ?_
  have h1 := coe_conjugationAut_zpow deg φ (mem_kernelSubgroup_iff_conj β hs) a e
  have h2 := coe_conjugationAut_zpow deg φ (mem_kernelSubgroup_iff_conj α hy) ((m : ℤ) * a)
    (Subfield.inclusion (unitClosure_mono deg φ
      (kernelSubgroup_le_kernelSubgroup β α hM₀ hαβ)) e *
        transportFactor deg φ β hs hβ α hy hαy hM₀ hαβ b)
  change ((conjugationAut deg φ (mem_kernelSubgroup_iff_conj β hs) ^ a) e : D) *
      (φ (t ^ (a + b) * y ^ (-(m * (a + b)))) : D) =
    (φ (t ^ a * y ^ (-(m * a))) : D) *
      ((conjugationAut deg φ (mem_kernelSubgroup_iff_conj α hy) ^ ((m : ℤ) * a))
        (Subfield.inclusion (unitClosure_mono deg φ
          (kernelSubgroup_le_kernelSubgroup β α hM₀ hαβ)) e *
            transportFactor deg φ β hs hβ α hy hαy hM₀ hαβ b) : D)
  rw [h1, h2]
  change unitConjugation φ (t ^ a) (e : D) * (φ (t ^ (a + b) * y ^ (-(m * (a + b)))) : D) =
    (φ (t ^ a * y ^ (-(m * a))) : D) *
      unitConjugation φ (y ^ ((m : ℤ) * a)) ((e : D) * (φ (t ^ b * y ^ (-(m * b))) : D))
  rw [unitConjugation_apply, unitConjugation_apply, ← map_inv, ← map_inv]
  calc (φ (t ^ a) : D) * (e : D) * (φ (t ^ a)⁻¹ : D) *
        (φ (t ^ (a + b) * y ^ (-(m * (a + b)))) : D)
      = (φ (t ^ a) : D) * ((e : D) *
          (φ ((t ^ a)⁻¹ * (t ^ (a + b) * y ^ (-(m * (a + b))))) : D)) := by
        simp only [map_mul, Units.val_mul, mul_assoc]
    _ = (φ (t ^ a * y ^ (-(m * a)) * y ^ ((m : ℤ) * a)) : D) * ((e : D) *
          (φ (t ^ b * y ^ (-(m * b)) * (y ^ ((m : ℤ) * a))⁻¹) : D)) :=
        unit_form φ (e : D) (by group) (by group)
    _ = _ := by simp only [map_mul, Units.val_mul, mul_assoc]

variable (jG : unitClosure deg φ G₀ →+*
    SkewLaurentSeries (unitClosure deg φ (kernelSubgroup α))
      (conjugationAut deg φ (mem_kernelSubgroup_iff_conj α hy)))
  (hjGC : ∀ e : unitClosure deg φ (kernelSubgroup α),
    jG ⟨e, unitClosure_mono deg φ (kernelSubgroup_le α) e.2⟩ = SkewLaurentSeries.C _ e)
  (hjGs : jG ⟨φ y, unit_mem_unitClosure deg φ hy⟩ = SkewLaurentSeries.single 1 1)

def ambientTransport :
    SkewLaurentSeries (unitClosure deg φ (kernelSubgroup β))
        (conjugationAut deg φ (mem_kernelSubgroup_iff_conj β hs)) →+*
      SkewLaurentSeries (unitClosure deg φ (kernelSubgroup α))
        (conjugationAut deg φ (mem_kernelSubgroup_iff_conj α hy)) :=
  SkewLaurentSeries.transportHom
    (Subfield.inclusion (unitClosure_mono deg φ (kernelSubgroup_le_kernelSubgroup β α hM₀ hαβ)))
    (transportFactor deg φ β hs hβ α hy hαy hM₀ hαβ) hm
    (transportFactor_zero deg φ β hs hβ α hy hαy hM₀ hαβ)
    (transportFactor_cond deg φ β hs hβ α hy hαy hM₀ hαβ)

theorem ambientTransport_apply
    (f : SkewLaurentSeries (unitClosure deg φ (kernelSubgroup β))
      (conjugationAut deg φ (mem_kernelSubgroup_iff_conj β hs))) :
    ambientTransport deg φ β hs hβ α hy hαy hM₀ hm hαβ f =
      SkewLaurentSeries.transport (τ := conjugationAut deg φ (mem_kernelSubgroup_iff_conj α hy))
        (Subfield.inclusion (unitClosure_mono deg φ
          (kernelSubgroup_le_kernelSubgroup β α hM₀ hαβ)))
        (transportFactor deg φ β hs hβ α hy hαy hM₀ hαβ) hm f :=
  rfl

include hjC hjs hjGC hjGs in
theorem ambientTransport_unitClosureHom (u : M₀.comap deg) :
    ambientTransport deg φ β hs hβ α hy hαy hM₀ hm hαβ (j (unitClosureHom deg φ M₀ u)) =
      jG (Subfield.inclusion (unitClosure_mono deg φ hM₀) (unitClosureHom deg φ M₀ u)) := by
  have hg : deg (u : U) ∈ M₀ := u.2
  have hgn : deg ((u : U) * y ^ (-((m : ℤ) * (β ⟨_, hg⟩).toAdd))) ∈ kernelSubgroup α := by
    rw [map_mul, map_zpow]
    have h := mul_zpow_mem_kernelSubgroup deg α hy hαy _ (hM₀ hg)
    rwa [hαβ _ hg] at h
  have h2 : jG (Subfield.inclusion (unitClosure_mono deg φ hM₀) (unitClosureHom deg φ M₀ u)) =
      SkewLaurentSeries.single ⟨φ ((u : U) * y ^ (-((m : ℤ) * (β ⟨_, hg⟩).toAdd))),
        unit_mem_unitClosure deg φ hgn⟩ ((m : ℤ) * (β ⟨_, hg⟩).toAdd) :=
    laurentExpansion_unit deg φ (mem_kernelSubgroup_iff_conj α hy) (kernelSubgroup_le α) hy jG
      hjGC hjGs _ hgn _
  rw [laurentExpansion_unitClosureHom deg φ β hs hβ j hjC hjs u, h2, ambientTransport_apply,
    SkewLaurentSeries.transport_single]
  refine congrArg (fun e => SkewLaurentSeries.single e ((m : ℤ) * (β ⟨_, hg⟩).toAdd))
    (Subtype.ext ?_)
  show (φ ((u : U) * t ^ (-(β ⟨_, hg⟩).toAdd)) : D) *
      (φ (t ^ (β ⟨_, hg⟩).toAdd * y ^ (-(m * (β ⟨_, hg⟩).toAdd))) : D) =
    (φ ((u : U) * y ^ (-((m : ℤ) * (β ⟨_, hg⟩).toAdd))) : D)
  rw [← Units.val_mul, ← map_mul]
  exact congrArg (fun h => (φ h : D)) (by group)

include hjC hjs hjGC hjGs in
theorem value_map_ambient (Q : RationalTerm (M₀.comap deg)) :
    (Q.value (unitClosureHom deg φ M₀)).map
        (jG.comp (Subfield.inclusion (unitClosure_mono deg φ hM₀))) =
      ((Q.value (unitClosureHom deg φ M₀)).map j).map
        (ambientTransport deg φ β hs hβ α hy hαy hM₀ hm hαβ) := by
  rw [Option.map_map, ← RingHom.coe_comp,
    ← RationalTerm.value_map_ringHom (jG.comp (Subfield.inclusion (unitClosure_mono deg φ hM₀)))
      (unitClosureHom deg φ M₀) (RingHom.injective _) Q,
    ← RationalTerm.value_map_ringHom ((ambientTransport deg φ β hs hβ α hy hαy hM₀ hm hαβ).comp j)
      (unitClosureHom deg φ M₀) (RingHom.injective _) Q]
  congr 1
  exact MonoidHom.ext fun u => Units.ext
    (ambientTransport_unitClosureHom deg φ β hs hβ j hjC hjs α hy hαy hM₀ hm hαβ jG hjGC hjGs
      u).symm

include hjC hjs hjGC hjGs hε hφε in
theorem ambient_comp (x : unitClosure deg φ M₀) :
    jG (Subfield.inclusion (unitClosure_mono deg φ hM₀) x) =
      ambientTransport deg φ β hs hβ α hy hαy hM₀ hm hαβ (j x) := by
  obtain ⟨r, hr, hv⟩ := exists_value_eq hε hφε M₀ x.2
  have h1 := RationalTerm.value_restrict (M₀.comap deg) φ
    (unitClosure deg φ M₀) (unitClosureHom deg φ M₀) (fun _ => rfl) r hr
  rw [hv] at h1
  have h2 : (r.restrict (M₀.comap deg) hr).value (unitClosureHom deg φ M₀) = some x := by
    cases h : (r.restrict (M₀.comap deg) hr).value (unitClosureHom deg φ M₀) with
    | none =>
      rw [h] at h1
      exact absurd h1 (Option.some_ne_none _)
    | some z =>
      rw [h] at h1
      exact congrArg some (Subtype.ext (Option.some.inj h1).symm)
  have h3 := value_map_ambient deg φ β hs hβ j hjC hjs α hy hαy hM₀ hm hαβ jG hjGC hjGs
    (r.restrict (M₀.comap deg) hr)
  rw [h2] at h3
  exact Option.some.inj h3

include hβ hjC hjs hαy hm hαβ hjGC hjGs hε hφε in
theorem coefficient_relation (I J : Finset ℕ) (hJ : J ⊆ I) (Y : ℕ → unitClosure deg φ M₀)
    (g : ℕ → G₀.comap deg) (hsum : ∑ i ∈ I, (Y i : D) * (φ (g i) : D) = 0) (k : ℤ)
    (n : ℕ → ℤ)
    (hn : ∀ i ∈ J, (m : ℤ) * n i + (α ⟨deg (g i : U), (g i).2⟩).toAdd = k)
    (hnJ : ∀ i ∈ I, i ∉ J → ∀ n' : ℤ, (m : ℤ) * n' + (α ⟨deg (g i : U), (g i).2⟩).toAdd ≠ k) :
    ∑ i ∈ J, ((j (Y i)).coeff (n i) : D) * (φ (t ^ n i * g i * y ^ (-k)) : D) = 0 := by
  have hZ : (∑ i ∈ I, Subfield.inclusion (unitClosure_mono deg φ hM₀) (Y i) *
      (⟨φ (g i), unit_mem_unitClosure deg φ (g i).2⟩ : unitClosure deg φ G₀)) = 0 :=
    Subtype.ext ((map_sum (unitClosure deg φ G₀).subtype _ I).trans hsum)
  have h1 := congrArg (fun f => (((jG f).coeff k : unitClosure deg φ (kernelSubgroup α)) : D)) hZ
  simp only [map_zero, SkewLaurentSeries.coeff_zero, map_sum, SkewLaurentSeries.coeff_sum,
    map_mul, ZeroMemClass.coe_zero] at h1
  have hgk : ∀ i, deg ((g i : U) * y ^ (-(α ⟨deg (g i : U), (g i).2⟩).toAdd)) ∈
      kernelSubgroup α := fun i => by
    rw [map_mul, map_zpow]
    exact mul_zpow_mem_kernelSubgroup deg α hy hαy _ (g i).2
  have hjg : ∀ i, jG ⟨φ (g i), unit_mem_unitClosure deg φ (g i).2⟩ =
      SkewLaurentSeries.single ⟨φ ((g i : U) * y ^ (-(α ⟨deg (g i : U), (g i).2⟩).toAdd)),
        unit_mem_unitClosure deg φ (hgk i)⟩ (α ⟨deg (g i : U), (g i).2⟩).toAdd := fun i =>
    laurentExpansion_unit deg φ (mem_kernelSubgroup_iff_conj α hy) (kernelSubgroup_le α) hy jG
      hjGC hjGs _ (hgk i) _
  have hzero : ∀ i ∈ I, i ∉ J →
      (((jG (Subfield.inclusion (unitClosure_mono deg φ hM₀) (Y i)) *
        jG ⟨φ (g i), unit_mem_unitClosure deg φ (g i).2⟩).coeff k :
          unitClosure deg φ (kernelSubgroup α)) : D) = 0 := by
    intro i hi hiJ
    rw [hjg i, ambient_comp deg φ hε hφε β hs hβ j hjC hjs α hy hαy hM₀ hm hαβ jG hjGC hjGs,
      SkewLaurentSeries.coeff_mul_single, ambientTransport_apply,
      SkewLaurentSeries.coeff_transport, SkewLaurentSeries.transportCoeff_of_not_dvd _ _ _
        (fun ⟨q, hq⟩ => hnJ i hi hiJ q (by linarith)), zero_mul, ZeroMemClass.coe_zero]
  have hval : ∀ i ∈ J,
      (((jG (Subfield.inclusion (unitClosure_mono deg φ hM₀) (Y i)) *
        jG ⟨φ (g i), unit_mem_unitClosure deg φ (g i).2⟩).coeff k :
          unitClosure deg φ (kernelSubgroup α)) : D) =
        ((j (Y i)).coeff (n i) : D) * (φ (t ^ n i * g i * y ^ (-k)) : D) := by
    intro i hi
    have hk : k - (α ⟨deg (g i : U), (g i).2⟩).toAdd = (m : ℤ) * n i := by
      linarith [hn i hi]
    rw [hjg i, ambient_comp deg φ hε hφε β hs hβ j hjC hjs α hy hαy hM₀ hm hαβ jG hjGC hjGs,
      SkewLaurentSeries.coeff_mul_single, hk, ambientTransport_apply,
      SkewLaurentSeries.coeff_transport, SkewLaurentSeries.transportCoeff_mul_left _ _ hm,
      MulMemClass.coe_mul, MulMemClass.coe_mul, coe_conjugationAut_zpow]
    change ((j (Y i)).coeff (n i) : D) * (φ (t ^ n i * y ^ (-(m * n i))) : D) *
        unitConjugation φ (y ^ ((m : ℤ) * n i))
          (φ ((g i : U) * y ^ (-(α ⟨deg (g i : U), (g i).2⟩).toAdd)) : D) = _
    rw [unitConjugation_unit, mul_assoc, ← Units.val_mul, ← map_mul, ← hn i hi]
    exact congrArg (fun h => ((j (Y i)).coeff (n i) : D) * (φ h : D)) (by group)
  calc ∑ i ∈ J, ((j (Y i)).coeff (n i) : D) * (φ (t ^ n i * g i * y ^ (-k)) : D)
      = ∑ i ∈ J, (((jG (Subfield.inclusion (unitClosure_mono deg φ hM₀) (Y i)) *
          jG ⟨φ (g i), unit_mem_unitClosure deg φ (g i).2⟩).coeff k :
            unitClosure deg φ (kernelSubgroup α)) : D) :=
        Finset.sum_congr rfl fun i hi => (hval i hi).symm
    _ = ∑ i ∈ I, (((jG (Subfield.inclusion (unitClosure_mono deg φ hM₀) (Y i)) *
          jG ⟨φ (g i), unit_mem_unitClosure deg φ (g i).2⟩).coeff k :
            unitClosure deg φ (kernelSubgroup α)) : D) :=
        Finset.sum_subset hJ hzero
    _ = 0 := by
        rw [← h1]
        exact (map_sum (unitClosure deg φ (kernelSubgroup α)).subtype _ I).symm

end

end B0192
