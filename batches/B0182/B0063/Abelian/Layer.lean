module

public import B0063.Filtered.Product
public import B0063.Filtered.Criterion
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Finiteness.Basic

@[expose] public section

namespace B0063

open Finset Function B0058

variable {p : ℕ} {B : Type*} [AddCommGroup B]

theorem exists_zmod_basis [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] :
    ∃ (d : ℕ) (bs : Fin d → V), (∀ v, ∃ c : Fin d → ℤ, v = ∑ t, c t • bs t) ∧
      (∀ c : Fin d → ℤ, ∑ t, c t • bs t = 0 → ∀ t, (p : ℤ) ∣ c t) := by
  let bs := Module.finBasis (ZMod p) V
  refine ⟨_, bs, fun v => ⟨fun t => ((bs.repr v t).val : ℤ), ?_⟩, fun c hc t => ?_⟩
  · conv_lhs => rw [← bs.sum_repr v]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Int.cast_smul_eq_zsmul (ZMod p), Int.cast_natCast, ZMod.natCast_zmod_val]
  · have h1 : ∑ t, (c t : ZMod p) • bs t = 0 := by
      simp only [Int.cast_smul_eq_zsmul]
      exact hc
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      ((Fintype.linearIndependent_iff.1 bs.linearIndependent) _ h1 t)

theorem exists_layer_basis [Fact p.Prime] [Finite B] {N N' : AddSubgroup B}
    (hp : ∀ x ∈ N, p • x ∈ N') :
    ∃ (d : ℕ) (b : Fin d → B), (∀ t, b t ∈ N) ∧
      (∀ x ∈ N, ∃ c : Fin d → ℤ, x - ∑ t, c t • b t ∈ N') ∧
      (∀ c : Fin d → ℤ, ∑ t, c t • b t ∈ N' → ∀ t, (p : ℤ) ∣ c t) := by
  classical
  let K := N'.addSubgroupOf N
  have hpV : ∀ v : ↥N ⧸ K, p • v = 0 := by
    intro v
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K v
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_addSubgroupOf.2 (by simpa using hp x.1 x.2)
  have : Module (ZMod p) (↥N ⧸ K) := AddCommGroup.zmodModule hpV
  have : Finite (↥N ⧸ K) := Finite.of_surjective _ (QuotientAddGroup.mk'_surjective K)
  obtain ⟨d, bs, hspan, hind⟩ := exists_zmod_basis (p := p) (V := ↥N ⧸ K)
  choose lift hlift using fun v : ↥N ⧸ K => QuotientAddGroup.mk'_surjective K v
  have hmk : ∀ c : Fin d → ℤ, QuotientAddGroup.mk' K (∑ t, c t • lift (bs t)) =
      ∑ t, c t • bs t := by
    intro c
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_zsmul, hlift]
  refine ⟨d, fun t => (lift (bs t) : B), fun t => (lift (bs t)).2, fun x hx => ?_,
    fun c hc t => ?_⟩
  · obtain ⟨c, hc⟩ := hspan (QuotientAddGroup.mk' K ⟨x, hx⟩)
    refine ⟨c, ?_⟩
    have h1 := hmk c
    rw [← hc, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply] at h1
    have h2 := AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_iff_sub_mem).1 h1.symm)
    simpa using h2
  · have h1 : QuotientAddGroup.mk' K (∑ t, c t • lift (bs t)) = 0 := by
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact AddSubgroup.mem_addSubgroupOf.2 (by simpa using hc)
    rw [hmk] at h1
    exact hind c h1 t

def IsLayerFamily (p : ℕ) (H : ℕ → AddSubgroup B) (j₀ m : ℕ) {n : ℕ} (b : Fin n → B)
    (ℓ : Fin n → ℕ) : Prop :=
  (∀ i, j₀ ≤ ℓ i ∧ ℓ i ≤ m) ∧ (∀ i, b i ∈ H (ℓ i)) ∧
    (∀ j, j₀ ≤ j → ∀ x ∈ H j, ∃ c : Fin n → ℤ, (∀ i, ℓ i ≠ j → c i = 0) ∧
      x - ∑ i, c i • b i ∈ H (j + 1)) ∧
    (∀ j, j₀ ≤ j → ∀ c : Fin n → ℤ, (∀ i, ℓ i ≠ j → c i = 0) → ∑ i, c i • b i ∈ H (j + 1) →
      ∀ i, (p : ℤ) ∣ c i)

variable {H : ℕ → AddSubgroup B}

theorem isLayerFamily_empty (hH : IsFiltration H) {j₀ m : ℕ} (hm : H (m + 1) = ⊥)
    (hj : m + 1 ≤ j₀) : IsLayerFamily p H j₀ m (Fin.elim0 : Fin 0 → B) Fin.elim0 := by
  refine ⟨fun i => i.elim0, fun i => i.elim0, fun j hj' x hx => ⟨Fin.elim0, fun i => i.elim0, ?_⟩,
    fun j _ c _ _ i => i.elim0⟩
  have h0 : x = 0 := by
    have := hH.antitone (show m + 1 ≤ j by omega) hx
    rw [hm] at this
    exact (AddSubgroup.mem_bot).1 this
  simp [h0]

theorem exists_isLayerFamily [hp : Fact p.Prime] [Finite B] (hH : IsFiltration H)
    (hHp : IsHomogeneousFiltration p H) {m : ℕ} (hm : H (m + 1) = ⊥) :
    ∀ d j₀, 1 ≤ j₀ → m + 1 ≤ j₀ + d →
      ∃ (n : ℕ) (b : Fin n → B) (ℓ : Fin n → ℕ), IsLayerFamily p H j₀ m b ℓ
  | 0, j₀, _, h2 => ⟨0, _, _, isLayerFamily_empty hH hm (by omega)⟩
  | d + 1, j₀, h1, h2 => by
    by_cases hj : m + 1 ≤ j₀
    · exact ⟨0, _, _, isLayerFamily_empty hH hm hj⟩
    obtain ⟨n, b, ℓ, hw, hb, hs, hi⟩ :=
      exists_isLayerFamily hH hHp hm d (j₀ + 1) (by omega) (by omega)
    have hp2 := hp.out.two_le
    obtain ⟨d', b', hb', hs', hi'⟩ := exists_layer_basis (N := H j₀) (N' := H (j₀ + 1))
      (fun x hx => hH.antitone (show j₀ + 1 ≤ j₀ + p - 1 by omega) (hHp j₀ x hx))
    refine ⟨d' + n, Fin.append b' b, Fin.append (fun _ => j₀) ℓ, fun i => ?_, fun i => ?_,
      fun j hj' x hx => ?_, fun j hj' c hc hsum i => ?_⟩
    · refine Fin.addCases (fun t => ?_) (fun t => ?_) i
      · simp only [Fin.append_left]
        omega
      · simp only [Fin.append_right]
        have := hw t
        omega
    · refine Fin.addCases (fun t => ?_) (fun t => ?_) i
      · simp only [Fin.append_left]
        exact hb' t
      · simp only [Fin.append_right]
        exact hb t
    · rcases eq_or_lt_of_le hj' with rfl | hlt
      · obtain ⟨c', hc'⟩ := hs' x hx
        refine ⟨Fin.append c' 0, fun i hi => ?_, ?_⟩
        · revert hi
          refine Fin.addCases (fun t => ?_) (fun t => ?_) i
          · simp
          · simp
        · simpa [Fin.sum_univ_add] using hc'
      · obtain ⟨c, hc0, hc⟩ := hs j hlt x hx
        refine ⟨Fin.append 0 c, fun i hi => ?_, ?_⟩
        · revert hi
          refine Fin.addCases (fun t => ?_) (fun t => ?_) i
          · simp
          · simp only [Fin.append_right]
            exact hc0 t
        · simpa [Fin.sum_univ_add] using hc
    · rw [Fin.sum_univ_add] at hsum
      simp only [Fin.append_left, Fin.append_right] at hsum
      rcases eq_or_lt_of_le hj' with rfl | hlt
      · have h0 : ∀ t, c (Fin.natAdd d' t) = 0 := fun t => hc _ (by
          simp only [Fin.append_right]
          have := hw t
          omega)
        simp only [h0, zero_smul, Finset.sum_const_zero, add_zero] at hsum
        refine Fin.addCases (fun t => ?_) (fun t => ?_) i
        · exact hi' (fun t => c (Fin.castAdd n t)) hsum t
        · rw [h0]
          exact dvd_zero _
      · have h0 : ∀ t, c (Fin.castAdd n t) = 0 := fun t => hc _ (by
          simp only [Fin.append_left]
          omega)
        simp only [h0, zero_smul, Finset.sum_const_zero, zero_add] at hsum
        refine Fin.addCases (fun t => ?_) (fun t => ?_) i
        · rw [h0]
          exact dvd_zero _
        · exact hi j hlt (fun t => c (Fin.natAdd d' t)) (fun t ht => hc _ (by simpa using ht))
            hsum t

theorem pow_ceilExponent_smul_eq_zero (hH : IsFiltration H) (hHp : IsHomogeneousFiltration p H)
    (hp : 2 ≤ p) {k ℓ : ℕ} (hk : H (k + 1) = ⊥) {b : B} (hb : b ∈ H ℓ) :
    (p ^ ceilExponent p ℓ (k + 1)) • b = 0 := by
  have := hHp.zpow_smul_mem hp hH (m := k + 1) hb
  rw [hk, ← Nat.cast_pow, natCast_zsmul] at this
  exact (AddSubgroup.mem_bot).1 this

variable [NeZero p]

def layerMap (k : ℕ) {n : ℕ} (ℓ : Fin n → ℕ) (b : Fin n → B)
    (hb : ∀ i, (p ^ ceilExponent p (ℓ i) (k + 1)) • b i = 0) : CyclicProduct p k ℓ →+ B :=
  AddMonoidHom.mk' (fun y => ∑ i, ZMod.lift (p ^ ceilExponent p (ℓ i) (k + 1))
    ⟨zmultiplesHom B (b i), by rw [zmultiplesHom_apply, natCast_zsmul]; exact hb i⟩ (y i))
    (fun y y' => by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib])

variable {k n : ℕ} {ℓ : Fin n → ℕ} {b : Fin n → B}
  {hb : ∀ i, (p ^ ceilExponent p (ℓ i) (k + 1)) • b i = 0}

omit [NeZero p] in
theorem layerMap_intCast (z : Fin n → ℤ) :
    layerMap k ℓ b hb (fun i => (z i : ZMod (p ^ ceilExponent p (ℓ i) (k + 1)))) =
      ∑ i, z i • b i := by
  simp only [layerMap, AddMonoidHom.mk'_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ZMod.lift_coe]
  simp [zmultiplesHom_apply]

omit [NeZero p] in
theorem layerMap_mem [Fact p.Prime] (hH : IsFiltration H) (hHp : IsHomogeneousFiltration p H)
    (hbH : ∀ i, b i ∈ H (ℓ i)) {j : ℕ} {y : CyclicProduct p k ℓ}
    (hy : y ∈ cyclicFiltration p k ℓ j) : layerMap k ℓ b hb y ∈ H j := by
  have hp2 := (Fact.out : p.Prime).two_le
  rw [mem_cyclicFiltration_iff] at hy
  simp only [AddSubgroup.mem_zmultiples_iff] at hy
  choose q hq using hy
  have hyz : y = fun i => (((q i * (p : ℤ) ^ ceilExponent p (ℓ i) j : ℤ)) :
      ZMod (p ^ ceilExponent p (ℓ i) (k + 1))) := by
    funext i
    rw [← hq i]
    push_cast
    rw [zsmul_eq_mul]
  rw [hyz, layerMap_intCast]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  rw [mul_smul]
  exact zsmul_mem (hHp.zpow_smul_mem hp2 hH (hbH i)) _

omit [NeZero p] in
theorem ceilExponent_succ_le_of_ne (hp : 2 ≤ p) {w j : ℕ} (hw : 2 ≤ w) (hj : j ≤ p)
    (hwj : w ≠ j) : ceilExponent p w (j + 1) ≤ ceilExponent p w j := by
  rw [ceilExponent_le_iff hp]
  have h1 := le_add_ceilExponent_mul hp w j
  rcases Nat.lt_or_gt_of_ne hwj with h | h
  · have hD : 1 ≤ ceilExponent p w j := by
      by_contra h0
      have : ceilExponent p w j = 0 := by omega
      rw [this] at h1
      omega
    have : p - 1 ≤ ceilExponent p w j * (p - 1) := Nat.le_mul_of_pos_left _ hD
    omega
  · omega

theorem layerMap_surjective_level [Fact p.Prime] (hH : IsFiltration H) {m : ℕ}
    (hm : H (m + 1) = ⊥) {n : ℕ} {ℓ : Fin n → ℕ} {b : Fin n → B}
    {hb : ∀ i, (p ^ ceilExponent p (ℓ i) (m + 1 + 1)) • b i = 0}
    (hfam : IsLayerFamily p H 2 m b ℓ) :
    ∀ d j, 2 ≤ j → m + 1 ≤ j + d → ∀ x ∈ H j,
      ∃ y ∈ cyclicFiltration p (m + 1) ℓ j, layerMap (m + 1) ℓ b hb y = x := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hYf := isFiltration_cyclicFiltration (p := p) (k := m + 1)
    (fun i => (show 1 ≤ ℓ i by have := (hfam.1 i).1; omega))
  have hzero : ∀ j, m + 1 ≤ j → ∀ x ∈ H j,
      ∃ y ∈ cyclicFiltration p (m + 1) ℓ j, layerMap (m + 1) ℓ b hb y = x := by
    intro j hjm x hx
    have h0 : x = 0 := by
      have := hH.antitone hjm hx
      rw [hm] at this
      exact (AddSubgroup.mem_bot).1 this
    exact ⟨0, zero_mem _, by rw [h0, map_zero]⟩
  intro d
  induction d with
  | zero => exact fun j _ hjd => hzero j hjd
  | succ d ih =>
    intro j hj hjd x hx
    by_cases hjm : m + 1 ≤ j
    · exact hzero j hjm x hx
    obtain ⟨c, hc0, hc⟩ := hfam.2.2.1 j hj x hx
    obtain ⟨y', hy', hy'x⟩ := ih (j + 1) (by omega) (by omega) _ hc
    refine ⟨(fun i => (c i : ZMod (p ^ ceilExponent p (ℓ i) (m + 1 + 1)))) + y', ?_, ?_⟩
    · refine add_mem (mem_cyclicFiltration_iff.2 fun i => ?_) (hYf.antitone (Nat.le_succ j) hy')
      by_cases hi : ℓ i = j
      · rw [← hi, ceilExponent_eq_zero hp2 le_rfl, pow_zero, zmultiples_one_eq_top]
        exact AddSubgroup.mem_top _
      · rw [hc0 i hi, Int.cast_zero]
        exact zero_mem _
    · rw [map_add, layerMap_intCast, hy'x]
      abel

theorem layerMap_mem_succ [Fact p.Prime] (hH : IsFiltration H)
    (hHp : IsHomogeneousFiltration p H) {m : ℕ} {n : ℕ} {ℓ : Fin n → ℕ} {b : Fin n → B}
    {hb : ∀ i, (p ^ ceilExponent p (ℓ i) (m + 1 + 1)) • b i = 0}
    (hfam : IsLayerFamily p H 2 m b ℓ) {j : ℕ} (hj : 2 ≤ j) (hjp : j ≤ p)
    {u : CyclicProduct p (m + 1) ℓ} (hu : u ∈ cyclicFiltration p (m + 1) ℓ j)
    (hθ : layerMap (m + 1) ℓ b hb u ∈ H (j + 1)) :
    u ∈ cyclicFiltration p (m + 1) ℓ (j + 1) := by
  classical
  have hp2 := (Fact.out : p.Prime).two_le
  let z : Fin n → ℤ := fun i => if ℓ i = j then ((u i).val : ℤ) else 0
  let u' : CyclicProduct p (m + 1) ℓ :=
    u - fun i => (z i : ZMod (p ^ ceilExponent p (ℓ i) (m + 1 + 1)))
  have hu' : u' ∈ cyclicFiltration p (m + 1) ℓ (j + 1) := by
    refine mem_cyclicFiltration_iff.2 fun i => ?_
    by_cases hi : ℓ i = j
    · have : u' i = 0 := by
        simp only [u', z, Pi.sub_apply, hi, ↓reduceIte, Int.cast_natCast, ZMod.natCast_zmod_val,
          sub_self]
      rw [this]
      exact zero_mem _
    · have : u' i = u i := by
        simp only [u', z, Pi.sub_apply, hi, ↓reduceIte, Int.cast_zero, sub_zero]
      rw [this]
      exact zmultiples_pow_le (ceilExponent_succ_le_of_ne hp2 (hfam.1 i).1 hjp hi)
        (mem_cyclicFiltration_iff.1 hu i)
  have hz : ∑ i, z i • b i ∈ H (j + 1) := by
    have h1 := layerMap_mem (hb := hb) hH hHp hfam.2.1 hu'
    have h2 : layerMap (m + 1) ℓ b hb u - layerMap (m + 1) ℓ b hb u' = ∑ i, z i • b i := by
      rw [← map_sub, ← layerMap_intCast (hb := hb)]
      congr 1
      simp [u']
    rw [← h2]
    exact sub_mem hθ h1
  have hdvd := hfam.2.2.2 j hj z (fun i hi => ite_eq_right hi) hz
  refine mem_cyclicFiltration_iff.2 fun i => ?_
  by_cases hi : ℓ i = j
  · have h1 : (p : ℤ) ∣ ((u i).val : ℤ) := by simpa [z, hi] using hdvd i
    obtain ⟨q, hq⟩ := h1
    have hle : ceilExponent p (ℓ i) (j + 1) ≤ 1 :=
      (ceilExponent_le_iff hp2).2 (by omega)
    refine zmultiples_pow_le hle ⟨q, ?_⟩
    dsimp only
    have hui : u i = (((u i).val : ℤ) : ZMod (p ^ ceilExponent p (ℓ i) (m + 1 + 1))) := by
      simp
    rw [hui, hq]
    push_cast
    rw [zsmul_eq_mul, pow_one, mul_comm]
  · have : u i = u' i := by
      simp only [u', z, Pi.sub_apply, hi, ↓reduceIte, Int.cast_zero, sub_zero]
    rw [this]
    exact mem_cyclicFiltration_iff.1 hu' i

theorem layerMap_ker_le [Fact p.Prime] (hH : IsFiltration H)
    (hHp : IsHomogeneousFiltration p H) {m : ℕ} {n : ℕ} {ℓ : Fin n → ℕ} {b : Fin n → B}
    {hb : ∀ i, (p ^ ceilExponent p (ℓ i) (m + 1 + 1)) • b i = 0}
    (hfam : IsLayerFamily p H 2 m b ℓ) {u : CyclicProduct p (m + 1) ℓ}
    (hu : layerMap (m + 1) ℓ b hb u = 0) :
    ∀ j, 2 ≤ j → j ≤ p + 1 → u ∈ cyclicFiltration p (m + 1) ℓ j := by
  intro j hj hjp
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_ge j 2 with h | h
    · rw [cyclicFiltration_eq_top_of_le fun i => by have := (hfam.1 i).1; omega]
      exact AddSubgroup.mem_top _
    · exact layerMap_mem_succ hH hHp hfam h (by omega) (ih h (by omega))
        (by rw [hu]; exact zero_mem _)

end B0063
