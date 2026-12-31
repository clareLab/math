module

public import B0195.Restricted.Cyclic
public import B0195.Examples.AwayThree
public import Mathlib.Analysis.SpecificLimits.Basic

public section

namespace B0195

open Finset B0135 MeasureTheory Filter MulAction ProbabilityTheory

def evenIntegers : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (Multiplicative.ofAdd 2)

def powersOfThreeChain (j : ℕ) : Subgroup (Multiplicative ℤ) :=
  Subgroup.zpowers (Multiplicative.ofAdd ((3 : ℤ) ^ j))

theorem eq_zero_of_forall_three_pow_dvd {x : ℤ} (h : ∀ j : ℕ, (3 : ℤ) ^ j ∣ x) : x = 0 := by
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h x.natAbs) ?_
  rw [Int.natAbs_pow]
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by norm_num) _)

theorem powersOfThreeChain_residual : IsResidualChain powersOfThreeChain := by
  refine ⟨fun j => inferInstance, fun j => ⟨?_⟩, fun i j hij => ?_, ?_⟩
  · rw [powersOfThreeChain, index_zpowers_ofAdd]
    exact Int.natAbs_ne_zero.2 (pow_ne_zero _ (by norm_num))
  · intro x hx
    rw [powersOfThreeChain, mem_zpowers_ofAdd_iff] at hx ⊢
    exact (pow_dvd_pow 3 hij).trans hx
  · refine le_bot_iff.1 fun x hx => ?_
    have h := eq_zero_of_forall_three_pow_dvd fun j =>
      (mem_zpowers_ofAdd_iff _ x).1 (Subgroup.mem_iInf.1 hx j)
    exact Subgroup.mem_bot.2 (by rw [← ofAdd_toAdd x, h]; rfl)

instance (j : ℕ) : (powersOfThreeChain j).FiniteIndex := powersOfThreeChain_residual.2.1 j

theorem evenIntegers_index : evenIntegers.index = 2 := by
  rw [evenIntegers, index_zpowers_ofAdd]
  rfl

theorem not_coinductionCondition_evenIntegers :
    ¬ CoinductionCondition evenIntegers powersOfThreeChain := by
  rintro (h | ⟨h, -⟩)
  · have h2 := evenIntegers_index
    rw [h, Subgroup.index_top] at h2
    exact absurd h2 (by norm_num)
  · rw [evenIntegers_index] at h
    exact absurd h (by norm_num)

theorem ofAdd_two_mul_mem_evenIntegers (k : ℤ) : Multiplicative.ofAdd (2 * k) ∈ evenIntegers :=
  (mem_zpowers_ofAdd_iff 2 _).2 ⟨k, rfl⟩

instance : Infinite evenIntegers :=
  Infinite.of_injective (fun k : ℤ => (⟨_, ofAdd_two_mul_mem_evenIntegers k⟩ : evenIntegers))
    fun a b h => by
      have h' := congrArg (fun x : evenIntegers => Multiplicative.toAdd (x : Multiplicative ℤ)) h
      simp only [toAdd_ofAdd] at h'
      omega

def evenIntegersGenerator : evenIntegers :=
  ⟨Multiplicative.ofAdd 2, Subgroup.mem_zpowers _⟩

theorem evenIntegers_zpowers (h : evenIntegers) : ∃ e : ℤ, evenIntegersGenerator ^ e = h := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h.2
  exact ⟨k, Subtype.ext (by rw [Subgroup.coe_zpow]; exact hk)⟩

theorem integers_zpowers (g : Multiplicative ℤ) : ∃ e : ℤ, Multiplicative.ofAdd 1 ^ e = g :=
  ⟨Multiplicative.toAdd g, by rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩

theorem mk_ofAdd_eq_iff (a x y : ℤ) :
    (QuotientGroup.mk (Multiplicative.ofAdd x) :
      Multiplicative ℤ ⧸ Subgroup.zpowers (Multiplicative.ofAdd a)) =
      QuotientGroup.mk (Multiplicative.ofAdd y) ↔ a ∣ y - x := by
  rw [QuotientGroup.eq, mem_zpowers_ofAdd_iff, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd,
    neg_add_eq_sub]

theorem ofAdd_pow_smul_mk (a b c : ℤ) (t : ℕ) :
    (Multiplicative.ofAdd a) ^ t • (QuotientGroup.mk (Multiplicative.ofAdd b) :
      Multiplicative ℤ ⧸ Subgroup.zpowers (Multiplicative.ofAdd c)) =
      QuotientGroup.mk (Multiplicative.ofAdd (t * a + b)) := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, ← ofAdd_nsmul, ← ofAdd_add, nsmul_eq_mul]

theorem eq_of_dvd_sub_of_lt {N t t' : ℕ} (ht : t < N) (ht' : t' < N)
    (h : (N : ℤ) ∣ (t' : ℤ) - t) : t = t' := by
  have h0 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
  omega

theorem card_quotient_powersOfThreeChain (j : ℕ) :
    Nat.card (Multiplicative ℤ ⧸ powersOfThreeChain j) = 3 ^ j := by
  have h := index_zpowers_ofAdd ((3 : ℤ) ^ j)
  rw [Int.natAbs_pow] at h
  exact h

theorem injOn_smul_eventually {G : Type} [Group G] {c : ℕ → Subgroup G}
    (hc : IsResidualChain c) (W₀ : Finset G) :
    ∀ᶠ j in atTop, ∀ v : G ⧸ c j, Set.InjOn (fun w : G => w • v) (W₀ : Set G) := by
  classical
  filter_upwards [injOn_eventually (H := ⊤) hc (W₀.subtype (· ∈ (⊤ : Subgroup G)))] with j hj
  intro v w hw w' hw' hww'
  have h := @hj v ⟨w, Subgroup.mem_top w⟩ (by simpa using hw) ⟨w', Subgroup.mem_top w'⟩
    (by simpa using hw') hww'
  exact congrArg Subtype.val h

theorem coinducedSpace_evenIntegers_injective {L : Type*} [MulAction evenIntegers L] :
    Function.Injective fun y : CoinducedSpace evenIntegers L =>
      (y.1 (Multiplicative.ofAdd 0), y.1 (Multiplicative.ofAdd 1)) := by
  intro y y' h
  simp only [Prod.mk.injEq] at h
  apply Subtype.ext
  funext x
  have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x % 2) *
      ((⟨_, ofAdd_two_mul_mem_evenIntegers (Multiplicative.toAdd x / 2)⟩ : evenIntegers) :
        Multiplicative ℤ) := by
    show x = Multiplicative.ofAdd (Multiplicative.toAdd x % 2 +
      2 * (Multiplicative.toAdd x / 2))
    rw [Int.emod_add_mul_ediv, ofAdd_toAdd]
  rw [hx, y.2, y'.2]
  rcases Int.emod_two_eq_zero_or_one (Multiplicative.toAdd x) with h0 | h1
  · rw [h0, h.1]
  · rw [h1, h.2]

theorem coprime_three_pow_two (j : ℕ) : IsCoprime (((3 ^ j : ℕ) : ℤ)) 2 := by
  push_cast
  exact IsCoprime.pow_left ⟨1, -1, by norm_num⟩

def IntegerChainWithoutWitness : Prop :=
  IsResidualChain powersOfThreeChain ∧ evenIntegers.index = 2 ∧
  ¬ UniformExpansion evenIntegers powersOfThreeChain ∧
  ∀ (L : Type) [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    [MulAction evenIntegers L] (ν : Measure L) [IsProbabilityMeasure ν],
    (∀ h : evenIntegers, ν.map (h • ·) = ν) →
    partitionEntropy (Γ := evenIntegers) (fun j => Multiplicative ℤ ⧸ powersOfThreeChain j) ν =
      0 ∧
    partitionEntropy (Γ := Multiplicative ℤ) (fun j => Multiplicative ℤ ⧸ powersOfThreeChain j)
      (coinducedSpaceMeasure evenIntegers ν) = 0

theorem integer_chain_without_witness : IntegerChainWithoutWitness := by
  have hc := powersOfThreeChain_residual
  have hn : Tendsto (fun j : ℕ => 3 ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hcount : Countable (Multiplicative ℤ) := Countable.of_equiv _ Multiplicative.ofAdd
  have hentropy : ∀ (L : Type) [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
      [MulAction evenIntegers L] (ν : Measure L) [IsProbabilityMeasure ν],
      (∀ h : evenIntegers, ν.map (h • ·) = ν) →
      partitionEntropy (Γ := evenIntegers) (fun j => Multiplicative ℤ ⧸ powersOfThreeChain j)
        ν = 0 ∧
      partitionEntropy (Γ := Multiplicative ℤ) (fun j => Multiplicative ℤ ⧸ powersOfThreeChain j)
        (coinducedSpaceMeasure evenIntegers ν) = 0 := by
    intro L _ _ _ _ ν _ hν
    have hact : ∀ h : evenIntegers, Measurable (h • · : L → L) := fun _ => Measurable.of_discrete
    refine ⟨partitionEntropy_eq_zero_of_cycle _ (injOn_eventually hc) evenIntegersGenerator
      evenIntegers_zpowers (fun j => 3 ^ j) hn
      (fun _ => QuotientGroup.mk (Multiplicative.ofAdd 0)) card_quotient_powersOfThreeChain
      (fun j t t' ht ht' h => ?_) ν hν, ?_⟩
    · have e : ∀ s : ℕ, evenIntegersGenerator ^ s •
          (QuotientGroup.mk (Multiplicative.ofAdd 0) :
            Multiplicative ℤ ⧸ powersOfThreeChain j) =
          QuotientGroup.mk (Multiplicative.ofAdd ((s : ℤ) * 2 + 0)) := fun s => by
        rw [Subgroup.smul_def, Subgroup.coe_pow]
        exact ofAdd_pow_smul_mk 2 0 _ s
      rw [e, e] at h
      have h2 := (mk_ofAdd_eq_iff ((3 : ℤ) ^ j) _ _).1 h
      have h3 : (((3 ^ j : ℕ) : ℤ)) ∣ ((t' : ℤ) - t) * 2 := by
        push_cast
        convert h2 using 1
        ring
      exact eq_of_dvd_sub_of_lt ht ht' ((coprime_three_pow_two j).dvd_of_dvd_mul_right h3)
    · have : Finite (CoinducedSpace evenIntegers L) :=
        Finite.of_injective _ coinducedSpace_evenIntegers_injective
      let _ : Fintype (CoinducedSpace evenIntegers L) := Fintype.ofFinite _
      have : MeasurableSingletonClass (CoinducedSpace evenIntegers L) :=
        Subtype.instMeasurableSingletonClass
      have := isProbabilityMeasure_coinducedSpaceMeasure (G := Multiplicative ℤ) hact ν
      refine partitionEntropy_eq_zero_of_cycle _ (injOn_smul_eventually hc)
        (Multiplicative.ofAdd 1) integers_zpowers (fun j => 3 ^ j) hn
        (fun _ => QuotientGroup.mk (Multiplicative.ofAdd 0)) card_quotient_powersOfThreeChain
        (fun j t t' ht ht' h => ?_) _ (coinducedSpaceMeasure_map_smul hact ν hν)
      have e : ∀ s : ℕ, Multiplicative.ofAdd (1 : ℤ) ^ s •
          (QuotientGroup.mk (Multiplicative.ofAdd 0) :
            Multiplicative ℤ ⧸ powersOfThreeChain j) =
          QuotientGroup.mk (Multiplicative.ofAdd ((s : ℤ) * 1 + 0)) := fun s =>
        ofAdd_pow_smul_mk 1 0 _ s
      rw [e, e] at h
      have h2 := (mk_ofAdd_eq_iff ((3 : ℤ) ^ j) _ _).1 h
      have h3 : (((3 ^ j : ℕ) : ℤ)) ∣ (t' : ℤ) - t := by
        push_cast
        convert h2 using 1
        ring
      exact eq_of_dvd_sub_of_lt ht ht' h3
  refine ⟨hc, evenIntegers_index, fun hexp => ?_, hentropy⟩
  obtain ⟨k, -, hbot⟩ := exists_finite_witness hc hexp not_coinductionCondition_evenIntegers
  have := hc.1 k
  have := hc.2.1 k
  have := finite_quotient_subgroupOf evenIntegers (powersOfThreeChain k)
  have := (hc.1 k).subgroupOf evenIntegers
  let m : MeasurableSpace (evenIntegers ⧸ (powersOfThreeChain k).subgroupOf evenIntegers) := ⊤
  have : MeasurableSingletonClass
      (evenIntegers ⧸ (powersOfThreeChain k).subgroupOf evenIntegers) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let _ : Fintype (evenIntegers ⧸ (powersOfThreeChain k).subgroupOf evenIntegers) :=
    Fintype.ofFinite _
  have hinv : ∀ h : evenIntegers, (uniformOn (Set.univ : Set
      (evenIntegers ⧸ (powersOfThreeChain k).subgroupOf evenIntegers))).map (h • ·) =
      uniformOn Set.univ := fun h => uniformOn_map_bijective (MulAction.bijective h)
  have h0 := (hentropy _ (uniformOn Set.univ) hinv).2
  rw [hbot m] at h0
  exact EReal.bot_ne_zero h0

end B0195
