module

public import B0198.Moment.Arith.Supports
public import B0198.Moment.Arith.Grid
public import B0198.Arithmetic.PrimeProduct
public import B0198.Arithmetic.SupportLog
public import B0198.Arithmetic.LogUnits
public import B0198.Arithmetic.Valuations
public import B0198.Arithmetic.RayLimit

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField Finset
open scoped Classical

theorem add_pow_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    a ^ (n + 1) + (n + 1) * b * a ^ n ≤ (a + b) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ a ^ n := pow_nonneg ha n
    have h2 : 0 ≤ b * b * a ^ n := by positivity
    calc a ^ (n + 1 + 1) + (↑(n + 1) + 1) * b * a ^ (n + 1)
        ≤ (a + b) * (a ^ (n + 1) + (n + 1) * b * a ^ n) := by
          push_cast
          rw [pow_succ a (n + 1), pow_succ a n]
          nlinarith
      _ ≤ (a + b) * (a + b) ^ (n + 1) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (a + b) ^ (n + 1 + 1) := by ring

theorem sum_powersetCard_prod_le {α : Type*} (P : Finset α) (w : α → ℝ) (hw : ∀ p, 0 ≤ w p)
    (l : ℕ) :
    ∑ u ∈ P.powersetCard l, ∏ p ∈ u, w p ≤ (∑ p ∈ P, w p) ^ l / l.factorial := by
  induction P using Finset.induction_on generalizing l with
  | empty =>
    cases l with
    | zero => simp
    | succ l =>
      rw [Finset.powersetCard_eq_empty.mpr (by simp)]
      simp
  | insert x P hx ih =>
    cases l with
    | zero => simp
    | succ l =>
      have hdisj : Disjoint (P.powersetCard (l + 1)) ((P.powersetCard l).image (insert x)) := by
        rw [Finset.disjoint_left]
        intro u hu hu'
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hu'
        exact hx ((Finset.mem_powersetCard.mp hu).1 (Finset.mem_insert_self x v))
      have hinj : Set.InjOn (insert x) (↑(P.powersetCard l) : Set (Finset α)) := by
        intro u hu v hv h
        have hxu : x ∉ u := fun h' => hx ((Finset.mem_powersetCard.mp hu).1 h')
        have hxv : x ∉ v := fun h' => hx ((Finset.mem_powersetCard.mp hv).1 h')
        calc u = (insert x u).erase x := (Finset.erase_insert hxu).symm
          _ = (insert x v).erase x := by rw [show insert x u = insert x v from h]
          _ = v := Finset.erase_insert hxv
      rw [Finset.powersetCard_succ_insert hx, Finset.sum_union hdisj,
        Finset.sum_image hinj, Finset.sum_insert hx]
      have hprod : ∀ u ∈ P.powersetCard l, ∏ p ∈ insert x u, w p = w x * ∏ p ∈ u, w p :=
        fun u hu => Finset.prod_insert fun h' => hx ((Finset.mem_powersetCard.mp hu).1 h')
      rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum]
      have h1 := ih (l + 1)
      have h2 := ih l
      set σ := ∑ p ∈ P, w p with hσ
      have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun p _ => hw p
      have hb := add_pow_ge hσ0 (hw x) l
      have hfac : ((l + 1).factorial : ℝ) = (l + 1) * l.factorial := by
        push_cast [Nat.factorial_succ]
        ring
      have hlf : (0 : ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
      calc _ ≤ σ ^ (l + 1) / ((l + 1).factorial : ℝ) + w x * (σ ^ l / l.factorial) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 (hw x))
        _ = (σ ^ (l + 1) + (l + 1) * w x * σ ^ l) / ((l + 1).factorial : ℝ) := by
            rw [hfac]
            field_simp
        _ ≤ (σ + w x) ^ (l + 1) / ((l + 1).factorial : ℝ) := by
            apply div_le_div_of_nonneg_right hb (by positivity)
        _ = (w x + σ) ^ (l + 1) / ((l + 1).factorial : ℝ) := by rw [add_comm]

variable {F : Type} [Field F] [NumberField F]

theorem oddPrimes_finite (S : Finset (PrimeIdeal F)) (a : SquareClass F) :
    (oddPrimes S a).Finite :=
  (ord_support_finite (Quotient.out a)).subset fun _ hp h0 => hp.2 (by rw [h0]; exact ⟨0, rfl⟩)

noncomputable def supportFinset (S : Finset (PrimeIdeal F)) (a : SquareClass F) :
    Finset (PrimeIdeal F) :=
  (oddPrimes_finite S a).toFinset

theorem mem_supportFinset (S : Finset (PrimeIdeal F)) (a : SquareClass F) (p : PrimeIdeal F) :
    p ∈ supportFinset S a ↔ p ∉ S ∧ ¬ Even (ord p (Quotient.out a)) := by
  rw [supportFinset, Set.Finite.mem_toFinset]
  rfl

theorem coe_supportFinset (S : Finset (PrimeIdeal F)) (a : SquareClass F) :
    (↑(supportFinset S a) : Set (PrimeIdeal F)) = oddPrimes S a :=
  Set.Finite.coe_toFinset _

theorem supportNorm_supportFinset_le (S : Finset (PrimeIdeal F))
    (hS : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) (X : ℕ) (a : SquareClass F)
    (ha : discriminantNorm a ≤ X) : supportNorm (supportFinset S a) ≤ X := by
  obtain ⟨-, -, hprod⟩ := oddPrimes_discriminant S hS a
  rw [← coe_supportFinset, finprod_mem_coe_finset] at hprod
  rw [supportNorm, norm_supportIdeal, ← hprod]
  have hlw := localWeight_le_one S (localize S a)
  have hlw0 := (localWeight_pos S (localize S a)).le
  have hX : (discriminantNorm a : ℝ) ≤ X := by exact_mod_cast ha
  nlinarith [(Nat.cast_nonneg (discriminantNorm a) : (0 : ℝ) ≤ _)]

theorem primeNorm_le_supportNorm {s : Finset (PrimeIdeal F)} {p : PrimeIdeal F} (hp : p ∈ s) :
    primeNorm p ≤ supportNorm s := by
  rw [supportNorm_erase hp]
  exact le_mul_of_one_le_right (primeNorm_pos p).le (one_le_idealNorm _)

theorem sample_finite (X : ℕ) : (sample (Set.univ : Set (SquareClass F)) X).Finite :=
  ((localMass F).1 X).subset fun _ ha => ha.2

theorem card_sample_supports_le (S : Finset (PrimeIdeal F))
    (hS : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) :
    ∃ A : ℝ, 0 < A ∧ ∀ (X : ℕ) (u : Finset (PrimeIdeal F)),
      ({a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ u ⊆ supportFinset S a}.ncard
        : ℝ) ≤ A * X / supportNorm u := by
  obtain ⟨C', hC'⟩ := oddPrimes_fibre_bound S
  obtain ⟨B, hB, hcount⟩ := idealCount_linear_bound F
  refine ⟨(C' + 1) * B, by positivity, fun X u => ?_⟩
  have hu0 := supportNorm_pos u
  set Y : ℝ := X / supportNorm u with hY
  have hY0 : 0 ≤ Y := by positivity
  set T := (primesUpTo F X).powerset.filter fun s => supportNorm s ≤ Y with hT
  have hsub : {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ u ⊆ supportFinset S a} ⊆
      ↑(T.biUnion fun s => (hC' ↑(s ∪ u)).1.toFinset) := by
    rintro a ⟨⟨-, hd⟩, hu⟩
    have hs := supportNorm_supportFinset_le S hS X a hd
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨supportFinset S a \ u, ?_, ?_⟩)
    · rw [hT, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro p hp
        rw [mem_primesUpTo (Nat.cast_nonneg X)]
        exact (primeNorm_le_supportNorm (Finset.sdiff_subset hp)).trans hs
      · rw [hY, le_div_iff₀ hu0]
        have he : supportNorm (supportFinset S a \ u) * supportNorm u =
            supportNorm (supportFinset S a) := by
          rw [supportNorm, supportNorm, supportNorm, norm_supportIdeal, norm_supportIdeal,
            norm_supportIdeal, Finset.prod_sdiff hu]
        rw [he]
        exact hs
    · rw [Set.Finite.mem_toFinset]
      show oddPrimes S a = ↑(supportFinset S a \ u ∪ u)
      rw [Finset.sdiff_union_of_subset hu, coe_supportFinset]
  have hTc : (T.card : ℝ) ≤ B * Y := by
    have hinj : Set.InjOn supportIdeal (↑T : Set (Finset (PrimeIdeal F))) :=
      fun s _ t _ h => supportIdeal_injective h
    have himg : T.image supportIdeal ⊆ idealsUpTo F Y := by
      intro I hI
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hI
      rw [mem_idealsUpTo hY0]
      exact (Finset.mem_filter.mp hs).2
    calc (T.card : ℝ) = (T.image supportIdeal).card := by
          rw [Finset.card_image_of_injOn hinj]
      _ ≤ (idealsUpTo F Y).card := by exact_mod_cast Finset.card_le_card himg
      _ ≤ B * Y := hcount Y hY0
  have hfib : ∀ s ∈ T, ((hC' ↑(s ∪ u)).1.toFinset).card ≤ C' := fun s _ => by
    rw [← Set.ncard_eq_toFinset_card _ (hC' ↑(s ∪ u)).1]
    exact (hC' _).2
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hle
  have hbu := (Finset.card_biUnion_le).trans (Finset.sum_le_card_nsmul _ _ _ hfib)
  rw [smul_eq_mul] at hbu
  have hC0 : (0 : ℝ) ≤ C' := Nat.cast_nonneg _
  calc _ ≤ ((T.card * C' : ℕ) : ℝ) := by exact_mod_cast hle.trans hbu
    _ = T.card * C' := by push_cast; ring
    _ ≤ B * Y * C' := mul_le_mul_of_nonneg_right hTc hC0
    _ ≤ (C' + 1) * B * Y := by nlinarith
    _ = _ := by rw [hY]; ring

theorem card_sample_intersection_le (S : Finset (PrimeIdeal F))
    (hS : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) :
    ∃ A : ℝ, 0 < A ∧ ∀ (X : ℕ) (P : Finset (PrimeIdeal F)) (l : ℕ),
      ({a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧
          l ≤ (P ∩ supportFinset S a).card}.ncard : ℝ) ≤
        A * X * (∑ p ∈ P, (primeNorm p)⁻¹) ^ l / l.factorial := by
  obtain ⟨A, hA, hcount⟩ := card_sample_supports_le S hS
  refine ⟨A, hA, fun X P l => ?_⟩
  set R := (sample_finite (F := F) X).toFinset with hR
  have hsub : {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧
      l ≤ (P ∩ supportFinset S a).card} ⊆ ↑((P.powersetCard l).biUnion fun u =>
        R.filter fun a => u ⊆ supportFinset S a) := by
    rintro a ⟨ha, hl⟩
    obtain ⟨u, hu, hcard⟩ := Finset.exists_subset_card_eq hl
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨u, ?_, ?_⟩)
    · exact Finset.mem_powersetCard.mpr ⟨hu.trans Finset.inter_subset_left, hcard⟩
    · exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ha,
        hu.trans Finset.inter_subset_right⟩
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hle
  have hterm : ∀ u ∈ P.powersetCard l, ((R.filter fun a => u ⊆ supportFinset S a).card : ℝ) ≤
      A * X * ∏ p ∈ u, (primeNorm p)⁻¹ := by
    intro u _
    have he : (↑(R.filter fun a => u ⊆ supportFinset S a) : Set (SquareClass F)) =
        {a | a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ u ⊆ supportFinset S a} := by
      ext a
      rw [Finset.coe_filter]
      show (a ∈ R ∧ _) ↔ (a ∈ sample (Set.univ : Set (SquareClass F)) X ∧ _)
      rw [hR, Set.Finite.mem_toFinset]
    rw [← Set.ncard_coe_finset, he]
    refine (hcount X u).trans_eq ?_
    rw [supportNorm, norm_supportIdeal, Finset.prod_inv_distrib, div_eq_mul_inv]
  have hsym := sum_powersetCard_prod_le P (fun p => (primeNorm p)⁻¹)
    (fun p => (inv_pos.mpr (primeNorm_pos p)).le) l
  have hAX : (0 : ℝ) ≤ A * X := by positivity
  calc _ ≤ (((P.powersetCard l).biUnion fun u =>
          R.filter fun a => u ⊆ supportFinset S a).card : ℝ) := by exact_mod_cast hle
    _ ≤ ∑ u ∈ P.powersetCard l, ((R.filter fun a => u ⊆ supportFinset S a).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ u ∈ P.powersetCard l, A * X * ∏ p ∈ u, (primeNorm p)⁻¹ := Finset.sum_le_sum hterm
    _ = A * X * ∑ u ∈ P.powersetCard l, ∏ p ∈ u, (primeNorm p)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ A * X * ((∑ p ∈ P, (primeNorm p)⁻¹) ^ l / l.factorial) :=
        mul_le_mul_of_nonneg_left hsym hAX
    _ = _ := by ring

end B0198.Moment.Arith
