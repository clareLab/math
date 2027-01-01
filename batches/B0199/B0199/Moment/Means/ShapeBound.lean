module

public import B0199.Moment.Cube.LabelConditions
public import B0199.Moment.Means.ShapeCount

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Filter Topology

variable {D : Datum} {d : LowDatum D} {m : ℕ}

def tripleOf (fr : Shape D d m)
    (x : (fr.TablePosition → fr.TablePosition → fr.TableEntry) × fr.StrictLabel 2) :
    Triple D d m :=
  ⟨fr, x⟩

theorem tripleOf_injOn (fr : Shape D d m) (s : Set (Triple D d m)) :
    Set.InjOn (tripleOf fr) (tripleOf fr ⁻¹' s) :=
  fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2

open scoped Classical in
theorem card_filter_fst_eq (J : Finset (Triple D d m)) (fr : Shape D d m) :
    (J.filter fun j : Triple D d m => j.1 = fr).card =
      (J.preimage (tripleOf fr) (tripleOf_injOn fr _)).card := by
  classical
  refine (Finset.card_bij (fun x _ => (⟨fr, x⟩ : Triple D d m)) ?_ ?_ ?_).symm
  · intro x hx
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_preimage.1 hx, rfl⟩
  · intro x _ y _ h
    exact eq_of_heq (Sigma.mk.inj h).2
  · intro j hj
    obtain ⟨hjJ, hj1⟩ := Finset.mem_filter.1 hj
    obtain ⟨a, x⟩ := j
    have hj1' : a = fr := hj1
    subst hj1'
    exact ⟨x, Finset.mem_preimage.2 hjJ, rfl⟩

theorem multiplicity_le {Cp r : ℕ} {c1 b : ℝ} (hb : 0 ≤ b) (hc1 : 0 ≤ c1)
    (hr : (r : ℝ) ≤ c1 * (1 + b)) :
    ((Cp ^ ((1 + r) ^ 2) * Cp ^ (1 + r) : ℕ) : ℝ) ≤
      Real.exp (2 * Real.log (Cp + 1) * (1 + c1) ^ 2 * (1 + b) ^ 3) := by
  have hle : 1 + r ≤ (1 + r) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h1 : Cp ^ ((1 + r) ^ 2) * Cp ^ (1 + r) ≤ (Cp + 1) ^ (2 * (1 + r) ^ 2) := by
    rw [two_mul, pow_add (Cp + 1)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ _) _)
      ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (by omega) hle))
  have hN : (((2 * (1 + r) ^ 2 : ℕ) : ℝ)) ≤ 2 * (1 + c1) ^ 2 * (1 + b) ^ 3 := by
    have e1 : (1 + (r : ℝ)) ≤ (1 + c1) * (1 + b) := by nlinarith
    have e2 : (1 + (r : ℝ)) ^ 2 ≤ ((1 + c1) * (1 + b)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) e1 2
    have e3 : (1 + b) ^ 2 ≤ (1 + b) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have e4 : (1 + c1) ^ 2 * (1 + b) ^ 2 ≤ (1 + c1) ^ 2 * (1 + b) ^ 3 :=
      mul_le_mul_of_nonneg_left e3 (by positivity)
    push_cast
    nlinarith
  have hlog : 0 ≤ Real.log ((Cp : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg Cp : (0 : ℝ) ≤ Cp)])
  calc ((Cp ^ ((1 + r) ^ 2) * Cp ^ (1 + r) : ℕ) : ℝ)
      ≤ (((Cp + 1) ^ (2 * (1 + r) ^ 2) : ℕ) : ℝ) := by exact_mod_cast h1
    _ = Real.exp (Real.log ((Cp + 1 : ℕ) : ℝ) * ((2 * (1 + r) ^ 2 : ℕ) : ℝ)) := by
        rw [← pow_eq_exp (p := Cp + 1) (by omega)]
        norm_cast
    _ ≤ Real.exp (2 * Real.log (Cp + 1) * (1 + c1) ^ 2 * (1 + b) ^ 3) := by
        refine Real.exp_le_exp.2 ?_
        push_cast at hN ⊢
        nlinarith [mul_le_mul_of_nonneg_left hN hlog]

theorem shapeWeight_of (hCF : Arith.CharacterFibres) (hcount : Arith.CocycleCountP)
    (hSM : Arith.SupportMomentsP) (hGD : Arith.GridDecompositionP) (hES : Arith.EnlargedSetSpec)
    (htame : Local.TameGeneratorP)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hfacts : StrictLabelFactsP) (hζ : Main.ZetaSpec) (hlat : Main.LowLatticesSpec)
    (hcol : Main.LowColumnsSpec) : ShapeWeight := by
  intro D d R m _ hm
  classical
  obtain ⟨CG, E, hGev⟩ := gridFacts_of hGD hSM hlat hcol hζ hcount hES htame D m hm
  have hreg := regConstK_spec hSM hlat hcol hζ hcount hES D m hm
  obtain ⟨Cp, hCp⟩ := pairs_card_le hfacts D d m
  obtain ⟨E', -, -, -, -, htau, -⟩ := hCF D.p D.F D.L (enlargedSet D) (hES D).2.1
  have hCFE := (htau (zetaL D) (selTau D) (hζ D)
    (fun q hq _ => (htame D q (fun h => hq ((hES D).2.1 q h))).1)).2
  set c1 := |(regConst D).1| with hc1
  set C₀ := (regConstK D m).1 with hC₀
  set K1 : ℝ := 2 * Real.log (Cp + 1) * (1 + c1) ^ 2 with hK1
  refine ⟨K1 + E' + m * C₀ + |CG|, ?_⟩
  filter_upwards [hGev, eventually_ge_atTop (Real.exp 1),
    tendsto_loglog.eventually_ge_atTop 0] with H hG hH hb
  intro J hJ
  set b := Real.log (Real.log H) with hbdef
  set X := (1 + b) ^ 3 with hX
  set Sh := J.image Sigma.fst with hSh
  have hsum1 : ∑ j ∈ J, paddedCard j.1 =
      ∑ fr ∈ Sh, ((J.filter fun j => j.1 = fr).card : ℝ) * paddedCard fr := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Sigma.fst) (t := Sh)
      (fun j hj => Finset.mem_image_of_mem _ hj)]
    refine Finset.sum_congr rfl fun fr _ => ?_
    calc ∑ j ∈ J.filter (fun j => j.1 = fr), paddedCard j.1
        = ∑ j ∈ J.filter (fun j => j.1 = fr), paddedCard fr :=
          Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
      _ = ((J.filter fun j => j.1 = fr).card : ℝ) * paddedCard fr := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hmult : ∀ fr ∈ Sh, ((J.filter fun j => j.1 = fr).card : ℝ) ≤ Real.exp (K1 * X) := by
    intro fr hfr
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.1 hfr
    obtain ⟨-, -, t₀, ht₀⟩ := hJ j₀ hj₀
    have hr := inactive_card_le htame hES hsec hCF hb ht₀
    let P : Finset ((j₀.1.TablePosition → j₀.1.TablePosition → j₀.1.TableEntry) ×
        j₀.1.StrictLabel 2) := J.preimage (tripleOf j₀.1) (tripleOf_injOn j₀.1 _)
    have hP := hCp j₀.1 P (by
      intro x hx
      have hx' : (⟨j₀.1, x⟩ : Triple D d m) ∈ J := Finset.mem_preimage.1 hx
      obtain ⟨-, -, t, ht⟩ := hJ _ hx'
      exact ⟨t, ht.2.2.1⟩)
    rw [card_filter_fst_eq]
    calc ((P.card : ℕ) : ℝ)
        ≤ ((Cp ^ ((1 + j₀.1.inactive.card) ^ 2) * Cp ^ (1 + j₀.1.inactive.card) : ℕ) : ℝ) := by
          exact_mod_cast hP
      _ ≤ Real.exp (K1 * X) := multiplicity_le hb (abs_nonneg _) hr
  have hgood : ∀ fr ∈ Sh, IsGoodShape H R fr := by
    intro fr hfr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hfr
    obtain ⟨hH1, hR1, t, ht⟩ := hJ j hj
    obtain ⟨-, -, hbase, -, hgd⟩ := ht
    refine ⟨hH1, hR1, t, hbase.1, ?_, hgd.2.1⟩
    rw [← hH1]
    exact hbase.2.2.2.1
  have hsh := shapes_sum_le hG hCFE htame hES hsec hm hb hreg.1 Sh hgood
  have hXpos : 1 ≤ X := one_le_pow₀ (by linarith)
  have hbX : b ≤ X := (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (by linarith) (by norm_num))
  have hb3 : b ^ 3 ≤ X := pow_le_pow_left₀ hb (by linarith) 3
  have hE' : (E' : ℝ) ≤ Real.exp (E' * X) := by
    have h1 : (E' : ℝ) ≤ Real.exp E' := by linarith [Real.add_one_le_exp (E' : ℝ)]
    exact h1.trans (Real.exp_le_exp.2 (le_mul_of_one_le_right (Nat.cast_nonneg _) hXpos))
  have hC0b : (C₀ * b) ^ m ≤ Real.exp (m * C₀ * X) := by
    have h0 : 0 ≤ C₀ * b := mul_nonneg hreg.1.le hb
    have h1 : C₀ * b ≤ Real.exp (C₀ * b) := by linarith [Real.add_one_le_exp (C₀ * b)]
    calc (C₀ * b) ^ m ≤ Real.exp (C₀ * b) ^ m := pow_le_pow_left₀ h0 h1 m
      _ = Real.exp (m * (C₀ * b)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (m * C₀ * X) := by
          refine Real.exp_le_exp.2 ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbX hreg.1.le)
            (Nat.cast_nonneg _)
  have hCG : Real.exp (CG * b ^ 3) ≤ Real.exp (|CG| * X) := by
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (le_abs_self CG)
      (pow_nonneg hb 3)).trans (mul_le_mul_of_nonneg_left hb3 (abs_nonneg _)))
  have hsc : H ≤ sc D H := le_sc hζ D hH
  have hH1 : 1 < H := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) hH
  have hpc : ∀ fr ∈ Sh, 0 ≤ paddedCard fr := fun fr _ => Nat.cast_nonneg _
  have hA : (E' : ℝ) * (C₀ * b) ^ m ≤ Real.exp (E' * X) * Real.exp (m * C₀ * X) :=
    mul_le_mul hE' hC0b (pow_nonneg (mul_nonneg hreg.1.le hb) m) (Real.exp_pos _).le
  have hB : H * Real.exp (CG * b ^ 3) ≤ sc D H * Real.exp (|CG| * X) :=
    mul_le_mul hsc hCG (Real.exp_pos _).le (sc_pos H hH1).le
  calc ∑ j ∈ J, paddedCard j.1
      = ∑ fr ∈ Sh, ((J.filter fun j => j.1 = fr).card : ℝ) * paddedCard fr := hsum1
    _ ≤ ∑ fr ∈ Sh, Real.exp (K1 * X) * paddedCard fr :=
        Finset.sum_le_sum fun fr hfr => mul_le_mul_of_nonneg_right (hmult fr hfr) (hpc fr hfr)
    _ = Real.exp (K1 * X) * ∑ fr ∈ Sh, paddedCard fr := by rw [Finset.mul_sum]
    _ ≤ Real.exp (K1 * X) * (E' * (C₀ * b) ^ m * (H * Real.exp (CG * b ^ 3))) :=
        mul_le_mul_of_nonneg_left hsh (Real.exp_pos _).le
    _ ≤ Real.exp (K1 * X) * ((Real.exp (E' * X) * Real.exp (m * C₀ * X)) *
          (sc D H * Real.exp (|CG| * X))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hA hB ?_ ?_) (Real.exp_pos _).le
        · exact mul_nonneg (by linarith) (Real.exp_pos _).le
        · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    _ = sc D H * Real.exp ((K1 + E' + m * C₀ + |CG|) * X) := by
        rw [show (K1 + E' + m * C₀ + |CG|) * X = K1 * X + E' * X + m * C₀ * X + |CG| * X by
          ring, Real.exp_add, Real.exp_add, Real.exp_add]
        ring

end B0199.Moment.Means
