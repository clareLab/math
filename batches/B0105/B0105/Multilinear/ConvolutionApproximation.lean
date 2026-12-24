module

public import B0105.Multilinear.ConvolutionStep

@[expose] public section

namespace B0105

open B0055
open B0057

open Finset Function Module
open scoped Classical BigOperators ComplexConjugate

noncomputable section

def ConvApproxWith (m l C : ℕ) : Prop :=
  ∀ (K V ι : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    [Fintype ι] [DecidableEq ι] (I : Finset ι) (r : ℕ) (α : Fin r → (ι → V) → K)
    (cs : List ι) (e : ℕ), I.card = m → cs.length = l → cs.Nodup → (∀ c ∈ cs, c ∈ I) →
    (∀ i, IsMultilinear K I (α i)) →
    ∃ (κ : Type) (_ : Fintype κ) (β : κ → (ι → V) → K) (g : (ι → V) → ℂ)
      (G : Finset ((ι → V) → K)) (E : Set (ι → V)),
      Fintype.card κ ≤ polyBound C (r + e) ∧ G.card ≤ polyBound C (r + e) ∧
      (∀ j, IsMultiaffine K I (β j)) ∧ IsCharacterSum β g ∧
      (∀ d ∈ cs.getLast?, ∀ f ∈ G, IsMultiaffine K (I.erase d) f) ∧ (cs = [] → E = ∅) ∧
      IsSaturated G E ∧ #{x | x ∈ E} * Fintype.card K ^ e ≤ Fintype.card (ι → V) ∧
      ∀ x, x ∉ E → ‖((iteratedConvolution cs (zeroIndicator α) x : ℝ) : ℂ) - g x‖ ≤
        ((Fintype.card K : ℝ) ^ e)⁻¹

theorem ConvApproxWith.mono {m l C C' : ℕ} (h : ConvApproxWith m l C) (hC : C ≤ C') :
    ConvApproxWith m l C' := by
  intro K V ι _ _ _ _ _ _ _ I r α cs e hI hl hnd hcs hα
  obtain ⟨κ, _, β, g, G, E, h1, h2, h3⟩ := h K V ι I r α cs e hI hl hnd hcs hα
  exact ⟨κ, inferInstance, β, g, G, E, h1.trans (polyBound_mono hC le_rfl),
    h2.trans (polyBound_mono hC le_rfl), h3⟩

theorem convApproxWith_zero (m : ℕ) : ConvApproxWith m 0 1 := by
  intro K V ι _ _ _ _ _ _ _ I r α cs e hI hl hnd hcs hα
  have hcs0 : cs = [] := List.length_eq_zero_iff.1 hl
  subst hcs0
  refine ⟨Fin r, inferInstance, α, fun x => ∑ v : Fin r → K,
    ((Fintype.card K : ℂ) ^ r)⁻¹ * addCharacter K (∑ i, v i * α i x), ∅, ∅, ?_, ?_,
    fun j => (hα j).isMultiaffine, ⟨Fin r → K, inferInstance,
      fun _ => ((Fintype.card K : ℂ) ^ r)⁻¹, fun v => v, ?_, fun x => rfl⟩,
    fun d hd => by simp at hd, fun _ => rfl, fun x x' _ hx => hx, ?_, fun x _ => ?_⟩
  · simp only [Fintype.card_fin, polyBound, pow_one, one_mul]
    omega
  · simp [polyBound]
  · have hq : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
    simp only [norm_inv, norm_pow, Complex.norm_natCast, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    rw [mul_inv_cancel₀ (pow_ne_zero _ hq.ne')]
  · simp
  · have e1 : ((iteratedConvolution [] (zeroIndicator α) x : ℝ) : ℂ) =
        ∑ v : Fin r → K, ((Fintype.card K : ℂ) ^ r)⁻¹ * addCharacter K (∑ i, v i * α i x) := by
      rw [iteratedConvolution_nil]
      have h1 := indicator_eq_expect_addCharacter_pi (K := K) (fun i => α i x)
      have h2 : zeroIndicator α x = if (fun i => α i x) = 0 then (1 : ℝ) else 0 := by
        unfold zeroIndicator
        refine if_congr ⟨fun h => funext h, fun h i => congr_fun h i⟩ rfl rfl
      rw [h2, h1, expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_fin,
        div_eq_mul_inv, sum_mul, Nat.cast_pow]
      exact sum_congr rfl fun v _ => mul_comm _ _
    rw [e1, sub_self, norm_zero]
    positivity

theorem linear_le_polyBound (a b n : ℕ) : a + b * n ≤ polyBound (a + b + 1) n := by
  unfold polyBound
  have h1 : 1 + n ≤ (1 + n) ^ (a + b + 1) := Nat.le_self_pow (by omega) _
  have h2 : (a + b + 1) * (1 + n) ≤ (a + b + 1) * (1 + n) ^ (a + b + 1) :=
    Nat.mul_le_mul_left _ h1
  nlinarith

theorem nat_bound_of_two {S A B Q q N : ℕ} (hq : 2 ≤ q) (hS : S ≤ A + B)
    (hA : A * (Q * q) ≤ N) (hB : B * (Q * q) ≤ N) : S * Q ≤ N := by
  have a1 : A * Q * 2 ≤ A * Q * q := Nat.mul_le_mul_left _ hq
  have a2 : B * Q * 2 ≤ B * Q * q := Nat.mul_le_mul_left _ hq
  have a3 : S * Q ≤ A * Q + B * Q := by rw [← add_mul]; exact Nat.mul_le_mul_right _ hS
  rw [← mul_assoc] at hA hB
  omega

theorem convApproxWith_succ {m l Cv Cin Cco : ℕ} (hCv : ConvApproxWith (m + 1) l Cv)
    (hIn : InnerApproxWith m Cin) (hCo : DenseColumnsWith m Cco) :
    ∃ C, ConvApproxWith (m + 1) (l + 1) C := by
  set Cs := Cv * (1 + 9) ^ Cv + 9 * Cv
  set Cu := Cs + Cs + 5
  set Cg := Cco * (1 + (Cs + 5)) ^ Cco + (Cs + 5) * Cco
  set Cp := Cin * (1 + Cu) ^ Cin + Cu * Cin
  refine ⟨(Cs + Cs + (Cs * Cu + Cs + Cu)) + (Cg + (Cp + (Cs * Cu + Cs + Cu))), ?_⟩
  intro K V ι _ _ _ _ _ _ _ I r α cs e hI hl hnd hcs hα
  have hne : cs ≠ [] := fun h' => by simp [h'] at hl
  obtain ⟨cs₀, c, rfl⟩ : ∃ cs₀ c, cs = cs₀ ++ [c] :=
    ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
  have hnd'' : (c :: cs₀).Nodup := by
    have h' := List.nodup_append_comm.1 hnd
    simpa using h'
  obtain ⟨hc₀, hnd₀⟩ := List.nodup_cons.1 hnd''
  have hcI : c ∈ I := hcs c (by simp)
  have hcs₀ : ∀ d ∈ cs₀, d ∈ I := fun d hd => hcs d (by simp [hd])
  have hl₀ : cs₀.length = l := by simpa using hl
  have hIc : (I.erase c).card = m := by rw [card_erase_of_mem hcI, hI, Nat.add_sub_cancel]
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hqR : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast hq2
  have hqpos : (0 : ℝ) < Fintype.card K := by linarith
  have ha9 : r + (2 * e + 6) ≤ polyBound 9 (r + e) :=
    le_trans (by omega) (linear_le_polyBound 6 2 (r + e))
  have ha4 : e + 3 ≤ polyBound 5 (r + e) :=
    le_trans (by omega) (linear_le_polyBound 3 1 (r + e))
  obtain ⟨κ, _, β, g, G₀, E, hκ, hG₀, hβ, hg, hG₀m, hE0, hEs, hEc, hfg⟩ :=
    hCv K V ι I r α cs₀ (2 * e + 6) hI hl₀ hnd₀ hcs₀ hα
  set θ : ℝ := ((Fintype.card K : ℝ) ^ (e + 3))⁻¹ with hθ
  have hθpos : 0 < θ := by positivity
  have hY : ∃ (FY : Finset ((ι → V) → K)) (Y : Set (ι → V)),
      FY.card ≤ polyBound Cg (r + e) ∧ (∀ f ∈ FY, IsMultiaffine K (I.erase c) f) ∧
      IsSaturated FY Y ∧ #{x | x ∈ Y} * Fintype.card K ^ (e + 2) ≤ Fintype.card (ι → V) ∧
      ∀ x, θ * Fintype.card V ≤ #{t | update x c t ∈ E} → x ∈ Y := by
    by_cases hcs₀e : cs₀ = []
    · have hE : E = ∅ := hE0 hcs₀e
      refine ⟨∅, ∅, by simp, by simp, fun _ _ _ h' => h', by simp, fun x hx => ?_⟩
      have h0 : #{t | update x c t ∈ E} = 0 := by
        rw [hE]
        simp
      rw [h0, Nat.cast_zero] at hx
      have : 0 < θ * Fintype.card V := mul_pos hθpos (by exact_mod_cast Fintype.card_pos)
      linarith
    · set d := cs₀.getLast hcs₀e
      have hdI : d ∈ I := hcs₀ d (List.getLast_mem hcs₀e)
      have hdc : d ≠ c := fun h' => hc₀ (h' ▸ List.getLast_mem hcs₀e)
      have hcd : c ∈ I.erase d := mem_erase.2 ⟨hdc.symm, hcI⟩
      have hId : (I.erase d).card = m := by
        rw [card_erase_of_mem hdI, hI, Nat.add_sub_cancel]
      have hG₀d : ∀ f ∈ G₀, IsMultiaffine K (I.erase d) f :=
        hG₀m d (List.getLast?_eq_some_getLast hcs₀e)
      obtain ⟨F, hFc, hFm, Y₀, Y, hY₀s, hYs, hY₀, hYX, hgap⟩ :=
        hCo K V ι (I.erase d) c G₀ E θ (e + 3) hId hcd hG₀d hEs
      refine ⟨F, Y, ?_, fun f hf => (hFm f hf).mono (erase_subset_erase c (erase_subset d I)),
        hYs, ?_, hYX⟩
      · refine hFc.trans ?_
        exact polyBound_comp (polyBound_add (hG₀.trans (polyBound_comp (C₂ := Cv) ha9)) ha4)
      · have hm1 : (#{x | x ∈ Y₀} : ℝ) * θ ≤ #{x | x ∈ E} :=
          card_mul_le_of_dense_columns hY₀
        have hm2 : #{x | x ∈ Y₀} * Fintype.card K ^ (e + 3) ≤ Fintype.card (ι → V) := by
          have hq3 : (0 : ℝ) < (Fintype.card K : ℝ) ^ (e + 3) := by positivity
          have h1 : (#{x | x ∈ Y₀} : ℝ) ≤ #{x | x ∈ E} * (Fintype.card K : ℝ) ^ (e + 3) := by
            have h' := mul_le_mul_of_nonneg_right hm1 hq3.le
            rwa [mul_assoc, hθ, inv_mul_cancel₀ hq3.ne', mul_one] at h'
          have h2 : (#{x | x ∈ E} : ℝ) * (Fintype.card K : ℝ) ^ (2 * e + 6) ≤
              Fintype.card (ι → V) := by exact_mod_cast hEc
          have h3 : (#{x | x ∈ Y₀} : ℝ) * (Fintype.card K : ℝ) ^ (e + 3) ≤
              Fintype.card (ι → V) :=
            calc (#{x | x ∈ Y₀} : ℝ) * (Fintype.card K : ℝ) ^ (e + 3) ≤
                  #{x | x ∈ E} * (Fintype.card K : ℝ) ^ (e + 3) *
                    (Fintype.card K : ℝ) ^ (e + 3) := mul_le_mul_of_nonneg_right h1 hq3.le
              _ = #{x | x ∈ E} * (Fintype.card K : ℝ) ^ (2 * e + 6) := by ring
              _ ≤ Fintype.card (ι → V) := h2
          exact_mod_cast h3
        have hsub : #{x | x ∈ Y} ≤ #{x | x ∈ Y ∧ x ∉ Y₀} + #{x | x ∈ Y₀} := by
          refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
          simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
          by_cases h' : x ∈ Y₀
          · exact Or.inr h'
          · exact Or.inl ⟨hx, h'⟩
        have hp : Fintype.card K ^ (e + 3) = Fintype.card K ^ (e + 2) * Fintype.card K :=
          pow_succ _ _
        rw [hp] at hgap hm2
        exact nat_bound_of_two hq2 hsub hgap hm2
  obtain ⟨FY, Y, hFYc, hFYm, hYs, hYc, hYX⟩ := hY
  have hfg' : ∀ x, x ∉ E → ‖((iteratedConvolution cs₀ (zeroIndicator α) x : ℝ) : ℂ) - g x‖ ≤
      ((Fintype.card K : ℝ) ^ (2 * e + 6))⁻¹ := hfg
  obtain ⟨κ', _, β', g', G, E', hκ', hGc, hβ', hg', hGm, hE's, hE'c, happrox⟩ :=
    exists_convolution_step hIn I hcI hIc β hβ hg
      (iteratedConvolution_nonneg cs₀ (zeroIndicator_nonneg α))
      (iteratedConvolution_le_one cs₀ (zeroIndicator_nonneg α) (zeroIndicator_le_one α))
      E e hfg' FY Y hFYm hYs hYc hYX
  have hs : Fintype.card κ ≤ polyBound Cs (r + e) := hκ.trans (polyBound_comp (C₂ := Cv) ha9)
  have hu : Fintype.card κ + (e + 2 + Fintype.card κ + 1) ≤ polyBound Cu (r + e) :=
    le_trans (by omega) (polyBound_add (polyBound_add hs hs) ha4)
  refine ⟨κ', inferInstance, β', g', G, E', ?_, ?_, hβ', hg', ?_, ?_, hE's, hE'c, ?_⟩
  · rw [hκ']
    refine (polyBound_add (polyBound_add hs hs) (polyBound_mul hs hu)).trans ?_
    exact polyBound_mono (by omega) le_rfl
  · refine hGc.trans ?_
    refine (polyBound_add hFYc (polyBound_add (polyBound_comp (C₂ := Cin) hu)
      (polyBound_mul hs hu))).trans ?_
    exact polyBound_mono (by omega) le_rfl
  · intro d' hd' f hf
    have h' : (cs₀ ++ [c]).getLast? = some c := by simp
    rw [h', Option.mem_def, Option.some_inj] at hd'
    rw [← hd']
    exact hGm f hf
  · intro h'
    exact absurd h' hne
  · intro x hx
    rw [iteratedConvolution_append_singleton]
    exact happrox x hx

theorem denseColumnsWith_zero : DenseColumnsWith 0 0 := by
  intro K V ι _ _ _ _ _ _ _ I c G E θ e hI hc
  rw [card_eq_zero] at hI
  subst hI
  exact absurd hc (notMem_empty c)

theorem convApproxWith_all {m Cin Cco : ℕ} (hIn : InnerApproxWith m Cin)
    (hCo : DenseColumnsWith m Cco) : ∀ l, ∃ C, ConvApproxWith (m + 1) l C
  | 0 => ⟨1, convApproxWith_zero _⟩
  | l + 1 => by
    obtain ⟨C, hC⟩ := convApproxWith_all hIn hCo l
    exact convApproxWith_succ hC hIn hCo

end

end B0105
