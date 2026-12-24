module
public import SelbergOrthogonality.GapTwo.StdGlue
public import SelbergOrthogonality.GapTwo.OffSpecLowerTerms
@[expose] public section
noncomputable section
open Real Complex Filter Set Finset
open scoped Topology
namespace Selberg.GapTwo.Std

def lowCoeff (a : Coeff) (f : Phase) (E : Finset ℝ) : Coeff :=
  ⟨fun n => a n * Complex.exp (-(2*π*I) * ((∑ e∈E, f e * (n:ℝ)^e : ℝ):ℂ)), by simp⟩

theorem lowCoeff_empty (a : Coeff) (f : Phase) : lowCoeff a f ∅ = a := by
  ext n
  change a n * Complex.exp (-(2*π*I) * ((∑ e∈(∅:Finset ℝ), f e * (n:ℝ)^e : ℝ):ℂ)) = a n
  simp

theorem lowCoeff_norm (a : Coeff) (f : Phase) (E : Finset ℝ) (n : ℕ) : ‖lowCoeff a f E n‖ = ‖a n‖ := by
  change ‖a n * Complex.exp (-(2*π*I) * ((∑ e∈E, f e * (n:ℝ)^e : ℝ):ℂ))‖ = ‖a n‖
  rw [norm_mul,Complex.norm_exp]
  simp

theorem lowCoeff_summable {a : Coeff} (f : Phase) (E : Finset ℝ) {s : ℂ}
    (h : Summable fun n => ‖LSeries.term a s n‖) : Summable fun n => ‖LSeries.term (lowCoeff a f E) s n‖ := by
  refine h.congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,norm_div,norm_div,lowCoeff_norm]

theorem lowCoeff_insert (a : Coeff) (A : Archimedean) (hd : 0 < A.degree) (f : Phase)
    {E : Finset ℝ} {e : ℝ} (he : e∉E) : lowCoeff a f (insert e E) =
      multCoeff (lowCoeff a f E) A (A.degree*e) (-(2*π*I)*(f e:ℂ)) := by
  classical
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hnp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have heq : rd A n ^ (A.degree*e) = (n:ℝ)^e := by
    unfold rd
    rw [← Real.rpow_mul hnp.le]
    congr 1
    field_simp
  change a n * Complex.exp (-(2*π*I) * ((∑ e'∈insert e E, f e' * (n:ℝ)^e' : ℝ):ℂ)) =
    (a n*Complex.exp (-(2*π*I) * ((∑ e'∈E, f e'*(n:ℝ)^e' : ℝ):ℂ))) *
      Complex.exp (-(2*π*I)*(f e:ℂ)*((rd A n^(A.degree*e):ℝ):ℂ))
  rw [Finset.sum_insert he,heq]
  push_cast
  rw [mul_add,Complex.exp_add]
  ring_nf

theorem lower_family {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (hd : 0 < A.degree) (f : Phase) (S : ℝ) {r C : ℝ} {H : ℂ → ℂ → ℂ}
    (D : TubeData ((2*π*f (1/A.degree)*I):ℂ) S r C H)
    (heq : ∀ s∈sStrip S, ∀ z∈tube ((2*π*f (1/A.degree)*I):ℂ) r, 0<z.re → H s z = smTw a A z s) :
    ∀ E : Finset ℝ, (∀ e∈E, 0<e ∧ e<1/A.degree) → ∃ r' C' : ℝ, ∃ H' : ℂ → ℂ → ℂ,
      TubeData ((2*π*f (1/A.degree)*I):ℂ) S r' C' H' ∧
      ∀ s∈sStrip S, ∀ z∈tube ((2*π*f (1/A.degree)*I):ℂ) r', 0<z.re → H' s z = smTw (lowCoeff a f E) A z s := by
  classical
  intro E
  induction E using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨r,C,H,D,by simpa [lowCoeff_empty] using heq⟩
  | @insert e E he ih =>
    intro hE
    obtain ⟨r',C',H',D',heq'⟩ := ih (fun i hi => hE i (mem_insert_of_mem hi))
    obtain ⟨hep,helt⟩ := hE e (mem_insert_self _ _)
    have hp : 0 < A.degree*e := mul_pos hd hep
    have hp1 : A.degree*e < 1 := by rw [lt_div_iff₀ hd] at helt; nlinarith
    set c : ℂ := -(2*π*I)*(f e:ℂ) with hc
    obtain ⟨C'',D''⟩ := multFamily_data D' hp hp1 c
    refine ⟨r'/2,C'',multFamily (A.degree*e) c H',D'',fun s hs z hz hzr => ?_⟩
    have hAbs : AbsCoeff (lowCoeff a f E) := lowCoeff_summable f E (summable_norm_term h (s:=2) (by norm_num))
    rw [multFamily_eq hAbs hd D' heq' hp hp1 c hs hz hzr,← lowCoeff_insert a A hd f he]

theorem tendsto_smTw_of_summable {b : Coeff} {s : ℂ} (h : Summable fun n => ‖LSeries.term b s n‖)
    {A : Archimedean} (α : ℝ) :
    Tendsto (fun ε => smTw b A (zEps α ε) s) (𝓝[>] 0) (𝓝 (smTw b A (2*π*α*I) s)) := by
  unfold smTw LSeries
  refine tendsto_tsum_of_dominated_convergence (bound := fun n => ‖LSeries.term b s n‖) h (fun n => ?_) ?_
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [LSeries.term_of_ne_zero hn]
    refine Tendsto.div_const (Tendsto.const_mul _ ?_) _
    exact (Complex.continuous_exp.tendsto _).comp (((tendsto_zEps α).mul_const _).neg)
  · filter_upwards [self_mem_nhdsWithin] with ε hε n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [LSeries.term_of_ne_zero hn,norm_div,norm_mul,Complex.norm_exp]
    have hE : (-(zEps α ε*(rd A n:ℂ))).re ≤ 0 := by
      simp only [neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,zEps_re,neg_nonpos]
      exact mul_nonneg hε.le (rd_pos A hn).le
    have h1 := Real.exp_le_one_iff.mpr hE
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) h1

theorem lowCoeff_eq_twist (a : Coeff) (A : Archimedean) (f : Phase) (hα : 0 < f (1/A.degree)) (s : ℂ) :
    smTw (lowCoeff a f (f.support.erase (1/A.degree))) A (2*π*f (1/A.degree)*I) s = twist a f.eval s := by
  classical
  have hm : 1/A.degree ∈ f.support := Finsupp.mem_support_iff.2 hα.ne'
  unfold smTw twist
  congr 1
  funext n
  change (a n * Complex.exp (-(2*π*I)*((∑ e∈f.support.erase (1/A.degree), f e * (n:ℝ)^e:ℝ):ℂ))) *
    Complex.exp (-(2*π*f (1/A.degree)*I*(rd A n:ℂ))) = a n*Complex.exp (-(2*π*I)*(f.eval n:ℂ))
  rw [mul_assoc,← Complex.exp_add]
  unfold Phase.eval Finsupp.sum rd
  rw [← Finset.add_sum_erase _ _ hm]
  push_cast
  ring_nf

theorem lower_terms {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (hd : 0 < A.degree) (f : Phase) (hf : ∀ e∈f.support, 0<e ∧ e≤1/A.degree)
    (hα : 0 < f (1/A.degree)) (S r C : ℝ) (hr : 0<r) (hC : 0<C) (H : ℂ → ℂ → ℂ)
    (hDs : ∀ z∈tube (2*π*f (1/A.degree)*I) r, DifferentiableOn ℂ (fun s=>H s z) (sStrip S))
    (hDz : ∀ s∈sStrip S, DifferentiableOn ℂ (H s) (tube (2*π*f (1/A.degree)*I) r))
    (hB : ∀ s∈sStrip S, ∀ (t : ℝ), 0≤t → ∀ z∈Metric.ball ((2*π*f (1/A.degree)*I)+(t:ℂ)) r, ‖H s z‖≤C*Real.exp (-t/2))
    (hE : ∀ s∈sStrip S, ∀ z∈tube (2*π*f (1/A.degree)*I) r, 0<z.re → H s z=smTw a A z s) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (sStrip S) ∧ ∀ s∈sStrip S, 1<s.re → G s=twist a f.eval s := by
  classical
  set E := f.support.erase (1/A.degree) with hE'
  set α := f (1/A.degree) with hα'
  set z₀ : ℂ := 2*π*α*I with hz₀
  have hEm : ∀ e∈E, 0<e ∧ e<1/A.degree := by
    intro e he
    rw [hE',mem_erase] at he
    exact ⟨(hf e he.2).1,lt_of_le_of_ne (hf e he.2).2 he.1⟩
  have D : TubeData z₀ S r C H := ⟨hr,hC,hDs,hDz,hB⟩
  obtain ⟨r',C',H',D',heq'⟩ := lower_family h hd f S D hE E hEm
  have hz₀mem : z₀∈tube z₀ r' := mem_tube_iff.2 ⟨0,le_rfl,by simpa using D'.hr⟩
  refine ⟨fun s => H' s z₀,D'.hs z₀ hz₀mem,fun s hs hs1 => ?_⟩
  have ht0 := tendsto_zEps α
  have hHcont : ContinuousAt (H' s) z₀ := ((D'.hz s hs).differentiableAt ((tube_open _ _).mem_nhds hz₀mem)).continuousAt
  have ht1 := hHcont.tendsto.comp ht0
  have ht2 := tendsto_smTw_of_summable (lowCoeff_summable f E (summable_norm_term h hs1)) (A:=A) α
  have hev : (fun ε => H' s (zEps α ε)) =ᶠ[𝓝[>] 0] fun ε => smTw (lowCoeff a f E) A (zEps α ε) s := by
    filter_upwards [ht0.eventually ((tube_open _ _).mem_nhds hz₀mem),self_mem_nhdsWithin] with ε hε hpos
    exact heq' s hs _ hε (by rw [zEps_re]; exact hpos)
  rw [lowCoeff_eq_twist a A f hα s] at ht2
  exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)

end Selberg.GapTwo.Std

namespace Selberg.GapTwo

open _root_.Selberg.GapTwo.Std

theorem off_spec {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (ha : a 1 = 1) (hθ : theta A = 0) (hd1 : 1 < A.degree) (hd2 : A.degree < 2)
    (f : Phase) (hf : ∀ e∈f.support, 0<e ∧ e≤1/A.degree)
    (hα : 0 < f (1/A.degree)) (hspec : ¬ Spec a A (f (1/A.degree))) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | 0<s.re} ∧ ∀ s : ℂ, 1<s.re → G s = twist a f.eval s := by
  have hd : 0 < A.degree := by linarith
  obtain ⟨G,hG,heq⟩ := extend_localStrip (twist_differentiableOn h f.eval) (fun S hS => by
    obtain ⟨r,C,hr,hC,H,hDs,hDz,hB,hE⟩ := localTube_extension h ha hθ hd1 hd2 hα hspec hS
    exact lower_terms h hd f hf hα S r C hr hC H hDs hDz hB hE)
  exact ⟨G,hG.differentiableOn,heq⟩

end Selberg.GapTwo
