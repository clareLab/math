module

public import SelbergOrthogonality.GapTwo.StdLocalTube

@[expose] public section

noncomputable section

open Real Complex Set Filter MeasureTheory Finset
open scoped Topology ComplexConjugate

namespace Selberg.GapTwo.Std

theorem extend_localStrip {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | 1<s.re})
    (hLoc : ∀ S : ℝ, 3<S → ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (sStrip S) ∧
      ∀ s∈sStrip S, 1<s.re → G s = F s) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ s : ℂ, 1<s.re → G s = F s := by
  classical
  choose G hG heq using fun n : ℕ => hLoc ((n:ℝ)+4) (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 3<(n:ℝ)+4)
  have hcoh : ∀ m n : ℕ, ∀ s∈sStrip ((m:ℝ)+4), s∈sStrip ((n:ℝ)+4) → G m s = G n s := by
    intro m n s hsm hsn
    set U := sStrip ((m:ℝ)+4) ∩ sStrip ((n:ℝ)+4) with hU
    have hUo : IsOpen U := (isOpen_sStrip _).inter (isOpen_sStrip _)
    have hUc : IsPreconnected U := ((convex_sStrip _).inter (convex_sStrip _)).isPreconnected
    have hGm := (hG m).mono (inter_subset_left : U⊆sStrip ((m:ℝ)+4))
    have hGn := (hG n).mono (inter_subset_right : U⊆sStrip ((n:ℝ)+4))
    set z : ℂ := ((5/4:ℝ):ℂ) with hz
    have hzS : ∀ n : ℕ, z∈sStrip ((n:ℝ)+4) := by
      intro n
      refine ⟨?_,?_⟩
      · rw [Metric.mem_ball,dist_zero_right,hz,norm_real,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
        linarith [Nat.cast_nonneg (α:=ℝ) n]
      · change z.re<3/2
        rw [hz,ofReal_re]
        norm_num
    have hzU : z∈U := ⟨hzS m,hzS n⟩
    have hev : G m =ᶠ[𝓝 z] G n := by
      have ho : IsOpen (U∩{s:ℂ|1<s.re}) := hUo.inter (isOpen_lt continuous_const continuous_re)
      have hz1 : 1<z.re := by rw [hz,ofReal_re]; norm_num
      filter_upwards [ho.mem_nhds ⟨hzU,hz1⟩] with w hw
      exact (heq m w hw.1.1 hw.2).trans (heq n w hw.1.2 hw.2).symm
    exact (hGm.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq (hGn.analyticOnNhd hUo) hUc hzU hev ⟨hsm,hsn⟩
  set N := fun s : ℂ => ⌈‖s‖⌉₊ with hN
  have hNs : ∀ s : ℂ, s.re<3/2 → s∈sStrip ((N s:ℝ)+4) := by
    intro s hs
    refine ⟨?_,hs⟩
    rw [Metric.mem_ball,dist_zero_right,hN]
    linarith [Nat.le_ceil ‖s‖]
  set G₀ := fun s : ℂ => if s.re<3/2 then G (N s) s else F s with hG₀
  have hG₀_eq : ∀ n : ℕ, ∀ s∈sStrip ((n:ℝ)+4), G₀ s = G n s := by
    intro n s hs
    have hs' : s.re<3/2 := hs.2
    change (if s.re<3/2 then G (N s) s else F s) = _
    rw [ite_eq_left hs']
    exact hcoh (N s) n s (hNs s hs') hs
  have hG₀_F : ∀ s : ℂ, 1<s.re → G₀ s = F s := by
    intro s hs
    change (if s.re<3/2 then G (N s) s else F s) = _
    split_ifs with hlt
    · exact heq (N s) s (hNs s hlt) hs
    · rfl
  refine ⟨G₀,fun s => ?_,hG₀_F⟩
  by_cases hs : s.re<3/2
  · exact ((hG (N s)).congr (fun x hx => hG₀_eq (N s) x hx)).differentiableAt ((isOpen_sStrip _).mem_nhds (hNs s hs))
  · have hs' : 1<s.re := by linarith
    exact (hF.congr (fun x hx => hG₀_F x hx)).differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hs')

end Selberg.GapTwo.Std
