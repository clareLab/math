module

public import B0039.Basic

@[expose] public section

namespace B0039

open Filter

noncomputable section

theorem poincareBound_mono {d : ℕ} (G : RegMultigraph d) {X : Type*} [PseudoMetricSpace X]
    {γ γ' : ℝ} (h : PoincareBound G X γ) (hγ : γ ≤ γ') : PoincareBound G X γ' := by
  intro f
  refine (h f).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  refine mul_le_mul_of_nonneg_right hγ ?_
  exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by positivity

theorem not_hasUniformPoincareFamily_of_noHadamardExpanders (hH : NoHadamardExpanders) :
    ¬ HasUniformPoincareFamily := by
  rintro ⟨d, P, G, hd, hN, hP⟩
  choose k hk using hN
  have hG : Tendsto (fun n => Fintype.card (G (k n)).V) atTop atTop :=
    tendsto_atTop_mono hk tendsto_id
  obtain ⟨X, hX⟩ := hH d hd (fun n => G (k n)) hG
  obtain ⟨n, hn⟩ := hX P
  exact hn (hP X (k n))

end

end B0039
