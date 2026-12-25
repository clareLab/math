module

public import B0126.Statements.Main
public import B0126.LogRatio.Separation.Characteristic
public import B0126.LogRatio.Construction.Properties
public import B0126.LogRatio.Limits

@[expose] public section

universe u

namespace B0126.LogRatio

open B0126.LogRatio.Construction

theorem log_ratio_separation : B0126.Statements.SeparationLogRatio.{u} := by
  intro p hp
  have := Fact.mk hp
  have hL := tendsto_div_mul_log (p := (p : ℝ))
    (L := fun k => Real.log (Fintype.card (network p k).V))
    (fun k hk => log_card_vertex_ge hk) (fun k hk => log_card_vertex_le hk)
  exact ⟨fun k => network p k, hL, tendsto_ratio (fun k hk => log_card_vertex_ge hk) hL,
    fun k hk => ⟨network_isSimple hk, network_connected hk, fun _ => rfl,
      network_hasLeafTerminals, log_card_vertex_ge hk, fun K _ _ => network_capacity_charP hk K,
      fun K _ _ => network_capacity_charZero hk K, fractionalFlowRate_le hk⟩⟩

end B0126.LogRatio
