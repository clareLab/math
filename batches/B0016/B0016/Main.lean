module

public import B0016.Main.Correct
public import B0016.Poly.Reduction

@[expose] public section

namespace B0016

open B0016.Statements

def StagesPoly : Prop :=
  (∀ (q : Polynomial ℕ) (s₀ N₀ : ℕ), Poly.PolyMap serCNF Poly.serTab (Poly.tabRedG q s₀ N₀)) ∧
    Poly.PolyMap Poly.serTab Poly.serKP (fun x => (x.1, Poly.nest x.1 x.2.1 x.2.2))

def LeavesSound : Prop :=
  ∀ (q : Polynomial ℕ) (A : Approximator) (s₀ N₀ : ℕ) (G : CNF), G ≠ [] → [] ∉ G →
    LeafSound q A s₀ N₀ G

theorem sqrtAdvantageToSD_of (hP : StagesPoly) (hL : LeavesSound) : SqrtAdvantageToSD := by
  intro c N₀ hc q
  obtain ⟨s₀, hy⟩ := red_yes c hc N₀
  refine ⟨red q s₀ N₀ 0, Poly.red_poly_of_tab 0 (hP.1 q s₀ N₀) hP.2,
    Poly.red_size_of_tab 0 (hP.1 q s₀ N₀) hP.2,
    fun A hq hA G => ⟨fun hS => ?_, fun hS => ?_⟩⟩
  · exact hy q 0 A G hq hA hS (hL q A s₀ N₀ G)
  · exact red_no q s₀ N₀ 0 A G hq hS (hL q A s₀ N₀ G)

end B0016
