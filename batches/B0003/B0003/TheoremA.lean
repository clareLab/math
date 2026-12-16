import B0003.Decoder.Main
import B0003.Gadget.Main

namespace B0003

open Statements

theorem gadget_good {n : ℕ} (F : CNF) (p q x : Fin n → Bool) (hn : 1 ≤ n) (hF : Exact3 n F)
    (hx : UniqueSolution n F x) (y : Fin (gadgetSize n F.length) → Bool)
    (hy : Legal ⟨gadgetSize n F.length, gadget n F p q, y⟩) :
    1 ≤ ∑ j, sgn (y j) * sgn (lift n F p q x j) := by
  obtain ⟨-, hodd, hex, -, hs, hc, -⟩ := crossGadget n F p q hn hF
  refine surplus_of_close y _ hodd (hy _ hex hodd ⟨hs x hx.1, fun z hz => ?_⟩)
  obtain ⟨x', hx', rfl⟩ := hc z hz
  rw [hx.2 x' hx']

theorem halfRadiusDecoder : HalfRadiusDecoder := by
  intro n F hF
  have hN : 1 ≤ gadgetSize n F.length := by simp only [gadgetSize]; omega
  have H := decodeWith_spec n _ _ (side n F.length) F (gadget n F) id hN
  refine ⟨fun O => (H O).1.trans_eq (by ring), fun O => (H O).2.1, fun O y hy => (H O).2.2.1 y hy,
    fun O x hx hlog => ?_⟩
  by_cases hn : n = 0
  · subst hn
    obtain rfl : x = fun _ => false := funext fun i => i.elim0
    have hs : holds (ext (fun _ : Fin 0 => false)) F = true := hx.1
    simp [decoder, decodeWith, rounds, run_bind, Prog.run, hs]
  have hs := side_def (n := n) F.length
  have hg : gadgetSize n F.length = 2 * side n F.length + 1 := rfl
  refine (H O).2.2.2 x Legal (fun p q => lift n F p q x) hx (fun p q j hj => ?_)
    (fun p q j hj => (crossGadget n F p q (by omega) hF).2.2.2.2.2.2.2.2.1 x j hj.1 hj.2)
    (fun p q y hy => gadget_good F p q x (by omega) hF hx y hy) hlog
  exact (crossGadget n F p q (by omega) hF).2.2.2.2.2.2.2.1 x j (by have := j.isLt; omega)

theorem listBound : ListBound := fun _ _ L y T ok => tags_bound L y T ok

theorem trueTagSurvives : TrueTagSurvives :=
  fun _ _ L y χ Z Z0 Z1 h1 h2 h3 => score_true L y χ Z Z0 Z1 h1 h2 h3

theorem halfRadiusAdmissible : HalfRadiusAdmissible := fun n F O x hF hx hO =>
  (halfRadiusDecoder n F hF).2.2.2 O x hx fun e he =>
    (run_legal _ hO [] e he).resolve_left (by simp)

end B0003
