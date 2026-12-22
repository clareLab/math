import Mathlib
import B0001.Statements.LevinReduction
import B0001.Reductions.ConcatSpec
import B0001.Machine.Theorems
import B0001.Reductions.SimulationBasic

noncomputable section

namespace B0001.Concat

open Turing Computability B0001.TM2Block B0001.Univ

def lh_trans (I : Simulator) (cf cs cg : List Bool) : Block UK (Option Bool) :=
  seq lh_load (seq (lh_run I cf) (seq (blk lh_popRes) (seq lh_mv2 (seq (lh_run I cs)
    (seq lh_pair (seq (lh_run I cg) lh_out))))))

theorem lh_trans_run (I : Simulator) (cf cs cg x y1 y2 y3 : List Bool) (t1 t2 t3 Lc m : ℕ)
    (h1 : HaltsWithin (ofWord cf) (x.map bitCode) t1 (y1.map bitCode))
    (h2 : HaltsWithin (ofWord cs) (y1.map bitCode) t2 (y2.map bitCode))
    (h3 : HaltsWithin (ofWord cg) (pairCode x y2) t3 (y3.map bitCode))
    (hL : cf.length + cs.length + cg.length ≤ Lc)
    (hx : x.length ≤ m) (hy1 : y1.length ≤ m) (hy2 : y2.length ≤ m) (hy3 : y3.length ≤ m)
    (ht1 : t1 ≤ m) (ht2 : t2 ≤ m) (ht3 : t3 ≤ m) :
    RunsLe (lh_trans I cf cs cg) none (fun k => if k = UK.inp then x else []) none
      (fun k => if k = UK.out then y3 else []) (lh_T I.a I.d Lc m) := by
  rw [ud_init]
  have r1 := lh_load_run x
  have r2 : RunsLe (lh_run I cf) none
      (⟨[], [], [], ud_zx x, [], [], [], ud_rz x, [], [], [], [], [], []⟩ : ud_St).toS none
      (⟨[], [], [], [], [], true :: ulist (y1.map bitCode), [], ud_rz x, [], [], [], [], [], []⟩ :
        ud_St).toS
      (1 + (I.a * (cf.length + (ulist (x.map bitCode)).length + t1 + 1) ^ I.d +
        (2 * cf.length + 1))) :=
    lh_run_run I cf (x.map bitCode) t1 (y1.map bitCode) h1 _ (by rfl) (by rfl) (by rfl) (by rfl)
  have r3 : RunsLe (blk lh_popRes) none
      (⟨[], [], [], [], [], true :: ulist (y1.map bitCode), [], ud_rz x, [], [], [], [], [], []⟩ :
        ud_St).toS none
      (⟨[], [], [], [], [], ulist (y1.map bitCode), [], ud_rz x, [], [], [], [], [], []⟩ :
        ud_St).toS 1 :=
    lh_popRes_run _ none true (ulist (y1.map bitCode)) (by rfl)
  have r4 : RunsLe lh_mv2 none
      (⟨[], [], [], [], [], ulist (y1.map bitCode), [], ud_rz x, [], [], [], [], [], []⟩ :
        ud_St).toS none
      (⟨[], [], [], ulist (y1.map bitCode), [], [], [], ud_rz x, [], [], [], [], [], []⟩ :
        ud_St).toS
      (4 * (ulist (y1.map bitCode)).length + 2) :=
    lh_mv2_run _ (ulist (y1.map bitCode)) (by rfl) (by rfl) (by rfl)
  have r5 : RunsLe (lh_run I cs) none
      (⟨[], [], [], ulist (y1.map bitCode), [], [], [], ud_rz x, [], [], [], [], [], []⟩ :
        ud_St).toS none
      (⟨[], [], [], [], [], true :: ulist (y2.map bitCode), [], ud_rz x, [], [], [], [], [], []⟩ :
        ud_St).toS
      (1 + (I.a * (cs.length + (ulist (y1.map bitCode)).length + t2 + 1) ^ I.d +
        (2 * cs.length + 1))) :=
    lh_run_run I cs (y1.map bitCode) t2 (y2.map bitCode) h2 _ (by rfl) (by rfl) (by rfl) (by rfl)
  have r6 : RunsLe lh_pair none
      (⟨[], [], [], [], [], true :: ulist (y2.map bitCode), [], ud_rz x, [], [], [], [], [], []⟩ :
        ud_St).toS none
      (⟨[], [], [], ulist (pairCode x y2), [], [], [], [], [], [], [], [], [], []⟩ : ud_St).toS
      (1 + ((2 * (ulist (y2.map bitCode)).length + 1) +
        ((2 * (ud_zy (y2.map bitCode)).length + 1) + (2 * (ud_rz x).length + 1)))) := by
    refine (lh_pair_run _ x (y2.map bitCode) (by rfl) (by rfl) (by rfl) (by rfl)
      (by rfl)).stk ?_
    simp [decodeBits_bitCode]
  have r7 : RunsLe (lh_run I cg) none
      (⟨[], [], [], ulist (pairCode x y2), [], [], [], [], [], [], [], [], [], []⟩ : ud_St).toS
      none
      (⟨[], [], [], [], [], true :: ulist (y3.map bitCode), [], [], [], [], [], [], [], []⟩ :
        ud_St).toS
      (1 + (I.a * (cg.length + (ulist (pairCode x y2)).length + t3 + 1) ^ I.d +
        (2 * cg.length + 1))) :=
    lh_run_run I cg (pairCode x y2) t3 (y3.map bitCode) h3 _ (by rfl) (by rfl) (by rfl) (by rfl)
  have r8 : RunsLe lh_out none
      (⟨[], [], [], [], [], true :: ulist (y3.map bitCode), [], [], [], [], [], [], [], []⟩ :
        ud_St).toS none
      (⟨[], y3, [], [], [], [], [], [], [], [], [], [], [], []⟩ : ud_St).toS
      (1 + ((3 * (ulist (y3.map bitCode)).length + 1) + (2 * (y3.map bitCode).length + 1))) := by
    refine (lh_out_run _ (y3.map bitCode) (by rfl) (by rfl) (by rfl)).stk ?_
    simp [decodeBits_bitCode]
  refine ((r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq r8))))))).stk
    (ud_fin _).symm).mono ?_
  have q1 := lh_Q_le I.a I.d cf.length (ulist (x.map bitCode)).length t1 Lc m
    (by have := lh_len_bits x; omega)
  have q2 := lh_Q_le I.a I.d cs.length (ulist (y1.map bitCode)).length t2 Lc m
    (by have := lh_len_bits y1; omega)
  have q3 := lh_Q_le I.a I.d cg.length (ulist (pairCode x y2)).length t3 Lc m
    (by have := lh_len_pair x y2; omega)
  have e1 := lh_len_bits y1
  have e2 := lh_len_bits y2
  have e3 := lh_len_bits y3
  have e4 := ud_len_zy (y2.map bitCode)
  have e5 := ud_len_rz x
  simp only [List.length_map] at e4 ⊢
  unfold lh_T
  omega

theorem basicSpec : BasicSpec :=
  ⟨lh_runs1_of_poly (idComputableInPolyTime (encodingList Bool).encode),
    lh_runs2_of_poly lh_projRPoly⟩

theorem transportSpec : TransportSpec := by
  intro cf cs cg q f s g hf hs hg
  have hf' : ∀ x, HaltsWithin (ofWord cf) (x.map bitCode) (q.eval x.length)
      ((f x).map bitCode) := fun x => (haltsWithin_iff _ _ _ _).1 (hf x)
  have hs' : ∀ x, HaltsWithin (ofWord cs) (x.map bitCode) (q.eval x.length)
      ((s x).map bitCode) := fun x => (haltsWithin_iff _ _ _ _).1 (hs x)
  have hg' : ∀ x y, HaltsWithin (ofWord cg) (pairCode x y) (q.eval (x.length + y.length))
      ((g (x, y)).map bitCode) := fun x y => (haltsWithin_iff _ _ _ _).1 (hg x y)
  have hrun : ∀ x : List Bool, RunsLe (lh_trans universalSimulator cf cs cg) none
      (fun k => if k = UK.inp then x else []) none
      (fun k => if k = UK.out then g (x, s (f x)) else [])
      ((lh_P universalSimulator.a universalSimulator.d (cf.length + cs.length + cg.length)
        (lh_M q)).eval x.length) := by
    intro x
    rw [lh_P_eval]
    have l1 := lh_out_le (hf' x)
    have l2 := lh_out_le (hs' (f x))
    have l3 := lh_out_le (hg' x (s (f x)))
    simp only [List.length_map] at l1 l2 l3
    obtain ⟨b1, b2, b3, b4⟩ := lh_M_bounds q x.length (f x).length (s (f x)).length l1
      (by omega)
    exact lh_trans_run universalSimulator cf cs cg x (f x) (s (f x)) (g (x, s (f x))) _ _ _ _ _
      (hf' x) (hs' (f x)) (hg' x (s (f x))) le_rfl (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  obtain ⟨c, q', hc⟩ := lh_runs1_of_poly (lh_poly _ _ _ hrun)
  exact ⟨c, q', hc⟩

end B0001.Concat
