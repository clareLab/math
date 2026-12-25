module

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

namespace B0079

open SimpleGraph

variable {V : Type*} {H : SimpleGraph V}

def walkUp (u : ℕ → V) (hadj : ∀ k, H.Adj (u k) (u (k + 1))) :
    (k m : ℕ) → H.Walk (u k) (u (k + m))
  | _, 0 => Walk.nil
  | k, m + 1 => Walk.cons (hadj k) ((walkUp u hadj (k + 1) m).copy rfl (congrArg u (by omega)))

theorem length_walkUp (u : ℕ → V) (hadj : ∀ k, H.Adj (u k) (u (k + 1))) (k m : ℕ) :
    (walkUp u hadj k m).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [walkUp, ih]

theorem support_walkUp (u : ℕ → V) (hadj : ∀ k, H.Adj (u k) (u (k + 1))) (k m : ℕ) :
    (walkUp u hadj k m).support = (List.range (m + 1)).map fun i => u (k + i) := by
  induction m generalizing k with
  | zero => simp [walkUp]
  | succ m ih =>
    rw [walkUp, Walk.support_cons, Walk.support_copy, ih]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    rw [show k + 1 + i = k + (i + 1) by omega]

theorem edges_walkUp (u : ℕ → V) (hadj : ∀ k, H.Adj (u k) (u (k + 1))) (k m : ℕ) :
    (walkUp u hadj k m).edges = (List.range m).map fun i => s(u (k + i), u (k + i + 1)) := by
  induction m generalizing k with
  | zero => simp [walkUp]
  | succ m ih =>
    rw [walkUp, Walk.edges_cons, Walk.edges_copy, ih]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    rw [show k + 1 + i = k + (i + 1) by omega]

theorem egirth_le_of_cycle {n : ℕ} (hn : 2 ≤ n) (v : Fin (n + 1) → V)
    (hv : Function.Injective v) (hadj : ∀ k, H.Adj (v k) (v (k + 1))) :
    H.egirth ≤ (n + 1 : ℕ) := by
  let u : ℕ → V := fun k => v ⟨k % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  have hu : ∀ k, H.Adj (u k) (u (k + 1)) := by
    intro k
    have e : (⟨k % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ + 1 : Fin (n + 1)) =
        ⟨(k + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
      ext
      rw [Fin.val_add, Fin.val_one', ← Nat.add_mod]
    have := hadj ⟨k % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
    rwa [e] at this
  have huinj : ∀ a b, a ≤ n → b ≤ n → u a = u b → a = b := by
    intro a b ha hb h
    have h' := congrArg Fin.val (hv h)
    simp only at h'
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  have hend : u (1 + n) = u 0 := by
    refine congrArg v (Fin.ext ?_)
    show (1 + n) % (n + 1) = 0 % (n + 1)
    rw [Nat.add_comm, Nat.mod_self, Nat.zero_mod]
  have key : ∀ x, x ≤ n → u (1 + x) = u (if x = n then 0 else 1 + x) := by
    intro x _
    by_cases hxn : x = n
    · rw [hxn]
      simp [hend]
    · simp [hxn]
  let P : H.Walk (u 1) (u 0) := (walkUp u hu 1 n).copy rfl hend
  have hP : P.IsPath := by
    rw [Walk.isPath_def, Walk.support_copy, support_walkUp]
    refine List.Nodup.map_on (fun a ha b hb h => ?_) List.nodup_range
    simp only [List.mem_range] at ha hb
    have h' : u (if a = n then 0 else 1 + a) = u (if b = n then 0 else 1 + b) := by
      rw [← key a (by omega), ← key b (by omega)]
      exact h
    have := huinj (if a = n then 0 else 1 + a) (if b = n then 0 else 1 + b)
      (by split_ifs <;> omega) (by split_ifs <;> omega) h'
    split_ifs at this <;> omega
  have hnot : s(u 0, u 1) ∉ P.edges := by
    rw [Walk.edges_copy, edges_walkUp, List.mem_map]
    rintro ⟨i, hi, he⟩
    rw [List.mem_range] at hi
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := huinj (1 + i) 0 (by omega) (by omega) h1
      omega
    · have hi0 := huinj (1 + i) 1 (by omega) (by omega) h1
      have := huinj (1 + i + 1) 0 (by omega) (by omega) h2
      omega
  have hC : (Walk.cons (hu 0) P).IsCycle := (Walk.cons_isCycle_iff P (hu 0)).mpr ⟨hP, hnot⟩
  have hlen : (Walk.cons (hu 0) P).length = n + 1 := by
    simp [P, length_walkUp]
  calc H.egirth ≤ (Walk.cons (hu 0) P).length := hC.egirth_le_length
    _ = (n + 1 : ℕ) := by rw [hlen]

end B0079
