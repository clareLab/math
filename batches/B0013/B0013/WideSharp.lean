module

public import B0013.WideCount

@[expose] public section

namespace B0013.Wide
open Statements Finset

open Numbered

theorem certificate_upper (d k : Nat) (wide : 3 ≤ d) :
    CertificateBound d k (coefficient d * (k+1)^exponent d) := by
  intro f Y X q a w _ scope cap bad
  obtain ⟨I, inside, away, sz, keep⟩ := fails_on_subcube w ((card_union_le _ _).trans cap) bad
  have b : q.2.card ≤ k := (Nat.le_add_left _ _).trans cap
  exact ⟨I, fun i hi => (mem_union.mp (scope (inside hi))).resolve_right
    (disjoint_left.mp away hi), sz.trans (outer_exponent (by omega) b), keep⟩

def addr (h m : Nat) : TermIndex h m ≃ Fin (m^degree h) :=
  key.trans (finCongr (keys h m))

def disjunction (h m : Nat) : ThreeDNF h m (m^degree h) :=
  fun z _ => (addr h m z, true)

theorem disjunction_spec (h m : Nat) (a : Assignment) :
    Fails (X h m (m^degree h)) (later h m (m^degree h)) (matrix (disjunction h m)).toFinset a ↔
      ∀ i ∈ Y h m (m^degree h), a i = false := by
  rw [fails]
  constructor
  · intro no i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    by_contra! on
    exact no ⟨(addr h m).symm j, fun _ => by simpa [disjunction] using on⟩
  rintro zero ⟨z, yes⟩
  have off := zero _ (List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨addr h m z, listed _, rfl⟩))
  exact Bool.false_ne_true (off.symm.trans (yes 0))

theorem certificate_lower {h m k s : Nat} (wide : 0 < h) (pos : 0 < m)
    (hk : factor h * m ≤ k) (suff : CertificateBound (h+2) k s) : m^degree h ≤ s := by
  let n := m^degree h
  let F := disjunction h m
  have w := (within (emit_size wide F)).1
  have cap : (X h m n).card + (later h m n).2.card ≤ k := by
    rw [← card_union_of_disjoint ((ordered h m n).2.1.mono_right subset_union_right),
      card_existVars]
    exact (linear h m pos).trans hk
  have no := (disjunction_spec h m (fun _ => false)).mpr (by simp)
  have inside : vars (matrix F).toFinset ⊆ Y h m n ∪ remaining (X h m n) (later h m n) :=
    closed wide F
  obtain ⟨I, _, sz, frozen⟩ := suff (matrix F) _ _ _ _ w (ordered h m n) inside cap no
  have sub : Y h m n ⊆ I := by
    intro i hi
    by_contra fresh
    let a : Assignment := fun j => decide (i = j)
    have bad := frozen a (fun j hj => by simp [a, show i ≠ j from fun e => fresh (e.symm ▸ hj)])
    have eq := (disjunction_spec h m a).mp bad i hi
    simp [a] at eq
  have count : (Y h m n).card = n := region_card (f := outside (h := h) (m := m) (n := n))
    (fun _ _ e => Sum.inl.inj (Sum.inl.inj e))
  exact count.symm.trans_le ((card_le_card sub).trans sz)

theorem sharp (d k : Nat) (wide : 3 ≤ d) (large : factor (d-2) ≤ k) :
    CertificateBound d k (coefficient d * (k+1)^exponent d) ∧
      ∀ s, CertificateBound d k s → k^exponent d ≤ (2 * factor (d-2))^exponent d * s := by
  refine ⟨certificate_upper d k wide, fun s suff => ?_⟩
  let h := d-2
  have he : h+2 = d := by unfold h; omega
  let m := k / factor h
  have pos : 0 < factor h := by unfold factor; omega
  have pm : 0 < m := Nat.div_pos large pos
  have lower := certificate_lower (h := h) (by omega) pm (Nat.mul_div_le k (factor h)) (by rwa [he])
    (s := s)
  have le : k ≤ 2 * factor h * m := by
    have div : k < (m+1)*factor h := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self m)
    have extra : factor h ≤ m*factor h := Nat.le_mul_of_pos_left _ pm
    rw [add_mul, one_mul] at div
    rw [mul_assoc, mul_comm (factor h)]
    omega
  have power : exponent d = degree h := by rw [← he, degree_eq]
  rw [power]
  exact (Nat.pow_le_pow_left le _).trans ((mul_pow ..).trans_le (Nat.mul_le_mul_left _ lower))

end B0013.Wide
