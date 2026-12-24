module

public import B0015.Registers.Bound

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015 Polynomial

def Ex.PolyBounded (e : Ex) : Prop := ∃ p, e.Good p

def Gen.PolyBounded (g : Gen) : Prop := ∃ p, g.Good p

theorem poly_num (c : ℕ) : (Ex.num c).PolyBounded := ⟨_, good_num c⟩

theorem poly_bv (i : ℕ) : (Ex.bv i).PolyBounded := ⟨_, good_bv i⟩

theorem poly_bin (o : Op) {a b : Ex} (ha : a.PolyBounded) (hb : b.PolyBounded) :
    (Ex.bin o a b).PolyBounded := by
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  exact ⟨_, good_bin o ha hb⟩

theorem poly_ifz {c a b : Ex} (hc : c.PolyBounded) (ha : a.PolyBounded) (hb : b.PolyBounded) :
    (Ex.ifz c a b).PolyBounded := by
  obtain ⟨_, hc⟩ := hc
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  exact ⟨_, good_ifz hc ha hb⟩

theorem poly_get (q : ℕ) {a : Ex} (ha : a.PolyBounded) : (Ex.get q a).PolyBounded := by
  obtain ⟨_, ha⟩ := ha
  exact ⟨_, good_get q ha⟩

theorem poly_idx (q : ℕ) {a : Ex} (ha : a.PolyBounded) : (Ex.idx q a).PolyBounded := by
  obtain ⟨_, ha⟩ := ha
  exact ⟨_, good_idx q ha⟩

theorem poly_len (q : ℕ) : (Ex.len q).PolyBounded := ⟨_, good_len q⟩

theorem poly_fold {n z f : Ex} (hn : n.PolyBounded) (hz : z.PolyBounded) (hf : f.PolyBounded)
    (hinv : ∃ B : Polynomial ℕ, ∀ V L β, EnvBound β V → ListBound L V → ∃ I : ℕ → ℕ → Prop,
      I (n.sem L β) (z.sem L β) ∧ (∀ i a, I i a → a ≤ B.eval V) ∧
      ∀ i < n.sem L β, ∀ a, I (i + 1) a → I i (f.sem L (i :: a :: β))) :
    (Ex.fold n z f).PolyBounded := by
  obtain ⟨_, hn⟩ := hn
  obtain ⟨_, hz⟩ := hz
  obtain ⟨_, hf⟩ := hf
  obtain ⟨B, hB⟩ := hinv
  exact ⟨_, good_fold hn hz hf B hB⟩

theorem poly_nil : Gen.nil.PolyBounded := ⟨_, ggood_nil⟩

theorem poly_push {a : Ex} (ha : a.PolyBounded) : (Gen.push a).PolyBounded := by
  obtain ⟨_, ha⟩ := ha
  exact ⟨_, ggood_push ha⟩

theorem poly_app {g h : Gen} (hg : g.PolyBounded) (hh : h.PolyBounded) : (Gen.app g h).PolyBounded
    := by
  obtain ⟨_, hg⟩ := hg
  obtain ⟨_, hh⟩ := hh
  exact ⟨_, ggood_app hg hh⟩

theorem poly_loop {n : Ex} {g : Gen} (hn : n.PolyBounded) (hg : g.PolyBounded) :
    (Gen.loop n g).PolyBounded := by
  obtain ⟨_, hn⟩ := hn
  obtain ⟨_, hg⟩ := hg
  exact ⟨_, ggood_loop hn hg⟩

theorem poly_ifzG {c : Ex} {g h : Gen} (hc : c.PolyBounded) (hg : g.PolyBounded)
    (hh : h.PolyBounded) :
    (Gen.ifz c g h).PolyBounded := by
  obtain ⟨_, hc⟩ := hc
  obtain ⟨_, hg⟩ := hg
  obtain ⟨_, hh⟩ := hh
  exact ⟨_, ggood_ifz hc hg hh⟩

theorem poly_lett {a : Ex} {g : Gen} (ha : a.PolyBounded) (hg : g.PolyBounded) :
    (Gen.lett a g).PolyBounded := by
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hg⟩ := hg
  exact ⟨_, ggood_lett ha hg⟩

theorem PolyMap.of_poly {X Y : Type} {sx : X → List ℕ} {sy : Y → List ℕ} {f : X → Y}
    (g : Gen) (hg : g.PolyBounded) (hf : ∀ x, g.sem (inL (sx x)) [] = sy (f x)) : PolyMap sx sy f :=
    by
  obtain ⟨p, hp⟩ := hg
  exact PolyMap.of_good g p hp hf

theorem Ex.PolyBounded.bound {e : Ex} (h : e.PolyBounded) : ∃ p : Polynomial ℕ, ∀ V L β,
    EnvBound β V → ListBound L V →
    e.sem L β ≤ p.eval V := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun V L β hβ hL => (hp).sem_le hβ hL⟩

def Ex.sh (c d : ℕ) : Ex → Ex
  | .num k => .num k
  | .bv i => .bv (if i < c then i else i + d)
  | .bin o a b => .bin o (Ex.sh c d a) (Ex.sh c d b)
  | .ifz x a b => .ifz (Ex.sh c d x) (Ex.sh c d a) (Ex.sh c d b)
  | .get q a => .get q (Ex.sh c d a)
  | .idx q a => .idx q (Ex.sh c d a)
  | .len q => .len q
  | .fold n z f => .fold (Ex.sh c d n) (Ex.sh c d z) (Ex.sh (c + 2) d f)

def unsh (c d : ℕ) (β : List ℕ) : List ℕ := β.take c ++ β.drop (c + d)

theorem getD_unsh (c d : ℕ) (β : List ℕ) (i : ℕ) :
    (unsh c d β).getD i 0 = if i < c then β.getD i 0 else β.getD (i + d) 0 := by
  simp only [unsh, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_take,
    List.getElem?_take, List.getElem?_drop]
  by_cases hc : c ≤ β.length
  · rw [min_eq_left hc]
    by_cases hi : i < c
    · simp only [hi, ite_true]
    · simp only [hi, ite_false]
      rw [show c + d + (i - c) = i + d by omega]
  · rw [min_eq_right (by omega)]
    by_cases hi : i < β.length
    · have : i < c := by omega
      simp only [hi, this, ite_true]
    · simp only [hi, ite_false]
      rw [List.getElem?_eq_none (by omega)]
      split_ifs
      · rw [List.getElem?_eq_none (by omega)]
      · rw [List.getElem?_eq_none (by omega)]

theorem unsh_cons2 (c d i a : ℕ) (β : List ℕ) :
    unsh (c + 2) d (i :: a :: β) = i :: a :: unsh c d β := by
  simp only [unsh, List.take_succ_cons, show c + 2 + d = c + d + 1 + 1 by omega,
    List.drop_succ_cons, List.cons_append]

theorem Ex.sem_sh : ∀ (e : Ex) (c d : ℕ) (L : ℕ → List ℕ) (β : List ℕ),
    (Ex.sh c d e).sem L β = e.sem L (unsh c d β)
  | .num _, _, _, _, _ => rfl
  | .bv i, c, d, L, β => by
      simp only [Ex.sh, Ex.sem, getD_unsh]
      split_ifs <;> rfl
  | .bin o a b, c, d, L, β => by
      simp only [Ex.sh, Ex.sem, Ex.sem_sh a, Ex.sem_sh b]
  | .ifz x a b, c, d, L, β => by
      simp only [Ex.sh, Ex.sem, Ex.sem_sh x, Ex.sem_sh a, Ex.sem_sh b]
  | .get q a, c, d, L, β => by simp only [Ex.sh, Ex.sem, Ex.sem_sh a]
  | .idx q a, c, d, L, β => by simp only [Ex.sh, Ex.sem, Ex.sem_sh a]
  | .len _, _, _, _, _ => rfl
  | .fold n z f, c, d, L, β => by
      simp only [Ex.sh, Ex.sem, Ex.sem_sh n, Ex.sem_sh z, Ex.sem_sh f, unsh_cons2]

theorem Ex.Bd_sh : ∀ (e : Ex) (c d : ℕ) (L : ℕ → List ℕ) (X : ℕ) (β : List ℕ),
    e.Bd L X (unsh c d β) → (Ex.sh c d e).Bd L X β
  | .num _, _, _, _, _, _, h => h
  | .bv i, c, d, L, X, β, h => by
      simp only [Ex.Bd, getD_unsh] at h
      simp only [Ex.sh, Ex.Bd]
      split_ifs at h ⊢ <;> exact h
  | .bin o a b, c, d, L, X, β, h => by
      refine ⟨Ex.Bd_sh a c d L X β h.1, Ex.Bd_sh b c d L X β h.2.1, ?_⟩
      rw [Ex.sem_sh, Ex.sem_sh]
      exact h.2.2
  | .ifz x a b, c, d, L, X, β, h => by
      refine ⟨Ex.Bd_sh x c d L X β h.1, ?_⟩
      have h2 := h.2
      rw [Ex.sem_sh]
      split_ifs at h2 ⊢
      · exact Ex.Bd_sh a c d L X β h2
      · exact Ex.Bd_sh b c d L X β h2
  | .get q a, c, d, L, X, β, h => ⟨Ex.Bd_sh a c d L X β h.1, h.2⟩
  | .idx q a, c, d, L, X, β, h => ⟨Ex.Bd_sh a c d L X β h.1, h.2⟩
  | .len _, _, _, _, _, _, h => h
  | .fold n z f, c, d, L, X, β, h => by
      obtain ⟨hn, hz, I, h0, hI, hf⟩ := h
      refine ⟨Ex.Bd_sh n c d L X β hn, Ex.Bd_sh z c d L X β hz, I, ?_, hI, ?_⟩
      · rw [Ex.sem_sh, Ex.sem_sh]
        exact h0
      · intro i hi a ha
        rw [Ex.sem_sh] at hi
        have := hf i hi a ha
        rw [← unsh_cons2] at this
        exact ⟨Ex.Bd_sh f (c + 2) d L X _ this.1, by rw [Ex.sem_sh]; exact this.2⟩

theorem EnvBound.drop_mid {β : List ℕ} {V : ℕ} (h : EnvBound β V) (c d : ℕ) : EnvBound
    (unsh c d β) V := by
  intro x hx
  simp only [unsh, List.mem_append] at hx
  rcases hx with hx | hx
  · exact h x (List.mem_of_mem_take hx)
  · exact h x (List.mem_of_mem_drop hx)

theorem good_sh {e : Ex} {p : Polynomial ℕ} (h : e.Good p) (c d : ℕ) : (Ex.sh c d e).Good p :=
  fun V L β hβ hL => Ex.Bd_sh e c d L _ β (h V L _ (hβ.drop_mid c d) hL)

theorem poly_sh {e : Ex} (h : e.PolyBounded) (c d : ℕ) : (Ex.sh c d e).PolyBounded := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, good_sh hp c d⟩

def lift (d : ℕ) (e : Ex) : Ex := Ex.sh 0 d e

theorem sem_lift (d : ℕ) (e : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (lift d e).sem L β = e.sem L (β.drop d) := by
  rw [lift, Ex.sem_sh]
  simp [unsh]

theorem sem_lift1 (e : Ex) (L : ℕ → List ℕ) (x : ℕ) (β : List ℕ) :
    (lift 1 e).sem L (x :: β) = e.sem L β := by
  rw [sem_lift]
  rfl

theorem sem_lift2 (e : Ex) (L : ℕ → List ℕ) (x y : ℕ) (β : List ℕ) :
    (lift 2 e).sem L (x :: y :: β) = e.sem L β := by
  rw [sem_lift]
  rfl

theorem poly_lift {e : Ex} (h : e.PolyBounded) (d : ℕ) : (lift d e).PolyBounded := poly_sh h 0 d

def addE (a b : Ex) : Ex := .bin .add a b

def subE (a b : Ex) : Ex := .bin .sub a b

def mulE (a b : Ex) : Ex := .bin .mul a b

def pairE (a b : Ex) : Ex := .bin .pair a b

def leE (a b : Ex) : Ex := .ifz (subE a b) (.num 1) (.num 0)

def ltE (a b : Ex) : Ex := leE (addE a (.num 1)) b

def eqE (a b : Ex) : Ex := .ifz (subE a b) (.ifz (subE b a) (.num 1) (.num 0)) (.num 0)

def minE (a b : Ex) : Ex := .ifz (subE a b) a b

def notE (a : Ex) : Ex := .ifz a (.num 1) (.num 0)

def divE (a b : Ex) : Ex :=
  .ifz b (.num 0) (.fold a (.num 0)
    (.ifz (.bv 1) (.ifz (subE (mulE (addE (.bv 0) (.num 1)) (lift 2 b)) (lift 2 a))
      (addE (.bv 0) (.num 1)) (.num 0)) (.bv 1)))

def modE (a b : Ex) : Ex := subE a (mulE b (divE a b))

def cpowE (x cap : Ex) : Ex :=
  .fold x (minE (.num 1) cap) (minE (mulE (.num 2) (.bv 1)) (lift 2 cap))

def bitE (x k cap : Ex) : Ex := modE (divE x (cpowE k cap)) (.num 2)

section Sem

variable (L : ℕ → List ℕ) (β : List ℕ)

@[simp] theorem sem_addE (a b : Ex) : (addE a b).sem L β = a.sem L β + b.sem L β := rfl

@[simp] theorem sem_subE (a b : Ex) : (subE a b).sem L β = a.sem L β - b.sem L β := rfl

@[simp] theorem sem_mulE (a b : Ex) : (mulE a b).sem L β = a.sem L β * b.sem L β := rfl

@[simp] theorem sem_pairE (a b : Ex) : (pairE a b).sem L β = Nat.pair (a.sem L β) (b.sem L β) :=
  rfl

@[simp] theorem sem_leE (a b : Ex) :
    (leE a b).sem L β = if a.sem L β ≤ b.sem L β then 1 else 0 := by
  show (if a.sem L β - b.sem L β = 0 then 1 else 0) = _
  split_ifs <;> omega

@[simp] theorem sem_ltE (a b : Ex) :
    (ltE a b).sem L β = if a.sem L β < b.sem L β then 1 else 0 := by
  show (if a.sem L β + 1 - b.sem L β = 0 then 1 else 0) = _
  split_ifs <;> omega

@[simp] theorem sem_eqE (a b : Ex) :
    (eqE a b).sem L β = if a.sem L β = b.sem L β then 1 else 0 := by
  show (if a.sem L β - b.sem L β = 0 then (if b.sem L β - a.sem L β = 0 then 1 else 0)
    else 0) = _
  split_ifs <;> omega

@[simp] theorem sem_minE (a b : Ex) : (minE a b).sem L β = min (a.sem L β) (b.sem L β) := by
  show (if a.sem L β - b.sem L β = 0 then a.sem L β else b.sem L β) = _
  split_ifs <;> omega

@[simp] theorem sem_notE (a : Ex) : (notE a).sem L β = if a.sem L β = 0 then 1 else 0 := rfl

theorem dfold_stay (F : ℕ → ℕ → ℕ) (hF : ∀ i a, a ≠ 0 → F i a = a) :
    ∀ m a, a ≠ 0 → dfold F m a = a
  | 0, _, _ => rfl
  | m + 1, a, ha => by rw [dfold, hF m a ha, dfold_stay F hF m a ha]

theorem dfold_div (a b : ℕ) (hb : 0 < b) : ∀ m, dfold (fun i acc => if acc = 0 then
    (if (i + 1) * b - a = 0 then i + 1 else 0) else acc) m 0 = min m (a / b)
  | 0 => by simp [dfold]
  | m + 1 => by
      rw [dfold]
      simp only [ite_true]
      by_cases h : (m + 1) * b - a = 0
      · rw [ite_eq_left h, dfold_stay _ (fun i x hx => by simp [hx]) m _ (by omega)]
        have : m + 1 ≤ a / b := (Nat.le_div_iff_mul_le hb).2 (by omega)
        omega
      · rw [ite_eq_right h, dfold_div a b hb m]
        have : a / b < m + 1 := by
          by_contra hc
          have := (Nat.le_div_iff_mul_le hb).1 (by omega : m + 1 ≤ a / b)
          omega
        omega

@[simp] theorem sem_divE (a b : Ex) : (divE a b).sem L β = a.sem L β / b.sem L β := by
  simp only [divE, Ex.sem]
  split_ifs with h0
  · rw [h0, Nat.div_zero]
  · simp only [sem_subE, sem_mulE, sem_addE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero,
      sem_lift2]
    rw [dfold_div _ _ (by omega)]
    exact min_eq_right (Nat.div_le_self _ _)

@[simp] theorem sem_modE (a b : Ex) : (modE a b).sem L β = a.sem L β % b.sem L β := by
  simp only [modE, sem_subE, sem_mulE, sem_divE]
  exact (Nat.mod_eq_sub_mul_div).symm

theorem dfold_pow (c : ℕ) : ∀ m, dfold (fun _ acc => min (2 * acc) c) m (min 1 c) = min (2 ^ m) c
  | 0 => by simp [dfold]
  | m + 1 => by
      have key : ∀ k x, x = min (2 ^ k) c →
          dfold (fun _ acc => min (2 * acc) c) m x = min (2 ^ (k + m)) c := by
        intro k x hx
        induction m generalizing k x with
        | zero => simp [dfold, hx]
        | succ m ih =>
            rw [dfold, ih (k + 1)]
            · rw [show k + 1 + m = k + (m + 1) by omega]
            · rw [hx, pow_succ]
              rcases le_total (2 ^ k) c with h | h
              · rw [min_eq_left h]
                omega
              · rw [min_eq_right h]
                have : c ≤ 2 ^ k * 2 := by omega
                omega
      rw [dfold, key 1 _ (by rw [pow_one]; omega), show 1 + m = m + 1 by omega]

@[simp] theorem sem_cpowE (x cap : Ex) :
    (cpowE x cap).sem L β = min (2 ^ x.sem L β) (cap.sem L β) := by
  simp only [cpowE, Ex.sem, sem_minE, sem_mulE, List.getD_cons_succ, List.getD_cons_zero,
    sem_lift2]
  exact dfold_pow _ _

@[simp] theorem sem_bitE (x k cap : Ex) :
    (bitE x k cap).sem L β = x.sem L β / min (2 ^ k.sem L β) (cap.sem L β) % 2 := by
  simp [bitE, Ex.sem]

theorem bit_eq (x k c : ℕ) (h : 2 ^ k ≤ c) :
    x / min (2 ^ k) c % 2 = if x.testBit k then 1 else 0 := by
  rw [min_eq_left h, Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_two_eq_zero_or_one (x / 2 ^ k)
  split_ifs with hb <;> simp_all

end Sem

theorem poly_addE {a b : Ex} (ha : a.PolyBounded) (hb : b.PolyBounded) : (addE a b).PolyBounded :=
  poly_bin _ ha hb

theorem poly_subE {a b : Ex} (ha : a.PolyBounded) (hb : b.PolyBounded) : (subE a b).PolyBounded :=
  poly_bin _ ha hb

theorem poly_mulE {a b : Ex} (ha : a.PolyBounded) (hb : b.PolyBounded) : (mulE a b).PolyBounded :=
  poly_bin _ ha hb

theorem poly_pairE {a b : Ex} (ha : a.PolyBounded) (hb : b.PolyBounded) : (pairE a b).PolyBounded :=
  poly_bin _ ha hb

theorem poly_leE {a b : Ex} (ha : a.PolyBounded) (hb : b.PolyBounded) : (leE a b).PolyBounded :=
  poly_ifz (poly_subE ha hb) (poly_num 1) (poly_num 0)

theorem poly_ltE {a b : Ex} (ha : a.PolyBounded) (hb : b.PolyBounded) : (ltE a b).PolyBounded :=
  poly_leE (poly_addE ha (poly_num 1)) hb

theorem poly_eqE {a b : Ex} (ha : a.PolyBounded) (hb : b.PolyBounded) : (eqE a b).PolyBounded :=
  poly_ifz (poly_subE ha hb) (poly_ifz (poly_subE hb ha) (poly_num 1) (poly_num 0)) (poly_num 0)

theorem poly_minE {a b : Ex} (ha : a.PolyBounded) (hb : b.PolyBounded) : (minE a b).PolyBounded :=
  poly_ifz (poly_subE ha hb) ha hb

theorem poly_notE {a : Ex} (ha : a.PolyBounded) : (notE a).PolyBounded :=
  poly_ifz ha (poly_num 1) (poly_num 0)

theorem poly_divE {a b : Ex} (ha : a.PolyBounded) (hb : b.PolyBounded) : (divE a b).PolyBounded :=
    by
  refine poly_ifz hb (poly_num 0) (poly_fold ha (poly_num 0) (poly_ifz (poly_bv 1)
    (poly_ifz (poly_subE (poly_mulE (poly_addE (poly_bv 0) (poly_num 1)) (poly_lift hb 2))
        (poly_lift ha 2))
      (poly_addE (poly_bv 0) (poly_num 1)) (poly_num 0)) (poly_bv 1)) ?_)
  obtain ⟨pa, hpa⟩ := ha.bound
  refine ⟨pa, fun V L β hβ hL => ⟨fun _ acc => acc ≤ a.sem L β, Nat.zero_le _,
    fun _ _ h => le_trans h (hpa V L β hβ hL), fun i hi acc hacc => ?_⟩⟩
  simp only [Ex.sem, List.getD_cons_succ, List.getD_cons_zero, sem_subE, sem_mulE, sem_addE]
  split_ifs <;> omega

theorem poly_modE {a b : Ex} (ha : a.PolyBounded) (hb : b.PolyBounded) : (modE a b).PolyBounded :=
  poly_subE ha (poly_mulE hb (poly_divE ha hb))

theorem poly_cpowE {x cap : Ex} (hx : x.PolyBounded) (hc : cap.PolyBounded) :
    (cpowE x cap).PolyBounded := by
  refine poly_fold hx (poly_minE (poly_num 1) hc) (poly_minE (poly_mulE (poly_num 2) (poly_bv 1))
    (poly_lift hc 2)) ?_
  obtain ⟨pc, hpc⟩ := hc.bound
  refine ⟨pc + 1, fun V L β hβ hL => ⟨fun _ acc => acc ≤ cap.sem L β + 1, ?_,
    fun _ _ h => le_trans h (by have := hpc V L β hβ hL; simp; omega), fun i hi acc hacc => ?_⟩⟩
  · simp only [sem_minE, Ex.sem]
    omega
  · simp only [sem_minE, sem_mulE, Ex.sem, sem_lift2]
    omega

theorem poly_bitE {x k cap : Ex} (hx : x.PolyBounded) (hk : k.PolyBounded) (hc : cap.PolyBounded) :
    (bitE x k cap).PolyBounded :=
  poly_modE (poly_divE hx (poly_cpowE hk hc)) (poly_num 2)

end B0015.Poly
