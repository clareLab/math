module

public import B0089.Averaging
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0089

open B0009 B0009.Statements B0009.Resolution B0009.Pebbling B0009.Pebbling.XorPebbling
  B0009.Pebbling.Repeated B0009.Pebbling.Repeated.Bounds B0009.Pebbling.Repeated.Downloads
  Finset

variable {p : Shape} {k s q B m L start a b : Nat}
  {T : Statements.Refutation (problem p.graph k) k s Semantic} {H : Finset Nat}

structure SupportInterval (T : Statements.Refutation (problem p.graph k) k s Semantic)
    (start a b : Nat) (H : Finset Nat) : Prop where
  order : a ≤ b
  le_last : b ≤ T.last
  chains : H ⊆ range p.r
  support : ∀ t, a ≤ t → t ≤ b → ∀ i ∈ H, InSuffixSupport p k (T.config t) start i

theorem SupportInterval.sensitive (h : SupportInterval T start a b H) :
    ∀ t, a ≤ t → t ≤ b → ∀ i ∈ H, ∃ y, start ≤ y ∧ y < p.b ∧
      Statements.Sensitive (T.config t) k (low i y) := by
  intro t at' tb i hi
  obtain ⟨y, sy, yb, key⟩ := h.support t at' tb i hi
  exact ⟨y, sy, yb, sensitive_of_mem_boundary key⟩

theorem SupportInterval.card_le (h : SupportInterval T start a b H) (hk : 0 < k)
    {t : Nat} (at' : a ≤ t) (tb : t ≤ b) :
    H.card ≤ supportBound k (k+1) (T.config t).card := by
  have sub : H ⊆ (boundary p k (T.config t)).image index := by
    intro i hi
    obtain ⟨y, _, _, key⟩ := h.support t at' tb i hi
    exact mem_image.mpr ⟨_, key, index_node ..⟩
  exact (card_le_card sub).trans
    (card_image_le.trans (boundary_bound hk (T.within _ (tb.trans h.le_last)).2))

theorem exists_supportInterval (hk : 0 < k) (hm : 0 < m) (tail : start < p.b)
    (hbudget : T.downloads T.last ≤ q * B)
    (large : q * (m * levelStep p k s L) < p.h * p.r) :
    ∃ a b H, SupportInterval T start a b H ∧ L ≤ T.downloads b - T.downloads a ∧
      p.r - H.card ≤ B / (p.b-start) + p.r / m := by
  classical
  obtain ⟨u, v, uv, endAt, cost, gain⟩ := exists_progress_gain T hk hbudget large
  obtain ⟨X, seg⟩ := exists_downloadSet T uv endAt
  obtain ⟨a, b, _, ab, bv, time, few⟩ := exists_sparse_level seg hk hm gain.le start
  let I := range p.r \ coveredChains p X start
  let M := missingChains T I start a b
  let H := I \ M
  refine ⟨a, b, H, ⟨ab, bv.trans endAt, sdiff_subset.trans sdiff_subset, ?_⟩, time, ?_⟩
  · intro t at' tb i hi
    obtain ⟨inI, keep⟩ := mem_sdiff.mp hi
    by_contra absent
    exact keep (mem_filter.mpr ⟨inI, t, at', tb, absent⟩)
  · have covered_le : (coveredChains p X start).card ≤ B / (p.b-start) :=
      (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt tail)).mpr
        ((coveredChains_card_mul_le p X start).trans (seg.card_le.trans cost))
    have cap : I.card ≤ p.r := (card_le_card sdiff_subset).trans (card_range _).le
    have occ : m * M.card ≤ I.card := few
    have missed : M.card ≤ p.r / m := (Nat.le_div_iff_mul_le hm).mpr
      (by rw [Nat.mul_comm]; exact occ.trans cap)
    have one : p.r - (coveredChains p X start).card ≤ I.card := by
      simpa only [I, card_range] using le_card_sdiff (coveredChains p X start) (range p.r)
    have two : I.card - M.card ≤ H.card := le_card_sdiff M I
    omega

def intervalHeight (A m k s : Nat) := 8 * (4*A*m*m) * m * (supportBound k (k+1) s + 1)

variable {r n A : Nat}

theorem le_two_mul_mul_div {x y : Nat} (pos : 0 < y) (le : y ≤ x) : x ≤ 2*y*(x/y) := by
  have large : 1 ≤ x/y := (Nat.le_div_iff_mul_le pos).mpr (by simpa using le)
  have := Nat.le_mul_of_pos_right y large
  have := Nat.mod_add_div x y
  have := Nat.mod_lt x pos
  rw [Nat.mul_assoc]
  omega

theorem interval_parameters (ha : 0 < A) (hm : 0 < m) (hheight : intervalHeight A m k s ≤ n)
    (hr : 0 < r) :
    let q := 4*A*m*m
    let N := n*r
    let L := N/(2*q*m)
    let B := N/(2*m*m)
    A*N ≤ q*B ∧ B/(n/m) ≤ r/m ∧ 0 < n/m ∧
    q * (m * (L + 2 * supportBound k (k+1) s * r + 1)) < N ∧ N ≤ 4*q*m*L := by
  intro q N L B
  have pq : 0 < q := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) ha) hm) hm
  have mq : m ≤ q :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) ha) hm)
  change 8*q*m*(supportBound k (k+1) s + 1) ≤ n at hheight
  have wide : 8*q*m ≤ n :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hheight
  have fit : 2*q*m ≤ N := by
    have := Nat.le_mul_of_pos_right n hr
    unfold N
    rw [Nat.mul_assoc 2]
    rw [Nat.mul_assoc 8] at wide
    omega
  have size := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 mq)
  have pos := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hm) hm
  have small := le_two_mul_mul_div pos (size.trans fit)
  have mn : m ≤ n :=
    (Nat.le_mul_of_pos_left m (Nat.mul_pos (by decide : 0 < 8) pq)).trans wide
  have nm : 0 < n/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using mn)
  refine ⟨?_, ?_, nm, ?_, ?_⟩
  · calc
      _ ≤ A * (2*(2*m*m)*B) := Nat.mul_le_mul_left _ small
      _ = q*B := by unfold q; ring
  · have limit : B * (2*m*m) ≤ N := Nat.div_mul_le_self ..
    have lower := Nat.mul_le_mul_right r (le_two_mul_mul_div hm mn)
    have cmp : (B*m) * (2*m) ≤ (r*(n/m)) * (2*m) := by
      calc
        _ = B * (2*m*m) := by ring
        _ ≤ n*r := limit
        _ ≤ 2*m*(n/m)*r := lower
        _ = _ := by ring
    have h := Nat.le_of_mul_le_mul_right cmp (Nat.mul_pos (by decide) hm)
    apply (Nat.le_div_iff_mul_le hm).mpr
    apply Nat.le_of_mul_le_mul_right _ nm
    calc
      _ = B/(n/m) * (n/m) * m := by ring
      _ ≤ B*m := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      _ ≤ _ := h
  · let S := supportBound k (k+1) s
    have bound : 2 * (q * (m * L)) ≤ N := by
      rw [← Nat.mul_assoc q, ← Nat.mul_assoc 2, ← Nat.mul_assoc 2]
      rw [Nat.mul_comm _ L]
      exact Nat.div_mul_le_self N (2*q*m)
    have cap : 4 * (q * (m * (2*S*r+1))) ≤ N := by
      calc
        _ ≤ 4 * (q * (m * (2*S*r+2*r))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ (by omega)))
        _ = 8*q*m*(S+1)*r := by ring
        _ ≤ n*r := Nat.mul_le_mul_right r hheight
    have nonzero : 0 < N := pos.trans_le (size.trans fit)
    rw [Nat.add_assoc L, Nat.mul_add m L, Nat.mul_add q]
    unfold S at cap
    omega
  · rw [show 4*q*m = 2*(2*q*m) by ring]
    exact le_two_mul_mul_div (pos.trans_le size) fit

theorem long_interval (ha : 0 < A) (hm : 0 < m) (hk : 0 < k) (hr : 0 < r) (hn : 0 < n)
    (hheight : intervalHeight A m k s ≤ n)
    (T : Statements.Refutation (problem (shape r n hr hn).graph k) k s Semantic)
    (hdownloads : T.downloads T.last ≤ A * (n*r)) :
    ∃ a b H, SupportInterval T (n - n/m) a b H ∧ m*(r-H.card) ≤ 2*r ∧
      n*r ≤ 16*A*m^3 * (T.downloads b - T.downloads a) := by
  obtain ⟨hcost, covered_le, tail, gain, time⟩ := interval_parameters ha hm hheight hr
  have depth : n - n/m < n := by omega
  obtain ⟨a,b,H,keep,long,many⟩ := exists_supportInterval (T := T) hk hm depth
    (hdownloads.trans hcost) gain
  change r - H.card ≤ _ / (n - (n - n/m)) + r/m at many
  rw [Nat.sub_sub_self (Nat.div_le_self n m)] at many
  refine ⟨a,b,H,keep,?_,?_⟩
  · have opt := many.trans (Nat.add_le_add covered_le le_rfl)
    have lim := Nat.mul_le_mul_left m opt
    rw [Nat.mul_add] at lim
    have := Nat.mul_div_le r m
    omega
  · rw [show 16*A*m^3 = 4*(4*A*m*m)*m by ring]
    exact time.trans (Nat.mul_le_mul_left _ long)

theorem all_chains (ha : 0 < A) (hk : 0 < k) (hr : 0 < r) (hn : 0 < n)
    (hheight : intervalHeight A (2*r+1) k s ≤ n)
    (T : Statements.Refutation (problem (shape r n hr hn).graph k) k s Semantic)
    (hdownloads : T.downloads T.last ≤ A * (n*r)) :
    ∃ a b, SupportInterval T (n - n/(2*r+1)) a b (range r) ∧
      n*r ≤ 16*A*(2*r+1)^3 * (T.downloads b - T.downloads a) := by
  obtain ⟨a,b,H,keep,count,long⟩ :=
    long_interval ha (by omega : 0 < 2*r+1) hk hr hn hheight T hdownloads
  have many : r ≤ H.card := by
    by_contra! less
    have := Nat.le_mul_of_pos_right (2*r+1) (Nat.sub_pos_of_lt less)
    omega
  have eq : H = range r :=
    eq_of_subset_of_card_le keep.chains (by rw [card_range]; exact many)
  exact ⟨a, b, eq ▸ keep, long⟩

theorem downloads_gt_of_supportBound_lt (hk : 0 < k) (ha : 0 < A) (hr : 0 < r) (hn : 0 < n)
    (small : supportBound k (k+1) s < r) (hheight : intervalHeight A (2*r+1) k s ≤ n)
    {d l : Nat} (h : Refutes (problem (shape r n hr hn).graph k) k s Semantic d l) :
    A * (n*r) < d := by
  obtain ⟨T, loads, _⟩ := refutes_iff.mp h
  by_contra! hbudget
  obtain ⟨a, b, keep, _⟩ := all_chains ha hk hr hn hheight T (loads.trans_le hbudget)
  have size := keep.card_le hk le_rfl keep.order
  have cap := (T.within a (keep.order.trans keep.le_last)).1
  have mono : supportBound k (k+1) (T.config a).card ≤ supportBound k (k+1) s :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)
  rw [card_range] at size
  omega

theorem resolution_upper (k : Nat) (hr : 0 < r) (hn : 0 < n) :
    ∃ d l, Refutes (problem (shape r n hr hn).graph k) 1 (threshold k * r) Syntax d l ∧
      l ≤ 3 * Batch.stepLength k * (r * n) := by
  obtain ⟨d, l, path, bound⟩ := upper_linear k hr hn
  refine ⟨d, l, by rwa [Nat.mul_comm], bound.trans ?_⟩
  have := Nat.mul_pos hr hn
  calc
    _ ≤ (3*(r*n)) * Batch.stepLength k := Nat.mul_le_mul_right _ (by
      rw [Nat.mul_assoc]
      omega)
    _ = _ := by ring

end B0089
