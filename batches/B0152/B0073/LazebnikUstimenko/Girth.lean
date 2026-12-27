module

public import B0073.LazebnikUstimenko.Projection
public import Mathlib.Combinatorics.SimpleGraph.Girth

@[expose] public section

namespace B0073

theorem coordinate_val {F : Type*} [Zero F] {k : ℕ} (v : Fin (k + 1) → F) (i : Fin (k + 1)) :
    coordinate v i = v i := by
  unfold coordinate
  split_ifs with h
  · rfl
  · exact absurd i.isLt h

theorem eq_of_coordinate_eq {F : Type*} [Zero F] {k : ℕ} {x y : Fin (k + 1) → F}
    (h : ∀ t, t ≤ k → coordinate x t = coordinate y t) : x = y :=
  funext fun i => by
    rw [← coordinate_val x i, ← coordinate_val y i]
    exact h i (Nat.lt_succ_iff.mp i.isLt)

variable {F : Type*} [Field F] {k : ℕ}

theorem lazebnikUstimenko_adj_inl_inr (l : {l : Fin (k + 1) → F // coordinate l 1 = coordinate l 2})
    (r : {r : Fin (k + 1) → F // coordinate r 1 = 0}) :
    (lazebnikUstimenko F k).Adj (.inl l) (.inr r) ↔
      IsIncident k (coordinate l.1) (coordinate r.1) := by
  simp [lazebnikUstimenko]

theorem lazebnikUstimenko_adj_inr_inl (l : {l : Fin (k + 1) → F // coordinate l 1 = coordinate l 2})
    (r : {r : Fin (k + 1) → F // coordinate r 1 = 0}) :
    (lazebnikUstimenko F k).Adj (.inr r) (.inl l) ↔
      IsIncident k (coordinate l.1) (coordinate r.1) := by
  rw [SimpleGraph.adj_comm]
  exact lazebnikUstimenko_adj_inl_inr l r

def vertexImage (fL fR : (ℕ → F) → ℕ → F) : LazebnikUstimenkoVertex F k → ℕ → F
  | .inl l => fL (coordinate l.1)
  | .inr r => fR (coordinate r.1)

theorem le_of_periodic_of_eq_inr (hk : 2 ≤ k) {n : ℕ} (hn : 0 < n)
    (v : ℕ → LazebnikUstimenkoVertex F k)
    (hadj : ∀ t, (lazebnikUstimenko F k).Adj (v t) (v (t + 1))) (hper : ∀ t, v (t + n) = v t)
    (hnb : ∀ t, v t ≠ v (t + 2)) (r₀ : {r : Fin (k + 1) → F // coordinate r 1 = 0})
    (h0 : v 0 = .inr r₀) : 2 * ((k + 1) / 2) + 4 ≤ n := by
  have hpar : ∀ t, (t % 2 = 0 → ∃ r, v t = .inr r) ∧ (t % 2 = 1 → ∃ l, v t = .inl l) := by
    intro t
    induction t with
    | zero => exact ⟨fun _ => ⟨r₀, h0⟩, fun h => absurd h (by norm_num)⟩
    | succ t ih =>
      have ha := hadj t
      rcases Nat.mod_two_eq_zero_or_one t with hp | hp
      · obtain ⟨r, hr⟩ := ih.1 hp
        refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
        rw [hr] at ha
        rcases hx : v (t + 1) with l | r'
        · exact ⟨l, rfl⟩
        · rw [hx] at ha
          exact absurd ha (by simp [lazebnikUstimenko])
      · obtain ⟨l, hl⟩ := ih.2 hp
        refine ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
        rw [hl] at ha
        rcases hx : v (t + 1) with l' | r
        · rw [hx] at ha
          exact absurd ha (by simp [lazebnikUstimenko])
        · exact ⟨r, rfl⟩
  have hvn : v n = v 0 := by simpa using hper 0
  have hn2 : n % 2 = 0 := by
    by_contra hc
    obtain ⟨l, hl⟩ := (hpar n).2 (by omega)
    rw [hvn, h0] at hl
    exact Sum.inr_ne_inl hl
  obtain ⟨fL, fR, hf, hz⟩ := exists_isColorInjectiveHom_eq_zero k (coordinate r₀.1) r₀.2
  have hw : IsNonbacktrackingWalk k n (fun j => vertexImage fL fR (v j)) := by
    refine ⟨fun j _ => ⟨fun hp => ?_, fun hp => ?_⟩, fun j _ => ⟨fun hp => ?_, fun hp => ?_⟩,
      fun j hj0 hjn => ?_⟩
    · obtain ⟨r, hr⟩ := (hpar j).1 hp
      simp only [hr, vertexImage]
      exact hf.2.1 _ r.2
    · obtain ⟨l, hl⟩ := (hpar j).2 hp
      simp only [hl, vertexImage]
      exact hf.1 _ l.2
    · obtain ⟨r, hr⟩ := (hpar j).1 hp
      obtain ⟨l, hl⟩ := (hpar (j + 1)).2 (by omega)
      have ha := hadj j
      rw [hr, hl, lazebnikUstimenko_adj_inr_inl] at ha
      simp only [hr, hl, vertexImage]
      exact hf.2.2.1 _ _ l.2 r.2 ha
    · obtain ⟨l, hl⟩ := (hpar j).2 hp
      obtain ⟨r, hr⟩ := (hpar (j + 1)).1 (by omega)
      have ha := hadj j
      rw [hl, hr, lazebnikUstimenko_adj_inl_inr] at ha
      simp only [hr, hl, vertexImage]
      exact hf.2.2.1 _ _ l.2 r.2 ha
    · have hne := hnb (j - 1)
      rw [show j - 1 + 2 = j + 1 by omega] at hne
      have ha1 := hadj (j - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at ha1
      have ha2 := hadj j
      rcases Nat.mod_two_eq_zero_or_one j with hp | hp
      · obtain ⟨r, hr⟩ := (hpar j).1 hp
        obtain ⟨l₁, hl₁⟩ := (hpar (j - 1)).2 (by omega)
        obtain ⟨l₂, hl₂⟩ := (hpar (j + 1)).2 (by omega)
        rw [hl₁, hr, lazebnikUstimenko_adj_inl_inr] at ha1
        rw [hr, hl₂, lazebnikUstimenko_adj_inr_inl] at ha2
        simp only [hl₁, hl₂, vertexImage]
        refine hf.2.2.2.1 _ _ fun hc => hne ?_
        rw [hl₁, hl₂]
        congr 1
        exact Subtype.ext (eq_of_coordinate_eq
          (eq_of_isIncident_left hk l₁.2 l₂.2 ha1 ha2 hc.symm))
      · obtain ⟨l, hl⟩ := (hpar j).2 hp
        obtain ⟨r₁, hr₁⟩ := (hpar (j - 1)).1 (by omega)
        obtain ⟨r₂, hr₂⟩ := (hpar (j + 1)).1 (by omega)
        rw [hr₁, hl, lazebnikUstimenko_adj_inr_inl] at ha1
        rw [hl, hr₂, lazebnikUstimenko_adj_inl_inr] at ha2
        simp only [hr₁, hr₂, vertexImage]
        refine hf.2.2.2.2 _ _ fun hc => hne ?_
        rw [hr₁, hr₂]
        congr 1
        exact Subtype.ext (eq_of_coordinate_eq
          (eq_of_isIncident_right r₁.2 r₂.2 ha1 ha2 hc.symm))
  have hN : 2 * ((k + 1) / 2) ≤ k + 1 := by omega
  have hw0 : ∀ m, m ≤ (k + 1) / 2 → projection (vertexImage fL fR (v 0)) m = 0 := by
    intro m hm
    rw [h0]
    exact projection_eq_zero hk hN hz hm
  refine hw.le_length hk hN hn2 (by omega) hw0 fun m hm => ?_
  show projection (vertexImage fL fR (v n)) m = 0
  rw [hvn]
  exact hw0 m hm

theorem le_of_periodic (hk : 2 ≤ k) {n : ℕ} (hn : 0 < n) (v : ℕ → LazebnikUstimenkoVertex F k)
    (hadj : ∀ t, (lazebnikUstimenko F k).Adj (v t) (v (t + 1))) (hper : ∀ t, v (t + n) = v t)
    (hnb : ∀ t, v t ≠ v (t + 2)) : 2 * ((k + 1) / 2) + 4 ≤ n := by
  rcases hv : v 0 with l | r
  · have ha := hadj 0
    rw [hv] at ha
    rcases hv1 : v (0 + 1) with l' | r'
    · rw [hv1] at ha
      exact absurd ha (by simp [lazebnikUstimenko])
    · refine le_of_periodic_of_eq_inr hk hn (fun t => v (t + 1)) (fun t => hadj (t + 1))
        (fun t => ?_) (fun t => ?_) r' hv1
      · have := hper (t + 1)
        rwa [show t + 1 + n = t + n + 1 by omega] at this
      · have := hnb (t + 1)
        rwa [show t + 1 + 2 = t + 2 + 1 by omega] at this
  · exact le_of_periodic_of_eq_inr hk hn v hadj hper hnb r hv

theorem lazebnikUstimenko_girth (F : Type*) [Field F] (k : ℕ) (hk : 2 ≤ k) :
    ((2 * ((k + 1) / 2) + 4 : ℕ) : ℕ∞) ≤ (lazebnikUstimenko F k).egirth := by
  rw [SimpleGraph.le_egirth]
  intro a c hc
  have hL := hc.three_le_length
  have key : 2 * ((k + 1) / 2) + 4 ≤ c.length := by
    refine le_of_periodic hk (n := c.length) (by omega) (fun t => c.getVert (t % c.length))
      (fun t => ?_) (fun t => by simp) (fun t h => ?_)
    · show (lazebnikUstimenko F k).Adj (c.getVert (t % c.length))
        (c.getVert ((t + 1) % c.length))
      have hi : t % c.length < c.length := Nat.mod_lt _ (by omega)
      rcases Nat.lt_or_ge (t % c.length + 1) c.length with h | h
      · have e : (t + 1) % c.length = t % c.length + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < c.length), Nat.mod_eq_of_lt h]
        rw [e]
        exact c.adj_getVert_succ (by omega)
      · have e1 : t % c.length = c.length - 1 := by omega
        have e : (t + 1) % c.length = 0 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < c.length), e1,
            Nat.sub_add_cancel (by omega), Nat.mod_self]
        rw [e, e1, c.getVert_zero]
        have := c.adj_getVert_succ (i := c.length - 1) (by omega)
        rwa [Nat.sub_add_cancel (by omega), c.getVert_length] at this
    · have h1 := Nat.mod_lt t (by omega : 0 < c.length)
      have h2 := Nat.mod_lt (t + 2) (by omega : 0 < c.length)
      have hm1 : t % c.length ∈ {i | i ≤ c.length - 1} :=
        show t % c.length ≤ c.length - 1 by omega
      have hm2 : (t + 2) % c.length ∈ {i | i ≤ c.length - 1} :=
        show (t + 2) % c.length ≤ c.length - 1 by omega
      have := hc.getVert_injOn' hm1 hm2 h
      have h3 := Nat.sub_mod_eq_zero_of_mod_eq this.symm
      rw [show t + 2 - t = 2 by omega] at h3
      have := Nat.le_of_dvd (by norm_num) (Nat.dvd_of_mod_eq_zero h3)
      omega
  exact_mod_cast key

end B0073
