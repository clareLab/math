import B0001.Reductions.LinkerCore

namespace B0001.Link

open B0001.Univ

theorem la_vals_fst {α : Type} (d : ℕ) (l : List α) (φ : α → ℕ) (g : α → ℕ × ℕ)
    (h : ∀ a, (g a).1 ≠ d) :
    la_vals d (l.flatMap fun a => [(d, φ a), g a]) = l.map φ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, la_vals_append, ih, List.map_cons]
      simp [la_vals, h a]

theorem la_vals_snd {α : Type} (d : ℕ) (l : List α) (φ : α → ℕ) (f : α → ℕ × ℕ)
    (h : ∀ a, (f a).1 ≠ d) :
    la_vals d (l.flatMap fun a => [f a, (d, φ a)]) = l.map φ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, la_vals_append, ih, List.map_cons]
      simp [la_vals, h a]

theorem la_vals_none {α : Type} (d : ℕ) (l : List α) (f g : α → ℕ × ℕ)
    (h1 : ∀ a, (f a).1 ≠ d) (h2 : ∀ a, (g a).1 ≠ d) :
    la_vals d (l.flatMap fun a => [f a, g a]) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, la_vals_append, ih]
      simp [la_vals, h1 a, h2 a]

def la_norm (a : ℕ) : ℕ := if a = 0 then 0 else 1

def la_tN (T : ℕ) : List ℕ := (List.range T).map la_norm

def la_hsMv (d J v₀ : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((d, v₀), (J, 0)), ((d, v₀ + 1), (J, 0))]

theorem la_norm_lt (a : ℕ) : la_norm a < 2 := by
  unfold la_norm
  split_ifs <;> omega

theorem la_norm_norm (a : ℕ) : la_norm (la_norm a) = la_norm a := by
  unfold la_norm
  split_ifs <;> simp_all

theorem la_norm_bit (b : Bool) : la_norm (bitCode b) = bitCode b := by
  cases b <;> rfl

theorem la_tN_length (T : ℕ) : (la_tN T).length = T := by
  simp [la_tN]

theorem la_tN_getD {T a : ℕ} (ha : a < T) : (la_tN T).getD a 0 = la_norm a := by
  unfold la_tN
  simp_all

theorem la_hd_mv (d J v₀ a : ℕ) :
    la_hd (la_hsMv d J v₀) (la_norm a) = ((d, v₀ + la_norm a), (J, 0)) := by
  unfold la_norm la_hd la_hsMv
  split_ifs <;> simp

theorem la_pushes_mv (T d J v₀ : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, a < T) :
    la_pushes (la_tN T) (la_hsMv d J v₀) l =
      l.flatMap fun a => [(d, v₀ + la_norm a), (J, 0)] := by
  unfold la_pushes
  apply List.flatMap_congr
  intro a ha
  rw [la_tN_getD (hl a ha), la_hd_mv]

theorem la_mv {Q : Prog} {B j X src d J v₀ T : ℕ}
    (hQ : ∀ m < 5, Q.getD (B * m + j) .halt = la_gat B j X src (la_tN T) (la_hsMv d J v₀) m)
    (hd : d ≠ src) (hJ : J ≠ src) (hdJ : d ≠ J) {l : List ℕ} {S : ℕ → List ℕ}
    (hS : S src = l) (hl : ∀ a ∈ l, a < T) :
    ∃ S' : ℕ → List ℕ, (step Q)^[3 * l.length + 1] ⟨some j, S⟩ = ⟨some X, S'⟩ ∧
      S' d = (l.map fun a => v₀ + la_norm a).reverse ++ S d ∧
      ∀ i, i ≠ src → i ≠ d → i ≠ J → S' i = S i := by
  have hlen : (la_hsMv d J v₀).length = 2 := rfl
  have hsrc : ∀ i < (la_hsMv d J v₀).length,
      (la_hd (la_hsMv d J v₀) i).1.1 ≠ src ∧ (la_hd (la_hsMv d J v₀) i).2.1 ≠ src := by
    intro i hi
    rw [hlen] at hi
    interval_cases i <;> simp [la_hd, la_hsMv, hd, hJ]
  have hQ' : ∀ m < 2 * (la_hsMv d J v₀).length + 1,
      Q.getD (B * m + j) .halt = la_gat B j X src (la_tN T) (la_hsMv d J v₀) m := by simp_all
  have hdisp : ∀ a ∈ l, a < (la_tN T).length ∧ (la_tN T).getD a 0 < (la_hsMv d J v₀).length := by
    intro a ha
    rw [la_tN_length, la_tN_getD (hl a ha), hlen]
    exact ⟨hl a ha, la_norm_lt a⟩
  refine ⟨_, la_xfer hQ' hsrc l S hS hdisp, ?_, ?_⟩
  · simp only [la_res, if_neg hd, la_pushes_mv T d J v₀ l hl]
    rw [la_vals_fst d l (fun a => v₀ + la_norm a) (fun _ => (J, 0)) (fun _ => Ne.symm hdJ)]
  · intro i h1 h2 h3
    simp only [la_res, if_neg h1, la_pushes_mv T d J v₀ l hl]
    rw [la_vals_none i l (fun a => (d, v₀ + la_norm a)) (fun _ => (J, 0))
      (fun _ => Ne.symm h2) (fun _ => Ne.symm h3)]
    rfl

def la_hsS (dA dB dW J : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((dA, 0), (dB, 0)), ((dA, 1), (dB, 1)), ((dW, 0), (J, 0)), ((dW, 1), (J, 0))]

theorem la_pushes_x (dA dB dW J : ℕ) (x : List Bool) :
    la_pushes [0, 1, 2, 3] (la_hsS dA dB dW J) (x.map bitCode) =
      x.flatMap fun b => [(dA, bitCode b), (dB, bitCode b)] := by
  induction x with
  | nil => rfl
  | cons b x ih =>
      rw [List.map_cons, la_pushes_cons, ih, List.flatMap_cons]
      cases b <;> rfl

theorem la_pushes_w (dA dB dW J : ℕ) (w : List Bool) :
    la_pushes [0, 1, 2, 3] (la_hsS dA dB dW J) (w.map fun b => 2 + bitCode b) =
      w.flatMap fun b => [(dW, bitCode b), (J, 0)] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      rw [List.map_cons, la_pushes_cons, ih, List.flatMap_cons]
      cases b <;> rfl

theorem la_pushes_append (tbl : List ℕ) (hs : List ((ℕ × ℕ) × (ℕ × ℕ))) (l₁ l₂ : List ℕ) :
    la_pushes tbl hs (l₁ ++ l₂) = la_pushes tbl hs l₁ ++ la_pushes tbl hs l₂ := by
  simp [la_pushes, List.flatMap_append]

theorem la_pairCode_length (x w : List Bool) : (pairCode x w).length = x.length + w.length := by
  simp [pairCode]

theorem la_split {Q : Prog} {B j X src dA dB dW J : ℕ}
    (hQ : ∀ m < 9, Q.getD (B * m + j) .halt = la_gat B j X src [0, 1, 2, 3] (la_hsS dA dB dW J) m)
    (h1 : dA ≠ src) (h2 : dB ≠ src) (h3 : dW ≠ src) (h4 : J ≠ src) (h5 : dA ≠ dB) (h6 : dA ≠ dW)
    (h7 : dA ≠ J) (h8 : dB ≠ dW) (h9 : dB ≠ J) (h10 : dW ≠ J) {x w : List Bool}
    {S : ℕ → List ℕ} (hS : S src = pairCode x w) :
    ∃ S' : ℕ → List ℕ, (step Q)^[3 * (x.length + w.length) + 1] ⟨some j, S⟩ = ⟨some X, S'⟩ ∧
      S' dA = (x.map bitCode).reverse ++ S dA ∧ S' dB = (x.map bitCode).reverse ++ S dB ∧
      S' dW = (w.map bitCode).reverse ++ S dW ∧
      ∀ i, i ≠ src → i ≠ dA → i ≠ dB → i ≠ dW → i ≠ J → S' i = S i := by
  have hlen : (la_hsS dA dB dW J).length = 4 := rfl
  have hsrc : ∀ i < (la_hsS dA dB dW J).length,
      (la_hd (la_hsS dA dB dW J) i).1.1 ≠ src ∧ (la_hd (la_hsS dA dB dW J) i).2.1 ≠ src := by
    intro i hi
    rw [hlen] at hi
    interval_cases i <;> simp [la_hd, la_hsS, h1, h2, h3, h4]
  have hQ' : ∀ m < 2 * (la_hsS dA dB dW J).length + 1,
      Q.getD (B * m + j) .halt = la_gat B j X src [0, 1, 2, 3] (la_hsS dA dB dW J) m := by simp_all
  have hdisp : ∀ a ∈ pairCode x w,
      a < ([0, 1, 2, 3] : List ℕ).length ∧
        ([0, 1, 2, 3] : List ℕ).getD a 0 < (la_hsS dA dB dW J).length := by
    intro a ha
    rw [pairCode, List.mem_append, List.mem_map, List.mem_map] at ha
    rcases ha with ⟨b, -, rfl⟩ | ⟨b, -, rfl⟩ <;> cases b <;> simp [la_hsS, bitCode]
  have hx := la_xfer hQ' hsrc (pairCode x w) S hS hdisp
  rw [la_pairCode_length] at hx
  have ep : la_pushes [0, 1, 2, 3] (la_hsS dA dB dW J) (pairCode x w) =
      (x.flatMap fun b => [(dA, bitCode b), (dB, bitCode b)]) ++
        (w.flatMap fun b => [(dW, bitCode b), (J, 0)]) := by
    rw [pairCode, la_pushes_append, la_pushes_x, la_pushes_w]
  refine ⟨_, hx, ?_, ?_, ?_, ?_⟩
  · simp only [la_res, if_neg h1, ep, la_vals_append]
    rw [la_vals_fst dA x bitCode (fun b => (dB, bitCode b)) (fun _ => Ne.symm h5),
      la_vals_none dA w (fun b => (dW, bitCode b)) (fun _ => (J, 0)) (fun _ => Ne.symm h6)
        (fun _ => Ne.symm h7)]
    simp
  · simp only [la_res, if_neg h2, ep, la_vals_append]
    rw [la_vals_snd dB x bitCode (fun b => (dA, bitCode b)) (fun _ => h5),
      la_vals_none dB w (fun b => (dW, bitCode b)) (fun _ => (J, 0)) (fun _ => Ne.symm h8)
        (fun _ => Ne.symm h9)]
    simp
  · simp only [la_res, if_neg h3, ep, la_vals_append]
    rw [la_vals_none dW x (fun b => (dA, bitCode b)) (fun b => (dB, bitCode b)) (fun _ => h6)
        (fun _ => h8),
      la_vals_fst dW w bitCode (fun _ => (J, 0)) (fun _ => Ne.symm h10)]
    simp
  · intro i hi1 hi2 hi3 hi4 hi5
    simp only [la_res, if_neg hi1, ep, la_vals_append]
    rw [la_vals_none i x (fun b => (dA, bitCode b)) (fun b => (dB, bitCode b))
        (fun _ => Ne.symm hi2) (fun _ => Ne.symm hi3),
      la_vals_none i w (fun b => (dW, bitCode b)) (fun _ => (J, 0)) (fun _ => Ne.symm hi4)
        (fun _ => Ne.symm hi5)]
    rfl

end B0001.Link
