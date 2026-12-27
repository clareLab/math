module

public import B0145.Fano.Dichotomy

@[expose] public section

namespace B0145.Fano

open B0017.Statements B0017.Z4Cube Finset
open Statements (Bits4)

noncomputable section

theorem ortho_iff : ∀ (x : Label) (u : V), ortho x u ↔ dot (normal x) u = 0 := by decide

theorem dot_table : ∀ (x : Label) (a0 a1 a2 a3 a4 a5 a6 : Fin 2), a2 = a0 + a1 →
    a4 = a0 + a3 → a5 = a1 + a3 → a6 = a2 + a3 →
      dot (normal x) (a0, a1, a3) = ![a0, a1, a2, a3, a4, a5, a6] x := by
  decide +kernel

theorem vec_eta (f : Label → Fin 2) : ![f 0, f 1, f 2, f 3, f 4, f 5, f 6] = f := by
  funext i
  fin_cases i <;> rfl

theorem dot_of_relations (x : Label) (f : Label → Fin 2) (h2 : f 2 = f 0 + f 1)
    (h4 : f 4 = f 0 + f 3) (h5 : f 5 = f 1 + f 3) (h6 : f 6 = f 2 + f 3) :
    dot (normal x) (f 0, f 1, f 3) = f x := by
  rw [dot_table x _ _ _ _ _ _ _ h2 h4 h5 h6, vec_eta]

theorem dot_coords : ∀ u : V, (dot (normal 0) u, dot (normal 1) u, dot (normal 3) u) = u := by
  decide

theorem twist_in : ∀ (x : Label) (p : V), ortho x p → ortho 2 p →
    phi x p = phi 2 p ∨ x ∉ line 6 := by
  decide +kernel

def PlaneCondition (x : Label) (a : Bits4) : Prop := ∀ m, ortho x m → ev a m (phi x m) = 0

instance (x : Label) (a : Bits4) : Decidable (PlaneCondition x a) := by
  unfold PlaneCondition
  infer_instance

def SumCondition (k : Label) (a b : Bits4) : Prop := ∀ u c, ev a u c + ev b u c = dot (normal k) u

instance (k : Label) (a b : Bits4) : Decidable (SumCondition k a b) := by
  unfold SumCondition
  infer_instance

theorem first_bit : ∀ i j k : Label, i ∈ line 6 → j ∈ line 6 → k ∈ line 6 → i ≠ j → i ≠ k →
    j ≠ k → ∀ a b : Bits4, PlaneCondition i a → PlaneCondition k a → PlaneCondition j b →
      PlaneCondition k b → SumCondition k a b → ev a 0 1 = 1 := by
  decide +kernel

theorem dot_zero : ∀ x : Label, dot (normal x) 0 = 0 := by decide

theorem add_eq_zero_bit : ∀ a b : Fin 2, a + b = 0 → b = 0 → a = 0 := by decide

def outerBit (s : Finset Label) : ℕ := if ∀ x ∈ s, x ∉ line 6 then 1 else 0

def twistBit (s : Finset Label) (p : V) : Fin 2 := if (2 : Label) ∈ s then phi 2 p else 0

theorem card_inf_ker {G : Type} [AddCommGroup G] (L : AddSubgroup G) (f : G →+ Fin 2) {g : G}
    (hg : g ∈ L) (fg : f g = 1) : Nat.card L = 2 * Nat.card ↥(L ⊓ f.ker) := by
  have hmap : L.map f = ⊤ := by
    rw [eq_top_iff]
    intro b _
    rcases bit_cases b with rfl | rfl
    · exact AddSubgroup.zero_mem _
    · exact ⟨g, hg, fg⟩
  have hcomap : Nat.card ↥(L.comap f.ker.subtype) = Nat.card ↥(L ⊓ f.ker) :=
    Nat.card_congr ⟨fun x => ⟨x.1.1, AddSubgroup.mem_inf.mpr ⟨x.2, x.1.2⟩⟩,
      fun y => ⟨⟨y.1, (AddSubgroup.mem_inf.mp y.2).2⟩, (AddSubgroup.mem_inf.mp y.2).1⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [kernel_card f L, hmap, AddSubgroup.card_top, hcomap, Nat.card_eq_fintype_card (α := Fin 2),
    Fintype.card_fin]

variable {E : Type} [AddCommGroup E] (exp : ∀ t : E, t + t = 0)
  {H : Label → AddSubgroup (Ambient E)} (dc : DigitCondition H) {i j k : Label}

namespace Obstruction

variable {exp} (ob : Obstruction exp H i j k)

def retraction : Digits E →+ V := (ob.l 0).prod ((ob.l 1).prod (ob.l 3))

theorem dot_retraction (κ : Digits E) (x : Label) :
    dot (normal x) (ob.retraction κ) = ob.l x κ := by
  obtain ⟨r2, r4, r5, r6⟩ := line_relations ob.l ob.lines κ
  exact dot_of_relations x (fun y => ob.l y κ) r2 r4 r5 r6

theorem ortho_retraction {x : Label} {κ : Digits E} (h : κ ∈ U exp H x) :
    ortho x (ob.retraction κ) := by
  rw [ortho_iff, dot_retraction]
  exact ob.vanish x κ h

theorem retraction_digitVec (u : V) (c : Fin 2) : ob.retraction (digitVec u c) = u := by
  change (ob.l 0 (digitVec u c), ob.l 1 (digitVec u c), ob.l 3 (digitVec u c)) = u
  rw [ob.std, ob.std, ob.std]
  exact dot_coords u

include dc in
theorem mem_twist (s : Finset Label) (κ : Digits E) {x : Label} (hx : x ∈ s)
    (hp : ∀ y ∈ s, ortho y (ob.retraction κ)) :
    κ ∈ U exp H x ↔
      κ + digitVec (ob.retraction κ) (twistBit s (ob.retraction κ)) ∈ U exp H x := by
  set p := ob.retraction κ
  have hcase : phi x p = twistBit s p ∨ x ∉ line 6 := by
    by_cases h2 : (2 : Label) ∈ s
    · rw [twistBit, ite_eq_left h2]
      exact twist_in x p (hp x hx) (hp 2 h2)
    · left
      have x2 : x ≠ 2 := fun e => h2 (e ▸ hx)
      rw [twistBit, ite_eq_right h2, phi, ite_eq_right x2]
  have hd : digitVec p (phi x p) + digitVec p (twistBit s p) ∈ U exp H x := by
    rw [← digitVec_add, twice]
    rcases hcase with e | out
    · rw [e, bit_double, digitVec_zero]
      exact (U exp H x).zero_mem
    · rcases bit_cases (phi x p + twistBit s p) with c | c
      · rw [c, digitVec_zero]
        exact (U exp H x).zero_mem
      · rw [c]
        exact delta_mem exp dc out
  have hφ := plane_mem exp dc (hp x hx)
  have eq : κ + digitVec p (twistBit s p) =
      κ + digitVec p (phi x p) + (digitVec p (phi x p) + digitVec p (twistBit s p)) := by
    rw [← add_assoc, add_assoc κ, digits_two exp, add_zero]
  rw [eq, (U exp H x).add_mem_cancel_right hd, (U exp H x).add_mem_cancel_right hφ]

include dc in
theorem card_twist (s : Finset Label) :
    Nat.card ↥(s.inf (U exp H)) =
      Nat.card {p : V // ∀ x ∈ s, ortho x p} * Nat.card ↥(s.inf (U exp H) ⊓ ob.retraction.ker) := by
  have shift : ∀ (κ : Digits E) (p : V), ob.retraction κ = 0 →
      ob.retraction (κ + digitVec p (twistBit s p)) = p := fun κ p h => by
    rw [map_add, h, zero_add, retraction_digitVec]
  have back : ∀ (κ : Digits E) (d : Digits E), κ + d + d = κ := fun κ d => by
    rw [add_assoc, digits_two exp, add_zero]
  let e : ↥(s.inf (U exp H)) ≃ {p : V // ∀ x ∈ s, ortho x p} ×
      ↥(s.inf (U exp H) ⊓ ob.retraction.ker) :=
    { toFun := fun κ =>
        (⟨ob.retraction κ.1, fun x hx =>
          ob.ortho_retraction (((mem_meet _ _ _).mp κ.2) x hx)⟩,
        ⟨κ.1 + digitVec (ob.retraction κ.1) (twistBit s (ob.retraction κ.1)),
          AddSubgroup.mem_inf.mpr ⟨(mem_meet _ _ _).mpr fun x hx =>
            (ob.mem_twist dc s κ.1 hx fun y hy =>
              ob.ortho_retraction (((mem_meet _ _ _).mp κ.2) y hy)).mp
                (((mem_meet _ _ _).mp κ.2) x hx),
            by rw [AddMonoidHom.mem_ker, map_add, retraction_digitVec, twice]⟩⟩)
      invFun := fun q =>
        ⟨q.2.1 + digitVec q.1.1 (twistBit s q.1.1), (mem_meet _ _ _).mpr fun x hx => by
          have hk : ob.retraction q.2.1 = 0 := (AddSubgroup.mem_inf.mp q.2.2).2
          have hm := (mem_meet _ _ _).mp (AddSubgroup.mem_inf.mp q.2.2).1
          have hs := shift q.2.1 q.1.1 hk
          refine (ob.mem_twist dc s _ hx fun y hy => ?_).mpr ?_
          · rw [hs]
            exact q.1.2 y hy
          · rw [hs, back]
            exact hm x hx⟩
      left_inv := fun κ => Subtype.ext (back _ _)
      right_inv := fun q => by
        have hk : ob.retraction q.2.1 = 0 := (AddSubgroup.mem_inf.mp q.2.2).2
        have hs := shift q.2.1 q.1.1 hk
        refine Prod.ext (Subtype.ext hs) (Subtype.ext ?_)
        change q.2.1 + digitVec q.1.1 (twistBit s q.1.1) +
          digitVec (ob.retraction (q.2.1 + digitVec q.1.1 (twistBit s q.1.1)))
            (twistBit s (ob.retraction (q.2.1 + digitVec q.1.1 (twistBit s q.1.1)))) = q.2.1
        rw [hs, back] }
  rw [Nat.card_congr e, Nat.card_prod]

include dc in
theorem first_bit_one (hi : i ∈ line 6) (hj : j ∈ line 6) (hk : k ∈ line 6) (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) : ob.μ (digitVec 0 1) = 1 := by
  rw [eval_bits]
  refine first_bit i j k hi hj hk ij ik jk _ (bitsOf ob.ν) (fun m hm => ?_) (fun m hm => ?_)
    (fun m hm => ?_) (fun m hm => ?_) (fun u c => ?_)
  · rw [← eval_bits]
    exact ob.μi _ (plane_mem exp dc hm)
  · rw [← eval_bits]
    exact ob.μk _ (plane_mem exp dc hm)
  · rw [← eval_bits]
    exact ob.νj _ (plane_mem exp dc hm)
  · rw [← eval_bits]
    exact ob.νk _ (plane_mem exp dc hm)
  · rw [← eval_bits, ← eval_bits, ob.sum, ob.std]

theorem μ_eq_zero_of_mem_j {κ : Digits E} (h : κ ∈ U exp H j) (hρ : ob.retraction κ = 0) :
    ob.μ κ = 0 := by
  have s := ob.sum κ
  rw [← dot_retraction, hρ, dot_zero, ob.νj κ h] at s
  exact add_eq_zero_bit _ _ s rfl

def kernel : AddSubgroup (Digits E) := ob.retraction.ker ⊓ ob.μ.ker

def family (x : Label) : AddSubgroup (V × ↥ob.kernel) :=
  (projImage (H x)).prod ((U exp H x).comap ob.kernel.subtype)

include dc in
theorem card_family (s : Finset Label) :
    Nat.card ↥(s.inf ob.family) =
      Nat.card {p : V // ∀ x ∈ s, ortho x p} * Nat.card ↥(s.inf (U exp H) ⊓ ob.kernel) := by
  have plane_iff : ∀ x p, p ∈ projImage (H x) ↔ ortho x p := fun x p =>
    Set.ext_iff.mp (dc.aligned x) p
  let e : ↥(s.inf ob.family) ≃ {p : V // ∀ x ∈ s, ortho x p} × ↥(s.inf (U exp H) ⊓ ob.kernel) :=
    { toFun := fun q =>
        (⟨q.1.1, fun x hx =>
          (plane_iff x _).mp (AddSubgroup.mem_prod.mp (((mem_meet _ _ _).mp q.2) x hx)).1⟩,
          ⟨q.1.2.1, AddSubgroup.mem_inf.mpr ⟨(mem_meet _ _ _).mpr fun x hx =>
            (AddSubgroup.mem_prod.mp (((mem_meet _ _ _).mp q.2) x hx)).2, q.1.2.2⟩⟩)
      invFun := fun r =>
        ⟨(r.1.1, ⟨r.2.1, (AddSubgroup.mem_inf.mp r.2.2).2⟩), (mem_meet _ _ _).mpr fun x hx =>
          AddSubgroup.mem_prod.mpr ⟨(plane_iff x _).mpr (r.1.2 x hx),
            ((mem_meet _ _ _).mp (AddSubgroup.mem_inf.mp r.2.2).1) x hx⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod]

include dc in
theorem card_decomposition (hi : i ∈ line 6) (hj : j ∈ line 6) (hk : k ∈ line 6) (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) (s : Finset Label) :
    Nat.card ↥(s.inf H) =
      Nat.card ↥(projImage (s.inf H)) * 2 ^ outerBit s * Nat.card ↥(s.inf ob.family) := by
  rw [Fano.card_split exp H s, ob.card_twist dc s, ob.card_family dc s, kernel, ← inf_assoc]
  set L := s.inf (U exp H) ⊓ ob.retraction.ker
  have line_eq := third ij ik jk hi hj hk
  by_cases out : ∀ x ∈ s, x ∉ line 6
  · have hδ : digitVec 0 1 ∈ L := AddSubgroup.mem_inf.mpr ⟨(mem_meet _ _ _).mpr fun x hx =>
      delta_mem exp dc (out x hx), by rw [AddMonoidHom.mem_ker, retraction_digitVec]⟩
    rw [card_inf_ker L ob.μ hδ (ob.first_bit_one dc hi hj hk ij ik jk), outerBit,
      ite_eq_left out]
    ring
  · push Not at out
    obtain ⟨x, hx, hl⟩ := out
    have xl := hl
    rw [line_eq, mem_insert, mem_insert, mem_singleton] at hl
    have vanish : ∀ g ∈ L, ob.μ g = 0 := fun g hg => by
      obtain ⟨hU, hρ⟩ := AddSubgroup.mem_inf.mp hg
      have hgx := (mem_meet _ _ _).mp hU x hx
      rcases hl with rfl | rfl | rfl
      · exact ob.μi g hgx
      · exact ob.μ_eq_zero_of_mem_j hgx hρ
      · exact ob.μk g hgx
    have eqL : L ⊓ ob.μ.ker = L :=
      inf_eq_left.mpr fun g hg => (AddMonoidHom.mem_ker).mpr (vanish g hg)
    have hn : ¬ ∀ y ∈ s, y ∉ line 6 := fun h => h x hx xl
    rw [eqL, outerBit, ite_eq_right hn, pow_zero, mul_one]

end Obstruction

end

end B0145.Fano
