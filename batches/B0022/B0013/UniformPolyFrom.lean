module

public import B0013.UniformLoop

@[expose] public section

namespace B0013.Wide.Uniform
open Statements Finset

open B0013.Bits

variable {I J A B C : Type} [Binary A] [Binary B] [Binary C] {e : I → A}

def PolyFrom (e : I → A) (f : I → B) :=
  ∃ g : A → B, Poly g ∧ ∀ i, g (e i) = f i

def PolyUnaryFrom (e : I → A) (n : I → Nat) := PolyFrom e (fun i => unary (n i))

theorem PolyFrom.input (e : I → A) : PolyFrom e e := ⟨_, Poly.ident, fun _ => rfl⟩
theorem PolyFrom.const (b : B) : PolyFrom e (fun _ => b) := ⟨_, Poly.const b, fun _ => rfl⟩

theorem PolyFrom.map {f : I → B} {g : B → C} (h : PolyFrom e f) (p : Poly g) :
    PolyFrom e (fun i => g (f i)) := by
  obtain ⟨_, a, b⟩ := h
  exact ⟨_, p.comp a, fun i => by rw [b]⟩

theorem PolyFrom.usingEnv {f : I → B} {env : J → C} {j : J → I} (h : PolyFrom e f)
    (link : PolyFrom env (fun t => e (j t))) : PolyFrom env (fun t => f (j t)) := by
  obtain ⟨_, p, eq⟩ := h
  obtain ⟨_, q, same⟩ := link
  exact ⟨_, p.comp q, fun i => by rw [same, eq]⟩

theorem PolyFrom.pair {f : I → B} {g : I → C} (h : PolyFrom e f) (p : PolyFrom e g) :
    PolyFrom e (fun i => (f i, g i)) := by
  obtain ⟨_, a, b⟩ := h
  obtain ⟨_, c, d⟩ := p
  exact ⟨_, a.pair c, fun i => by rw [b, d]⟩

theorem PolyFrom.congr {f g : I → B} (h : PolyFrom e f) (eq : ∀ i, f i = g i) : PolyFrom e g :=
  funext eq ▸ h

theorem PolyFrom.join {f g : I → List B} (h : PolyFrom e f) (p : PolyFrom e g) :
    PolyFrom e (fun i => f i ++ g i) := (h.pair p).map Poly.append

theorem PolyFrom.cons {f : I → B} {g : I → List B} (h : PolyFrom e f) (p : PolyFrom e g) :
    PolyFrom e (fun i => f i :: g i) := (h.pair p).map Poly.cons

theorem PolyFrom.single {f : I → B} (h : PolyFrom e f) :
    PolyFrom e (fun i => [f i]) := h.cons (PolyFrom.const [])

theorem PolyFrom.triple {f g p : I → B} (a : PolyFrom e f) (b : PolyFrom e g) (c : PolyFrom e p) :
    PolyFrom e (fun i => [f i, g i, p i]) := a.cons (b.cons c.single)

theorem PolyFrom.ite {c : I → Bool} {f g : I → B}
    (h : PolyFrom e c) (a : PolyFrom e f) (b : PolyFrom e g) :
    PolyFrom e (fun i => if c i then f i else g i) :=
  (h.pair (a.pair b)).map Poly.mux

theorem PolyFrom.fixed (js : List J) {f : I → J → List B} (h : ∀ j, PolyFrom e (fun i => f i j)) :
    PolyFrom e (fun i => js.flatMap (f i)) := by
  induction js with
  | nil => exact PolyFrom.const []
  | cons j js ih => simpa only [List.flatMap_cons] using (h j).join ih

theorem PolyFrom.fixedMap (js : List J) {f : I → J → B} (h : ∀ j, PolyFrom e (fun i => f i j)) :
    PolyFrom e (fun i => js.map (f i)) := by
  induction js with
  | nil => exact PolyFrom.const []
  | cons j js ih => simpa only [List.map_cons] using (h j).cons ih

variable {x y : I → Nat}

theorem PolyUnaryFrom.const (n : Nat) : PolyUnaryFrom e (fun _ => n) := PolyFrom.const (unary n)
theorem PolyUnaryFrom.nat (p : PolyUnaryFrom e x) : PolyFrom e x :=
  (PolyFrom.map p Poly.length).congr (fun _ => length_unary _)
theorem PolyUnaryFrom.add (p : PolyUnaryFrom e x) (q : PolyUnaryFrom e y) :
    PolyUnaryFrom e (fun i => x i + y i) :=
  (PolyFrom.join p q).congr (fun _ => (List.replicate_add ..).symm)
theorem PolyUnaryFrom.mul (p : PolyUnaryFrom e x) (q : PolyUnaryFrom e y) :
    PolyUnaryFrom e (fun i => x i * y i) :=
  ((PolyFrom.pair p q).map Poly.times).congr (fun _ => by simp [unary])
theorem PolyUnaryFrom.pow (p : PolyUnaryFrom e x) (h : Nat) :
    PolyUnaryFrom e (fun i => x i ^ h) := by
  induction h with
  | zero => simp only [pow_zero]; exact .const 1
  | succ h ih => simpa only [pow_succ] using ih.mul p

theorem PolyUnaryFrom.le (p : PolyUnaryFrom e x) (q : PolyUnaryFrom e y) :
    PolyFrom e (fun i => decide (x i ≤ y i)) :=
  ((PolyFrom.pair p q).map Poly.fits).congr (fun _ => by simp)

theorem PolyUnaryFrom.sub (p : PolyUnaryFrom e x) (q : PolyUnaryFrom e y) :
    PolyUnaryFrom e (fun i => x i - y i) :=
  ((PolyFrom.pair q p).map Poly.drop).congr (fun _ => by simp [unary])

end B0013.Wide.Uniform
