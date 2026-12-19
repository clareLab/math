module

public import B0013.UniformLoop

@[expose] public section

namespace B0013.Wide.Uniform
open Statements Finset

open B0013.Bits

variable {I J A B C : Type} [Binary A] [Binary B] [Binary C] {e : I → A}

def On (e : I → A) (f : I → B) :=
  ∃ g : A → B, Poly g ∧ ∀ i, g (e i) = f i

def Small (e : I → A) (n : I → Nat) := On e (fun i => unary (n i))

theorem On.input (e : I → A) : On e e := ⟨_, Poly.ident, fun _ => rfl⟩
theorem On.const (b : B) : On e (fun _ => b) := ⟨_, Poly.const b, fun _ => rfl⟩

theorem On.map {f : I → B} {g : B → C} (h : On e f) (p : Poly g) :
    On e (fun i => g (f i)) := by
  obtain ⟨_, a, b⟩ := h
  exact ⟨_, p.comp a, fun i => by rw [b]⟩

theorem On.usingEnv {f : I → B} {env : J → C} {j : J → I} (h : On e f)
    (link : On env (fun t => e (j t))) : On env (fun t => f (j t)) := by
  obtain ⟨_, p, eq⟩ := h
  obtain ⟨_, q, same⟩ := link
  exact ⟨_, p.comp q, fun i => by rw [same, eq]⟩

theorem On.pair {f : I → B} {g : I → C} (h : On e f) (p : On e g) :
    On e (fun i => (f i, g i)) := by
  obtain ⟨_, a, b⟩ := h
  obtain ⟨_, c, d⟩ := p
  exact ⟨_, a.pair c, fun i => by rw [b, d]⟩

theorem On.congr {f g : I → B} (h : On e f) (eq : ∀ i, f i = g i) : On e g :=
  funext eq ▸ h

theorem On.join {f g : I → List B} (h : On e f) (p : On e g) :
    On e (fun i => f i ++ g i) := (h.pair p).map Poly.append

theorem On.cons {f : I → B} {g : I → List B} (h : On e f) (p : On e g) :
    On e (fun i => f i :: g i) := (h.pair p).map Poly.cons

theorem On.single {f : I → B} (h : On e f) :
    On e (fun i => [f i]) := h.cons (On.const [])

theorem On.triple {f g p : I → B} (a : On e f) (b : On e g) (c : On e p) :
    On e (fun i => [f i, g i, p i]) := a.cons (b.cons c.single)

theorem On.ite {c : I → Bool} {f g : I → B}
    (h : On e c) (a : On e f) (b : On e g) :
    On e (fun i => if c i then f i else g i) :=
  (h.pair (a.pair b)).map Poly.mux

theorem On.fixed (js : List J) {f : I → J → List B} (h : ∀ j, On e (fun i => f i j)) :
    On e (fun i => js.flatMap (f i)) := by
  induction js with
  | nil => exact On.const []
  | cons j js ih => simpa only [List.flatMap_cons] using (h j).join ih

theorem On.fixedMap (js : List J) {f : I → J → B} (h : ∀ j, On e (fun i => f i j)) :
    On e (fun i => js.map (f i)) := by
  induction js with
  | nil => exact On.const []
  | cons j js ih => simpa only [List.map_cons] using (h j).cons ih

variable {x y : I → Nat}

theorem Small.const (n : Nat) : Small e (fun _ => n) := On.const (unary n)
theorem Small.nat (p : Small e x) : On e x :=
  (On.map p Poly.length).congr (fun _ => length_unary _)
theorem Small.add (p : Small e x) (q : Small e y) : Small e (fun i => x i + y i) :=
  (On.join p q).congr (fun _ => (List.replicate_add ..).symm)
theorem Small.mul (p : Small e x) (q : Small e y) : Small e (fun i => x i * y i) :=
  ((On.pair p q).map Poly.times).congr (fun _ => by simp [unary])
theorem Small.pow (p : Small e x) (h : Nat) : Small e (fun i => x i ^ h) := by
  induction h with
  | zero => simp only [pow_zero]; exact .const 1
  | succ h ih => simpa only [pow_succ] using ih.mul p

theorem Small.le (p : Small e x) (q : Small e y) :
    On e (fun i => decide (x i ≤ y i)) :=
  ((On.pair p q).map Poly.fits).congr (fun _ => by simp)

theorem Small.sub (p : Small e x) (q : Small e y) : Small e (fun i => x i - y i) :=
  ((On.pair q p).map Poly.drop).congr (fun _ => by simp [unary])

end B0013.Wide.Uniform
