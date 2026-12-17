module

public import B0009.QuadraticTradeoff
import Mathlib.Tactic.Ring

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling.Repeated
open Finset Resolution Replay

namespace Shape

variable (p : Shape)

def cache (r : Nat) := (range r).image p.anchor

theorem cache_size (r : Nat) : (p.cache r).card ≤ r :=
  card_image_le.trans (card_range _).le

end Shape

end B0009.Pebbling.Repeated
