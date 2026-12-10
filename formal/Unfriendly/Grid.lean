import Unfriendly.Geometry
namespace Seven
/-! The seven-row specialization of the literal board enumerator. -/
abbrev tails := Diagram.tails (strip 7)
abbrev boards := Diagram.boards (strip 7)
abbrev count := Diagram.count (strip 7)
abbrev op := Diagram.op (strip 7)
abbrev observe := Diagram.observe (strip 7)
abbrev terminal := Diagram.terminal (strip 7)
abbrev iter := Diagram.iter (strip 7)
abbrev poly := Diagram.poly (strip 7)
abbrev samples := Diagram.samples (strip 7)
abbrev trace := Diagram.trace (strip 7)
theorem iter_succ' (k : Nat) (v : Vec) : iter (k+1) v = iter k (op v) :=
  Diagram.iter_succ' (strip 7) k v
abbrev tail_count := Diagram.tail_count (strip 7)
theorem count_eq (k : Nat) : count (k+2) = observe (iter k terminal) :=
  Diagram.count_eq (strip 7) k
abbrev op_mix := Diagram.op_mix (strip 7)
abbrev iter_mix := Diagram.iter_mix (strip 7)
abbrev op_zero := Diagram.op_zero (strip 7)
theorem iter_zero (k : Nat) : iter k zeroV = zeroV := Diagram.iter_zero (strip 7) k
abbrev observe_poly := Diagram.observe_poly (strip 7)
theorem trace_get (k : Nat) (v : Vec) (i : Nat) (hi : i<k) :
    (trace k v)[i]? = some (observe (iter i v)) := Diagram.trace_get (strip 7) k v i hi
end Seven
