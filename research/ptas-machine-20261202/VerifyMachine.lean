import TournamentMachineResearch

#print axioms TournamentTM2Decode.decode_outputs_in_time
#print axioms TournamentTM2Decode.decode_encoded_in_time
#print axioms TournamentTM2UnaryDouble.caller_double_exact
#print axioms TournamentHeaderSemantics.parse_in_input_length
#print axioms TournamentInputLength.polynomial_bound_transfer
#print axioms TournamentTimedTransfer.field_then

open Computability Turing TournamentTM2Decode

def runExample (n : ℕ) : Nat × Option (Bool × Nat) :=
  let steps := (decode_outputs_in_time n).steps
  let result := (fun c : Option machine.Cfg => c.bind machine.step)^[steps]
    (some (initList machine ((encodeNat n).map Γ'.bit).reverse))
  (steps, result.map fun cfg => (cfg.l.isNone, (cfg.stk machine.k₁).length))

#eval runExample 0
#eval runExample 1
#eval runExample 13

example (n : ℕ) : Nonempty (TM2OutputsInTime machine
    ((encodeNat n).map Γ'.bit).reverse
    (some (TournamentTM2UnaryDouble.unary n)) (3*n + 3*(encodeNat n).length + 2)) :=
  ⟨decode_outputs_in_time n⟩
