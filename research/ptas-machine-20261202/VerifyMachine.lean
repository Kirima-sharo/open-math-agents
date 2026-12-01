import TournamentMachineResearch

#print axioms TournamentTM2Decode.decode_outputs_in_time
#print axioms TournamentTM2Decode.decode_encoded_in_time
#print axioms TournamentTM2UnaryDouble.caller_double_exact
#print axioms TournamentHeaderSemantics.parse_in_input_length
#print axioms TournamentInputLength.polynomial_bound_transfer
#print axioms TournamentTimedTransfer.field_then
#print axioms TournamentTM2NumericHeader.numeric_header_in_time
#print axioms TournamentNumericHeaderPolynomial.parse_in_polynomial
#print axioms TournamentNumericHeaderPolynomial.fixed_parameter_polynomial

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

namespace NumericHeaderExamples
open TournamentTM2NumericHeader

def runHeader (a b n : ℕ) : Nat × Option (Bool × List Nat × Bool) :=
  let tail : List Γ' := [.blank, .bit true, .bit false, .comma]
  let input := TournamentTM2InputHeader.headerWord (encodeNat a) (encodeNat b) (encodeNat n) tail
  let steps := numericTime a b n
  let result := TournamentTM2NumericHeader.next^[steps]
    (some (initList TournamentTM2NumericHeader.machine input))
  (steps, result.map fun cfg =>
    let pc : Option TournamentTM2NumericHeader.Label := cfg.l
    let remaining : List Γ' := cfg.stk inputStack
    (decide (pc = some .afterHeader),
      [(cfg.stk numeratorStack).length, (cfg.stk denominatorStack).length,
        (cfg.stk none).length, (cfg.stk (some none)).length,
        (cfg.stk TournamentTM2NumericHeader.digitsStack).length],
      decide (remaining = tail)))

#eval runHeader 0 0 0
#eval runHeader 5 2 3
#eval runHeader 0 1 0
end NumericHeaderExamples

#print axioms TournamentAccuracyNatural.encoded_parameters_eq
#print axioms TournamentAccuracyNatural.compiled_accuracy_terminates
#print axioms TournamentAccuracyNatural.fixed_prelude_polynomial
#eval (TournamentAccuracyNatural.bucketCount 2 5, TournamentAccuracyNatural.sampleScale 2 5)
#eval (TournamentAccuracyNatural.bucketCount 0 5, TournamentAccuracyNatural.sampleScale 0 5)
