import TournamentImplementationResearch

#check TournamentNaturalAnswer.original_quality
#check TournamentTM2ParsedSquare.parsed_square_in_time
#check TournamentTM2MatrixAddress.clean_in_time
#check TournamentTM2EncodeNatural.encode_outputs_in_time
#check TournamentTM2Cleanup.plan_to_output

#print axioms TournamentNaturalAnswer.original_quality
#print axioms TournamentNaturalAnswer.answerNat_eq_memo
#print axioms TournamentNaturalAnswer.answerNat_perm_range
#print axioms TournamentNaturalAnswer.original_output_length
#print axioms TournamentIntervalMemo.full_table_entries
#print axioms TournamentIntervalMemo.lookup_build
#print axioms TournamentIntervalMemoApproximation.multiplicative_bound
#print axioms TournamentNaturalScoring.solveNat_eq
#print axioms TournamentNaturalAdditiveAlgorithm.memo_eq_encoded
#print axioms TournamentRankingEncoding.listCost_encode
#print axioms TournamentListLocalSearch.algorithm_eq_answer
#print axioms TournamentListLocalSearch.local_optimal
#print axioms TournamentListLocalSearch.cost_le_five
#print axioms TournamentTM2Embedding.terminal_run_lift
#print axioms TournamentNumericHeaderContinuation.header_in_caller
#print axioms TournamentTM2Arithmetic.machine_product
#print axioms TournamentTM2ParsedSquare.parsed_square_in_time
#print axioms TournamentTM2MatrixRead.matrix_entry_in_time
#print axioms TournamentTM2MatrixAddress.clean_in_time
#print axioms TournamentTM2EncodeNatural.caller_exact
#print axioms TournamentTM2EncodeNatural.encode_outputs_in_time
#print axioms TournamentTM2Cleanup.plan_to_output

namespace ImplementationAudit

example (ε : OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments.Tolerance)
    (input : OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments.Input) :
    TournamentInputLength.word ε.val.num.natAbs ε.val.den input.2 =
      OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments.encodeInput ε input := rfl

example (n : ℕ) : TournamentTM2EncodeNatural.field n =
    OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments.encodeNatural n := rfl

namespace Quality
open Computability TournamentNaturalAnswer TournamentRankingEncoding
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments


private def checkFields (a b n : ℕ) (matrix : List Γ') : List ℕ × ℕ :=
  let ranks := answerNat a b n matrix
  (ranks, (ranks.flatMap encodeNatural).length)

#eval checkFields 100000 1 0 []
#eval checkFields 0 0 1 [.bit false]
#eval checkFields 100000 1 2 [.bit false, .bit false, .bit true, .bit false]
#eval checkFields 100000 1 3 (matrixSymbols (n := 3) fun u v => decide ((u.val+1)%3=v.val))
end Quality

namespace LocalMove
open TournamentListLocalSearch TournamentRankingEncoding
open Computability
private def sample : List Γ' := ([false,true,true,false, false,false,false,true,
  false,true,false,false, true,false,true,false] : List Bool).map Γ'.bit
private def exampleRanks := borda 4 sample
#eval (exampleRanks, listCost 4 sample exampleRanks)
#eval (search 4 sample 1 exampleRanks, listCost 4 sample (search 4 sample 1 exampleRanks))
#eval (algorithm 4 sample, listCost 4 sample (algorithm 4 sample))
#eval TournamentLocal.localAnswer ⟨4, fun i j => arcAt 4 sample i j⟩
#eval (candidates 4 exampleRanks).length
#eval algorithm 0 []
#eval (algorithm 2 [.blank], TournamentLocal.localAnswer ⟨2, fun i j => arcAt 2 [.blank] i j⟩)
end LocalMove

namespace ParsedSquare
open Computability Turing TournamentTM2ParsedSquare

def checkParsedSquare (a b n : ℕ) : ℕ × Bool := Id.run do
  let adj := fun u v : Fin n => decide (u.val < v.val)
  let word := TournamentInputLength.word a b adj
  let steps := TournamentTM2NumericHeader.numericTime a b n + (2*n+2) + (n*(2*n+4)+2)
  let allStacks : List Stack := [.inl none, .inl (some none),
    .inl (some (some 0)), .inl (some (some 1)), .inl (some (some 2)), .inl (some (some 3)),
    .inr 0, .inr 1]
  let expected := config .done (TournamentInputLength.matrixWord adj) n a b n (n*n)
  let result := (TournamentTimedTransfer.next machine.step)^[steps] (some (initList machine word))
  return (steps, match result with
    | none => false
    | some c =>
      let actualLabel : Option Label := c.l
      decide (actualLabel = some (pc .done)) && (!c.var) &&
      allStacks.all (fun k =>
        let actualWord : List Γ' := c.stk k
        let expectedWord : List Γ' := expected.stk k
        decide (actualWord = expectedWord)) &&
      decide (steps ≤ 16*word.length+4*(a+b)+4))

#eval checkParsedSquare 0 1 0
#eval checkParsedSquare 5 2 3
#eval checkParsedSquare 2 5 4
#eval ((List.range 4).flatMap fun a => (List.range 4).flatMap fun b =>
  (List.range 7).map fun n => (checkParsedSquare a b n).2).all id
end ParsedSquare

namespace Serializer
open Computability TournamentTM2EncodeNatural

example (n : ℕ) : field n = TournamentInputLength.encodeNatural n := rfl


private def showSymbol : Γ' → Char
  | .bit true => '1' | .bit false => '0' | .comma => ','
  | .ket => ']' | .bra => '[' | .blank => '_'

-- Execute the actual transition function. Keep a nonempty suffix and a tagged caller stack.
private def runField (n : ℕ) : Option (Bool × ℕ × String × String × ℕ) :=
  let saved : Fin 1 → List Γ' := fun _ => [.bra]
  let f := next (command (m := 1) id)
  (f^[exactTime n] (some (config id .boot n 0 [] [.ket] saved))).map fun c =>
    (decide (c.l = some .done), exactTime n, String.ofList ((c.stk output).map showSymbol),
      String.ofList ((c.stk (some (some (some (some 0))))).map showSymbol),
      (c.stk count).length + (c.stk quotient).length + (c.stk digits).length)

#eval ([0, 1, 2, 4, 6, 13, 258] : List ℕ).map runField
end Serializer

namespace MatrixAddress
open Computability TournamentTM2MatrixAddress

-- Verify every active stack, a saved caller stack, and both values of the fetched bit.
private def runEntry {n : ℕ} (u v : Fin n) : Bool :=
  let adj := fun x y : Fin n => decide (x < y)
  let mat := TournamentInputLength.matrixWord adj
  let extra : Fin 1 → List Γ' := fun _ => [.bra]
  let out : List Γ' := [.comma]
  let expected := config .done n u v 0 mat (.bit (adj u v) :: out) extra
  let steps := 5*(u.val*n+v.val)+4*u.val+7
  let allPorts : List (Stack 1) := [.inl .address, .inl .matrix, .inl .scratch, .inl .output,
    .inl .width, .inl .row, .inl .column, .inl .savedRow, .inr 0]
  match (TournamentTimedTransfer.next (machine 1).step)^[steps]
    (some (config .copy n u v 0 mat out extra)) with
  | none => false
  | some actual =>
    let label : Option Label := actual.l
    decide (label = some .done) && (!actual.var) && allPorts.all fun k =>
      let actualWord : List Γ' := actual.stk k
      let expectedWord : List Γ' := expected.stk k
      decide (actualWord = expectedWord)

#eval (List.finRange 4).all fun u => (List.finRange 4).all (fun v => runEntry u v)
end MatrixAddress

namespace Cleanup
open Turing Computability TournamentTM2Cleanup

def program (l : Fin 3) : TournamentTM2UnaryDouble.Command (Fin 3) (Fin 3) :=
  if l = 0 then clearStatement 1 0 1 else if l = 1 then clearStatement 2 1 2 else .halt

def machine : FinTM2 where
  K := Fin 3
  k₀ := 1
  k₁ := 0
  Γ _ := Γ'
  Λ := Fin 3
  main := 0
  σ := Bool
  initialState := false
  m := program

def todo : List (Fin 3 × Fin 3) := [(1,0),(2,1)]
def bank (out a b : List Γ') (k : Fin 3) := if k = 0 then out else if k = 1 then a else b

def runCheck (a b : List Γ') : Bool :=
  let out : List Γ' := [.bit false,.comma]
  match (TournamentTimedTransfer.next (TM2.step program))^[a.length+b.length+3]
      (some (config 0 (bank out a b))) with
  | none => false
  | some c => decide (c.l = none) && (!c.var) &&
    decide (c.stk 0 = out) && decide (c.stk 1 = []) && decide (c.stk 2 = [])

#eval runCheck [] []
#eval runCheck [.blank,.comma,.bit true] [.bit false,.bit true]
end Cleanup

end ImplementationAudit

