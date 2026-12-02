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

-- BEGIN RECORD AND PRECISION AUDITS

#print axioms TournamentTM2Relabel.terminal_run
#print axioms TournamentTM2UnaryRecordRead.split_exact
#print axioms TournamentTM2UnaryRecordRead.read_exact
#print axioms TournamentTM2UnaryRecordRead.read_in_time
#print axioms TournamentTM2MatrixRead.frame_outside
#print axioms TournamentUnaryRecordStorage.record_length
#print axioms TournamentUnaryRecordStorage.rank_length
#print axioms TournamentUnaryRecordStorage.full_table_length
#print axioms TournamentTM2UnaryCompare.compare_exact
#print axioms TournamentTM2UnaryCompare.compare_bank_exact
#print axioms TournamentTM2UnaryCompare.compare_in_time
#print axioms TournamentTM2UnaryCompare.machine
#print axioms TournamentTM2UnaryCompare.machine_compare
#print axioms TournamentTM2CountedLoop.test_zero
#print axioms TournamentTM2CountedLoop.test_succ
#print axioms TournamentTM2CountedLoop.visits_length
#print axioms TournamentTM2CountedLoop.elapsed_eq_sum
#print axioms TournamentTM2CountedLoop.loop_exact
#print axioms TournamentTM2CountedLoop.loop_in_time
#print axioms TournamentTM2CountedLoop.loop_uniform
#print axioms TournamentTM2CountedLoop.checkpoint_exact
#print axioms TournamentTM2CountedLoop.body_entry_exact
#print axioms TournamentTM2CountedLoop.ProductExample.body_exact
#print axioms TournamentTM2CountedLoop.ProductExample.product_exact
#print axioms TournamentTM2CountedLoop.ProductExample.product_in_time
#print axioms TournamentTM2RecordCopy.word_exact
#print axioms TournamentTM2Arithmetic.frame_outside
#print axioms TournamentTM2RecordReplace.split_exact
#print axioms TournamentTM2RecordReplace.replace_exact
#print axioms TournamentTM2RecordReplace.replace_in_time
#print axioms TournamentTM2RankCompare.rank_compare_exact
#print axioms TournamentTM2RankCompare.elapsed_le
#print axioms TournamentTM2RankCompare.rank_compare_in_time
#print axioms TournamentTM2RankCompare.machine_compare
#print axioms TournamentTM2UnaryDivision.cells_outside
#print axioms TournamentTM2UnaryDivision.subtract_exact
#print axioms TournamentTM2UnaryDivision.compare_exact
#print axioms TournamentTM2UnaryDivision.scan_exact
#print axioms TournamentTM2UnaryDivision.division_exact
#print axioms TournamentTM2UnaryDivision.exactTime_le
#print axioms TournamentTM2UnaryDivision.caller_in_time
#print axioms TournamentTM2UnaryDivision.machine_divide
#print axioms TournamentTM2UnaryDivision.ceil_formula
#print axioms TournamentTM2UnaryDivision.ceil_exact
#print axioms TournamentTM2UnaryDivision.machine_ceil
#print axioms TournamentTM2PairCost.pair_exact
#print axioms TournamentTM2PairCost.elapsed_le
#print axioms TournamentTM2PairCost.pair_in_time
#print axioms TournamentTM2PairCost.permutation_pair_in_time
#print axioms TournamentTM2PairCost.caller_permutation_pair_in_time
#print axioms TournamentTM2AccuracyParameters.caller_exact
#print axioms TournamentTM2AccuracyParameters.time_le
#print axioms TournamentTM2AccuracyParameters.budget_le
#print axioms TournamentTM2AccuracyParameters.encoded_in_time
#print axioms TournamentTM2AccuracyParameters.machine_in_time
#print axioms TournamentTM2AccuracyParameters.bank_outside
#print axioms TournamentTM2RankingCost.total_contribution
#print axioms TournamentTM2RankingCost.cost_exact
#print axioms TournamentTM2RankingCost.exactTime_le
#print axioms TournamentTM2RankingCost.cost_in_time
#print axioms TournamentTM2RankingCost.caller_cost_in_time
#print axioms TournamentTM2RankingCost.bound_in_word
#print axioms TournamentTM2RankingCost.fixed_cost_in_input_time
#print axioms TournamentTM2DensePrecision.cube_exact
#print axioms TournamentTM2DensePrecision.scale_exact
#print axioms TournamentTM2DensePrecision.circuit_exact
#print axioms TournamentTM2DensePrecision.dense_constant
#print axioms TournamentTM2DensePrecision.dense_time_bound
#print axioms TournamentTM2DensePrecision.dense_in_time
#print axioms TournamentTM2DensePrecision.caller_dense_in_time
#print axioms TournamentTM2ParsedAccuracy.accuracy_exact
#print axioms TournamentTM2ParsedAccuracy.parse_accuracy_in_time
#print axioms TournamentTM2ParsedAccuracy.fixed_parameter_polynomial
#print axioms TournamentTM2ParsedDenseAccuracy.parse_dense_accuracy_in_time
#print axioms TournamentTM2ParsedDenseAccuracy.fixed_parameter_polynomial
#print axioms TournamentTM2ParsedDenseAccuracy.original_parameters
#print axioms TournamentTM2CountRecord.emit_exact
#print axioms TournamentTM2CountRecord.pass_exact
#print axioms TournamentTM2CountRecord.passTime_le
#print axioms TournamentTM2DegreeRecord.degrees_exact
#print axioms TournamentTM2DegreeRecord.exactTime_le
#print axioms TournamentTM2DegreeRecord.degrees_in_time
#print axioms TournamentTM2DegreeRecord.caller_degrees_in_time
#print axioms TournamentTM2DegreeRecord.degree_semantics
#print axioms TournamentTM2DegreeRecord.record_length_le
#print axioms TournamentTM2DegreeRecord.borda_from_degrees
#print axioms TournamentTM2RankShift.shift_exact
#print axioms TournamentTM2Relocate.relocate_exact
#print axioms TournamentTM2Relocate.time_le
#print axioms TournamentTM2Relocate.candidate_in_time
#print axioms TournamentTM2Relocate.machine_candidate
#print axioms TournamentTM2BordaRankRecord.delta_eq
#print axioms TournamentTM2BordaRankRecord.ranks_exact
#print axioms TournamentTM2BordaRankRecord.exactTime_le
#print axioms TournamentTM2BordaRankRecord.caller_ranks_in_time
#print axioms TournamentTM2BordaRankRecord.borda_in_time
#print axioms TournamentTM2Borda.borda_exact
#print axioms TournamentTM2Borda.elapsed_le
#print axioms TournamentTM2Borda.borda_in_time
#print axioms TournamentTM2Borda.caller_borda_in_time

namespace Checkpoint_TournamentTM2RelabelAudit

namespace RelabelAudit
open Turing Computability TournamentTM2Relabel
open TournamentTM2Arithmetic (Label ports cfg)
open TournamentTM2UnaryDouble (unary Symbol Command)

def exchange : Fin 6 ≃ Fin 6 := Equiv.swap 0 1

def caller : Label → Command (Fin 6) Label
  | .done => .push 5 (fun _ => .blank) .halt
  | l => statement exchange id (TournamentTM2Arithmetic.program l)

def product (base : Fin 6 → List Symbol) (x n a : ℕ) :
    StateTransition.EvalsToInTime (TM2.step caller)
      (config exchange id (cfg .multiply (ports.frame base (unary x) (unary a) [] (unary n) [])))
      (some (config exchange id (cfg .done (ports.frame base (unary x) (unary (a+n*x)) [] (unary n) []))))
      (n*(2*x+4)+2) :=
  terminal_run exchange id TournamentTM2Arithmetic.program caller .done rfl
    (by intro l hl; cases l <;> simp_all [caller]) _ _ rfl
    (TournamentTM2Arithmetic.machine_product base x n a)


def checkProduct (x n a : ℕ) : Bool :=
  let base : Fin 6 → List Symbol := fun _ => [.comma,.bit false]
  let before := config exchange id (cfg .multiply (ports.frame base (unary x) (unary a) [] (unary n) []))
  let after := config exchange id (cfg .done (ports.frame base (unary x) (unary (a+n*x)) [] (unary n) []))
  match (TournamentTimedTransfer.next (TM2.step caller))^[n*(2*x+4)+2] (some before) with
  | none => false
  | some c => decide (c.l = after.l) && (!c.var) &&
    (List.finRange 6).all (fun k => decide (c.stk k = after.stk k))

#eval checkProduct 2 3 1
#eval checkProduct 0 3 1
#eval checkProduct 2 0 1
end RelabelAudit

end Checkpoint_TournamentTM2RelabelAudit

namespace Checkpoint_TournamentTM2UnaryRecordRead_audit

open Computability Turing TournamentTM2UnaryRecordRead
open TournamentTM2MatrixRead (Ports cfg frame frame_outside)
open TournamentTM2UnaryDouble (unary Symbol Command)
namespace Audit
def p : Ports (Fin 5) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
def M (l : Fin 3) : Command (Fin 5) (Fin 3) :=
  if l=0 then seekStmt p 0 1 else if l=1 then restoreStmt p 1 2 else .halt
def machine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 3
  Γ _ := Symbol
  Λ := Fin 3
  main := 0
  σ := Bool
  initialState := false
  m := M
def base (_ : Fin 5) : List Symbol := [.comma, .bit false, .blank]
def cert (xs : List ℕ) (i : Fin xs.length) (a : ℕ) :=
  read_in_time M p 0 1 2 rfl rfl base xs i i.isLt a
def test (xs : List ℕ) (i : Fin xs.length) (a : ℕ) : Bool := Id.run do
  let value := xs[i]
  let word := record xs
  let steps := 2*((record (xs.take i)).length+value)+2
  let result := (TournamentTimedTransfer.next machine.step)^[steps]
    (some (cfg (0 : Fin 3) (frame p base (unary i) word [] (unary a))))
  let some q := result | return false
  return decide (steps ≤ 2*word.length) &&
    decide ((show Option (Fin 3) from q.l) = some 2) &&
    decide ((show Bool from q.var) = false) &&
    decide ((show List Symbol from q.stk (0 : Fin 5)) = unary i) &&
    decide ((show List Symbol from q.stk (1 : Fin 5)) = word) &&
    decide ((show List Symbol from q.stk (2 : Fin 5)) = []) &&
    decide ((show List Symbol from q.stk (3 : Fin 5)) = unary (a+value)) &&
    decide ((show List Symbol from q.stk (4 : Fin 5)) = base 4)
#eval ((List.range 4).map (·+1)).all fun len =>
  (List.range (4^len)).all fun mask =>
    let xs := List.ofFn (fun j : Fin len => (mask / 4^j.val) % 4)
    (List.finRange xs.length).all fun i => [0, 2].all fun a => test xs i a
end Audit

end Checkpoint_TournamentTM2UnaryRecordRead_audit

namespace Checkpoint_TournamentUnaryRecordStorageAudit

open TournamentUnaryRecordStorage TournamentTM2UnaryRecordRead TournamentIntervalDP
open TournamentIntervalMemo

def sampleAdj : Adjacency 3 := fun u v => decide (u.val < v.val)
def sampleOracle : Oracle 3 := fun _ _ _ => Equiv.refl _
#eval (record [0,2,1,0]).length
#eval (record (TournamentRankingEncoding.encode (Equiv.refl (Fin 3)))).length
#eval ((tableWord (build sampleAdj sampleOracle 4 (by decide))).length,
  entries (build sampleAdj sampleOracle 4 (by decide)))

example : (tableWord (build sampleAdj sampleOracle 4 (by decide))).length ≤ 5^4 :=
  full_table_length sampleAdj sampleOracle

end Checkpoint_TournamentUnaryRecordStorageAudit

namespace Checkpoint_TournamentTM2UnaryCompareAudit

open Computability Turing TournamentTM2UnaryCompare
open TournamentTM2Arithmetic (cfg)
open TournamentTM2UnaryDouble (unary)
open TournamentTimedTransfer (next)


-- Inspect the reached label, both original inputs, scratch and a tagged caller stack.
private def checkComparison (a b : ℕ) : Option (Ordering × ℕ × ℕ × ℕ × Bool × ℕ) := do
  let t := 2*min a b + 2
  let base := fun _ : Fin 4 => [Γ'.ket, .comma]
  let initial := cfg Label.scan (ports.frame base (unary a) (unary b) [])
  let c ← (next (TM2.step program))^[t] (some initial)
  let some (.done o) := c.l | none
  return (o, (c.stk (0 : Fin 4)).length, (c.stk (1 : Fin 4)).length, (c.stk (2 : Fin 4)).length,
    decide (c.stk (3 : Fin 4) = [Γ'.ket, .comma]), t)

#eval ([(0,0), (0,5), (5,0), (3,3), (2,7), (7,2), (1,30), (30,1)] : List (ℕ × ℕ)).map
  (fun (a,b) => checkComparison a b)

end Checkpoint_TournamentTM2UnaryCompareAudit

namespace Checkpoint_TournamentTM2CountedLoopAudit

open Computability Turing
open TournamentTM2CountedLoop TournamentTM2CountedLoop.ProductExample
open TournamentTM2UnaryDouble (unary)
open TournamentTM2Arithmetic (cfg)


/-- Drive the finite machine, read every physical stack, check the live label and register. -/
private def runProduct (n width initial : ℕ) : ℕ × Bool :=
  let base : Stack 2 → List Γ' := fun s => match s with
    | .inl _ => [.blank]
    | .inr i => if i = 0 then [.comma,.bit false] else [.ket,.bra,.bit true]
  let start := cfg Label.test (frame (fuel 2) (bank base width) n initial)
  let steps := n*(2*width+3)+1
  let result := (TournamentTimedTransfer.next (machine 2).step)^[steps] (some start)
  (steps, match result with
    | none => false
    | some c =>
      let pc : Option Label := c.l
      let actual : Stack 2 → List Γ' := c.stk
      decide (pc = some .done) && (!c.var) &&
      decide (actual (.inl 0) = []) && decide (actual (.inl 1) = unary width) &&
      decide (actual (.inl 2) = unary (initial+n*width)) && decide (actual (.inl 3) = []) &&
      decide (actual (.inr 0) = [.comma,.bit false]) && decide (actual (.inr 1) = [.ket,.bra,.bit true]))

#eval runProduct 0 7 4
#eval runProduct 5 0 11
#eval runProduct 3 4 7
#eval runProduct 8 3 1
#eval ((List.range 6).flatMap (fun n => (List.range 6).flatMap fun w =>
  (List.range 4).map fun a => (runProduct n w a).2)).all id

private def checkEntry (n width initial : ℕ) (j : Fin n) : Bool :=
  let base : Stack 1 → List Γ' := fun _ => [.ket]
  let start := cfg Label.test (frame (fuel 1) (bank base width) n initial)
  match (TournamentTimedTransfer.next (machine 1).step)^[j.val*(2*width+3)+1] (some start) with
  | none => false
  | some c =>
    let pc : Option Label := c.l
    let actual : Stack 1 → List Γ' := c.stk
    decide (pc = some .add) && (!c.var) && decide (actual (.inl 0) = unary (n-(j.val+1))) &&
    decide (actual (.inl 1) = unary width) && decide (actual (.inl 2) = unary (initial+j.val*width)) &&
    decide (actual (.inl 3) = []) && decide (actual (.inr 0) = [.ket])

#eval (List.range 8).all fun n => (List.finRange n).all (checkEntry n 4 7)

-- The generic data transition can observe the index remaining after each dispatch.
#eval visits (fun i x : ℕ => x+i+1) 4 10
#eval (finish (fun i x : ℕ => x+i+1) 4 10, elapsed (fun i x : ℕ => x+i+1) (fun i x => i+x) 4 10)

end Checkpoint_TournamentTM2CountedLoopAudit

namespace Checkpoint_TournamentTM2RecordCopy_audit

open Computability Turing TournamentTM2RecordCopy
open TournamentTM2UnaryDouble (Symbol Command)
open TournamentTM2Arithmetic (AddPorts cfg)
namespace CopyAudit
def p : AddPorts (Fin 4) := ⟨0, 1, 2, by decide, by decide, by decide⟩
def M (l : Fin 3) : Command (Fin 4) (Fin 3) :=
  if l=0 then forwardStmt p 0 1 else if l=1 then backStmt p 1 2 else .halt
def machine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 1
  Γ _ := Symbol
  Λ := Fin 3
  main := 0
  σ := Bool
  initialState := false
  m := M
def alphabet : List Symbol := [.blank,.bit false,.bit true,.bra,.ket,.comma]
def base (_ : Fin 4) : List Symbol := [.bra,.ket,.bit false]
def cert (xs : List ℕ) (suffix : List Symbol) := record_in_time M p 0 1 2 rfl rfl base xs suffix
def test (word suffix : List Symbol) : Bool := Id.run do
  let result := (TournamentTimedTransfer.next machine.step)^[2*word.length+2]
    (some (cfg (0 : Fin 3) (p.frame base word suffix [])))
  let some q := result | return false
  return decide ((show Option (Fin 3) from q.l) = some 2) &&
    decide ((show Bool from q.var) = false) &&
    decide ((show List Symbol from q.stk (0 : Fin 4)) = word) &&
    decide ((show List Symbol from q.stk (1 : Fin 4)) = word++suffix) &&
    decide ((show List Symbol from q.stk (2 : Fin 4)) = []) &&
    decide ((show List Symbol from q.stk (3 : Fin 4)) = base 3)
#eval (List.range 4).all fun len =>
  (List.range (6^len)).all fun n =>
    let word := List.ofFn (fun j : Fin len => alphabet[(n / 6^j.val) % 6]!)
    [[], [.comma,.blank,.bit false]].all fun suffix => test word suffix
end CopyAudit

end Checkpoint_TournamentTM2RecordCopy_audit

namespace Checkpoint_TournamentTM2RecordReplace_audit

open Computability Turing TournamentTM2RecordReplace
open TournamentTM2UnaryRecordRead (record restoreStmt)
open TournamentTM2RecordCopy (forwardStmt backStmt)
open TournamentTM2MatrixRead (Ports cfg frame frame_outside)
open TournamentTM2UnaryDouble (unary Symbol Command)
namespace ReplaceAudit
def p : Ports (Fin 5) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
def M (l : Fin 5) : Command (Fin 5) (Fin 5) :=
  if l=0 then seekStmt p 0 1 else if l=1 then forwardStmt (copyPorts p) 1 2
  else if l=2 then backStmt (copyPorts p) 2 3 else if l=3 then restoreStmt p 3 4 else .halt
def machine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 1
  Γ _ := Symbol
  Λ := Fin 5
  main := 0
  σ := Bool
  initialState := false
  m := M
def base (_ : Fin 5) : List Symbol := [.bra,.bit false,.ket]
def cert (xs : List ℕ) (i : Fin xs.length) (v : ℕ) :=
  replace_in_time M p 0 1 2 3 4 rfl rfl rfl rfl base xs i i.isLt v
def test (xs : List ℕ) (i : Fin xs.length) (v : ℕ) : Bool := Id.run do
  let steps := 2*(record (xs.take i)).length + xs[i] + 2*v + 4
  let result := (TournamentTimedTransfer.next machine.step)^[steps]
    (some (cfg (0 : Fin 5) (frame p base (unary i) (record xs) [] (unary v))))
  let some q := result | return false
  return decide (steps ≤ 2*(record xs).length+2*v+2) &&
    decide ((show Option (Fin 5) from q.l) = some 4) &&
    decide ((show Bool from q.var) = false) &&
    decide ((show List Symbol from q.stk (0 : Fin 5)) = unary i) &&
    decide ((show List Symbol from q.stk (1 : Fin 5)) = record (xs.set i v)) &&
    decide ((show List Symbol from q.stk (2 : Fin 5)) = []) &&
    decide ((show List Symbol from q.stk (3 : Fin 5)) = unary v) &&
    decide ((show List Symbol from q.stk (4 : Fin 5)) = base 4)
#eval ((List.range 4).map (·+1)).all fun len =>
  (List.range (4^len)).all fun mask =>
    let xs := List.ofFn (fun j : Fin len => (mask / 4^j.val) % 4)
    (List.finRange xs.length).all fun i => (List.range 4).all fun v => test xs i v
end ReplaceAudit

end Checkpoint_TournamentTM2RecordReplace_audit

namespace Checkpoint_TournamentTM2RankCompareAudit

open Computability Turing TournamentTM2RankCompare
open TournamentTM2UnaryDouble (Symbol unary)
open TournamentTM2UnaryRecordRead (record)
open TournamentTM2MatrixRead (cfg)
open TournamentTimedTransfer (next)


private def runPair (xs : List ℕ) (i j : Fin xs.length) : Option (Ordering × Bool × ℕ × ℕ) := do
  let bank : Fin 7 → List Symbol := ![unary i.val, unary j.val, record xs, [], [], [], [.ket, .comma]]
  let initial := cfg (Sum.inl Stage.readA : Label) bank
  let t := elapsed xs i j
  let c ← (next (TM2.step program))^[t] (some initial)
  let some (.inr o) := c.l | none
  return (o, decide (∀ k : Fin 7, c.stk k = bank k), t, 8*(record xs).length)

#eval runPair [0] 0 0
#eval runPair [2,0,1] 0 1
#eval runPair [2,0,1] 1 0
#eval runPair [2,0,1] 2 2
#eval runPair [0,3,0,3,0] 1 3
#eval runPair [0,3,0,3,0] 4 0

end Checkpoint_TournamentTM2RankCompareAudit

namespace Checkpoint_TournamentTM2UnaryDivisionAudit

open Computability Turing
open TournamentTM2UnaryDivision
open TournamentTM2UnaryDouble (Symbol unary)
open TournamentTM2Arithmetic (cfg)
open TournamentTimedTransfer (next)


/-- Match the exact accuracy expression in the checked approximation program. -/
example (x d : ℕ) : TournamentAccuracyNatural.ceilQuot x d = (x+d-1)/d := rfl

private abbrev Ports := Fin 4 ⊕ Fin 2
private def selected : Fin 4 ↪ Ports := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
private def saved : Ports → List Symbol
  | .inl _ => [.blank]
  | .inr i => if i = 0 then [.bra,.bit false] else [.ket,.comma,.bit true]

private def runDivision (x d initial : ℕ) : ℕ × ℕ × ℕ × Bool :=
  let steps := exactTime x d
  let result := (next (TM2.step (command selected id)))^[steps]
    (some (cfg Label.start (cells selected saved x d 0 initial)))
  match result with
  | none => (steps, 0, 0, false)
  | some c =>
    let r := c.stk (.inl 0)
    let q := c.stk (.inl 3)
    (steps, q.length, r.length,
     decide (c.l = some .done) && (!c.var) &&
     decide (r = unary (x%d)) && decide (q = unary (initial+x/d)) &&
     decide (c.stk (.inl 1) = unary d) && decide (c.stk (.inl 2) = []) &&
     decide (c.stk (.inr 0) = saved (.inr 0)) && decide (c.stk (.inr 1) = saved (.inr 1)) &&
     decide (steps ≤ 8*x+3))

private def runCeil (x d : ℕ) : ℕ × ℕ × Bool :=
  let steps := exactTime x d+1
  let start := cfg (some Label.start) (cells ownPorts (fun _ => []) x d 0 0)
  match (next ceilMachine.step)^[steps] (some start) with
  | none => (steps,0,false)
  | some c =>
    let pc : Option (Option Label) := c.l
    let actual : Fin 4 → List Symbol := c.stk
    (steps, (actual 3).length, decide (pc = some none) && (!c.var) &&
      decide (actual 0 = unary (x%d)) && decide (actual 1 = unary d) &&
      decide (actual 2 = []) && decide (actual 3 = unary (TournamentAccuracyNatural.ceilQuot x d)))

#eval ([⟨0,7⟩, ⟨3,8⟩, ⟨7,1⟩, ⟨12,3⟩, ⟨17,5⟩, ⟨17,0⟩] : List (ℕ × ℕ)).map
  fun (x,d) => (runDivision x d 0, runCeil x d)
#eval runDivision 17 5 9
#eval (List.range 26).all fun x => (List.range 12).all fun d =>
  (runDivision x d 5).2.2.2 && (runCeil x d).2.2

end Checkpoint_TournamentTM2UnaryDivisionAudit

namespace Checkpoint_TournamentTM2PairCostAudit

open Computability Turing TournamentTM2PairCost
open TournamentTM2Arithmetic (cfg)
open TournamentInputLength (matrixWord)
open TournamentTimedTransfer (next)


-- Test the physical step function and all thirteen stacks, including the old
-- matrix output suffix and an independent caller stack. Start at seven tokens.
private def runOne (adj : Fin 3 → Fin 3 → Bool) (u v : Fin 3) : Option (Bool × ℕ × Bool × ℕ) := do
  let r : Fin 3 → ℕ := ![2,0,1]
  let saved := fun _ : Fin (1+4) => [Γ'.bra]
  let input := bank (m := 1) 3 u v 7 (List.ofFn r) (matrixWord adj) [.ket] saved
  let t := elapsed adj r u v
  let c ← (next (TM2.step (program 1)))^[t] (some (cfg (.address .copy) input))
  let expected := bank (m := 1) 3 u v (7+increment (adj u v) (r u) (r v)) (List.ofFn r) (matrixWord adj) [.ket] saved
  return (decide (c.l = some .done), (c.stk (.inr (extraIx 1 3))).length,
    decide (∀ k : Stack 1, c.stk k = expected k), t)

private def cycle3 (u v : Fin 3) := decide ((u.val+1)%3=v.val)

#eval runOne cycle3 0 1
#eval runOne cycle3 1 2
#eval runOne cycle3 0 2
#eval runOne cycle3 2 0
#eval runOne (fun _ _ => true) 2 2

end Checkpoint_TournamentTM2PairCostAudit

namespace Checkpoint_TournamentTM2AccuracyParameters_audit

open Computability Turing TournamentTM2AccuracyParameters
open TournamentTM2UnaryDouble (Symbol unary)
open TournamentTM2Arithmetic (cfg)
open TournamentAccuracyNatural (bucketCount sampleScale)

namespace AccuracyAudit

def base (_ : Slot ⊕ Fin 1) : List Symbol := [.bra, .bit false, .comma, .ket]

def test (a b : ℕ) : Bool := Id.run do
  let result := (TournamentTimedTransfer.next (machine 1).step)^[time a b]
    (some (cfg (Label.add false) (bank (ownPorts 1) base a b 0 0 0)))
  let some q := result | return false
  let stk : Slot ⊕ Fin 1 → List Symbol := q.stk
  return decide (time a b ≤ budget a b) &&
    decide ((show Option Label from q.l) = some .done) &&
    decide ((show Bool from q.var) = false) &&
    decide (stk (.inl .a) = unary a) && decide (stk (.inl .b) = unary b) &&
    decide (stk (.inl .k) = unary (bucketCount a b)) &&
    decide (stk (.inl .t) = unary (sampleScale a b)) &&
    decide (stk (.inl .num) = []) && decide (stk (.inl .scratch) = []) &&
    decide (stk (.inl .saved) = []) && decide (stk (.inr 0) = base (.inr 0))

#eval (List.range 5).all fun a => (List.range 5).all fun b => test a b
#eval (test 2 5, bucketCount 2 5, sampleScale 2 5, time 2 5, budget 2 5)
#eval (test 0 3, bucketCount 0 3, sampleScale 0 3)
#eval (test 3 0, bucketCount 3 0, sampleScale 3 0)
end AccuracyAudit

end Checkpoint_TournamentTM2AccuracyParameters_audit

namespace Checkpoint_TournamentTM2RankingCostAudit

open Computability Turing TournamentTM2RankingCost
open TournamentTM2Arithmetic (cfg)
open TournamentTimedTransfer (next)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)


/-- Run the combined transition function, then inspect all thirteen stacks,
including the bit-output suffix, independent caller data and restored indices. -/
private def run {n : ℕ} (adj : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n)) (a : ℕ) :
    ℕ × ℕ × ℕ × Bool :=
  let saved : Fin (1+4) → List Γ' := fun _ => [.ket,.bra,.bit true]
  let suffix : List Γ' := [.comma,.bit false]
  let wanted := cost adj π
  let steps := exactTime adj π
  let initial := cfg Label.start (bank adj π suffix saved 0 0 a)
  let expected := bank adj π suffix saved 0 0 (a+wanted)
  match (next (TM2.step (program 1)))^[steps] (some initial) with
  | none => (steps,wanted,0,false)
  | some c =>
    (steps,wanted,(c.stk (.inr (TournamentTM2PairCost.extraIx 1 3))).length,
      decide (c.l = some Label.done) && (!c.var) && decide (∀ k, c.stk k = expected k) &&
      decide (steps ≤ timeBound n))

private def cycle3 (u v : Fin 3) := decide ((u.val+1)%3 = v.val)
private def tour3 (mask : ℕ) (u v : Fin 3) : Bool :=
  if u = v then false else
    let bit := mask.testBit (min u.val v.val + max u.val v.val - 1)
    if u < v then bit else !bit

private def orders3 : List (Equiv.Perm (Fin 3)) :=
  [Equiv.refl _, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2,
    (Equiv.swap 0 1).trans (Equiv.swap 1 2), (Equiv.swap 1 2).trans (Equiv.swap 0 1)]

#eval run (fun _ _ : Fin 0 => false) (Equiv.refl _) 7
#eval run (fun _ _ : Fin 1 => true) (Equiv.refl _) 7
#eval run cycle3 (Equiv.refl _) 7
#eval run cycle3 (Equiv.swap 0 1) 7
#eval run (fun u v : Fin 4 => decide (v < u)) (Equiv.refl _) 2
#eval (List.range 8).all fun mask => orders3.all (fun π => (run (tour3 mask) π 5).2.2.2)
#eval (List.range 16).all fun mask => ([Equiv.refl _, Equiv.swap 0 1] : List (Equiv.Perm (Fin 2))).all
  (fun π => (run (fun u v : Fin 2 => mask.testBit (u.val*2+v.val)) π 3).2.2.2)

end Checkpoint_TournamentTM2RankingCostAudit

namespace Checkpoint_TournamentTM2DensePrecisionAudit

open Computability Turing TournamentTM2DensePrecision
open TournamentTM2Arithmetic (cfg)
open TournamentTimedTransfer (next)


-- Execute the real transition function. Each result reports the two source
-- lengths, two result lengths, exact step count, and preservation of all stacks.
private def run {N : ℕ} (fs : Factors N) (a b : ℕ) : Option (ℕ × ℕ × ℕ × ℕ × ℕ × Bool) := do
  let saved := fun _ : Fin 1 => [Γ'.ket, .comma]
  let input := bank a b 0 0 saved
  let t := elapsed fs a b
  let c ← (next (TM2.step (program fs 1)))^[t] (some (cfg (Label.cube false .copy) input))
  let expected := bank a b (a^3) ((b^3)*product fs N le_rfl) saved
  return ((c.stk (.inl (.arg false))).length, (c.stk (.inl (.arg true))).length,
    (c.stk (.inl (.result false))).length, (c.stk (.inl (.result true))).length, t,
    decide (c.l = some .done ∧ ∀ k : Stack 1, c.stk k = expected k))

#eval product denseFactors 21 le_rfl
#eval run (![.two, .five, .seven] : Factors 3) 2 2
#eval run (![.two] : Factors 1) 0 3
#eval run denseFactors 3 0

end Checkpoint_TournamentTM2DensePrecisionAudit

namespace Checkpoint_TournamentTM2ParsedAccuracyAudit

open Computability Turing TournamentTM2ParsedAccuracy


def checkParsedAccuracy (a b n : ℕ) : ℕ × Bool := Id.run do
  let adj := fun u v : Fin n => decide ((u.val+1) % (n+1) = v.val)
  let word := TournamentInputLength.word a b adj
  let steps := TournamentTM2NumericHeader.numericTime a b n +
    TournamentTM2AccuracyParameters.time a b
  let allStacks : List Stack := [.inl none, .inl (some none),
    .inl (some (some 0)), .inl (some (some 1)), .inl (some (some 2)), .inl (some (some 3)),
    .inr 0, .inr 1, .inr 2, .inr 3]
  let expected := config .done (TournamentInputLength.matrixWord adj) n a b
    (TournamentAccuracyNatural.bucketCount a b) (TournamentAccuracyNatural.sampleScale a b)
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
      decide (steps ≤ 8*word.length+4*(a+b)+TournamentTM2AccuracyParameters.budget a b))

#eval checkParsedAccuracy 0 1 0
#eval checkParsedAccuracy 5 2 3
#eval checkParsedAccuracy 2 5 4
#eval ((List.range 4).flatMap fun a => (List.range 4).flatMap fun b =>
  (List.range 4).map fun n => (checkParsedAccuracy a b n).2).all id

end Checkpoint_TournamentTM2ParsedAccuracyAudit

namespace Checkpoint_TournamentTM2ParsedDenseAccuracyAudit

open Computability Turing TournamentTM2ParsedDenseAccuracy
open TournamentNaturalAdditiveAlgorithm (denseNumerator denseDenominator)


/-- The real constant is exercised on the zero-denominator boundary. The
kernel-checked theorem above covers all positive denominators symbolically. -/
def checkParsedDense (a n : ℕ) : ℕ × Bool := Id.run do
  let b := 0
  let x := denseNumerator a
  let y := denseDenominator b
  let adj := fun u v : Fin n => decide (v.val < u.val)
  let word := TournamentInputLength.word a b adj
  let steps := TournamentTM2NumericHeader.numericTime a b n +
    TournamentTM2DensePrecision.elapsed TournamentTM2DensePrecision.denseFactors a b +
    TournamentTM2AccuracyParameters.time x y
  let allStacks : List Stack := [.inl none, .inl (some none),
    .inl (some (some 0)), .inl (some (some 1)), .inl (some (some 2)), .inl (some (some 3)),
    .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]
  let expected := config (accuracyPC .done) (TournamentInputLength.matrixWord adj) n a b x y
    (TournamentAccuracyNatural.bucketCount x y) (TournamentAccuracyNatural.sampleScale x y)
  let result := (TournamentTimedTransfer.next machine.step)^[steps] (some (initList machine word))
  return (steps, match result with
    | none => false
    | some c =>
      let actualLabel : Option Label := c.l
      decide (actualLabel = some (accuracyPC .done)) && (!c.var) &&
      allStacks.all (fun k =>
        let actualWord : List Γ' := c.stk k
        let expectedWord : List Γ' := expected.stk k
        decide (actualWord = expectedWord)) &&
      decide (steps ≤ 8*word.length+4*(a+b)+parameterTime a b))

#eval checkParsedDense 0 0
#eval checkParsedDense 3 3
#eval ((List.range 6).flatMap fun a =>
  (List.range 4).map fun n => (checkParsedDense a n).2).all id

end Checkpoint_TournamentTM2ParsedDenseAccuracyAudit

namespace Checkpoint_TournamentTM2DegreeRecordAudit

open Computability Turing TournamentTM2DegreeRecord
open TournamentTM2UnaryRecordRead (record)
open TournamentTM2Arithmetic (cfg)
open TournamentTimedTransfer (next)


private def runCheck {n : ℕ} (adj : Fin n → Fin n → Bool) : ℕ × List ℕ × Bool :=
  let saved := fun _ : Fin (1+2) => [Γ'.ket,.comma]
  let out := [Γ'.bit false,.bra]
  let suffix := [Γ'.blank,.comma]
  let deg := List.ofFn (TournamentLocal.indegree adj)
  let steps := exactTime adj
  let expected := bank adj out saved 0 0 0 (record deg ++ suffix)
  let initial := cfg (Label.pass .start) (bank adj out saved 0 0 0 suffix)
  match (next (TM2.step (program 1)))^[steps] (some initial) with
  | none => (steps,deg,false)
  | some c => (steps,deg,decide (c.l = some (.pass .done)) && (!c.var) &&
      decide (∀ k, c.stk k = expected k) && decide (steps ≤ bound n))

#eval runCheck (fun _ _ : Fin 0 => false)
#eval runCheck (fun _ _ : Fin 1 => true)
#eval runCheck (fun _ _ : Fin 3 => true)
#eval runCheck (fun v u : Fin 4 => decide (v < u))
#eval runCheck (fun v u : Fin 4 => decide (v > u))
#eval (List.range 512).all fun mask =>
  (runCheck (fun v u : Fin 3 => mask.testBit (v.val*3+u.val))).2.2

end Checkpoint_TournamentTM2DegreeRecordAudit

namespace Checkpoint_TournamentTM2Relocate_audit

open Turing Computability TournamentTM2Relocate
open TournamentTM2UnaryDouble (Symbol unary)
open TournamentTM2UnaryRecordRead (record)
open TournamentListLocalSearch (relocate)

namespace RelocateAudit

def reserve (_ : Fin 2) : List Symbol := [.bra,.bit false,.ket]
def check (xs : List ℕ) (i : Fin xs.length) (k : Fin xs.length) (suffix : List Symbol) : Bool := Id.run do
  let steps := time xs i k
  let result := (TournamentTimedTransfer.next (machine 2).step)^[steps]
    (some (state Label.read i k 0 0 (record xs) [] suffix reserve))
  let some q := result | return false
  let data : Stack 2 → List Symbol := q.stk
  return decide (steps ≤ 11*xs.length^2+10*xs.length+3) &&
    decide ((show Option Label from q.l) = some .done) &&
    decide ((show Bool from q.var) = false) &&
    decide (data (.inl .index) = unary i) && decide (data (.inl .dest) = unary k) &&
    decide (data (.inl .src) = record xs) && decide (data (.inl .rev) = []) &&
    decide (data (.inl .old) = []) && decide (data (.inl .pos) = []) &&
    decide (data (.inl .tmp) = []) && decide (data (.inl .out) = record (relocate xs i k) ++ suffix) &&
    decide (data (.inr 0) = reserve 0) && decide (data (.inr 1) = reserve 1)

#eval ((List.range 3).map (·+1)).all fun n =>
  (List.range (n^n)).all fun mask =>
    let xs := List.ofFn (fun v : Fin n => (mask / n^v.val) % n)
    (List.finRange xs.length).all fun i => (List.finRange xs.length).all fun k =>
      [[], [.comma,.blank,.bit false]].all fun suffix => check xs i k suffix

#eval (check [2,0,1] 0 0 [], relocate [2,0,1] 0 0, time [2,0,1] 0 0)
#eval (check [2,0,1] 1 2 [], relocate [2,0,1] 1 2, time [2,0,1] 1 2)
end RelocateAudit

end Checkpoint_TournamentTM2Relocate_audit

namespace Checkpoint_TournamentTM2BordaRankRecordAudit

open Computability Turing TournamentTM2BordaRankRecord
open TournamentTM2Arithmetic (cfg)
open TournamentTimedTransfer (next)
open TournamentTM2UnaryRecordRead (record)


private def run (d : List ℕ) : Option (List ℕ × Bool × ℕ) := do
  let sentinel := fun _ : Stack 1 => [Γ'.bra]
  let ranks := TournamentListLocalSearch.weightRanks d.length (TournamentRankingEncoding.rankAt d)
  let initial := bank d sentinel 0 0 0 [.ket]
  let expected := bank d sentinel 0 0 0 (record ranks ++ [.ket])
  let c ← (next (TM2.step (program 1)))^[exactTime d] (some (cfg (.pass .start) initial))
  return (ranks, decide (c.l = some (.pass .done) ∧ ∀ k : Stack 1, c.stk k = expected k), exactTime d)

#eval ([[], [0], [2,0,1], [1,1,1], [3,0,3,0]] : List (List ℕ)).map run

end Checkpoint_TournamentTM2BordaRankRecordAudit

namespace Checkpoint_TournamentTM2BordaAudit

open Computability Turing TournamentTM2Borda
open TournamentTM2Arithmetic (cfg)
open TournamentTM2UnaryRecordRead (record)
open TournamentInputLength (matrixWord)
open TournamentTimedTransfer (next)


-- Execute both passes in one run and compare every stack against both records,
-- the original matrix, a nonempty matrix output suffix, and caller sentinels.
private def run {n : ℕ} (adj : Fin n → Fin n → Bool) : Option (List ℕ × List ℕ × Bool × ℕ × ℕ) := do
  let saved := fun _ : Fin (1+5) => [Γ'.bra]
  let d := TournamentTM2DegreeRecord.degrees adj
  let r := TournamentListLocalSearch.borda n (matrixWord adj)
  let input := bank adj [.ket] saved [] [.comma, .bra]
  let expected := bank adj [.ket] saved (record d) (record r ++ [.comma, .bra])
  let c ← (next (TM2.step (program 1)))^[elapsed adj] (some (cfg (Sum.inl (.pass .start) : Label) input))
  return (d, r, decide (c.l = some (.inr (.pass .done)) ∧ ∀ k : Stack 1, c.stk k = expected k), elapsed adj, bound n)

#eval run (fun _ _ : Fin 0 => false)
#eval run (fun _ _ : Fin 1 => false)
#eval run (fun u v : Fin 3 => decide ((u.val+1)%3=v.val))
#eval run (fun u v : Fin 3 => decide (v<u))
#eval run (fun _ _ : Fin 3 => true)

end Checkpoint_TournamentTM2BordaAudit

-- LOCAL UNPUBLISHED CHECKPOINT

#print axioms TournamentTM2ParsedDenseBorda.run_in_time
#print axioms TournamentTM2ParsedDenseBorda.budget_le
#print axioms TournamentTM2ParsedDenseBorda.original_in_polynomial
#print axioms TournamentTM2ParsedDenseBorda.original_outputs
#print axioms TournamentTM2LocalCandidate.body_in_time
#print axioms TournamentTM2FirstBetter.rows_eq_candidates
#print axioms TournamentTM2FirstBetter.first_in_time
#print axioms TournamentTM2FirstBetter.polynomial_bound
#print axioms TournamentTM2FirstBetter.machine_first
#print axioms TournamentTM2LocalSearch.install_winner
#print axioms TournamentTM2LocalSearch.search_in_time
#print axioms TournamentTM2LocalSearch.controller
#print axioms TournamentTM2LocalSearch.search_valid
#print axioms TournamentTM2LocalSearch.from_borda
#print axioms TournamentTM2LocalSearch.budget_formula
#print axioms TournamentTM2LocalSearch.budget_in_word
#print axioms TournamentTM2LocalSearch.machine_localAnswer
#print axioms TournamentTM2ParsedLocalSearch.run_in_time
#print axioms TournamentTM2ParsedLocalSearch.budget_le
#print axioms TournamentTM2ParsedLocalSearch.original_in_polynomial
#print axioms TournamentTM2ParsedLocalSearch.original_outputs
#print axioms TournamentTM2ParsedLocalSearch.local_optimal
#print axioms TournamentTM2ParsedLocalSearch.tournament_factor_five
#print axioms TournamentTM2RankJoin.join_exact
#print axioms TournamentTM2RankJoin.encode_join
#print axioms TournamentTM2RankJoin.elapsed_rank_le
#print axioms TournamentTM2RankJoin.joined_length
#print axioms TournamentTM2RankJoin.rank_join_in_time
#print axioms TournamentTM2RankJoin.caller_rank_join_in_time
#print axioms TournamentTM2RankJoin.prefix_symbols
#print axioms TournamentListGreedy.pair_eq
#print axioms TournamentListGreedy.score_eq
#print axioms TournamentListGreedy.greedy_eq
#print axioms TournamentTM2ArcScore.pair_exact
#print axioms TournamentTM2ArcScore.elapsed_le
#print axioms TournamentTM2ArcScore.caller_pair_in_time
#print axioms TournamentTM2ScoreSum.prefix_exact
#print axioms TournamentTM2ScoreSum.sample_exact
#print axioms TournamentTM2ScoreSum.elapsed_le
#print axioms TournamentTM2ScoreSum.prefix_in_time
#print axioms TournamentTM2WeightedScore.score_exact
#print axioms TournamentTM2WeightedScore.elapsed_le
#print axioms TournamentTM2WeightedScore.score_in_time
#print axioms TournamentTM2MemoCell.take_exact
#print axioms TournamentTM2MemoCell.payload_exact
#print axioms TournamentTM2MemoCell.move_exact
#print axioms TournamentTM2MemoLookup.copy_exact
#print axioms TournamentTM2MemoLookup.cell_exact
#print axioms TournamentTM2MemoLookup.cellTime_le
#print axioms TournamentTM2MemoLookup.lookup_exact
#print axioms TournamentTM2MemoLookup.lookup_in_time
#print axioms TournamentTM2MemoLookup.result_eq_lookup
#print axioms TournamentTM2MemoLookup.build_widths_nodup
#print axioms TournamentTM2MemoLookup.table_result_in_time
#print axioms TournamentTM2MemoLookup.build_hit_in_time
#print axioms TournamentTM2MemoLookup.full_build_in_time
#print axioms TournamentTM2MemoLookup.caller_table_hit_in_time
#print axioms TournamentTM2RadixCounter.value_lt
#print axioms TournamentTM2RadixCounter.advance_radices
#print axioms TournamentTM2RadixCounter.advance_value
#print axioms TournamentTM2RadixCounter.overflow_iff
#print axioms TournamentTM2RadixCounter.overflow_zero
#print axioms TournamentTM2RadixCounter.phase_exact
#print axioms TournamentTM2RadixCounter.advance_exact
#print axioms TournamentTM2RadixCounter.exactTime_le
#print axioms TournamentTM2RadixCounter.advance_in_time
#print axioms TournamentTM2RadixEnumeration.product_at
#print axioms TournamentTM2RadixEnumeration.samples_at
#print axioms TournamentTM2RadixEnumeration.sampleOptions_at
#print axioms TournamentTM2RadixEnumeration.capacity_pack
#print axioms TournamentTM2RadixEnumeration.enumerate_at
#print axioms TournamentTM2RadixEnumeration.pack_surj
#print axioms TournamentTM2RadixEnumeration.enumerate_coverage
#print axioms TournamentTM2RadixEnumeration.digits_ext
#print axioms TournamentTM2RadixEnumeration.advance_schedule
#print axioms TournamentTM2RadixInit.emit_exact
#print axioms TournamentTM2RadixInit.init_exact
#print axioms TournamentTM2RadixInit.word_length
#print axioms TournamentTM2RadixInit.elapsed_le
#print axioms TournamentTM2RadixInit.init_in_time
#print axioms TournamentTM2RadixLoop.visit_values
#print axioms TournamentTM2RadixLoop.elapsed_le
#print axioms TournamentTM2RadixLoop.loop_exact
#print axioms TournamentTM2RadixLoop.full_exact
#print axioms TournamentTM2RadixLoop.checkpoint_exact
#print axioms TournamentTM2RadixLoop.original_checkpoint
#print axioms TournamentTM2RadixLoop.full_in_time
#print axioms TournamentTM2RadixLoop.TraceExample.trace_exact
#print axioms TournamentTM2RadixLoop.TraceExample.trace_halt_exact
#print axioms TournamentTM2EncodeRanking.ranking_exact
#print axioms TournamentTM2EncodeRanking.time_le
#print axioms TournamentTM2EncodeRanking.permutation_in_time
#print axioms TournamentTM2RankingOutput.outputs_in_time
#print axioms TournamentTM2RankingOutput.permutation_outputs_in_time
#print axioms TournamentTM2IndexOf.index_exact
#print axioms TournamentTM2IndexOf.scanTime_le
#print axioms TournamentTM2IndexOf.time_le
#print axioms TournamentTM2IndexOf.inverse_in_time
#print axioms TournamentTM2IndexOf.caller_inverse_in_time
#print axioms TournamentTM2RankCompose.compose_exact
#print axioms TournamentTM2RankCompose.time_bound
#print axioms TournamentTM2RankCompose.permutation_in_time
#print axioms TournamentTM2RankCompose.caller_permutation_in_time
#print axioms TournamentTM2SampleDigit.digit_exact
#print axioms TournamentTM2SampleDecode.item_exact
#print axioms TournamentTM2SampleDecode.scan_exact
#print axioms TournamentTM2SampleDecode.sample_exact
#print axioms TournamentTM2SampleDecode.elapsed_le
#print axioms TournamentTM2SampleDecode.sample_in_time
#print axioms TournamentTM2SampleDecode.caller_sample_in_time
#print axioms TournamentTM2SampleInterface.digit_lookup
#print axioms TournamentTM2SampleInterface.length_digitsFor
#print axioms TournamentTM2SampleInterface.outputs
#print axioms TournamentTM2SampleInterface.valid_digits
#print axioms TournamentTM2SampleInterface.caller_original_sample
#print axioms TournamentTM2RelabeledMatrix.point_in_time
#print axioms TournamentTM2RelabeledMatrix.matrix_in_time
#print axioms TournamentTM2RelabeledMatrix.bound_formula
#print axioms TournamentTM2RelabeledMatrix.bound_in_word
#print axioms TournamentTM2RelabeledMatrix.machine_matrix
#print axioms TournamentTM2GreedyLabel.greedy_exact
#print axioms TournamentTM2GreedyLabel.elapsed_le
#print axioms TournamentTM2GreedyLabel.original_label
#print axioms TournamentTM2GreedyLabel.original_in_time
#print axioms TournamentTM2MemoWrite.cell_exact
#print axioms TournamentTM2MemoWrite.cell_in_time
#print axioms TournamentTM2MemoWrite.ranking_in_time
#print axioms TournamentTM2MemoWrite.caller_ranking_in_time
#print axioms TournamentTM2MemoSplit.split_in_time
#print axioms TournamentTM2MemoSplit.machine_split
#print axioms TournamentTM2MemoSplit.built_storage
#print axioms TournamentTM2MemoSplit.built_split
#print axioms TournamentTM2MemoSplit.caller_split
#print axioms TournamentTM2DigitWindow.expose_exact
#print axioms TournamentTM2DigitWindow.restore_exact
#print axioms TournamentTM2DigitWindow.word_commas
#print axioms TournamentTM2SampleWindow.window_exact
#print axioms TournamentTM2SampleWindow.elapsed_le
#print axioms TournamentTM2SampleWindow.window_in_time
#print axioms TournamentTM2SampleWindow.caller_window
#print axioms TournamentTM2SampleWindow.split_pack
#print axioms TournamentTM2SampleWindow.pack_length
#print axioms TournamentTM2SampleWindow.caller_schedule
#print axioms TournamentTM2PositionBucket.bucket_exact
#print axioms TournamentTM2PositionBucket.elapsed_le
#print axioms TournamentTM2PositionBucket.caller_bucket
#print axioms TournamentTM2BlockLayout.item_exact
#print axioms TournamentTM2BlockLayout.layout_exact
#print axioms TournamentTM2BlockLayout.elapsed_le
#print axioms TournamentTM2BlockLayout.caller_layout
#print axioms TournamentTM2BalancedLayout.block_row
#print axioms TournamentTM2BalancedLayout.future_row
#print axioms TournamentTM2BalancedLayout.caller_balanced
#print axioms TournamentTM2DrawBudget.count_exact
#print axioms TournamentTM2DrawBudget.step_exact
#print axioms TournamentTM2DrawBudget.draws_length
#print axioms TournamentTM2DrawBudget.time_le
#print axioms TournamentTM2DrawBudget.caller_count
#print axioms TournamentTM2DrawBudget.caller_draw
#print axioms TournamentTM2IntervalMatrix.point_in_time
#print axioms TournamentTM2IntervalMatrix.matrix_in_time
#print axioms TournamentTM2IntervalMatrix.machine_matrix
#print axioms TournamentTM2IntervalMatrix.input_in_time
#print axioms TournamentTM2IntervalMatrix.caller_matrix_in_time
#print axioms TournamentTM2IntervalMatrix.bound_formula
#print axioms TournamentTM2IntervalMatrix.bound_in_word
#print axioms TournamentTM2IntervalMatrix.memo_cell
#print axioms TournamentTM2ParsedRelabeledMatrix.run_in_time
#print axioms TournamentTM2ParsedRelabeledMatrix.original_in_polynomial
#print axioms TournamentTM2ParsedRelabeledMatrix.original_outputs
#print axioms TournamentTM2ParsedRelabeledMatrix.read_graph
#print axioms TournamentTM2ParsedRelabeledMatrix.memo_input
#print axioms TournamentTM2ParsedRelabeledMatrix.original_answer_bridge
#print axioms TournamentTM2BlockEmit.tagging_exact
#print axioms TournamentTM2BlockEmit.updated_exact
#print axioms TournamentTM2BlockEmit.updated_in_time
#print axioms TournamentTM2BlockEmit.caller_updated_in_time
#print axioms TournamentTM2BlockEmit.emit_cons
#print axioms TournamentTM2KeepBestRecord.install_exact
#print axioms TournamentTM2KeepBestRecord.choose_exact
#print axioms TournamentTM2KeepBestRecord.caller_install_in_time
#print axioms TournamentTM2KeepBestRecord.caller_choose_in_time
#print axioms TournamentTM2KeepBestRecord.caller_rank_in_time
#print axioms TournamentTM2KeepBestRecord.result_best_append
#print axioms TournamentTM2RadixGroup.group_exact
#print axioms TournamentTM2RadixGroup.elapsed_le
#print axioms TournamentTM2RadixGroup.group_original
#print axioms TournamentTM2RadixGroup.caller_group
#print axioms TournamentTM2RadixGroup.digit_word_length
#print axioms TournamentTM2RadixGroup.pack_word_le
#print axioms TournamentTM2RadixGroup.record_vertices_le
#print axioms TournamentTM2RadixGroup.window_bound
#print axioms TournamentTM2StackInjection.run
#print axioms TournamentTM2SampledBlock.sampled_in_time
#print axioms TournamentTM2SampledBlock.emit_cons
#print axioms TournamentTM2SampledBlock.emit_bound
#print axioms TournamentTM2SampledBlock.budget_le
#print axioms TournamentTM2SampledBlock.scheduled_in_time
#print axioms TournamentTM2SampledBlock.round_le_input
#print axioms TournamentTM2DenseInit.item_exact
#print axioms TournamentTM2DenseInit.init_exact
#print axioms TournamentTM2DenseInit.original_word
#print axioms TournamentTM2DenseInit.original_exact
#print axioms TournamentTM2DenseInit.first_value
#print axioms TournamentTM2DenseInit.first_exact
#print axioms TournamentTM2DenseInit.elapsed_le
#print axioms TournamentTM2DenseInit.original_input_time
#print axioms TournamentTM2DenseInit.caller_initial
#print axioms TournamentTM2RangeRecord.copy_width
#print axioms TournamentTM2RangeRecord.copy_value
#print axioms TournamentTM2RangeRecord.loop_exact
#print axioms TournamentTM2RangeRecord.range_exact
#print axioms TournamentTM2RangeRecord.encode_identity
#print axioms TournamentTM2RangeRecord.identity_in_time
#print axioms TournamentTM2RangeRecord.caller_identity_in_time
#print axioms TournamentTM2BranchMachine.count
#print axioms TournamentTM2BranchMachine.geometry
#print axioms TournamentTM2BranchMachine.charge
#print axioms TournamentTM2BranchMachine.visit
#print axioms TournamentTM2BranchCommit.commit
#print axioms TournamentTM2BranchAssignment.sweep
#print axioms TournamentTM2BranchAssignment.assignment
#print axioms TournamentTM2BranchAssignment.caller_assignment
#print axioms TournamentTM2BranchAssignment.indexed_run
#print axioms TournamentTM2BranchAssignment.ascending_ids
#print axioms TournamentTM2BranchAssignment.encoded_bound
#print axioms TournamentTM2SplitCandidate.candidate_in_time
#print axioms TournamentTM2SplitCandidate.built_in_time
#print axioms TournamentTM2SplitCandidate.prefix_in_time
#print axioms TournamentTM2SplitCandidate.caller_in_time
#print axioms TournamentTM2SplitCandidate.full_prefix
#print axioms TournamentTM2SplitCandidate.cell_prefix_in_time
#print axioms TournamentTM2SplitCandidate.score_keep_in_time
#print axioms TournamentTM2SplitCandidate.caller_score_keep_in_time
#print axioms TournamentTM2IdentityCandidate.identity_in_time
#print axioms TournamentTM2IdentityCandidate.caller_identity

namespace LocalCheckpoint_TournamentTM2ParsedDenseBordaAudit

open Computability Turing TournamentTM2ParsedDenseBorda
open TournamentNaturalAdditiveAlgorithm (denseNumerator denseDenominator)
open TournamentInputLength (word matrixWord)
open TournamentTM2UnaryRecordRead (record)


-- Zero denominators here are raw input fields. The original positive rational
-- inputs are covered symbolically by original_in_polynomial. Test every stack,
-- both records, the Boolean register, the continuation, and the polynomial.
private def sameWord (xs ys : List Γ') : Bool := decide (xs = ys)

private def run (a : ℕ) {n : ℕ} (adj : Fin n → Fin n → Bool) : Option (ℕ × List ℕ × List ℕ × Bool) := do
  let b := 0
  let x := denseNumerator a
  let y := denseDenominator b
  let w := word a b adj
  let steps := TournamentTM2NumericHeader.numericTime a b n +
    TournamentTM2DensePrecision.elapsed TournamentTM2DensePrecision.denseFactors a b +
    TournamentTM2AccuracyParameters.time x y + TournamentTM2Borda.elapsed adj
  let c ← (TournamentTimedTransfer.next machine.step)^[steps] (some (initList machine w))
  let expected := result a b adj
  let d := TournamentTM2DegreeRecord.degrees adj
  let r := TournamentListLocalSearch.borda n (matrixWord adj)
  let allStacks : List Stack := [.inl (.inl none), .inl (.inl (some none))] ++
    (List.ofFn fun i : Fin 4 => .inl (.inl (some (some i)))) ++
    (List.ofFn fun i : Fin 6 => .inl (.inr i)) ++ (List.ofFn fun i : Fin 9 => .inr i)
  let pc : Option Label := c.l
  let flag : Bool := c.var
  let read : Stack → List Γ' := fun s => c.stk s
  let correct := decide (pc = some done) && !flag &&
    sameWord (read degreeStack) (record d) && sameWord (read rankingStack) (record r) &&
    allStacks.all (fun s => sameWord (read s) (expected.stk s))
  let bound := 27*w.length^2+36*w.length+4*(a+b)+TournamentTM2ParsedDenseAccuracy.parameterTime a b+6
  return (steps, d, r, correct && decide (steps ≤ bound))

#eval run 0 (fun _ _ : Fin 0 => false)
#eval run 2 (fun _ _ : Fin 1 => false)
#eval run 3 (fun u v : Fin 3 => decide ((u.val+1)%3=v.val))
#eval run 3 (fun u v : Fin 3 => decide (v<u))
#eval run 0 (fun _ _ : Fin 3 => true)

end LocalCheckpoint_TournamentTM2ParsedDenseBordaAudit

namespace LocalCheckpoint_TournamentTM2FirstBetter_audit

open Turing Computability TournamentTM2FirstBetter
open TournamentTM2LocalCandidate (bank Stack)
open TournamentTM2UnaryDouble (Symbol)
open TournamentTM2Arithmetic (cfg)
open TournamentTM2UnaryRecordRead (record)
open TournamentRankingEncoding (listCost matrixSymbols)
open TournamentListLocalSearch (improve)

namespace FirstBetterAudit

def extra (i : Fin 4) : List Symbol := ![[.blank],[.comma,.bit false],[.bra,.ket],[.bit true,.blank]] i

def decode : ℕ → List Symbol → Option (List ℕ)
  | a, [] => if a=0 then some [] else none
  | a, .bit true :: xs => decode (a+1) xs
  | a, .comma :: xs => (decode 0 xs).map (a :: ·)
  | _, _ => none

/-- Count visits to the candidate entry as well as individual TM2 transitions. -/
def drive : ℕ → ℕ → ℕ → machine.Cfg → Option (ℕ × ℕ × machine.Cfg)
  | fuel, used, visits, q =>
    let pc : Option Label := q.l
    if pc = some (.done true) ∨ pc = some (.done false) then some (used,visits,q) else
      match fuel with
      | 0 => none
      | fuel+1 => match machine.step q with
        | none => none
        | some q' =>
          let pc' : Option Label := q'.l
          let entered := pc=some (.back false .lt) ∧ pc'=some (.body (.gen .read))
          drive fuel (used+1) (visits + if entered then 1 else 0) q'

def test (n mask : ℕ) (ranks : List ℕ) : Bool × ℕ × ℕ × List ℕ := Id.run do
  let adj := fun (u v : Fin n) => mask.testBit (u.val*n+v.val)
  let mat := matrixSymbols adj
  let threshold := listCost n mat ranks
  let input := cfg (Label.test true) (bank n mat (record ranks) [] threshold 0 0 0 extra)
  let some (used,visits,q) := drive (outerBound n n) 0 0 input | return (false,0,0,[])
  let expected := improve n mat ranks
  let out := expected.getD ranks
  let stk : Stack → List Symbol := q.stk
  let good := decide (used ≤ outerBound n n) && decide (visits ≤ n*n) &&
    decide ((show Option Label from q.l) = some (.done expected.isSome)) &&
    decide ((show Bool from q.var) = false) && decide (decode 0 (stk 8) = some out) &&
    (List.finRange 20).all (fun i => decide (stk i = bank n mat (record ranks) (record out) threshold 0 0 0 extra i))
  return (good,used,visits,(decode 0 (stk 8)).getD [])

#eval test 0 0 []
#eval (List.range 2).all fun mask => (test 1 mask [0]).1
#eval (List.range 16).all fun mask => [[0,1],[1,0]].all fun ranks => (test 2 mask ranks).1
#eval test 3 200 [0,1,2]
#eval test 3 38 [0,1,2]
#eval test 3 200 [2,1,0]
end FirstBetterAudit

end LocalCheckpoint_TournamentTM2FirstBetter_audit

namespace LocalCheckpoint_TournamentTM2LocalSearch_audit

open Turing Computability TournamentTM2LocalSearch
open TournamentTM2LocalCandidate (Stack)
open TournamentTM2Arithmetic (cfg)
open TournamentTM2UnaryDouble (Symbol)
open TournamentTM2UnaryRecordRead (record)
open TournamentRankingEncoding (matrixSymbols)
open TournamentListLocalSearch (borda search)

namespace LocalSearchAudit

def reserve (i : Fin 2) : List Symbol := ![[.bra,.bit false],[.comma,.blank,.ket]] i

structure Counters where
  used : ℕ := 0
  fuelLoaded : Option ℕ := none
  scans : ℕ := 0
  wins : ℕ := 0
  deriving Repr

def drive : ℕ → Counters → machine.Cfg → Option (Counters × machine.Cfg)
  | budgetLeft, obs, q =>
    let pc : Option Label := q.l
    if pc=some .done then some (obs,q) else
      match budgetLeft with
      | 0 => none
      | limit+1 => match machine.step q with
        | none => none
        | some q' =>
          let pc' : Option Label := q'.l
          let stk : Stack → List Symbol := q'.stk
          let f := if pc=some .dropN ∧ pc'=some (.score .start) then some (stk 16).length else obs.fuelLoaded
          let scans := obs.scans + if pc=some .test ∧ pc'=some (.scan (.test true)) then 1 else 0
          let wins := obs.wins + if pc≠some .discardOld ∧ pc'=some .discardOld then 1 else 0
          drive limit ⟨obs.used+1,f,scans,wins⟩ q'

def test (n mask : ℕ) (ranks : List ℕ) : Bool × Counters × List ℕ := Id.run do
  let adj := fun (u v : Fin n) => mask.testBit (u.val*n+v.val)
  let mat := matrixSymbols adj
  let input := cfg Label.copyN (bank adj (record ranks) [] 0 0 0 reserve)
  let some (obs,q) := drive (budget n) {} input | return (false,{},[])
  let expected := search n mat (n*n) ranks
  let stk : Stack → List Symbol := q.stk
  let good := decide (obs.used ≤ budget n) && decide (obs.fuelLoaded=some (n*n)) &&
    decide (obs.scans≤n*n) && decide (obs.wins≤obs.scans) &&
    decide ((show Option Label from q.l)=some .done) && decide ((show Bool from q.var)=false) &&
    (List.finRange 20).all (fun i => decide (stk i = bank adj (record expected) [] 0 0 0 reserve i))
  return (good,obs,expected)

def testBorda (n mask : ℕ) :=
  let adj := fun (u v : Fin n) => mask.testBit (u.val*n+v.val)
  test n mask (borda n (matrixSymbols adj))

#eval testBorda 0 0
#eval (List.range 2).all fun mask => (testBorda 1 mask).1
#eval (List.range 16).all fun mask => [[0,1],[1,0]].all fun ranks => (test 2 mask ranks).1
#eval test 3 200 [0,1,2]
#eval testBorda 3 200
#eval testBorda 3 38
end LocalSearchAudit

end LocalCheckpoint_TournamentTM2LocalSearch_audit

namespace LocalCheckpoint_TournamentTM2ParsedLocalSearch_audit

open Turing Computability TournamentTM2ParsedLocalSearch
open TournamentTM2UnaryDouble (Symbol)
open TournamentTM2UnaryRecordRead (record)
open TournamentNaturalAdditiveAlgorithm (denseNumerator denseDenominator)
open TournamentAccuracyNatural (bucketCount sampleScale)
open TournamentInputLength (word matrixWord)
open TournamentListLocalSearch (algorithm)

namespace ParsedSearchAudit

structure Stats where
  steps : ℕ := 0
  enteredSearch : ℕ := 0
  scans : ℕ := 0
  wins : ℕ := 0
  deriving Repr

def atLocal (pc : Option Label) (l : TournamentTM2LocalSearch.Label) : Bool :=
  match pc with
  | some (.inr x) => decide (x=l)
  | _ => false

def drive : ℕ → Stats → machine.Cfg → Option (Stats × machine.Cfg)
  | limit, stats, q =>
    let pc : Option Label := q.l
    if pc=some done then some (stats,q) else
      match limit with
      | 0 => none
      | fuel+1 => match machine.step q with
        | none => none
        | some q' =>
          let pc' : Option Label := q'.l
          let started := stats.enteredSearch + if !atLocal pc .copyN && atLocal pc' .copyN then 1 else 0
          let scans := stats.scans + if atLocal pc .test && atLocal pc' (.scan (.test true)) then 1 else 0
          let wins := stats.wins + if !atLocal pc .discardOld && atLocal pc' .discardOld then 1 else 0
          drive fuel ⟨stats.steps+1,started,scans,wins⟩ q'

-- Small raw fields make it possible to inspect every actual transition.
-- Positive rational encodings are handled by the universal theorem below.
def test (a n mask : ℕ) : Bool × Stats × List ℕ × List ℕ := Id.run do
  let b := 0
  let adj := fun (u v : Fin n) => mask.testBit (u.val*n+v.val)
  let input := word a b adj
  let mw := matrixWord adj
  let x := denseNumerator a
  let y := denseDenominator b
  let expected := algorithm n mw
  let seed := TournamentListLocalSearch.borda n mw
  let some (stats,q) := drive (rawBudget a b adj) {} (initList machine input) | return (false,{},seed,[])
  let allSlots : List Stack := (List.ofFn fun i : Fin 20 => localPort (.inl i)) ++ (List.ofFn fun i : Fin 5 => localPort (.inr i))
  let stk : Stack → List Symbol := q.stk
  let want := bank mw n a b x y (bucketCount x y) (sampleScale x y)
    (record (TournamentTM2DegreeRecord.degrees adj)) (record expected)
  let good := decide ((show Option Label from q.l)=some done) && decide ((show Bool from q.var)=false) &&
    decide (stats.enteredSearch=1) && decide (stats.steps ≤ rawBudget a b adj) &&
    decide (stats.scans ≤ n*n) && allSlots.all fun s => decide (stk s = want s)
  return (good,stats,seed,expected)

#eval test 0 0 0
#eval test 2 1 1
#eval test 1 2 4
#eval test 2 3 140
#eval test 3 3 200
#eval test 1 3 511
end ParsedSearchAudit

end LocalCheckpoint_TournamentTM2ParsedLocalSearch_audit

namespace LocalCheckpoint_TournamentTM2RankJoinAudit

open Computability Turing TournamentTM2RankJoin
open TournamentTM2UnaryDouble (Symbol unary)
open TournamentTM2UnaryRecordRead (record)
open TournamentTM2Arithmetic (cfg)
open TournamentTimedTransfer (next)


private def check (k : ℕ) (xs ys : List ℕ) : ℕ × List ℕ × Bool := Id.run do
  let saved := fun i : Fin 2 => if i=0 then [.ket,.bit false] else [.blank,.bra]
  let suffix := [.bra,.blank,.comma]
  let output := xs ++ ys.map (k+·)
  let beg := bank (record xs) (record ys) (unary k) suffix [] [] saved
  let endBank := bank (record xs) (record ys) (unary k) (record output ++ suffix) [] [] saved
  let time := elapsed k xs ys
  let some c := (next (TM2.step (program 2)))^[time] (some (cfg .reverse beg)) | return (time,output,false)
  return (time, output, decide (c.l=some .done ∧ c.var=false ∧ ∀ s : Stack 2, c.stk s=endBank s))

#eval check 0 [] []
#eval check 4 [1,3,0,2] []
#eval check 0 [] [1,0]
#eval check 2 [1,0] [2,0,1]
#eval check 7 [0] [0,0,2]
#eval ([[],[0],[1],[0,0],[1,0],[0,2,1]] : List (List ℕ)).all fun xs =>
  ([[],[0],[2],[0,0],[1,0],[2,1,0]] : List (List ℕ)).all fun ys =>
    (List.range 6).all fun k => (check k xs ys).2.2

end LocalCheckpoint_TournamentTM2RankJoinAudit

namespace LocalCheckpoint_TournamentListGreedyAudit

open TournamentListGreedy TournamentInputLength


private def mat := matrixWord (fun u v : Fin 3 => decide (v < u))
#eval (List.range 4).map (score 3 mat 2 3 [0,2] [1,3] [0,0,2] [0,0,3] 1)
#eval greedy 3 mat 4 2 3 [0,2] [1,3] [0,0,2] [0,0,3] 1
#eval greedy 3 mat 4 0 0 [] [] [] [] 2
#eval greedy 0 [] 0 0 0 [] [] [] [] 0

end LocalCheckpoint_TournamentListGreedyAudit

namespace LocalCheckpoint_TournamentTM2ArcScoreAudit

open Computability Turing TournamentTM2ArcScore
open TournamentTM2UnaryDouble (Symbol unary)
open TournamentTM2Arithmetic (cfg)
open TournamentInputLength (matrixWord)
open TournamentTimedTransfer (next)


private def run {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n) (a b : ℕ) : ℕ × ℕ × Bool := Id.run do
  let base := fun _ : Fin (1+3) => [.bra,.bit false,.ket]
  let suffix := [.blank,.comma]
  let p := TournamentNaturalScoring.arcScore adj (u,a) (v,b)
  let start := bank n u v a b 3 (matrixWord adj) suffix base
  let expected := bank n u v a b (3+p) (matrixWord adj) suffix base
  let steps := elapsed n u v a b
  let some c := (next (TM2.step (program 1)))^[steps] (some (cfg .vertices start)) | return (steps,p,false)
  return (steps, p, decide (c.l=some .done ∧ c.var=false ∧ ∀ s : Stack 1, c.stk s=expected s))

private def decreasing (u v : Fin 3) := decide (v ≤ u)
#eval run decreasing 1 1 1 3
#eval run decreasing 0 2 1 1
#eval run decreasing 2 0 1 1
#eval run decreasing 0 2 3 1
#eval run decreasing 2 0 3 1
-- All 16 matrices on two vertices, four ordered vertex pairs, nine label pairs.
#eval (List.range 16).all fun mask =>
  let adj := fun u v : Fin 2 => mask.testBit (2*u.val+v.val)
  (List.finRange 2).all (fun u => (List.finRange 2).all (fun v =>
    (List.range 3).all (fun a => (List.range 3).all (fun b => (run adj u v a b).2.2))))

end LocalCheckpoint_TournamentTM2ArcScoreAudit

namespace LocalCheckpoint_TournamentTM2ScoreSumAudit

open Computability Turing TournamentTM2ScoreSum
open TournamentTM2Arithmetic (cfg)
open TournamentTimedTransfer (next)
open TournamentNaturalScoring (prefixScore sampleScore)


private def check {n} (adj : Fin n → Fin n → Bool) (target : Fin n) (a : ℕ)
    (p : List (Fin n × ℕ)) : ℕ × ℕ × Bool := Id.run do
  let d : Data 2 n := ⟨adj,target,a,[.blank,.comma],fun i => if i=0 then [.ket] else [.bra,.bit false]⟩
  let value := prefixScore adj p (target,a)
  let start := bank d (idWord p) (labelWord p) 0 0 4 [] [] []
  let expected := bank d (idWord p) (labelWord p) 0 0 (4+value) [] [] []
  let steps := elapsed d p
  let some c := (next (TM2.step (program 2)))^[steps] (some (cfg (.copy false) start)) | return (steps,value,false)
  return (steps,value,decide (c.l=some .done ∧ c.var=false ∧ ∀ s : Stack 2, c.stk s=expected s) &&
    decide (value = sampleScore adj p (target,a) ∧ steps ≤ bound d p))

private def down := fun u v : Fin 3 => decide (v ≤ u)
#eval check down 1 2 []
#eval check down 1 2 [(1,0),(1,2),(1,8)]
#eval check down 1 2 [(0,1),(0,1),(2,4)]
#eval check down 1 0 [(2,3),(0,1),(1,0),(2,0)]
#eval (List.range 16).all fun mask =>
  let adj := fun u v : Fin 2 => mask.testBit (2*u.val+v.val)
  (List.finRange 2).all fun v => (List.range 3).all fun a =>
    ([[],[(0,0)],[(1,2),(1,2)],[(0,1),(1,0),(0,2)]] : List (List (Fin 2 × ℕ))).all fun p =>
      (check adj v a p).2.2

end LocalCheckpoint_TournamentTM2ScoreSumAudit

namespace LocalCheckpoint_TournamentTM2WeightedScoreAudit

open Computability Turing TournamentTM2WeightedScore
open TournamentTM2Arithmetic (cfg)
open TournamentTimedTransfer (next)


private def run {n : ℕ} (d : Data n) : ℕ × ℕ × Bool := Id.run do
  let steps := elapsed d
  let v := value d
  let some c := (next (TM2.step program))^[steps] (some (cfg (.pass false (.copy false)) (bank d 0 0 0 4)))
    | return (steps,v,false)
  let expected := bank d 0 0 0 (4+v)
  return (steps,v,decide (c.l=.some .done ∧ c.var=false ∧ ∀ s : Stack, c.stk s=expected s) && decide (steps≤bound d))

private def small (t f a : ℕ) : Data 3 :=
  ⟨fun u v => decide (v≤u),1,a,[(0,1),(2,3)],[(0,0),(0,0),(1,4)],t,f,[.blank,.comma],[.bra,.ket]⟩

#eval run (small 2 3 2)
#eval run (small 0 3 2)
#eval run (small 2 0 2)
#eval run { small 0 0 2 with p := [], s := [] }
#eval (List.range 4).all fun t => (List.range 4).all fun f => (List.range 5).all fun a => (run (small t f a)).2.2

end LocalCheckpoint_TournamentTM2WeightedScoreAudit

namespace LocalCheckpoint_TournamentTM2MemoLookupAudit

open Computability Turing TournamentTM2MemoLookup
open TournamentTM2Arithmetic (cfg)
open TournamentTM2UnaryRecordRead (record)
open TournamentRankingEncoding (encode)
open TournamentIntervalMemo (Table Oracle build lookup?)
open TournamentTimedTransfer (next)


private def table (n layers : ℕ) (hl : layers ≤ n+1) : Table :=
  build (fun u v : Fin n => decide (v < u))
    (fun _ w _ => Equiv.refl (Fin w)) layers hl

private def manual : Table :=
  [⟨2,[Equiv.swap 0 1, Equiv.refl _]⟩,⟨1,[]⟩,⟨0,[Equiv.refl _, Equiv.refl _]⟩]

-- Compute the independent expectation using the existing dependent lookup.
-- The executed transition function sees only its tape contents.
private def run (t : Table) (qw qa : ℕ) : ℕ × ℕ × Option (List ℕ) × Bool :=
  let extra : Fin 2 → List Γ' := fun j => if j=0 then [.bra,.ket] else [.bit false,.blank,.comma]
  let out : List Γ' := [.ket,.bit false]
  let inp := tableInput qw qa t extra
  let answer := (lookup? qa qw t).map encode
  let steps := lookupTime qw qa (cells t)
  let expected := bank inp {output:=((answer.map record).getD [])++out}
  match (next (TM2.step (program 2)))^[steps] (some (config .copy inp {output:=out})) with
  | none => (inp.table.length,steps,answer,false)
  | some c =>
    (inp.table.length,steps,answer,decide (c.l = some (if answer.isSome then Label.hit else Label.miss))
      && (!c.var) && decide (∀ k, c.stk k = expected k) && decide (steps ≤ 8*inp.table.length+4))

#eval run [] 0 0
#eval run manual 2 0
#eval run manual 2 1
#eval run manual 0 1
#eval run manual 1 0
#eval run manual 100 200
#eval run (table 3 4 (by decide)) 3 0
#eval (List.range 5).all fun n => (List.finRange (n+2)).all fun d =>
  (List.range (n+3)).all fun qw => (List.range (n+3)).all fun qa =>
    (run (table n d (by omega)) qw qa).2.2.2

end LocalCheckpoint_TournamentTM2MemoLookupAudit

namespace LocalCheckpoint_TournamentTM2RadixCounterAudit

open Computability Turing TournamentTM2RadixCounter
open TournamentTM2UnaryDouble (Symbol)
open TournamentTM2Arithmetic (AddPorts cfg)
open TournamentTimedTransfer (next)


private def ports : AddPorts (Fin 4) := ⟨0,1,2,by decide,by decide,by decide⟩
private def outside : Fin 4 → List Symbol := fun _ => [.bra,.blank,.comma,.ket]

-- Independently compute the initial and expected output digits from an integer ordinal.
private def atOrdinal (bases : List ℕ) (i : ℕ) : List Digit :=
  match bases with
  | [] => []
  | b :: bs => ⟨i % b,b-(i%b+1)⟩ :: atOrdinal bs (i/b)

private def run (bases : List ℕ) (i : ℕ) : ℕ × List ℕ × Bool × Bool :=
  let ds := atOrdinal bases i
  let count := bases.prod
  let overflow := i+1=count
  let expected := atOrdinal bases ((i+1)%count)
  let elapsed := exactTime ds
  let final := ports.frame outside (word expected) [] []
  match (next (TM2.step (code ports id)))^[elapsed] (some (cfg Stage.scan (ports.frame outside (word ds) [] []))) with
  | none => (elapsed,[],overflow,false)
  | some c => (elapsed,expected.map Digit.used,overflow,
      decide (c.l = some (.done overflow)) && !c.var && decide (∀ k, c.stk k = final k)
        && decide (elapsed ≤ 3*(word ds).length+2) && decide (value ds = i))

#eval run [] 0
#eval run [1,1,1] 0
#eval run [2,3] 0
#eval run [2,3] 1
#eval run [2,3] 5
#eval run [2,1,3,4] 23

private def vectors : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (List.range 4).flatMap fun b => (vectors n).map ((b+1)::·)

private def casesToRun : List (List ℕ × ℕ) :=
  ((List.range 5).flatMap vectors).flatMap fun bs => (List.range bs.prod).map (bs,·)

#eval (casesToRun.length,casesToRun.all (fun (bs,i) => (run bs i).2.2.2))

end LocalCheckpoint_TournamentTM2RadixCounterAudit

namespace LocalCheckpoint_TournamentTM2RadixEnumerationAudit

open TournamentTM2RadixCounter TournamentTM2RadixEnumeration
open TournamentBranchEnumeration (Rule count enumerate sampleOptions)


private def blocks : List (List ℕ) := [[0],[1],[2]]
private def rule : Rule ℕ 2 := fun _ _ s _ => (s.head?.map Prod.snd).getD 0
private def choiceAt (i : Fin 8) : Schedule 2 1 blocks :=
  (fun _ => ⟨i.val / 2,by change i.val / 2 < 4; omega⟩,
   fun _ => ⟨i.val % 2,by change i.val % 2 < 2; omega⟩,
   Fin.elim0,PUnit.unit)

private def trial (i : Fin 8) : ℕ × ℕ × Bool :=
  let s := choiceAt i
  let j : Fin 8 := ⟨(i.val+1)%8,by omega⟩
  let x := pack 2 1 blocks s
  (value x,exactTime x,decide (capacity x = 8) && decide (value x = i.val) &&
    decide (advance x = pack 2 1 blocks (choiceAt j)) &&
    decide ((enumerate rule 1 [] blocks)[i.val]? = some (emit rule 1 [] blocks s)))

#eval (List.finRange 8).map trial
#eval count 0 1 blocks
#eval count 0 0 blocks
#eval (sampleOptions 0 2 ([] : List ℕ)).length
#eval (sampleOptions 0 2 [7]).length

end LocalCheckpoint_TournamentTM2RadixEnumerationAudit

namespace LocalCheckpoint_TournamentTM2RadixInitAudit

open Computability Turing TournamentTM2RadixInit
open TournamentTM2UnaryDouble (unary Symbol)
open TournamentTM2Arithmetic (MulPorts cfg)
open TournamentTimedTransfer (next)


private def p : MulPorts (Fin 6) where
  src := 0
  dst := 1
  tmp := 2
  times := 3
  saved := 4
  sd := by decide
  ts := by decide
  td := by decide
  separate := by decide
  timesOutside := by decide
  savedOutside := by decide

private def trial (d b : ℕ) : ℕ × Bool :=
  let f : Fin 6 → List Symbol := fun _ => [.bra,.ket,.blank]
  let suffix : List Symbol := [.ket,.bra,.comma,.bit true]
  let good := decide (d=0 ∨ b≠0)
  let dest := if good then Label.ready else Label.noChoices
  let data := if good then ((List.replicate d (List.replicate (b-1) (.bit false : Symbol)++[.comma])).flatten) else []
  let expected := p.frame f (unary d) [] [] (unary b) (data++suffix)
  let tm := elapsed d b
  match (next (TM2.step (code p id)))^[tm] (some (cfg Label.check (p.frame f (unary d) [] [] (unary b) suffix))) with
  | none => (tm,false)
  | some c => (tm,decide (c.l = some dest) && !c.var && decide (∀ i, c.stk i = expected i)
      && decide (tm ≤ 2*data.length+4*d+4))

#eval [trial 0 0,trial 4 0,trial 0 4,trial 3 1,trial 3 4]
#eval (List.range 12).all fun d => (List.range 12).all fun b => (trial d b).2

end LocalCheckpoint_TournamentTM2RadixInitAudit

namespace LocalCheckpoint_TournamentTM2RadixLoopAudit

open Computability Turing TournamentTM2RadixLoop
open TournamentTM2RadixCounter (Digit Stage value word capacity)
open TournamentTM2UnaryDouble (Symbol)
open TournamentTM2Arithmetic (cfg)
open TournamentTimedTransfer (next)
open TraceExample (ports program bank recordHead)


-- The expected trace is independently generated from ordinary integer remainders.
private def trial (bases : List ℕ) : ℕ × ℕ × Bool :=
  let ds : List Digit := bases.map (fun b => ⟨0,b-1⟩)
  let old : List Symbol := [.bra,.bit true,.comma]
  let b := bases.head?.getD 1
  let count := bases.prod
  let obs := (List.range count).reverse.map (fun i => Γ'.bit (decide (0 < i%b)))
  let expected := ports.frame (bank (obs++old)) (word ds) [] []
  let tm := elapsed recordHead (fun _ _ => 1) count ds old+1
  match (next (TM2.step program))^[tm] (some (cfg (Stage.done false) (ports.frame (bank old) (word ds) [] []))) with
  | none => (count,tm,false)
  | some c => (count,tm,decide (c.l = none) && !c.var && decide (∀ k : Fin 5, (c.stk k : List Symbol) = expected k)
      && decide (tm ≤ count*(1+3*(word ds).length+2)+1) && decide ((visits count ds).map value = List.range count))

private def vectors : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (List.range 3).flatMap fun b => (vectors n).map ((b+1)::·)

#eval [trial [],trial [1,1],trial [2,3],trial [4,1,3],trial [3,3,3]]
#eval let shapes := (List.range 5).flatMap vectors
      (shapes.length,(shapes.map List.prod).sum,shapes.all fun s => (trial s).2.2)

end LocalCheckpoint_TournamentTM2RadixLoopAudit

namespace LocalCheckpoint_TournamentTM2RankingOutputAudit

open Computability Turing
open TournamentTM2UnaryRecordRead (record)


namespace PreservingAudit
open TournamentTM2EncodeRanking

def check (xs : List ℕ) (suffix : List Γ') : Bool := Id.run do
  let base : Fin 4 → List Γ' := fun _ => [.bra,.bit false,.ket]
  let result := (TournamentTimedTransfer.next (machine 2).step)^[time xs]
    (some (state Label.flip 0 (record xs) [] suffix base))
  let expected := bank 0 (record xs) []
    (xs.flatMap OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments.encodeNatural ++ suffix) base
  let some c := result | return false
  let stk : Stack 2 → List Γ' := c.stk
  let label : Option Label := c.l
  return decide (label = some .done) && (!c.var) &&
    decide (∀ k : Stack 2, stk k = expected k) && decide (time xs ≤ 7*(record xs).length+2)
end PreservingAudit

namespace CanonicalAudit
open TournamentTM2RankingOutput

def check (xs : List ℕ) : ℕ × Bool := Id.run do
  let word := record xs
  let out := xs.flatMap OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments.encodeNatural
  let steps := TournamentTM2EncodeRanking.time xs + word.length+2
  let result := (TournamentTimedTransfer.next machine.step)^[steps] (some (initList machine word))
  let expected := haltList machine out
  let some c := result | return (steps,false)
  let stk : Stack → List Γ' := c.stk
  let wanted : Stack → List Γ' := expected.stk
  let label : Option Label := c.l
  return (steps, decide (label = none) && (!c.var) &&
    decide (∀ k : Stack, stk k = wanted k) && decide (steps ≤ 8*word.length+4))

#eval check []
#eval check [0]
#eval check [2,0,1]
#eval check [258,0,13]
#eval (List.range 5).all fun n => (List.range (4^n)).all fun mask =>
  let xs := List.ofFn (fun i : Fin n => mask / 4^i.val % 4)
  (check xs).2 && [[],[Γ'.ket,.comma]].all (PreservingAudit.check xs)
end CanonicalAudit

end LocalCheckpoint_TournamentTM2RankingOutputAudit

namespace LocalCheckpoint_TournamentTM2IndexOfAudit

open Turing Computability TournamentTM2IndexOf
open TournamentTM2UnaryRecordRead (record)


def check (xs : List ℕ) (q : ℕ) : ℕ × ℕ × Bool := Id.run do
  let extra : Fin 2 → List Γ' := fun _ => [.ket,.comma,.bit false]
  let steps := time xs q
  let result := (TournamentTimedTransfer.next (machine 2).step)^[steps]
    (some (state Label.copy (record xs) [] 0 q 0 extra))
  let expected := bank (record xs) [] 0 q (xs.idxOf q) extra
  let some c := result | return (steps,0,false)
  let stk : Stack 2 → List Γ' := c.stk
  let label : Option Label := c.l
  return (steps,(stk (.inl .index)).length,
    decide (label = some .done) && (!c.var) &&
    decide (∀ k : Stack 2, stk k = expected k) && decide (steps ≤ 9*(record xs).length+3))

#eval check [] 0
#eval check [0,0,2,0] 0
#eval check [2,0,1] 1
#eval check [2,0,1] 3
#eval check [0,1,2] 100
#eval (List.range 5).all fun n => (List.range (4^n)).all fun mask =>
  let xs := List.ofFn (fun i : Fin n => mask / 4^i.val % 4)
  (List.range 5).all fun q => (check xs q).2.2

end LocalCheckpoint_TournamentTM2IndexOfAudit

namespace LocalCheckpoint_TournamentTM2RankComposeAudit

open Turing Computability TournamentTM2RankCompose
open TournamentTM2UnaryRecordRead (record)


def check (xs ys : List ℕ) (out : List Γ') : ℕ × List ℕ × Bool := Id.run do
  let extra : Fin 2 → List Γ' := fun i => if i=0 then [.ket,.bit false] else [.comma,.bra]
  let steps := time xs ys
  let result := (TournamentTimedTransfer.next (machine 2).step)^[steps]
    (some (state Label.flip (record xs) (record ys) [] 0 0 out extra))
  let values := xs.map fun x => ys[x]?.getD 0
  let expected := bank (record xs) (record ys) [] 0 0 (record values++out) extra
  let some c := result | return (steps,values,false)
  let stk : Stack 2 → List Γ' := c.stk
  let label : Option Label := c.l
  return (steps,values,decide (label=some .done) && (!c.var) &&
    decide (∀ k : Stack 2, stk k=expected k))

#eval check [] [] []
#eval check [1,0,2] [0,2,1] []
#eval check [0,2,1] [1,0,2] [.ket,.comma]
#eval check [2,2,0,1] [3,0,2] [.bra,.bit false]
#eval (List.range 4).all fun n => (List.range (3^n)).all fun a =>
  let xs := List.ofFn (fun i : Fin n => a/3^i.val%3)
  (List.range 27).all fun b =>
    let ys := List.ofFn (fun i : Fin 3 => b/3^i.val%3)
    [[],[.ket,.comma]].all fun out => (check xs ys out).2.2
#eval (List.range 4).all fun n =>
  let perms := (List.range n).permutations
  perms.all fun xs => perms.all fun ys =>
    let r := check xs ys [.ket]
    r.2.2 && decide (r.1 ≤ 2*n^3+4*n^2+4*n+2)

end LocalCheckpoint_TournamentTM2RankComposeAudit

namespace LocalCheckpoint_TournamentTM2SampleDecodeAudit

open Computability Turing TournamentTM2SampleDecode
open TournamentTM2UnaryDouble (Symbol)
open TournamentTM2Arithmetic (cfg)
open TournamentTM2RadixCounter (Digit word)
open TournamentTM2UnaryRecordRead (record)
open TournamentTimedTransfer (next)


-- Build the independent expected output from direct List.product indexing.
-- Vertex IDs need not be their positions. The final counter tail contains
-- symbols which do not form digits and must be preserved byte for byte.
private def trial (vs : List ℕ) (k : ℕ) (logical : List ℕ) : ℕ × List (ℕ × ℕ) × Bool :=
  let pool := vs ×ˢ List.range k
  let expected := logical.map (fun j => (pool[j]?).getD (0,0))
  let ds : List Digit := logical.reverse.map (fun j => ⟨j,pool.length-(j+1)⟩)
  let tail : List Symbol := [.bra,.bit true,.comma,.blank]
  let io : List Symbol := [.ket,.bit false]
  let lo : List Symbol := [.comma,.bit true,.bra]
  let aux : Fin 2 → List Symbol := fun j => if j=0 then [.ket,.blank,.bra] else [.bit false,.comma]
  let i : Input 2 := ⟨k,vs,aux⟩
  let initial : Work := {digits:=word ds++tail,count:=logical.length,ids:=io,labels:=lo}
  let final := bank i {initial with ids:=record (expected.map Prod.fst)++io,labels:=record (expected.map Prod.snd)++lo} 0 0 0
  let tm := elapsed vs k ds
  match (next (TM2.step (program 2)))^[tm] (some (cfg Label.loop (bank i initial 0 0 0))) with
  | none => (tm,expected,false)
  | some c => (tm,expected,decide (c.l = some Label.done) && !c.var && decide (∀ j, c.stk j = final j)
      && decide (tm ≤ 12*(word ds).length+logical.length*(3*(record vs).length+9)+3))

private def choices (base : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | d+1 => (List.range base).flatMap fun j => (choices base d).map (j::·)

private def tests : List (List ℕ × ℕ × List ℕ) :=
  ([[],[2],[4,1,4]] : List (List ℕ)).flatMap fun vs =>
    (List.range 4).flatMap fun t =>
      let k := t+1
      ((List.range 4).flatMap (choices (vs.length*k))).map (fun sample => (vs,k,sample))

#eval trial [] 3 []
#eval trial [9,2,5] 3 [0,8,1,8]
#eval trial [5,1,5] 2 [4,1,3]
#eval (tests.length,tests.all (fun (vs,k,sm) => (trial vs k sm).2.2))

end LocalCheckpoint_TournamentTM2SampleDecodeAudit

namespace LocalCheckpoint_TournamentTM2SampleInterfaceAudit

open TournamentTM2SampleInterface
open TournamentTM2RadixEnumeration (Choice digitsFor)
open TournamentTM2SampleDecode (ids labels)
open TournamentTM2UnaryRecordRead (record)


private def vs : List (Fin 8) := [6,2,5]
private def f : Choice 3 2 vs := show Fin 4 → Fin 9 from ![8,1,8,3]
private def sample := decoded 2 vs f
private def ds := digitsFor _ f

#eval sample
#eval ds.map TournamentTM2RadixCounter.Digit.used
#eval (decide (record (ids (vs.map Fin.val) 3 ds) = TournamentTM2ScoreSum.idWord sample),
       decide (record (labels 3 ds) = TournamentTM2ScoreSum.labelWord sample))
#eval decoded 10 ([] : List (Fin 8)) (k:=3) Fin.elim0

end LocalCheckpoint_TournamentTM2SampleInterfaceAudit

namespace LocalCheckpoint_TournamentTM2RelabeledMatrix_audit

open Computability Turing TournamentTM2RelabeledMatrix
open TournamentTM2UnaryDouble (Symbol)
open TournamentTM2UnaryRecordRead (record)
open TournamentTM2Arithmetic (cfg)
open TournamentInputLength (matrixWord)

namespace RelabeledAudit

def drive : ℕ → ℕ → ℕ → machine.Cfg → Option (ℕ × ℕ × machine.Cfg)
  | limit, used, cells, q =>
    let pc : Option Label := q.l
    if pc=some .done then some (used,cells,q) else
      match limit with
      | 0 => none
      | t+1 => match machine.step q with
        | none => none
        | some q' =>
          let pc' : Option Label := q'.l
          let entered := pc=some (.loop true) ∧ pc'=some (.point (.index false .copy))
          drive t (used+1) (cells + if entered then 1 else 0) q'

def maskValue : List Symbol → ℕ
  | [] => 0
  | .bit b :: xs => b.toNat+2*maskValue xs
  | _ :: xs => 2*maskValue xs

def test (n mask : ℕ) (ranks : List ℕ) (suffix : List Symbol) : Bool × ℕ × ℕ × ℕ := Id.run do
  let mat := matrixWord fun (u v : Fin n) => mask.testBit (u.val*n+v.val)
  let reordered := matrixWord fun (u v : Fin n) => mask.testBit (ranks.idxOf u.val*n + ranks.idxOf v.val)
  let spare : List Symbol := [.bra,.bit false,.blank,.ket]
  let q := cfg (Label.copy false) (bank n mat (record ranks) 0 0 0 0 suffix spare)
  let some (used,visits,q') := drive (timeBound n) 0 0 q | return (false,0,0,0)
  let stk : Stack → List Symbol := q'.stk
  let newMask := maskValue ((stk 3).take (n*n))
  let good := decide (used≤timeBound n) && decide (visits=n*n) &&
    decide ((show Option Label from q'.l)=some .done) && decide ((show Bool from q'.var)=false) &&
    (List.finRange 14).all (fun j => decide (stk j = bank n mat (record ranks) 0 0 0 0 (reordered++suffix) spare j))
  return (good,used,visits,newMask)

#eval test 0 0 [] [.comma,.blank]
#eval (List.range 2).all fun mask => (test 1 mask [0] []).1
#eval (List.range 16).all fun mask => [[0,1],[1,0]].all fun r =>
  [[],[.blank,.comma,.bit false]].all fun s => (test 2 mask r s).1
#eval [0,2,27,140,200,511].all fun mask => ([0,1,2] : List ℕ).permutations.all fun r =>
  (test 3 mask r [.ket]).1
#eval test 3 2 [2,0,1] [.ket]
end RelabeledAudit

end LocalCheckpoint_TournamentTM2RelabeledMatrix_audit

namespace LocalCheckpoint_TournamentTM2GreedyLabelAudit

open Computability Turing TournamentTM2GreedyLabel
open TournamentTM2Arithmetic (cfg)
open TournamentTimedTransfer (next)


private def run {n : ℕ} (d : Data n) (k : ℕ) : ℕ × List ℕ × ℕ × Bool := Id.run do
  let scores := (List.range k).map (value d)
  let winner := bestID (best d k)
  let cost := bestValue d (best d k)
  let time := elapsed d k
  let expected := bank d k 0 0 0 winner cost
  let some c := (next (TM2.step program))^[time] (some (cfg (.copy false) (bank d k 0 0 0 0 0)))
    | return (time,scores,winner,false)
  return (time,scores,winner,decide (c.l=some .done ∧ c.var=false ∧ ∀ s : Stack, c.stk s=expected s) && decide (time≤bound d k))

private def ties : Data 3 :=
  ⟨fun u v => decide (v<u),1,0,[(0,3),(2,0)],[],1,2,[.blank,.comma],[.ket,.bra]⟩
#eval run ties 0
#eval run ties 1
#eval run ties 4
#eval run {ties with p := [(2,2)]} 4
#eval run {ties with p := [(1,1),(1,3)],s := [(1,0),(1,0)],t:=2,future:=3} 4
#eval (List.range 16).all fun mask =>
  (List.finRange 2).all fun v => (List.range 4).all fun k =>
    let d : Data 2 := ⟨fun u w => mask.testBit (2*u.val+w.val),v,0,[(0,1),(1,0)],[(1,2),(1,2)],1,2,[.blank],[.ket]⟩
    (run d k).2.2.2

end LocalCheckpoint_TournamentTM2GreedyLabelAudit

namespace LocalCheckpoint_TournamentTM2MemoWriteAudit

open Turing Computability TournamentTM2MemoWrite
open TournamentTM2UnaryDouble (unary)
open TournamentTM2UnaryRecordRead (record field)


def check (width start : ℕ) (ranks : List ℕ) (tail : List Γ') : ℕ × Bool := Id.run do
  let extra : Fin 2 → List Γ' := fun i => if i=0 then [.ket,.bit false] else [.bra,.comma]
  let steps := elapsed width start ranks
  let result := (TournamentTimedTransfer.next (machine 2).step)^[steps]
    (some (TournamentTM2Arithmetic.cfg (Label.copy .ranks) (bank (record ranks) (unary width) (unary start) [] tail extra)))
  let wanted := field width ++ field start ++ record ranks ++ tail
  let expected := bank (record ranks) (unary width) (unary start) [] wanted extra
  let some c := result | return (steps,false)
  let stk : Stack 2 → List Γ' := c.stk
  let label : Option Label := c.l
  return (steps,decide (label=some .done) && (!c.var) && decide (∀ k : Stack 2, stk k=expected k))

#eval check 0 0 [] []
#eval check 0 8 [] [.comma,.bit true]
#eval check 3 2 [2,0,1] [.ket]
#eval (List.range 5).all fun w => (List.range 7).all fun a =>
  (List.range 4).all fun n => (List.range (3^n)).all fun mask =>
    let xs := List.ofFn (fun i : Fin n => mask/3^i.val%3)
    [[],[.ket,.comma]].all fun tail => (check w a xs tail).2
#eval (List.range 5).all fun n => ((List.range n).permutations).all fun xs =>
  (List.range 5).all fun a =>
    let r := check n a xs [.comma]
    r.2 && decide (r.1≤2*(max n a)^2+4*(max n a)+8)

end LocalCheckpoint_TournamentTM2MemoWriteAudit

namespace LocalCheckpoint_TournamentTM2MemoSplitAudit

open Turing Computability TournamentTM2MemoSplit
open TournamentTM2UnaryRecordRead (record)
open TournamentRankingEncoding (encode)


def rank : (n : ℕ) → ℕ → Equiv.Perm (Fin n)
  | 0, _ => Equiv.refl _
  | n+1, a => if a%2=0 then Equiv.refl _ else Equiv.swap 0 (Fin.last n)

def tab (n seed : ℕ) : TournamentIntervalMemo.Table :=
  (List.ofFn fun w : Fin (n+1) =>
    (⟨w.val,List.ofFn fun a : Fin (n+1-w.val) => rank w.val (a.val+seed)⟩ : Σ w, List (TournamentIntervalDP.Rank w))).reverse

abbrev FullStack := Stack ⊕ Fin 2
abbrev Config := TM2.Cfg (fun _ : FullStack => Γ') Label Bool
def program (l : Label) : TournamentTM2UnaryDouble.Command FullStack Label :=
  TournamentTM2Embedding.liftStmt id (code id l)

def run : ℕ → Config → ℕ × Option Config
  | 0, c => (0,some c)
  | fuel+1, c =>
    if c.l=some .done then (0,some c) else
      match TM2.step program c with
      | none => (1,none)
      | some c' => let rest := run fuel c'; (rest.1+1,rest.2)

def check (n seed width start k : ℕ) (out : List Γ') : ℕ × List ℕ × Bool := Id.run do
  let table := tab n seed
  let tw := TournamentUnaryRecordStorage.tableWord table
  let lp := (TournamentIntervalMemo.lookup? start k table).getD (Equiv.refl _)
  let rp := (TournamentIntervalMemo.lookup? (start+k) (width-k) table).getD (Equiv.refl _)
  let joined := encode lp ++ (encode rp).map (k+·)
  let extra : Fin 2 → List Γ' := fun i => if i=0 then [.blank,.bit false,.bra] else [.ket]
  let bound := 16*tw.length+2*width^2+2*width+12
  let initial := TournamentTM2Embedding.frame (bank tw k start (width-k) (start+k) [] [] out) extra
  let expected := TournamentTM2Embedding.frame (bank tw k start (width-k) (start+k)
    (record (encode lp)) (record (encode rp)) (record joined++out)) extra
  let result := run bound (TournamentTM2Arithmetic.cfg (Label.left .copy) initial)
  let some c := result.2 | return (result.1,joined,false)
  let stk : FullStack → List Γ' := c.stk
  return (result.1,joined,decide (c.l=some .done) && (!c.var) &&
    decide (∀ j : FullStack, stk j=expected j) && decide (result.1≤bound))

#eval check 0 0 0 0 0 []
#eval check 4 1 4 0 2 [.ket]
#eval check 4 0 3 0 1 [.comma,.bit true]
#eval check 4 1 0 4 0 [.bra]
#eval (List.range 5).all fun n => (List.range 2).all fun seed =>
  (List.range (n+1)).all fun w => (List.range (n+1-w)).all fun a =>
    (List.range (w+1)).all fun k => [[],[.ket,.comma]].all fun suffix =>
      (check n seed w a k suffix).2.2

end LocalCheckpoint_TournamentTM2MemoSplitAudit

namespace LocalCheckpoint_TournamentTM2SampleWindowAudit

open Computability Turing TournamentTM2SampleWindow
open TournamentTM2UnaryDouble (Symbol)
open TournamentTM2UnaryRecordRead (record)
open TournamentTM2RadixCounter (Digit word)
open TournamentTM2SampleDecode (Input)
open TournamentTimedTransfer (next)


private def trial (low : List Digit) (vs : List ℕ) (k : ℕ) (logical : List ℕ) : ℕ × List (ℕ × ℕ) × Bool :=
  let pool := vs ×ˢ List.range k
  let ds : List Digit := logical.reverse.map (fun j => ⟨j,pool.length-(j+1)⟩)
  let sm := logical.map (fun j => pool[j]?.getD (0,0))
  let high : List Symbol := [.bit false,.comma,.bra,.bit true,.ket]
  let all := word low ++ (word ds++high)
  let ext : Fin 2 → List Symbol := fun j => if j=0 then [.bra,.ket] else [.bit false,.comma]
  let i : Input 2 := ⟨k,vs,ext⟩
  let oi : List Symbol := [.comma,.bra]
  let ol : List Symbol := [.ket,.bit false]
  let initial := state Label.seek i (before all logical.length oi ol) low.length []
  let expected := bank i (before all logical.length (record (sm.map Prod.fst)++oi) (record (sm.map Prod.snd)++ol))
    low.length []
  let steps := elapsed vs k low ds
  match (next (TM2.step (program 2)))^[steps] (some initial) with
  | none => (steps,sm,false)
  | some c => (steps,sm,decide (c.l = some Label.done) && !c.var && decide (∀ j, c.stk j = expected j)
      && decide (steps ≤ bound vs low ds) &&
      decide (steps = TournamentTM2SampleDecode.elapsed vs k ds+2*(word low).length+2))

private def lows : List (List Digit) := [[],[⟨0,0⟩],[⟨0,2⟩,⟨3,0⟩],[⟨1,1⟩,⟨0,0⟩,⟨2,1⟩]]
private def choices (b : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (List.range b).flatMap (fun j => (choices b n).map (j::·))

private def tests := lows.flatMap fun low =>
  ([[],[3],[5,2,5]] : List (List ℕ)).flatMap fun vs => (List.range 3).flatMap fun z =>
    let k := z+1
    ((List.range 3).flatMap (choices (vs.length*k))).map (fun s => (low,vs,k,s))

#eval trial [] [] 2 []
#eval trial [⟨0,2⟩,⟨2,0⟩] [] 2 []
#eval trial [⟨1,2⟩,⟨0,0⟩] [7,3,7] 2 [4,1,4,3]
#eval (tests.length, tests.all fun (low,vs,k,sm) => (trial low vs k sm).2.2)

private def pre : List (List (Fin 3)) := [[0]]
private def later : List (List (Fin 3)) := [[1],[2]]
private def sched : TournamentTM2RadixEnumeration.Schedule 2 1 (pre++[]::later) :=
  (fun _ => ⟨2,by decide⟩, fun _ => ⟨3,by decide⟩, fun _ => ⟨1,by decide⟩, Fin.elim0, PUnit.unit)

-- The selected middle block itself is empty. Its nonempty future still contributes one draw.
#eval (TournamentTM2RadixEnumeration.pack 2 1 (pre++[]::later) sched).map Digit.used
#eval slots 1 later
#eval TournamentTM2SampleInterface.decoded 1 later.flatten (suffixSchedule 2 1 ([]::later) pre sched).1

end LocalCheckpoint_TournamentTM2SampleWindowAudit

namespace LocalCheckpoint_TournamentTM2BalancedLayoutAudit

open Computability Turing TournamentTM2BlockLayout
open TournamentTM2UnaryDouble (Symbol)
open TournamentTM2UnaryRecordRead (record)
open TournamentTimedTransfer (next)


-- The expected records use the original balanced block list and the suffix
-- of that list. They are independent of the machine's comparison formulas.
private def checked (n k : ℕ) (j : Fin (k+1)) : ℕ × List ℕ × List ℕ × Bool :=
  let full := TournamentBalancedBlocks.blocks n (r:=k+1) (by omega)
  let b := ((full[j.val]?).getD []).map Fin.val
  let f := ((full.drop (j.val+1)).flatten).map Fin.val
  let ext : Fin 2 → List Symbol := fun q => if q=0 then [.ket,.blank,.bit false] else [.bra,.comma]
  let i : Input 2 := ⟨n,k+1,j.val,ext⟩
  let old : Out := ⟨[.ket,.bit true],[.comma,.bra],3,5⟩
  let new : Out := ⟨record b++old.bw,record f++old.fw,3+b.length,5+f.length⟩
  let want := bank i new 0 0
  let tm := elapsed n (k+1) j.val
  match (next (TM2.step (program 2)))^[tm] (some (cfgAt .start i old 0 0)) with
  | none => (tm,b,f,false)
  | some c => (tm,b,f,decide (c.l=some Label.done) && !c.var && decide (∀ u, c.stk u = want u)
      && decide (tm ≤ bound n (k+1) j.val))

#eval checked 0 3 1
#eval checked 2 4 1
#eval checked 2 4 4
#eval checked 7 2 1
#eval checked 6 0 0
#eval let cases := (List.range 9).flatMap fun n => (List.range 8).flatMap fun k =>
        (List.finRange (k+1)).map (fun j => (checked n k j).2.2.2)
      (cases.length,cases.all id)

end LocalCheckpoint_TournamentTM2BalancedLayoutAudit

namespace LocalCheckpoint_TournamentTM2DrawBudgetAudit

open Computability Turing TournamentTM2DrawBudget
open TournamentTM2UnaryDouble (Symbol)
open TournamentTM2RadixCounter (word Digit)
open TournamentTimedTransfer (next)


private def extra : Fin 2 → List Symbol := fun j => if j=0 then [.bra,.blank] else [.bit false,.ket]
private def w : List Symbol := word [⟨0,2⟩,⟨2,0⟩,⟨1,1⟩]

private def checkCount (xs : List Symbol) (r : ℕ) : ℕ × Bool :=
  let want := bank extra xs (r+(xs.filter (· == .comma)).length) 3 0 5 0 []
  let steps := 2*xs.length+2
  match (next (TM2.step (program 2)))^[steps] (st .count extra xs r 3 0 5 0 []) with
  | none => (steps,false)
  | some c => (steps,decide (c.l=some Label.done) && !c.var && decide (∀ j, c.stk j=want j))

private def checkDraw (t f rest : ℕ) : ℕ × ℕ × Bool :=
  let d := if f>0 then t*t else 0
  let expected := bank extra w rest t f d 0 []
  let steps := time t f
  match (next (TM2.step (program 2)))^[steps] (st .check extra w (rest+d) t f 0 0 []) with
  | none => (steps,d,false)
  | some c => (steps,d,decide (c.l=some Label.done) && !c.var && decide (∀ j, c.stk j=expected j)
      && decide (steps ≤ 4*t*t+7*t+8))

#eval [checkCount [] 0,checkCount w 3,checkCount [.bra,.comma,.ket,.bit false,.comma] 5]
#eval [checkDraw 3 0 0,checkDraw 0 5 13,checkDraw 2 4 8,checkDraw 5 2 0]
#eval let grid := (List.range 7).flatMap fun t => (List.range 6).flatMap fun f =>
        (List.range 10).map (fun r => (checkDraw t f r).2.2)
      (grid.length,grid.all id)

end LocalCheckpoint_TournamentTM2DrawBudgetAudit

namespace LocalCheckpoint_TournamentTM2IntervalMatrix_audit

open Computability Turing TournamentTM2IntervalMatrix
open TournamentTM2UnaryDouble (Command Symbol)
open TournamentTM2Arithmetic (cfg)
open TournamentInputLength (matrixWord)

namespace IntervalMatrixAudit

abbrev Tapes := Stack ⊕ Unit
abbrev Config := TournamentTM2BoolScan.Config Tapes Label

def program (l : Label) : Command Tapes Label := TournamentTM2Embedding.liftStmt id (code id l)

def run : ℕ → ℕ → ℕ → Config → Option (ℕ × ℕ × Config)
  | limit, used, cells, q =>
    if q.l=some .done then some (used,cells,q) else
      match limit with
      | 0 => none
      | k+1 => match TM2.step program q with
        | none => none
        | some q' =>
          let cell := q.l=some (.loop true) ∧ q'.l=some (.point (.add .rowStart))
          run k (used+1) (cells + if cell then 1 else 0) q'

def slots : List Stack :=
  [.inl .address,.inl .matrix,.inl .scratch,.inl .output,.inl .width,.inl .row,.inl .column,.inl .savedRow] ++
    (List.finRange 4).map Sum.inr

def value : List Symbol → ℕ
  | [] => 0
  | .bit b :: xs => b.toNat+2*value xs
  | _ :: xs => 2*value xs

def test (n mask a m : ℕ) (suffix : List Symbol) : Bool × ℕ × ℕ × ℕ := Id.run do
  let mat := matrixWord fun (i j : Fin n) => mask.testBit (i.val*n+j.val)
  let expected := (List.range m).flatMap fun i => (List.range m).map fun j =>
    Γ'.bit (mask.testBit ((a+i)*n+a+j))
  let reserve : Unit → List Symbol := fun _ => [.ket,.bit false,.bra,.blank]
  let input := TournamentTM2Embedding.frame (bank n a m mat 0 0 0 0 suffix) reserve
  let some (used,cells,q) := run (timeBound n m) 0 0 (cfg (.copy false) input) | return (false,0,0,0)
  let output := q.stk (.inl (.inl .output))
  let b := bank n a m mat 0 0 0 0 (expected++suffix)
  let good := decide (cells=m*m) && decide (used≤timeBound n m) && decide (q.l=some .done) &&
    decide (q.var=false) && decide (q.stk (.inr ())=reserve ()) &&
    slots.all (fun j => decide (q.stk (.inl j)=b j))
  return (good,used,cells,value (output.take (m*m)))

def windows (n mask : ℕ) : Bool := (List.range (n+1)).all fun a =>
  (List.range (n-a+1)).all fun m => [[],[.blank,.comma,.bit false]].all fun s => (test n mask a m s).1

#eval windows 0 0
#eval (List.range 2).all (windows 1)
#eval (List.range 16).all (windows 2)
#eval [0,2,27,140,200,511].all (windows 3)
#eval test 4 64 1 2 [.ket]
#eval test 4 64 4 0 [.ket]

end IntervalMatrixAudit

end LocalCheckpoint_TournamentTM2IntervalMatrix_audit

namespace LocalCheckpoint_TournamentTM2ParsedRelabeledMatrix_audit

open Turing Computability
open TournamentTM2ParsedRelabeledMatrix
open TournamentTM2UnaryDouble (Symbol)
open TournamentTM2UnaryRecordRead (record)
open TournamentNaturalAdditiveAlgorithm (denseNumerator denseDenominator)
open TournamentAccuracyNatural (bucketCount sampleScale)
open TournamentInputLength (word matrixWord)

namespace ParsedRelabeledAudit

def entering (pc : Option Label) : Bool := match pc with
  | some (.inr _) => true
  | _ => false

def returned : Option Label → Bool
  | some (.inr .done) => true
  | _ => false

def entersCell : Option Label → Option Label → Bool
  | some (.inr (.loop true)),some (.inr (.point (.index false .copy))) => true
  | _,_ => false

structure Stats where
  steps : ℕ := 0
  transitions : ℕ := 0
  cells : ℕ := 0
  deriving Repr

def drive : ℕ → Stats → machine.Cfg → Option (Stats × machine.Cfg)
  | limit,st,q =>
    let pc : Option Label := q.l
    if returned pc then some (st,q) else
      match limit with
      | 0 => none
      | f+1 => match machine.step q with
        | none => none
        | some q' =>
          let pc' : Option Label := q'.l
          let phase := (!entering pc) && entering pc'
          let point := entersCell pc pc'
          drive f ⟨st.steps+1,st.transitions+(if phase then 1 else 0),st.cells+(if point then 1 else 0)⟩ q'

def maskValue : List Symbol → ℕ
  | [] => 0
  | .bit b :: xs => b.toNat+2*maskValue xs
  | _ :: xs => 2*maskValue xs

def allSlots : List Stack := (List.ofFn fun i : Fin 20 => TournamentTM2ParsedLocalSearch.localPort (.inl i)) ++
  (List.ofFn fun i : Fin 5 => TournamentTM2ParsedLocalSearch.localPort (.inr i))

def check (q : machine.Cfg) (n mask a b x y k t : ℕ) (d : List Symbol) (ranks : List ℕ) : Bool × ℕ := Id.run do
  let adj := fun (u v : Fin n) => mask.testBit (u.val*n+v.val)
  let newMat := matrixWord fun (u v : Fin n) => mask.testBit (ranks.idxOf u.val*n+ranks.idxOf v.val)
  let old := TournamentTM2ParsedLocalSearch.bank (matrixWord adj) n a b x y k t d (record ranks)
  let stk : Stack → List Symbol := q.stk
  let ok := returned q.l && decide ((show Bool from q.var)=false) &&
    allSlots.all (fun j => if j=reorderedStack then decide (stk j=newMat) else decide (stk j=old j))
  return (ok,maskValue (stk reorderedStack))

-- Positive denominators generate a dense unary word with at least 28 billion
-- symbols. The raw-word execution tests keep b=0; the formal run covers all b.
def rawTest (a n mask : ℕ) : Bool × Stats × List ℕ × ℕ := Id.run do
  let b := 0
  let adj := fun (u v : Fin n) => mask.testBit (u.val*n+v.val)
  let x := denseNumerator a
  let y := denseDenominator b
  let ranks := TournamentListLocalSearch.algorithm n (matrixWord adj)
  let some (st,q) := drive (rawBudget a b adj) {} (initList machine (word a b adj)) | return (false,{},[],0)
  let (good,newMask) := check q n mask a b x y (bucketCount x y) (sampleScale x y)
    (record (TournamentTM2DegreeRecord.degrees adj)) ranks
  return (good && decide (st.transitions=1) && decide (st.cells=n*n) && decide (st.steps≤rawBudget a b adj),st,ranks,newMask)

-- Direct execution at the live handoff exercises six distinct nonempty
-- parameter fields and a non-involutive rank.
def boundaryTest : Bool × Stats × ℕ := Id.run do
  let n := 3
  let mask := 2
  let r := [2,0,1]
  let d : List Symbol := [.blank,.ket,.comma]
  let a := 2
  let b := 5
  let x := 8
  let y := 11
  let k := 4
  let t := 12
  let mat := matrixWord fun (u v : Fin n) => mask.testBit (u.val*n+v.val)
  let q := TournamentTM2Arithmetic.cfg (Sum.inr (.copy false) : Label)
    (TournamentTM2ParsedLocalSearch.bank mat n a b x y k t d (record r))
  let some (st,q') := drive (TournamentTM2RelabeledMatrix.timeBound n) {} q | return (false,{},0)
  let (ok,mask') := check q' n mask a b x y k t d r
  return (ok && decide (st.transitions=0) && decide (st.cells=9),st,mask')

#eval rawTest 0 0 0
#eval rawTest 2 1 1
#eval rawTest 1 2 4
#eval rawTest 2 3 140
#eval rawTest 3 3 200
#eval rawTest 1 3 511
#eval boundaryTest

end ParsedRelabeledAudit

end LocalCheckpoint_TournamentTM2ParsedRelabeledMatrix_audit

namespace LocalCheckpoint_TournamentTM2BlockEmitAudit

open Computability Turing TournamentTM2BlockEmit
open TournamentTM2Arithmetic (cfg)
open TournamentTimedTransfer (next)


private def run {n k} [NeZero k] (d : Context n k) (block : List (Fin n)) : ℕ × List ℕ × Bool := Id.run do
  let i := [.bra,.blank]
  let l := [.ket,.comma]
  let b := blockWord block
  let taggedBlock := tagged d block
  let result := taggedBlock.map (fun x => x.2.val)
  let ts := elapsed d block
  let start := bank d 0 0 0 b [] i l
  let target := bank d 0 0 0 b [] (ids (d.p++taggedBlock)++i) (labels (d.p++taggedBlock)++l)
  let some c := (next (TM2.step program))^[ts] (some (cfg .reverse start)) | return (ts,result,false)
  return (ts,result,decide (c.l=some .done ∧ c.var=false ∧ ∀ z : Stack, c.stk z=target z) && decide (ts≤bound d block))

private def distinction : Context 3 2 := ⟨fun u v => decide (v<u),[],[(2,0)],1,1,[.blank,.ket],[.bra,.comma]⟩
-- The incorrect online convention would produce [1,0] for this same block.
#eval run distinction [0,1]
#eval TournamentNaturalScoring.greedyNat distinction.adj 1 [(0,1)] 1 distinction.s (1 : Fin 3)
#eval run {distinction with s := [(2,0),(2,0),(2,0),(2,0)],t:=2} [0,1]
#eval run ({distinction with p := [(2,1)], s := [],future:=0} : Context 3 2) [1,0]
#eval run {distinction with p := [(2,1)]} []
#eval run (⟨fun _ _ => false,[],[],1,0,[.bra],[.blank]⟩ : Context 0 1) []
#eval (List.range 16).all fun mask =>
  let d : Context 2 2 := ⟨fun u v => mask.testBit (2*u.val+v.val),[(0,1)],[(1,1),(1,1)],1,2,[.ket],[.blank,.bra]⟩
  ([[],[0],[1],[0,1],[1,0],[0,0,1]] : List (List (Fin 2))).all fun b => (run d b).2.2

end LocalCheckpoint_TournamentTM2BlockEmitAudit

namespace LocalCheckpoint_TournamentTM2KeepBestRecordAudit

open Computability Turing TournamentTM2KeepBestRecord
open TournamentTM2Arithmetic (cfg)
open TournamentTM2UnaryDouble (Symbol unary)
open TournamentTM2UnaryRecordRead (record)
open TournamentTimedTransfer (next)


private def ports : Ports (Fin 6) := Fin.castLEEmb (by decide)
private def testProgram := code ports id
private def stocks (candidate incumbent : List Symbol) (a b : ℕ) : Fin 6 → List Symbol :=
  ![candidate, unary a, incumbent, unary b, [], [.ket,.bit false,.blank]]

/-- Execute the certified number of transitions. Check each of the six banks,
the live label, and the finite register against an independent reference. -/
private def run (force : Bool) (candidate incumbent : List Symbol) (a b : ℕ) : ℕ × Bool := Id.run do
  let time := if force then installTime candidate incumbent a b else chooseTime candidate incumbent a b
  let replace := force || decide (a<b)
  let expected := stocks candidate (if replace then candidate else incumbent) a (if replace then a else b)
  let entry := if force then Stage.install else .compare
  let some c := (next (TM2.step testProgram))^[time] (some (cfg entry (stocks candidate incumbent a b)))
    | return (time,false)
  return (time,decide (c.l=some .done ∧ c.var=false ∧ ∀ i : Fin 6, c.stk i=expected i))

#eval run false (record [1,0]) (record [0,1]) 0 1
#eval run false (record [1,0]) (record [0,1]) 1 0
#eval run false (record [1,0]) (record [0,1]) 1 1
#eval run false (record []) (record []) 0 0
#eval run true (record [1,0]) (record [0,1]) 1 0
#eval run true [.bra,.ket,.bit false] [.blank] 3 1
#eval ([false,true].all fun force =>
  ([[],[.bra],[.ket,.blank,.bit false]] : List (List Symbol)).all fun candidate =>
  ([[],[.comma],[.bit true,.bit false]] : List (List Symbol)).all fun incumbent =>
  (List.range 4).all fun a => (List.range 4).all fun b =>
    (run force candidate incumbent a b).2)

end LocalCheckpoint_TournamentTM2KeepBestRecordAudit

namespace LocalCheckpoint_TournamentTM2RadixGroupAudit

open Computability Turing TournamentTM2RadixGroup
open TournamentTM2UnaryDouble (Symbol)
open TournamentTM2Arithmetic (cfg)
open TournamentTimedTransfer (next)


private def trial (t k f : ℕ) : ℕ × ℕ × Bool :=
  let d := if f=0 then 0 else t*t
  let b := f*k
  let fields := (List.replicate d (List.replicate (b-1) (Γ'.bit false)++[.comma])).flatten
  let old : List Symbol := [.bit true,.comma,.ket]
  let ext : Fin 2 → List Symbol := fun j => if j=0 then [.bra,.comma] else [.bit false,.ket]
  let want := bank t k f (fields++old) 0 0 0 ext
  let steps := elapsed t k f
  match (next (TM2.step (program 2)))^[steps] (some (cfg Label.check (bank t k f old 0 0 0 ext))) with
  | none => (steps,fields.length,false)
  | some c => (steps,fields.length,decide (c.l=some Label.done) && !c.var && decide (∀ j,c.stk j=want j) &&
      decide (fields.length=d*b) && decide (steps ≤ bound t k f))

#eval [trial 4 3 0,trial 0 3 5,trial 2 1 1,trial 2 3 2,trial 3 2 4]
#eval let grid := (List.range 5).flatMap fun t => (List.range 5).flatMap fun j =>
        (List.range 7).map (fun f => (trial t (j+1) f).2.2)
      (grid.length,grid.all id)

end LocalCheckpoint_TournamentTM2RadixGroupAudit

namespace LocalCheckpoint_TournamentTM2SampledBlockAudit

open Computability Turing TournamentTM2SampledBlock
open TournamentTM2Arithmetic (cfg)
open TournamentTM2UnaryDouble (Symbol)
open TournamentTM2RadixCounter (Digit)
open TournamentTM2RadixEnumeration (Choice draws)
open TournamentTimedTransfer (next)


private def checkBlock {n k} [NeZero k] (d : Data n k) (low : List Digit) (f : Choice k d.t d.future) :
    ℕ × List ℕ × Bool := Id.run do
  let i : List Symbol := [.ket,.blank]
  let l : List Symbol := [.bra,.bit false]
  let w := counter d low f [.comma,.blank,.ket]
  let sm := sample d f
  let c := context d sm
  let update := d.p ++ TournamentTM2BlockEmit.tagged c d.block
  let draw := draws d.t d.future
  let steps := TournamentTM2SampleWindow.elapsed (d.future.map Fin.val) k low (ds d f) + TournamentTM2BlockEmit.elapsed c d.block
  let initial := bank d [] w low.length draw i l
  let finalBank := bank d sm w low.length draw (TournamentTM2BlockEmit.ids update++i) (TournamentTM2BlockEmit.labels update++l)
  let result := update.map (fun x => x.2.val)
  let some q := (next (TM2.step program))^[steps] (some (cfg (.window .seek) initial)) | return (steps,result,false)
  return (steps,result,decide (q.l=some .done ∧ q.var=false ∧ ∀ j : Stack, q.stk j=finalBank j) && decide (steps≤budget d low f))

private def single : Data 3 2 := ⟨fun u v => decide (v<u),[],1,[2],[0,1],[.ket],[.bra,.blank]⟩
private def repeats : Data 3 2 := {single with t:=2}
private def last : Data 3 2 := {single with p := [(0,1),(1,0)],future:=[],block:=[2]}
private def emptyBlock : Data 3 2 := {single with block:=[]}
private def zero : Data 0 1 := ⟨fun _ _ => false,[],1,[],[],[.blank],[.ket]⟩
private def later : List (List (Fin 3)) := [[],[2]]
private def original : TournamentTM2RadixEnumeration.Schedule 2 1 (single.block::later) :=
  ⟨fun _ => (0 : Fin 2),fun _ => (1 : Fin 2),Fin.elim0,PUnit.unit⟩

#eval Fintype.card Stack
#eval checkBlock single [⟨1,1⟩,⟨0,1⟩] (fun _ => (0 : Fin 2))
#eval checkBlock repeats [⟨1,1⟩] (fun j => (if j.val=2 then 1 else 0 : Fin 2))
#eval checkBlock emptyBlock [] (fun _ => (1 : Fin 2))
#eval checkBlock last [] Fin.elim0
#eval checkBlock zero [] Fin.elim0
#eval checkBlock single (TournamentTM2RadixEnumeration.pack 2 1 later original.2) original.1
#eval (List.range 8).all fun mask =>
  let d : Data 3 2 := {single with adj := fun u v => mask.testBit (u.val+v.val)}
  (List.finRange 2).all fun z =>
    (checkBlock d [⟨0,2⟩] fun _ => z).2.2

end LocalCheckpoint_TournamentTM2SampledBlockAudit

namespace LocalCheckpoint_TournamentTM2DenseInitAudit

open Computability Turing TournamentTM2DenseInit
open TournamentTM2UnaryDouble (Symbol jump)
open TournamentTM2Arithmetic (cfg)
open TournamentTimedTransfer (next)


private abbrev K := Slot ⊕ Fin 2
private abbrev Q := Label ⊕ Unit
private def ports : Slot ↪ K := Function.Embedding.inl
private def wrapper : Q → TournamentTM2UnaryDouble.Command K Q
  | .inl .done => jump (.inr ())
  | .inl pc => TournamentTM2StackInjection.statement ports Sum.inl (program pc)
  | .inr () => .halt

private def frame (a : Params) (w : List Symbol) : K → List Symbol
  | .inl s => bank a 0 0 w {} s
  | .inr j => if j=0 then [.ket,.comma,.bra] else [.bit true,.bit false,.comma]

-- Construct the expected field sequence from the original list of balanced blocks.
-- Later logical blocks appear first in the physical word. No runtime bound or
-- expected machine word helper participates in the expected-data computation.
private def expected {V : Type} (k t : ℕ) : List (List V) → List ℕ
  | [] => []
  | _::bs =>
    let f := bs.flatten.length
    expected k t bs ++ (if f=0 then [] else List.replicate (t*t) (f*k))

private def trial (n k' t : ℕ) : ℕ × List ℕ × Bool :=
  let k := k'+1
  let a : Params := ⟨n,k,t⟩
  let refs := TournamentBalancedBlocks.blocks n (r:=k) (by omega)
  let radices := expected k t refs
  let suffix : List Symbol := [.ket,.bit true,.comma]
  let out := (radices.flatMap fun r => List.replicate (r-1) (.bit false)++[.comma])++suffix
  let tm := elapsed a
  match (next (TM2.step wrapper))^[tm] (some (cfg (.inl .start) (frame a suffix))) with
  | none => (tm,radices,false)
  | some c =>
    let first := decide (c.l=some (.inl .done)) && !c.var && decide (∀ j,c.stk j=frame a out j)
    let continuation := match TM2.step wrapper c with
      | none => false
      | some d => decide (d.l=some (.inr ())) && !d.var && decide (∀ j,d.stk j=frame a out j)
    (tm,radices,first && continuation && decide (tm ≤ budget n k t))

#eval [trial 0 3 2,trial 2 4 1,trial 5 2 1,trial 4 2 0,trial 4 0 1]
#eval let grid := (List.range 6).flatMap fun n => (List.range 5).flatMap fun k =>
        (List.range 3).map fun t => (trial n k t).2.2
      (grid.length,grid.all id)

end LocalCheckpoint_TournamentTM2DenseInitAudit

namespace LocalCheckpoint_TournamentTM2RangeRecordAudit

open Turing Computability TournamentTM2RangeRecord
open TournamentTM2UnaryDouble (unary)
open TournamentTM2UnaryRecordRead (record)


def check (n : ℕ) (tail : List Γ') : ℕ × Bool := Id.run do
  let extra : Fin 2 → List Γ' := fun i => if i=0 then [.ket,.bit false] else [.bra,.comma]
  let steps := elapsed n
  let result := (TournamentTimedTransfer.next (machine 2).step)^[steps]
    (some (TournamentTM2Arithmetic.cfg Label.copyWidth (bank (unary n) [] [] tail extra)))
  let expected := bank (unary n) [] [] (record (List.range n)++tail) extra
  let some c := result | return (steps,false)
  let stk : Stack 2 → List Γ' := c.stk
  let label : Option Label := c.l
  return (steps,decide (label=some .done) && (!c.var) && decide (∀ k : Stack 2,stk k=expected k))

def live : Label → TournamentTM2UnaryDouble.Command (Stack 2) Label
  | .done => .push (.inr 0) (fun _ => .bra) .halt
  | l => code 2 id l

example (n : ℕ) (tail : List Γ') (extra : Fin 2 → List Γ') :
    (TournamentTimedTransfer.next (TM2.step live))^[elapsed n]
      (some (TournamentTM2Arithmetic.cfg Label.copyWidth (bank (unary n) [] [] tail extra))) =
    some (TournamentTM2Arithmetic.cfg Label.done
      (bank (unary n) [] [] (record (List.range n)++tail) extra)) := by
  apply range_exact live id
  intro l h
  cases l <;> first | contradiction | rfl

def liveCheck (n : ℕ) : Bool := Id.run do
  let extra : Fin 2 → List Γ' := fun i => if i=0 then [.ket] else [.comma,.bit false]
  let result := (TournamentTimedTransfer.next (TM2.step live))^[elapsed n+1]
    (some (TournamentTM2Arithmetic.cfg Label.copyWidth (bank (unary n) [] [] [.ket] extra)))
  let expected := bank (unary n) [] [] (record (List.range n)++[.ket])
    (fun i => if i=0 then [.bra,.ket] else [.comma,.bit false])
  let some c := result | return false
  let stk : Stack 2 → List Γ' := c.stk
  return decide (c.l=none) && (!c.var) && decide (∀ k : Stack 2,stk k=expected k)

#eval check 0 []
#eval check 1 [.ket]
#eval check 4 [.comma,.bit true]
#eval check 20 []
#eval (List.range 41).all fun n => [[],[.ket],[.comma,.bit false]].all fun tail => (check n tail).2
#eval (List.range 41).all liveCheck

end LocalCheckpoint_TournamentTM2RangeRecordAudit

namespace LocalCheckpoint_TournamentTM2BranchAssignmentAudit

open Computability Turing TournamentTM2BranchMachine TournamentTM2BranchAssignment
open TournamentTM2RadixEnumeration (Choice Schedule pack emit draws digitsFor)
open TournamentTM2RadixCounter (word value)
open TournamentTM2UnaryDouble (Symbol Command jump)
open TournamentTM2Arithmetic (cfg)
open TournamentBalancedBlocks (blocks)
open TournamentTimedTransfer (next)


private def choice {n k : ℕ} (hk : 0<k) (t seed : ℕ) (vs : List (Fin n)) : Choice k t vs := fun i =>
  ⟨(seed+i.val) % (TournamentTM2RadixEnumeration.alphabet k vs).length,Nat.mod_lt _ (by
    cases vs with
    | nil => exact Fin.elim0 (show Fin 0 from i)
    | cons v vs => simpa only [TournamentTM2RadixEnumeration.alphabet,List.length_product,List.length_finRange,List.length_cons]
        using Nat.mul_pos (Nat.succ_pos vs.length) hk)⟩

private def fixture {n k : ℕ} (hk : 0<k) (t seed : ℕ) : (bs : List (List (Fin n))) → Schedule k t bs
  | [] => PUnit.unit
  | _::bs => ⟨choice hk t seed bs.flatten,fixture hk t (seed+1) bs⟩

private def extProgram : Stage → Command (Stack ⊕ Bool) Stage
  | .done => .push (.inr true) (fun _ => .ket) (jump .done)
  | pc => TournamentTM2StackInjection.statement Function.Embedding.inl id (program pc)

private def trial {n k : ℕ} [NeZero k] (adj : Fin n → Fin n → Bool) (t seed : ℕ) (extended : Bool := false) :
    ℕ × List ℕ × Bool := Id.run do
  let hk := Nat.pos_of_ne_zero (NeZero.ne k)
  let bs := blocks n hk
  let s := fixture hk t seed bs
  let digits := pack k t bs s
  let d : Data n k := ⟨adj,t,word digits,[.blank,.bra],[.ket,.bit false,.comma]⟩
  let expected := emit (TournamentNaturalScoring.greedyNat adj t) t [] bs s
  let visits := (assignment d s rfl).steps
  let labels := expected.map fun x => x.2.val
  let finalBank := bank d (idle expected 0 0 0)
  let original := (TournamentBranchEnumeration.enumerate (TournamentNaturalScoring.greedyNat (k:=k) adj t) t [] bs)[value digits]?
  let boundAndOrder := decide (visits≤totalBudget n k t ∧ original=some expected ∧ expected.map Prod.fst=List.finRange n)
  if extended then
    let extras : Bool → List Symbol := fun b => if b then [.bit true,.blank] else [.comma,.bra]
    let initial := Sum.elim (bank d {}) extras
    let some result := (next (TM2.step extProgram))^[visits] (some (cfg (.budget true .count) initial)) | return (visits,labels,false)
    let some live := TM2.step extProgram result | return (visits,labels,false)
    return (visits,labels,boundAndOrder && decide (result.l=some .done ∧ result.var=false ∧
      (∀ j : Stack ⊕ Bool,result.stk j=Sum.elim finalBank extras j) ∧ live.stk (.inr true)=.ket::extras true))
  let some q := (next (TM2.step program))^[visits] (some (cfg (.budget true .count) (bank d {}))) | return (visits,labels,false)
  return (visits,labels,boundAndOrder && decide (q.l=some .done ∧ q.var=false ∧ ∀ j : Stack,q.stk j=finalBank j))

#eval Fintype.card Stack
#eval trial (k:=1) (fun (_ _ : Fin 0) => false) 1 0
#eval trial (k:=4) (fun (_ _ : Fin 0) => false) 1 0
#eval trial (k:=1) (fun (u v : Fin 3) => decide (u<v)) 0 0
#eval trial (k:=4) (fun (u v : Fin 2) => decide (u<v)) 1 1 true
#eval trial (k:=2) (fun (u v : Fin 3) => decide (v<u)) 2 1
#eval trial (k:=3) (fun (u v : Fin 4) => decide (v<u)) 1 4
#eval (List.range 16).all fun mask => (List.range 2).all fun seed =>
  (trial (k:=2) (fun (u v : Fin 2) => mask.testBit (2*u.val+v.val)) 1 seed).2.2

end LocalCheckpoint_TournamentTM2BranchAssignmentAudit

namespace LocalCheckpoint_TournamentTM2SplitCandidate_audit

namespace SplitCandidateAudit

open Computability Turing TournamentTM2SplitCandidate
open TournamentTM2UnaryDouble (Symbol unary)
open TournamentRankingEncoding (encode)
open TournamentTM2UnaryRecordRead (record)

def rank : (n : ℕ) → ℕ → Equiv.Perm (Fin n)
  | 0, _ => Equiv.refl _
  | w+1, s => if s%2=0 then Equiv.refl _ else Equiv.swap 0 (Fin.last w)

def tab (n seed : ℕ) : TournamentIntervalMemo.Table :=
  (List.ofFn fun w : Fin (n+1) =>
    (⟨w.val,List.ofFn fun i : Fin (n+1-w.val) => rank w.val (i.val+seed)⟩ : Σ w, List (TournamentIntervalDP.Rank w))).reverse

abbrev Tapes := Stack ⊕ Unit
abbrev State := TM2.Cfg (fun _ : Tapes => Symbol) Label Bool
def lifted (s : Label) : TournamentTM2UnaryDouble.Command Tapes Label := TournamentTM2Embedding.liftStmt id (program s)

structure Stats where
  steps : ℕ := 0
  scores : ℕ := 0
  choices : ℕ := 0
  deriving Repr

def drive : ℕ → Stats → State → Option (Stats × State)
  | fuel, stats, q =>
    if q.l=some .done then some (stats,q) else
      match fuel with
      | 0 => none
      | n+1 => match TM2.step lifted q with
        | none => none
        | some q' =>
          let sc := stats.scores + if q'.l=some (.score .start) ∧ q.l≠some (.score .start) then 1 else 0
          let ch := stats.choices + if q'.l=some (.keep .compare) ∧ q.l≠some (.keep .compare) then 1 else 0
          drive n ⟨stats.steps+1,sc,ch⟩ q'

def costOf (width mask : ℕ) (r : List ℕ) : ℕ :=
  ((List.range width).map fun u => ((List.range width).filter fun v =>
    mask.testBit (u*width+v) && decide (r[v]?.getD 0 < r[u]?.getD 0)).length).sum

def test (n a m k mask seed initialSeed : ℕ) (coreOnly : Bool := false) :
    Bool × Stats × ℕ × ℕ × List ℕ := Id.run do
  let table := tab n seed
  let mat := TournamentInputLength.matrixWord fun (u v : Fin m) => mask.testBit (u.val*m+v.val)
  let tw := TournamentUnaryRecordStorage.tableWord table
  let left := encode ((TournamentIntervalMemo.lookup? a k table).getD (Equiv.refl _))
  let right := encode ((TournamentIntervalMemo.lookup? (a+k) (m-k) table).getD (Equiv.refl _))
  let proposed := left++right.map (k+·)
  let old := encode (rank m initialSeed)
  let oc := costOf m mask old
  let nc := costOf m mask proposed
  let chosen := if nc < oc then proposed else old
  let extra : Unit → List Symbol := fun _ => [.blank,.ket,.bit false,.comma]
  let ext : Fin 6 → List Symbol := ![mat,unary m,record old,unary oc,[],[]]
  let expectedExt : Fin 6 → List Symbol := ![mat,unary m,record chosen,unary (min oc nc),[],[]]
  let base := TournamentTM2MemoSplit.bank tw k a (m-k) (a+k) [] [] []
  let startBase := TournamentTM2MemoSplit.bank tw k a (m-k) (a+k) [] [] (if coreOnly then record proposed else [])
  let start := TournamentTM2Arithmetic.cfg (if coreOnly then Label.score .start else Label.split (.left .copy))
    (TournamentTM2Embedding.frame (TournamentTM2Embedding.frame startBase ext) extra)
  let expected := TournamentTM2Embedding.frame (TournamentTM2Embedding.frame base expectedExt) extra
  let bound := if coreOnly then scoreBudget m else budget m tw.length
  let some (st,q) := drive bound {scores:=if coreOnly then 1 else 0} start | return (false,{},oc,nc,[])
  let ports : List Tapes := ((List.finRange 15).map (fun i => .inl (.inl i))) ++
    ((List.finRange 6).map (fun i => .inl (.inr i))) ++ [.inr ()]
  return (decide (st.scores=1 ∧ st.choices=1 ∧ st.steps≤bound ∧ q.l=some .done ∧ q.var=false) &&
    ports.all (fun j => decide (q.stk j=expected j)),st,oc,nc,chosen)

#eval test 0 0 0 0 0 1 1
#eval test 2 0 2 1 2 0 1
#eval test 2 0 2 1 4 0 1
#eval test 2 0 2 1 0 0 1
#eval test 4 1 3 1 73 1 0
#eval test 4 4 0 0 0 1 0
#eval (List.range 16).all fun mask => (List.range 3).all fun k => (List.range 2).all fun seed =>
  (List.range 2).all fun old => (test 2 0 2 k mask seed old).1
#eval (List.range 4).all fun n => (List.range (n+1)).all fun m => (List.range (n-m+1)).all fun a =>
  (List.range (m+1)).all fun k => (test n a m k 19 1 0).1
#eval (List.range 16).all fun mask => (List.range 2).all fun old => (test 2 0 2 1 mask 0 old true).1
end SplitCandidateAudit

end LocalCheckpoint_TournamentTM2SplitCandidate_audit

namespace LocalCheckpoint_TournamentTM2IdentityCandidateAudit

open Turing Computability TournamentTM2IdentityCandidate
open TournamentTM2SplitCandidate (Stack bank load ready)
open TournamentIntervalDP (Rank Adjacency)
open TournamentBucketCost (cost)


def rank : (n : ℕ) → Bool → Rank n
  | 0, _ => Equiv.refl _
  | n+1, b => if b then Equiv.swap 0 (Fin.last n) else Equiv.refl _

def table (n : ℕ) : TournamentIntervalMemo.Table :=
  [⟨n,[rank n false,rank n true]⟩,⟨0,[Equiv.refl _,Equiv.refl _]⟩]

abbrev FullStack := Stack ⊕ Fin 2
abbrev Config := TM2.Cfg (fun _ : FullStack => Γ') Label Bool

def live : Label → TournamentTM2UnaryDouble.Command FullStack Label
  | .done => .push (.inr 0) (fun _ => .bra) .halt
  | l => TournamentTM2Embedding.liftStmt id (program l)

def run : ℕ → Config → ℕ × Option Config
  | 0, c => (0,some c)
  | fuel+1, c =>
    if c.l=some .done then (0,some c) else
      match TM2.step live c with
      | none => (1,none)
      | some c' => let rest := run fuel c'; (rest.1+1,rest.2)

def check (n mask : ℕ) (swapped : Bool) (a k : ℕ) : ℕ × List ℕ × Bool := Id.run do
  let A : Adjacency n := fun u v => decide (mask/2^(u.val*n+v.val)%2=1)
  let old := rank n swapped
  let identity := Equiv.refl (Fin n)
  let better := if cost A identity < cost A old then identity else old
  let d := load A (table n) a k
  let extra : Fin 2 → List Γ' := fun i => if i=0 then [.ket,.comma] else [.bit false,.blank]
  let initial := TournamentTM2Embedding.frame (bank d (ready A old)) extra
  let wanted := TournamentTM2Embedding.frame (bank d (ready A better)) extra
  let after := TournamentTM2Embedding.frame (bank d (ready A better))
    (fun i => if i=0 then [.bra,.ket,.comma] else [.bit false,.blank])
  let result := run (budget n) (TournamentTM2Arithmetic.cfg (.range .copyWidth) initial)
  let ranks := TournamentRankingEncoding.encode better
  let some c := result.2 | return (result.1,ranks,false)
  let stk : FullStack → List Γ' := c.stk
  let ok := decide (c.l=some .done) && (!c.var) && decide (∀ q : FullStack,stk q=wanted q)
  let some e := TM2.step live c | return (result.1,ranks,false)
  let endStk : FullStack → List Γ' := e.stk
  return (result.1,ranks,ok && decide (result.1≤budget n) && decide (e.l=none) && (!e.var) &&
    decide (∀ q : FullStack,endStk q=after q))

#eval check 0 0 false 5 0
#eval check 2 2 true 3 1
#eval check 2 4 true 3 1
#eval check 2 0 true 3 1
#eval check 3 38 true 1 2
#eval (List.range 4).all fun n => (List.range (min (2^(n*n)) 16)).all fun mask =>
  [false,true].all fun swapped => [0,5].all fun a => [0,n].all fun k => (check n mask swapped a k).2.2

end LocalCheckpoint_TournamentTM2IdentityCandidateAudit

#eval IO.println "CHECKPOINT BASELINE COMPLETE"

#eval IO.println "CHECKPOINT AUDIT BEGIN TournamentTM2LabelRankingAudit"

namespace NextAudit_TournamentTM2LabelRankingAudit

open Turing Computability TournamentTM2LabelRanking
open TournamentTM2UnaryDouble (Symbol Command jump)
open TournamentTM2BordaRankRecord (Stack Label program bank exactTime)
open TournamentTM2Arithmetic (cfg)
open TournamentTM2UnaryRecordRead (record)
open TournamentTimedTransfer (next)











private abbrev K := Stack 0 ⊕ Bool
private abbrev Q := Label ⊕ Unit
private def ports : Stack 0 ↪ K := Function.Embedding.inl
private def caller : Q → Command K Q
  | .inl (.pass .done) => jump (.inr ())
  | .inl pc => TournamentTM2StackInjection.statement ports Sum.inl (program 0 pc)
  | .inr () => .halt

private def frame (src : Stack 0 → List Symbol) : K → List Symbol
  | .inl i => src i
  | .inr false => [.ket,.comma,.bit false]
  | .inr true => [.bra,.bit true]

private def trial (ks : List ℕ) (k' : ℕ) : ℕ × List ℕ × Bool :=
  let n := ks.length
  let k := k'+1
  let label (v : Fin n) : Fin k := ⟨ks[v.val]!%k,Nat.mod_lt _ (by omega)⟩
  let out := (List.finRange n).map (fun v => (v,label v))
  let d := values out
  let ranks := TournamentRankingEncoding.encode (TournamentBucketRanking.ranking (TournamentOutputRanking.labelOf out))
  let ids := (List.finRange n).mergeSort (fun a b => decide (label a < label b ∨ (label a = label b ∧ a ≤ b)))
  let independent := (List.finRange n).map ids.idxOf
  let suffix : List Symbol := [.comma,.ket,.bit false]
  let base : Stack 0 → List Symbol := fun _ => [.bit true,.ket]
  let start := frame (bank d base 0 0 0 suffix)
  let stop := frame (bank d base 0 0 0 (record ranks++suffix))
  let steps := exactTime d
  match (next (TM2.step caller))^[steps] (some (cfg (.inl (.pass .start)) start)) with
  | none => (steps,ranks,false)
  | some c =>
    let first := decide (c.l=some (.inl (.pass .done))) && !c.var && decide (∀ i,c.stk i=stop i)
    let live := match TM2.step caller c with
      | none => false
      | some s => decide (s.l=some (.inr ())) && !s.var && decide (∀ i,s.stk i=stop i)
    (steps,ranks,first && live && decide (ranks=independent) && decide ((record d).length ≤ n*k) && decide (steps≤bound n k))

#eval [trial [] 3,trial [0] 0,trial [3,3,3,3] 3,trial [2,0,1] 2,trial [2,0,2,0] 2,trial [5,0] 8]
#eval let grid := (List.range 3).flatMap fun i => (List.range 5).flatMap fun n =>
        let k := i+1
        (List.range (k^n)).map fun m => (trial ((List.range n).map fun j => m/k^j%k) i).2.2
      (grid.length,grid.all id)

end NextAudit_TournamentTM2LabelRankingAudit

#eval IO.println "CHECKPOINT AUDIT END TournamentTM2LabelRankingAudit"

#eval IO.println "CHECKPOINT AUDIT BEGIN TournamentTM2DenseCandidateAudit"

namespace NextAudit_TournamentTM2DenseCandidateAudit

open Computability Turing TournamentTM2DenseCandidateMachine TournamentTM2DenseCandidate
open TournamentTM2UnaryDouble (Symbol Command jump)
open TournamentTM2Arithmetic (cfg)
open TournamentTM2RadixEnumeration (Schedule Choice pack draws)
open TournamentTM2RadixCounter (word value)
open TournamentTimedTransfer (next)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)














private def choice {n k : ℕ} (hk : 0<k) (t seed : ℕ) (vs : List (Fin n)) : Choice k t vs := fun i =>
  ⟨(seed+i.val) % (TournamentTM2RadixEnumeration.alphabet k vs).length,Nat.mod_lt _ (by
    cases vs with
    | nil => exact Fin.elim0 (show Fin 0 from i)
    | cons v vs => simpa only [TournamentTM2RadixEnumeration.alphabet,List.length_product,List.length_finRange,List.length_cons]
        using Nat.mul_pos (Nat.succ_pos vs.length) hk)⟩
private def schedule {n k : ℕ} (hk : 0<k) (t seed : ℕ) : (bs : List (List (Fin n))) → Schedule k t bs
  | [] => PUnit.unit
  | _::bs => ⟨choice hk t seed bs.flatten,schedule hk t (seed+1) bs⟩

private def returning : Stage → Command (Stack ⊕ Bool) Stage
  | .done => jump entry
  | q => TournamentTM2StackInjection.statement Function.Embedding.inl id (program q)

private def trial {n k : ℕ} [NeZero k] (adj : Fin n → Fin n → Bool) (t seed : ℕ)
    (a : Retained) (extended : Bool := false) : ℕ × ℕ × ℕ × Bool × Bool := Id.run do
  let bs := Blocks n k
  let s := schedule (Nat.pos_of_ne_zero (NeZero.ne k)) t seed bs
  let ds := pack k t bs s
  let d : TournamentTM2BranchMachine.Data n k := ⟨adj,t,word ds,[.ket,.blank],[.bit false,.comma]⟩
  let out := ((TournamentBranchEnumeration.enumerate (TournamentNaturalScoring.greedyNat (k:=k) adj t) t [] bs)[value ds]?).getD []
  let rank := TournamentBucketRanking.ranking (TournamentOutputRanking.labelOf out)
  let price := TournamentNaturalScoring.branchCost adj out
  let replaced := !a.seen || decide (price<a.price)
  let survivor := if replaced then remember rank price else a
  let time := steps d ds a
  let initial := bank d a {}
  let finalBank := bank d survivor {}
  let ok := decide (price=cost adj rank ∧ time≤bound n k t)
  if extended then
    let ext := fun b : Bool => if b then ([.ket,.bit true,.blank] : List Symbol) else [.bra,.comma]
    let start := Sum.elim initial ext
    let some q := (next (TM2.step returning))^[time] (some (cfg entry start)) | return (time,price,a.price,replaced,false)
    let some resume := TM2.step returning q | return (time,price,a.price,replaced,false)
    let second := steps d ds survivor
    let some endQ := (next (TM2.step returning))^[second] (some resume) | return (time,price,a.price,replaced,false)
    return (time,price,a.price,replaced,ok && decide (q.l=some .done ∧ q.var=false ∧ resume.l=some entry ∧
      endQ.l=some .done ∧ endQ.var=false ∧ ∀ j : Stack ⊕ Bool,q.stk j=Sum.elim finalBank ext j ∧ endQ.stk j=Sum.elim finalBank ext j))
  let some q := (next (TM2.step program))^[time] (some (cfg entry initial)) | return (time,price,a.price,replaced,false)
  return (time,price,a.price,replaced,ok && decide (q.l=some .done ∧ q.var=false ∧ ∀ j : Stack,q.stk j=finalBank j))

private def up (u v : Fin 3) := decide (u<v)
private def down (u v : Fin 3) := decide (v<u)
private def cycle3 (u v : Fin 3) := decide ((u.val+1)%3 = v.val)
private def back : Equiv.Perm (Fin 3) := Equiv.swap 0 2
private def cycleIncumbent : Equiv.Perm (Fin 3) := (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)

#eval Fintype.card Stack
#eval trial (k:=1) (fun (_ _ : Fin 0) => false) 1 0 {} true
#eval trial (k:=2) down 0 0 {(remember back (cost down back)) with seen:=false}
#eval trial (k:=2) up 0 0 (remember back (cost up back))
#eval trial (k:=2) down 0 0 (remember back (cost down back))
#eval trial (k:=2) cycle3 0 0 (remember cycleIncumbent (cost cycle3 cycleIncumbent)) true
#eval trial (k:=4) (fun (u v : Fin 2) => decide (v<u)) 2 9 {}
#eval (List.range 16).all fun mask => (List.range 2).all fun seed =>
  let adj := fun (u v : Fin 2) => mask.testBit (2*u.val+v.val)
  let p := Equiv.swap (0:Fin 2) 1
  [false,true].all fun seen =>
    (trial (k:=2) adj 1 seed {(remember p (cost adj p)) with seen:=seen}).2.2.2.2

end NextAudit_TournamentTM2DenseCandidateAudit

#eval IO.println "CHECKPOINT AUDIT END TournamentTM2DenseCandidateAudit"

#eval IO.println "CHECKPOINT AUDIT BEGIN TournamentTM2DenseSearchAudit"

namespace NextAudit_TournamentTM2DenseSearchAudit

namespace TournamentTM2DenseSearchAudit

open Turing Computability
open TournamentTM2UnaryDouble (Symbol Command token unary jump)
open TournamentTM2Arithmetic (cfg)
open TournamentTM2DenseSearchMachine (Stage bank program)
open TournamentTM2DenseCandidateMachine (Stack p rankWord incumbent retainedPrice marker entry)
open TournamentTM2BranchMachine (Data)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)
open TournamentTM2DenseSearch











private abbrev K := Stack ⊕ Bool
private abbrev Q := Stage ⊕ Unit
private abbrev Cfg := TM2.Cfg (fun _ : K => Symbol) Q Bool
private abbrev Trace := List Symbol × List Symbol × List Symbol × List Symbol
private def ports : Stack ↪ K := Function.Embedding.inl
private def caller : Q → Command K Q
  | .inl .done => jump (.inr ())
  | .inl pc => TournamentTM2StackInjection.statement ports Sum.inl (program pc)
  | .inr () => .halt

private def frame (b : Stack → List Symbol) : K → List Symbol
  | .inl i => b i
  | .inr false => [.bit true,.ket,.bra]
  | .inr true => [.comma,.bit false]

-- Stop at the actual return label and sample the four physical registers at
-- every candidate entry, including the unique entry when the digit word is empty.
private def measure : ℕ → ℕ → Cfg → List Trace → Option (ℕ × Cfg × List Trace)
  | 0,_,_,_ => none
  | f+1,i,c,xs =>
    if c.l=some (.inl .done) then some (i,c,xs.reverse) else
      match TM2.step caller c with
      | none => none
      | some z =>
        let ys := if z.l=some (.inl (.body entry)) ∧ c.l≠z.l then
          (z.stk (.inl (p .counter)),z.stk (.inl incumbent),z.stk (.inl retainedPrice),z.stk (.inl marker))::xs else xs
        measure f (i+1) z ys

private def trial {n k : ℕ} [NeZero k] (adj : Fin n → Fin n → Bool) (t : ℕ) :
    ℕ × ℕ × List ℕ × ℕ × Bool := Id.run do
  let d : Data n k := ⟨adj,t,[],[.bit false,.bra],[.ket,.comma]⟩
  let orig := TournamentNaturalAdditiveAlgorithm.withParameters adj k t (Nat.pos_of_ne_zero (NeZero.ne k))
  let xs := candidates d
  let q := cost adj orig
  let ranks := TournamentRankingEncoding.encode orig
  let cap := budget n k t
  let some (steps,c,trace) := measure (cap+1) 0 (cfg (.inl (.init .start)) (frame (bank d {} []))) [] |
    return (0,0,ranks,q,false)
  let expected := frame (bank d ⟨rankWord orig,q,false⟩ [])
  let expectedTrace := (List.range xs.length).map fun i =>
    let code := TournamentTM2RadixCounter.word (TournamentTM2RadixCounter.advance^[i] (digits d))
    match (xs.take i).argmin (TournamentNaturalScoring.branchCost adj) with
    | none => (code,[],[],[])
    | some out =>
      let r := TournamentTM2DenseCandidate.rankOf out
      (code,rankWord r,unary (cost adj r),[token])
  let some live := TM2.step caller c | return (steps,trace.length,ranks,q,false)
  return (steps,trace.length,ranks,q,decide (c.l=some (.inl .done) ∧ c.var=false ∧ ∀ j,c.stk j=expected j) &&
    decide (live.l=some (.inr ()) ∧ live.var=false ∧ ∀ j,live.stk j=expected j) &&
    decide (steps≤cap ∧ trace=expectedTrace))

#eval Fintype.card K
#eval trial (k:=1) (fun (_ _ : Fin 0) => false) 0
#eval trial (k:=4) (fun (_ _ : Fin 0) => false) 2
#eval trial (k:=2) (fun (u v : Fin 2) => decide (v<u)) 0
#eval trial (k:=2) (fun (u v : Fin 2) => decide (v<u)) 1
#eval trial (k:=3) (fun (u v : Fin 2) => decide (u<v)) 1
#eval trial (k:=5) (fun (u v : Fin 2) => decide (v<u)) 1
#eval trial (k:=2) (fun (u v : Fin 3) => decide (u<v)) 1
#eval trial (k:=2) (fun (u v : Fin 3) => decide (v<u)) 1
#eval (List.range 16).all fun mask =>
  (trial (k:=2) (fun (u v : Fin 2) => mask.testBit (2*u.val+v.val)) 1).2.2.2.2

private def costsFor (mask : ℕ) : List ℕ :=
  let adj := fun (u v : Fin 3) => mask.testBit (3*u.val+v.val)
  let d : Data 3 3 := ⟨adj,1,[],[],[]⟩
  (candidates d).map (TournamentNaturalScoring.branchCost adj)

#eval let hit := (List.range 512).find? fun mask =>
        let prices := costsFor mask
        prices.any fun q => q<prices.headD 0
      hit.map fun mask => (mask,costsFor mask,trial (k:=3) (fun (u v : Fin 3) => mask.testBit (3*u.val+v.val)) 1)

end TournamentTM2DenseSearchAudit

end NextAudit_TournamentTM2DenseSearchAudit

#eval IO.println "CHECKPOINT AUDIT END TournamentTM2DenseSearchAudit"

#eval IO.println "CHECKPOINT AUDIT BEGIN TournamentTM2CellTail.audit"

namespace NextAudit_TournamentTM2CellTail_audit

namespace CellTailAudit
open Turing Computability TournamentTM2CellTail
open TournamentTM2UnaryDouble (Symbol unary)
open TournamentRankingEncoding (encode)
open TournamentTM2UnaryRecordRead (record)
open TournamentTM2SplitCandidate (Stack)

abbrev Tapes := Stack ⊕ Unit
abbrev State := TM2.Cfg (fun _ : Tapes => Symbol) Label Bool
abbrev Key := ℕ × ℕ × ℕ × ℕ

def live : Label → TournamentTM2UnaryDouble.Command Tapes Label
  | .done => .push (.inr ()) (fun _ => .bra) .halt
  | s => TournamentTM2Embedding.liftStmt id (program s)

structure Trace where
  steps : ℕ := 0
  identities : ℕ := 0
  revKeys : List Key := []
  deriving Repr
def drive : ℕ → Trace → State → Option (Trace × State)
  | fuel,t,q =>
    if q.l=some .done then some (t,q) else
      match fuel with
      | 0 => none
      | f+1 => match TM2.step live q with
        | none => none
        | some p =>
          let entered := p.l≠q.l
          let ids := t.identities + if entered ∧ p.l=some (.identity (.range .copyWidth)) then 1 else 0
          let seen := if entered ∧ p.l=some (.split (.split (.left .copy))) then
              ((p.stk (.inl (.inl 3))).length,(p.stk (.inl (.inl 4))).length,
               (p.stk (.inl (.inl 10))).length,(p.stk (.inl (.inl 11))).length)::t.revKeys
            else t.revKeys
          drive f ⟨t.steps+1,ids,seen⟩ p

def rank : (n : ℕ) → ℕ → Equiv.Perm (Fin n)
  | 0,_ => Equiv.refl _
  | n+1,s => if s%2=0 then Equiv.refl _ else Equiv.swap 0 (Fin.last n)
def table (n seed : ℕ) : TournamentIntervalMemo.Table :=
  (List.ofFn fun w : Fin (n+1) =>
    (⟨w.val,List.ofFn fun i : Fin (n+1-w.val) => rank w.val (i.val+seed)⟩ :
      Σ w, List (TournamentIntervalDP.Rank w))).reverse

def price (w mask : ℕ) (r : List ℕ) : ℕ :=
  ((List.range w).map fun u => ((List.range w).filter fun v =>
    mask.testBit (u*w+v) && decide (r[v]?.getD 0 < r[u]?.getD 0)).length).sum

def test (n a m mask seed initialSeed : ℕ) : Bool × Trace × List ℕ := Id.run do
  let rows := table n seed
  let tw := TournamentUnaryRecordStorage.tableWord rows
  let mat := TournamentInputLength.matrixWord fun (u v : Fin m) => mask.testBit (u.val*m+v.val)
  let old := encode (rank m initialSeed)
  let ks := (List.range m).filter (·>0)
  let expectedKeys := ks.map fun k => (k,a,m-k,a+k)
  let splits := ks.map fun k => encode (rank k (a+seed)) ++
    (encode (rank (m-k) (a+k+seed))).map (k+·)
  let choices := if m=0 then [] else List.range m :: splits
  let best := choices.foldl (fun inc new => if price m mask new < price m mask inc then new else inc) old
  let initData := (⟨tw,mat,m,a,record old,price m mask old⟩ : Contents)
  let finalData := {initData with kept:=record best,price:=price m mask best}
  let ext : Unit → List Symbol := fun _ => [.ket,.blank,.comma]
  let initial := TournamentTM2Embedding.frame (keys initData 0 0 0) ext
  let finalB := TournamentTM2Embedding.frame (keys finalData 0 0 0) ext
  let halted := TournamentTM2Embedding.frame (keys finalData 0 0 0) (fun _ : Unit => .bra::ext ())
  let slots : List Tapes := (List.finRange 15).map (fun i => .inl (.inl i)) ++
    (List.finRange 6).map (fun i => .inl (.inr i)) ++ [.inr ()]
  let tim := budget m a tw.length
  let some (t,q) := drive tim {} (TournamentTM2Arithmetic.cfg .start initial) | return (false,{},[])
  let some z := TM2.step live q | return (false,t,[])
  let ok := (t.revKeys.reverse == expectedKeys) && (t.identities == (if m=0 then 0 else 1)) &&
    (t.steps ≤ tim) && (m ≠ 0 || t.steps == 1) && (q.l == some .done) && (!q.var) &&
    slots.all (fun i => decide (q.stk i=finalB i)) && z.l.isNone && (!z.var) && slots.all (fun i => decide (z.stk i=halted i))
  return (ok,t,best)

#eval test 0 0 0 0 0 0
#eval test 3 3 0 511 1 1
#eval test 3 2 1 5 0 1
#eval test 3 0 3 0 1 1
#eval test 3 0 3 4 1 1
#eval test 3 0 3 12 1 1
#eval test 4 0 4 12345 1 1
#eval test 5 1 4 1123 0 1
#eval (List.range 4).all fun n => (List.range (n+1)).all fun m => (List.range (n-m+1)).all fun a =>
  (List.range 2).all fun seed => (List.range 2).all fun old => (test n a m 39 seed old).1
#eval (List.range 16).all fun mask => (List.range 2).all fun seed => (List.range 2).all fun old =>
  (test 2 0 2 mask seed old).1
#eval (List.range 16).all fun mask => (List.range 2).all fun seed =>
  (test 4 1 3 (mask*17+2) seed 1).1




end CellTailAudit

end NextAudit_TournamentTM2CellTail_audit

#eval IO.println "CHECKPOINT AUDIT END TournamentTM2CellTail.audit"

#eval IO.println "CHECKPOINT AUDIT BEGIN TournamentTM2MemoRowAudit"

namespace NextAudit_TournamentTM2MemoRowAudit

open Turing Computability TournamentTM2MemoRow
open TournamentTM2UnaryDouble (Symbol Command)
open TournamentTM2UnaryRecordRead (record)
open TournamentUnaryRecordStorage (cellWord)








abbrev Q := TournamentTM2RangeRecord.Label
abbrev Banks := Stack (Fin 2)
abbrev PC := Label Q
abbrev Config := TM2.Cfg (fun _ : Banks => Symbol) PC Bool

def ports : TournamentTM2RangeRecord.Stack 0 ↪ Banks :=
  ⟨fun q => match q with
    | .inl .width => .inl .width | .inl .counter => .inl .price
    | .inl .tmp => .inl .tmp | .inl .output => .inl .rank
    | .inr q => Fin.elim0 q, by decide⟩

def body : Q → Command Banks Q := fun q =>
  TournamentTM2StackInjection.statement ports id (TournamentTM2RangeRecord.code 0 id q)

def program : PC → Command Banks PC
  | .done => .push (.inr 0) (fun _ => .bra) .halt
  | q => code (Fin 2) body .copyWidth .done id q

def run (old : List Symbol) : ℕ → Config → Bool → Option PC → ℕ × Option Config × List ℕ × Bool
  | 0,c,commit,_ => (0,some c,[],commit || decide (c.stk (.inl .table)=old))
  | fuel+1,c,commit,previous =>
    let committing := commit || decide (c.l=some .copyRow)
    let preserved := committing || decide (c.stk (.inl .table)=old)
    if c.l=some .done then (0,some c,[],preserved) else
      match TM2.step program c with
      | none => (1,none,[],false)
      | some c' =>
        let z := run old fuel c' committing c.l
        (z.1+1,z.2.1,
          (if c.l=some (.cell .copyWidth) ∧ previous=some .test then [c.stk (.inl .start) |>.length] else [])++z.2.2.1,
          preserved && z.2.2.2)

def check (n m total : ℕ) (old : List Symbol) : ℕ × List ℕ × Bool := Id.run do
  let extra : Fin 2 → List Symbol := fun i => if i=0 then [.ket] else [.bit false,.comma]
  let cap := rowBudget n total (TournamentTM2RangeRecord.elapsed m)
  let initial := bank m total [] 0 [] old [] extra
  let newRow := (List.range total).flatMap fun a => cellWord a (Equiv.refl (Fin m))
  let expected := bank m 0 [] 0 [] (newRow++old) [] extra
  let after := bank m 0 [] 0 [] (newRow++old) []
    (fun i : Fin 2 => if i=0 then [.bra,.ket] else [.bit false,.comma])
  let z := run old cap (TournamentTM2Arithmetic.cfg .test initial) false none
  let some c := z.2.1 | return (z.1,z.2.2.1,false)
  let stk : Banks → List Symbol := c.stk
  let good := decide (c.l=some .done) && (!c.var) && decide (∀ q : Banks,stk q=expected q)
  let some d := TM2.step program c | return (z.1,z.2.2.1,false)
  let dstk : Banks → List Symbol := d.stk
  return (z.1,z.2.2.1,good && z.2.2.2 && decide (z.2.2.1=(List.range total).reverse) &&
    decide (z.1≤cap) && decide (d.l=none) && (!d.var) && decide (∀ q : Banks,dstk q=after q))

#eval check 0 0 1 [.ket]
#eval check 4 0 5 [.bra,.ket]
#eval check 4 4 1 []
#eval check 4 2 3 [.comma,.bit false]
#eval check 3 1 0 [.blank]
#eval (List.range 5).all fun n => (List.range (n+1)).all fun m =>
  (List.range (n+2)).all fun total => [[],[.ket],[.comma,.bit false]].all fun old => (check n m total old).2.2

end NextAudit_TournamentTM2MemoRowAudit

#eval IO.println "CHECKPOINT AUDIT END TournamentTM2MemoRowAudit"

#eval IO.println "CHECKPOINT AUDIT BEGIN TournamentTM2CombinedCell.audit"

namespace NextAudit_TournamentTM2CombinedCell_audit

namespace CombinedCellAudit
open Computability Turing TournamentTM2CombinedCell
open TournamentTM2UnaryDouble (Symbol unary)
open TournamentTM2UnaryRecordRead (record)
open TournamentRankingEncoding (encode)
open TournamentIntervalDP (Adjacency slice solve)

abbrev Tapes := Stack ⊕ Unit
abbrev State := TM2.Cfg (fun _ : Tapes => Symbol) Label Bool

def live : Label → TournamentTM2UnaryDouble.Command Tapes Label
  | .done => .push (.inr ()) (fun _ => .bra) .halt
  | l => TournamentTM2Embedding.liftStmt id (program l)

structure Trace where
  steps : ℕ := 0
  dense : ℕ := 0
  tail : ℕ := 0
  cleanup : ℕ := 0
  candidates : ℕ := 0
  splits : ℕ := 0
  checked : Bool := true
  deriving Repr

def drive (localWord : List Symbol) : ℕ → Trace → State → Option (Trace × State)
  | fuel,t,q =>
    if q.l=some .done then some (t,q) else match fuel with
    | 0 => none
    | f+1 => match TM2.step live q with
      | none => none
      | some p =>
        let hit := fun (pc : Label) => decide (p.l=some pc ∧ q.l≠some pc)
        let enterDense := hit (.dense (.init .start))
        let enterTail := hit (.tail .start)
        let enterClean := hit .clearMatrix
        let candidate := hit (.dense (.body TournamentTM2DenseCandidateMachine.entry))
        let spl := hit (.tail (.split (.split (.left .copy))))
        let good := t.checked && (!(enterDense || enterTail || enterClean) ||
          decide (p.stk (.inl (.inr .localGraph))=localWord))
        drive localWord f ⟨t.steps+1,t.dense+enterDense.toNat,t.tail+enterTail.toNat,t.cleanup+enterClean.toNat,
          t.candidates+candidate.toNat,t.splits+spl.toNat,good⟩ p

def test (n a m k t mask : ℕ) : Bool × Trace × List ℕ × ℕ :=
  if hk : 0 < k then
    if ha : a+m≤n then Id.run do
      let A : Adjacency n := fun i j => mask.testBit (i.val*n+j.val)
      let f := oracle A k t hk
      let table := TournamentIntervalMemo.build A f m (by omega)
      let row : List Symbol := [.bra,.bit false,.comma,.ket]
      let ctx := context (k:=k) (m:=m) A a t table row
      let ranks := encode (solve A f a m ha)
      let localWord : List Symbol := (List.range m).flatMap fun u => (List.range m).map fun v =>
        .bit (mask.testBit ((a+u)*n+(a+v)))
      let price := ((List.range m).map fun u => ((List.range m).filter fun v =>
        mask.testBit ((a+u)*n+(a+v)) && decide (ranks[v]?.getD 0 < ranks[u]?.getD 0)).length).sum
      let sentinel : Unit → List Symbol := fun _ => [.ket,.blank]
      let wanted := TournamentTM2Embedding.frame (bank ctx [] (record ranks) price) sentinel
      let halted := TournamentTM2Embedding.frame (bank ctx [] (record ranks) price) (fun _ : Unit => .bra::sentinel ())
      let start := TournamentTM2Arithmetic.cfg (Label.matrix (.copy false))
        (TournamentTM2Embedding.frame (bank ctx [] [] 0) sentinel)
      let time := budget n m a k t (TournamentUnaryRecordStorage.tableWord table).length
      let some (e,q) := drive localWord (min time 150000) {} start | return (false,{},[],0)
      let some z := TM2.step live q | return (false,e,[],0)
      let qbank : Tapes → List Symbol := q.stk
      let zbank : Tapes → List Symbol := z.stk
      let ok := e.checked && e.dense==1 && e.tail==1 && e.cleanup==1 && e.candidates>0 &&
        e.splits==m-1 && e.steps≤time && (!q.var) && q.l==some .done && (!z.var) && z.l.isNone &&
        decide (∀ i : Tapes, qbank i=wanted i) && decide (∀ i : Tapes, zbank i=halted i)
      return (ok,e,ranks,price)
    else (false,{},[],0)
  else (false,{},[],0)

#eval Fintype.card Stack
#eval test 0 0 0 1 0 0
#eval test 2 2 0 2 1 9
#eval test 2 1 1 1 0 11
#eval test 2 0 2 2 1 4
#eval test 2 0 2 2 1 6
#eval test 3 1 2 2 1 304
#eval test 3 0 3 2 1 12
#eval test 3 0 3 1 0 511
#eval (List.range 3).all fun n => (List.range (n+1)).all fun m => (List.range (n-m+1)).all fun a =>
  (test n a m 1 0 11).1
#eval (List.range 16).all fun mask => (test 2 0 2 2 1 mask).1





end CombinedCellAudit

end NextAudit_TournamentTM2CombinedCell_audit

#eval IO.println "CHECKPOINT AUDIT END TournamentTM2CombinedCell.audit"

#eval IO.println "CHECKPOINT AUDIT BEGIN TournamentTM2TableBuildAudit"

namespace NextAudit_TournamentTM2TableBuildAudit

open Computability Turing TournamentTM2TableBuild
open TournamentTM2UnaryDouble (Symbol Command jump)
open TournamentTM2Arithmetic (cfg)
open TournamentIntervalDP (Adjacency)
open TournamentUnaryRecordStorage (tableWord)
















private def meter {K : Type} [DecidableEq K] (p : Label → Command K Label) (maxTicks : ℕ)
    (s : TournamentTM2BoolScan.Config K Label) : Option (ℕ × TournamentTM2BoolScan.Config K Label) :=
  go maxTicks 0 s
where go : ℕ → ℕ → TournamentTM2BoolScan.Config K Label → Option (ℕ × TournamentTM2BoolScan.Config K Label)
  | 0,ticks,q => if q.l=some .done then some (ticks,q) else none
  | fuel+1,ticks,q => if q.l=some .done then some (ticks,q) else
    match TM2.step p q with
    | none => none
    | some next => go fuel (ticks+1) next

private def linked : Label → Command (Stack ⊕ Bool) Label
  | .done => .push (.inr true) (fun _ => .ket) (jump .copyN)
  | q => TournamentTM2StackInjection.statement Function.Embedding.inl id (program q)

private def check {n k : ℕ} [NeZero k] (A : Adjacency n) (t : ℕ) (outer := false) :
    ℕ × ℕ × ℕ × Bool := Id.run do
  let tab := table (k:=k) A t
  let w := tableWord tab
  let count := TournamentIntervalMemo.entries tab
  let start := bank A k t []
  let expected := bank A k t w
  let valid := decide (count=(n+2).choose 2 ∧ tab.map Sigma.fst=(List.range (n+1)).reverse)
  if outer then
    let saved : Bool → List Symbol := fun b => if b then [.comma,.bit true] else [.bra,.blank]
    let some (ticks,q) := meter linked 500000 (cfg .copyN (Sum.elim start saved)) | return (0,count,w.length,false)
    let some after := TM2.step linked q | return (ticks,count,w.length,false)
    return (ticks,count,w.length,valid && decide (ticks≤budget n k t ∧ q.var=false ∧ q.l=some .done ∧
      (∀ j : Stack ⊕ Bool,q.stk j=Sum.elim expected saved j) ∧ after.l=some .copyN ∧
        after.stk (.inr true)=.ket::saved true))
  let some (ticks,q) := meter program 500000 (cfg .copyN start) | return (0,count,w.length,false)
  return (ticks,count,w.length,valid && decide (ticks≤budget n k t ∧ q.l=some .done ∧ q.var=false ∧ ∀ j : Stack,q.stk j=expected j))

private def report {n k : ℕ} [NeZero k] (A : Adjacency n) (t : ℕ) (outer := false) : IO Unit := do
  let result := check (k:=k) A t outer
  IO.println s!"n={n} k={k} t={t} caller={outer} (actual steps, entries, table symbols, all banks) = {result}"
  unless result.2.2.2 do throw (IO.userError "full table execution mismatch")

#eval Fintype.card Stack
#eval report (k:=1) (fun (_ _ : Fin 0) => false) 1 true
#eval report (k:=1) (fun (_ _ : Fin 1) => false) 1
#eval report (k:=2) (fun (u v : Fin 2) => decide (v<u)) 1 true
#eval report (k:=1) (fun (u v : Fin 3) => decide ((u.val+1)%3=v.val)) 1

end NextAudit_TournamentTM2TableBuildAudit

#eval IO.println "CHECKPOINT AUDIT END TournamentTM2TableBuildAudit"

#eval IO.println "CHECKPOINT AUDIT BEGIN TournamentTM2FinalMemoOutputAudit"

namespace NextAudit_TournamentTM2FinalMemoOutputAudit

namespace TournamentTM2FinalMemoOutputAudit

open Turing Computability TournamentTM2FinalMemoOutput
open TournamentTM2UnaryDouble (Symbol Command jump)
open TournamentTM2Arithmetic (cfg)
open TournamentTM2UnaryRecordRead (record)
open TournamentIntervalDP (Rank)
open TournamentIntervalMemo (Table)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (encodeNatural)








private abbrev K := Slot ⊕ Bool
private abbrev Q := Stage ⊕ Unit
private abbrev Cfg := TM2.Cfg (fun _ : K => Symbol) Q Bool
private def ports : Slot ↪ K := Function.Embedding.inl
private def caller : Q → Command K Q
  | .inl .done => jump (.inr ())
  | .inl q => TournamentTM2StackInjection.statement ports Sum.inl (program q)
  | .inr () => .halt

private def frame (b : Slot → List Symbol) : K → List Symbol
  | .inl j => b j
  | .inr false => [.ket,.bit true,.comma]
  | .inr true => [.bra,.bit false,.blank]

private def meter : ℕ → ℕ → Cfg → Option (ℕ × Cfg)
  | 0,_,_ => none
  | fuel+1,i,c =>
    if c.l=some (.inl doneLabel) then some (i,c) else
      match TM2.step caller c with
      | none => none
      | some z => meter fuel (i+1) z

private def trial {n : ℕ} (t : Table) (π σ : Rank n) : ℕ × List ℕ × Bool := Id.run do
  let ans := List.ofFn (fun v : Fin n => (σ (π v)).val)
  let bytes := ans.flatMap encodeNatural
  let start := input t π
  let cap := budget n (TournamentUnaryRecordStorage.tableWord t).length
  let some (steps,c) := meter (cap+1) 0 (cfg (.inl entry) (frame start)) | return (0,ans,false)
  let want : Slot → List Symbol := fun i => if i=Slot.binary then bytes else []
  let some live := TM2.step caller c | return (steps,ans,false)
  let halt := (TournamentTimedTransfer.next machine.step)^[steps+1] (some (cfg entry start))
  let check := match halt with
    | none => false
    | some z =>
      let pc : Option Stage := z.l
      let reg : Bool := z.var
      let resultBank : Slot → List Symbol := z.stk
      let canonical : Slot → List Symbol := (haltList machine bytes).stk
      decide (pc=none ∧ reg=false ∧ ∀ j : Slot,resultBank j=canonical j)
  return (steps,ans,decide (steps≤cap ∧ c.l=some (.inl doneLabel) ∧ !c.var ∧ ∀ j,c.stk j=frame want j) &&
    decide (live.l=some (.inr ()) ∧ !live.var ∧ ∀ j,live.stk j=frame want j) && check)

private def exampleTable {n : ℕ} (σ : Rank n) : Table :=
  [⟨n+1,[Equiv.refl _]⟩,⟨n,[σ]⟩,⟨n,[Equiv.refl _]⟩]

#eval Fintype.card Slot
#eval trial (exampleTable (Equiv.refl (Fin 0))) (Equiv.refl (Fin 0)) (Equiv.refl _)
#eval let π := Equiv.swap (0 : Fin 3) 1
      let σ := Equiv.swap (1 : Fin 3) 2
      (trial (exampleTable σ) π σ,trial (exampleTable π) σ π)
#eval let grid := (List.range 5).flatMap fun n => (List.finRange (n+1)).flatMap fun a =>
        (List.finRange (n+1)).map fun b =>
          let π := Equiv.swap (0 : Fin (n+1)) a
          let σ := Equiv.swap (Fin.last n) b
          (trial (exampleTable σ) π σ).2.2
      (grid.length,grid.all id)
#eval let adj := fun u v : Fin 4 => decide (u<v)
      let oracle : TournamentIntervalMemo.Oracle 4 := fun _ _ _ => Equiv.refl _
      let full := TournamentIntervalMemo.build adj oracle 5 le_rfl
      trial full (Equiv.swap (0 : Fin 4) 3) (TournamentIntervalMemo.root adj oracle)

end TournamentTM2FinalMemoOutputAudit

end NextAudit_TournamentTM2FinalMemoOutputAudit

#eval IO.println "CHECKPOINT AUDIT END TournamentTM2FinalMemoOutputAudit"

#eval IO.println "CHECKPOINT AUDIT BEGIN TournamentTM2ParsedPreludeSupport.audit"

namespace NextAudit_TournamentTM2ParsedPreludeSupport_audit

open TournamentTM2ParsedPreludeSupport
open TournamentTM2ParsedRelabeledMatrix (Stack result)
open TournamentTM2ParsedLocalSearch (degreeStack)
open TournamentTM2UnaryDouble (Symbol)
open TournamentInputLength (matrixWord)

def allPorts : List Stack :=
  let h := TournamentTM2ParsedLocalSearch.header
  [h none,h (some none)] ++ (List.finRange 4).map (fun i => h (some (some i))) ++
    (List.finRange 6).map TournamentTM2ParsedLocalSearch.acc ++ (List.finRange 9).map TournamentTM2ParsedLocalSearch.borda ++
    (List.finRange 4).map Sum.inr

def verifySupport (a b n mask : ℕ) : Bool × ℕ × ℕ := Id.run do
  let adj (i j : Fin n) := mask.testBit (i.val*n+j.val)
  let c := result a b adj
  let deg := ((List.range n).map fun j => (List.range n).countP fun i => mask.testBit (i*n+j)).sum+n
  let actual := size c.stk
  let ok := (allPorts.all fun p => selected.any (fun j => decide (j=p)) || (c.stk p).isEmpty) &&
    (c.stk degreeStack).length==deg && actual≤4*n^2+2*n+parameterSize a b
  return (ok,actual,(c.stk degreeStack).length)

#eval selected.length
#eval allPorts.length
#eval decide selected.Nodup
#eval verifySupport 0 0 0 0
#eval verifySupport 0 0 1 1
#eval verifySupport 2 0 3 511
#eval (List.range 16).all fun mask => (verifySupport 1 0 2 mask).1
#eval (List.range 4).all fun n => (List.range 12).all fun mask => (verifySupport 0 0 n mask).1

end NextAudit_TournamentTM2ParsedPreludeSupport_audit

#eval IO.println "CHECKPOINT AUDIT END TournamentTM2ParsedPreludeSupport.audit"

#eval IO.println "CHECKPOINT AUDIT BEGIN TournamentTM2MasterTransfers.audit"

namespace NextAudit_TournamentTM2MasterTransfers_audit

namespace MasterTransferAudit
open Computability Turing
open TournamentTM2MasterMachine (Stack Transfer Label machine bank)
open TournamentTM2MasterTransfers (buckets scale)
open TournamentTM2UnaryDouble (Symbol)
open TournamentTM2Arithmetic (cfg)
open TournamentTM2UnaryRecordRead (record)

local instance : DecidableEq Stack := machine.kDecidableEq
local instance : Fintype Stack := machine.kFin

abbrev State := machine.Cfg
def drive (stop : Label) : ℕ → State → List Transfer → ℕ → Option (State × List Transfer × ℕ)
  | fuel,q,rev,steps =>
    if q.l=some stop then some (q,rev.reverse,steps) else match fuel with
    | 0 => none
    | f+1 => match machine.step q with
      | none => none
      | some z =>
        let r := match z.l with
          | some (.transfer t false) => if z.l≠q.l then t::rev else rev
          | _ => rev
        drive stop f z r (steps+1)

def eql (c : State) (stop : Label) (expected : Stack → List Symbol) : Bool :=
  let stk : Stack → List Symbol := c.stk
  c.l==some stop && (!c.var) && decide (∀ i : Stack,stk i=expected i)

def test (a n mask : ℕ) (tab : List Symbol) : Bool × ℕ × ℕ := Id.run do
  let b := 0
  let adj (i j : Fin n) := mask.testBit (i.val*n+j.val)
  let P := (TournamentTM2ParsedRelabeledMatrix.result a b adj).stk
  let A := TournamentTM2FinalMemoOutput.relabeled ⟨n,adj⟩
  let k := buckets a b
  let t := scale a b
  let T := TournamentTM2TableBuild.bank A k t
  let pi := record (TournamentLocal.localAnswer ⟨n,adj⟩)
  let zT := fun _ : TournamentTM2MasterMachine.TabStack => ([] : List Symbol)
  let zO := fun _ : TournamentTM2MasterMachine.OutStack => ([] : List Symbol)
  let t₁ := 2*n^2+2*n+2*k+2*t+8
  let t₂ := 2*tab.length+2*pi.length+2*n+6
  let stop₁ := Label.table .copyN
  let stop₂ := Label.output TournamentTM2FinalMemoOutput.entry
  let some (c,l,s) := drive stop₁ t₁ (cfg (.transfer .size false) (bank P zT zO [])) [.size] 0 | return (false,0,0)
  let some (e,j,u) := drive stop₂ t₂ (cfg (.transfer .table false) (bank P (T tab) zO [])) [.table] 0 | return (false,s,0)
  let ok := (s==t₁ && u==t₂) && decide (l=[.size,.graph,.buckets,.scale]) && decide (j=[.table,.initialRank,.finalSize]) &&
    eql c stop₁ (bank P (T []) zO []) && eql e stop₂ (bank P (T tab) (TournamentTM2FinalMemoOutput.inputBank n tab pi) [])
  return (ok,s,u)

#eval Fintype.card Stack
#eval test 0 0 0 []
#eval test 2 1 1 [.bra,.ket,.comma,.blank,.bit false,.bit true]
#eval test 1 3 140 [.bit true,.comma]
#eval (List.range 16).all fun mask => [1,2].all fun a =>
  (test a 2 mask [.comma,.bit true,.comma,.bit false]).1
#eval (List.range 4).all fun n => [0,1].all fun a => (test a n 45 []).1


end MasterTransferAudit

end NextAudit_TournamentTM2MasterTransfers_audit

#eval IO.println "CHECKPOINT AUDIT END TournamentTM2MasterTransfers.audit"

#eval IO.println "CHECKPOINT AUDIT BEGIN TournamentTM2MasterCleanupAudit"

namespace NextAudit_TournamentTM2MasterCleanupAudit

set_option synthInstance.maxSize 4096

open Computability Turing TournamentTM2MasterMachine TournamentTM2MasterCleanup
open TournamentTM2UnaryDouble (Symbol)
open TournamentTM2Arithmetic (cfg)
open TournamentTimedTransfer (next)










private def check (a n k t mask second : ℕ) (tab bytes : List Symbol) : IO Unit := do
  let adj := fun (u v : Fin n) => mask.testBit (u.val*n+v.val)
  let A := fun (u v : Fin n) => second.testBit (u.val*n+v.val)
  let count := ticks a 0 adj k t tab
  let start := cfg (.clean (.pre 0)) (state a 0 adj A k t tab bytes)
  let some q := (next machine.step)^[count-1] (some start) | throw (IO.userError "halted before final instruction")
  let some endQ := machine.step q | throw (IO.userError "missing halt transition")
  let clean := decide (q.l=some .halt ∧ endQ.l=none ∧ endQ.var=false ∧
    ∀ j : Stack,endQ.stk j=(haltList machine bytes).stk j)
  let exactTime := decide (count=TournamentTM2Cleanup.elapsed cleanup start.stk+1 ∧ count≤bound n a 0 k t tab.length)
  IO.println s!"n={n} a={a} b=0 k={k} t={t} tableSymbols={tab.length} outputSymbols={bytes.length} ticks={count} clean={clean} exactTime={exactTime}"
  unless clean && exactTime do throw (IO.userError "global cleanup audit failed")

#eval Fintype.card Stack
#eval check 0 0 0 0 0 0 [] []
#eval check 1 1 1 2 1 0 [.bra,.bit false,.blank] [.comma]
#eval check 2 3 3 4 511 29 [.ket,.bit true,.comma,.blank] [.bit false,.bit true,.comma]

end NextAudit_TournamentTM2MasterCleanupAudit

#eval IO.println "CHECKPOINT AUDIT END TournamentTM2MasterCleanupAudit"

#eval IO.println "CHECKPOINT AUDIT BEGIN TournamentTM2MasterEndToEndAudit"

namespace NextAudit_TournamentTM2MasterEndToEndAudit

set_option synthInstance.maxSize 4096

namespace TournamentTM2MasterEndToEndAudit

open Computability Turing TournamentTM2MasterMachine
open TournamentTM2UnaryDouble (unary)
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (Tolerance Input encodeNatural encodeInput)
open TournamentInputLength (word matrixWord)
open TournamentNaturalAnswer (answerNat originalAnswer)
open TournamentNaturalAdditiveAlgorithm (denseDenominator)
open TournamentIntervalDP (Adjacency)

/-- The final prelude bank physically contains the unary dense denominator.
Every legal rational has a positive reduced denominator, including unit accuracy. -/
theorem legal_denominator_tape (ε : Tolerance) {n : ℕ} (adj : Adjacency n) :
    28000000000 ≤ ((TournamentTM2ParsedRelabeledMatrix.result ε.val.num.natAbs ε.val.den adj).stk
      (TournamentTM2ParsedLocalSearch.acc 1)).length := by
  change _≤(unary (denseDenominator ε.val.den)).length
  rw [unary,List.length_replicate]
  have h : 1≤ε.val.den^3 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ ε.val.den_nz)
  exact (Nat.mul_le_mul_left 28000000000 h : 28000000000*1≤_)

theorem legal_empty_output (ε : Tolerance) (adj : Adjacency 0) : originalAnswer ε ⟨0,adj⟩=[] :=
  List.length_eq_zero_iff.mp (TournamentNaturalAnswer.answerNat_perm_range ε.val.num.natAbs ε.val.den 0
    (TournamentRankingEncoding.matrixSymbols adj)).length_eq

private def run (gas : ℕ) (c : machine.Cfg) : Option (ℕ × machine.Cfg) := go gas 0 c
where go : ℕ → ℕ → machine.Cfg → Option (ℕ × machine.Cfg)
  | 0,ticks,q => if q.l.isNone then some (ticks,q) else none
  | fuel+1,ticks,q => if q.l.isNone then some (ticks,q) else
    match machine.step q with
    | none => none
    | some q' => go fuel (ticks+1) q'

/-- All examples start in the actual initList configuration; no intermediate
bank or elapsed witness is used to advance the interpreter. -/
private def whole {n : ℕ} (a b : ℕ) (adj : Adjacency n) (suffix : String) : IO Unit := do
  let expected := answerNat a b n (matrixWord adj)
  let bytes := expected.flatMap encodeNatural
  let input := word a b adj
  let some (ticks,q) := run 150000 (initList machine input) | throw (IO.userError "whole machine did not halt within audit fuel")
  let ref := haltList machine bytes
  let ok := decide (q.l=none ∧ q.var=false ∧ q.stk outputPort=bytes ∧ ∀ j : Stack,q.stk j=ref.stk j)
  let ε : Tolerance := ⟨100000,by decide⟩
  let legalRank := originalAnswer ε ⟨n,adj⟩
  let sameBytes := decide (q.stk outputPort=legalRank.flatMap encodeNatural)
  let rawCost := TournamentRankingEncoding.listCost n (matrixWord adj) expected
  let legalCost := TournamentRankingEncoding.listCost n (matrixWord adj) legalRank
  IO.println s!"raw a={a} b={b} n={n} {suffix}: inputSymbols={input.length} actualSteps={ticks} rank={expected} outputSymbols={bytes.length} all162={ok} legal100000Rank={legalRank} sameBytes={sameBytes} costs=({rawCost},{legalCost})"
  unless ok do throw (IO.userError "whole machine output or final bank mismatch")
  if n≤2 && !sameBytes then throw (IO.userError "the cross-parameter check for the empty, singleton or transitive pair failed")

private def legalPrefix : IO Unit := do
  let ε : Tolerance := ⟨1,by decide⟩
  let inp : Input := ⟨0,fun _ _ => false⟩
  let w := encodeInput ε inp
  unless w=word 1 1 inp.2 do throw (IO.userError "unexpected original word")
  let steps := 2000
  let some q := (TournamentTimedTransfer.next machine.step)^[steps] (some (initList machine w))
    | throw (IO.userError "missing legal prefix")
  let pre := match q.l with | some (.pre _) => true | _ => false
  IO.println s!"legal tolerance=1 n=0: inputSymbols={w.length} actualPrefix={steps} preludeStillLive={pre} denseDenominator={denseDenominator ε.val.den}"
  unless pre do throw (IO.userError "unexpected legal prefix endpoint")



#eval Fintype.card Stack
#eval legalPrefix
#eval whole 0 0 (fun (_ _ : Fin 0) => false) "empty graph"
#eval whole 1 0 (fun (_ _ : Fin 1) => false) "singleton"
#eval whole 0 0 (fun (u v : Fin 2) => decide (u<v)) "forward"
#eval whole 1 0 (fun (u v : Fin 2) => decide (v<u)) "reverse"
#eval whole 2 0 (fun (u v : Fin 3) => decide ((u.val+1)%3=v.val)) "cycle"

end TournamentTM2MasterEndToEndAudit

end NextAudit_TournamentTM2MasterEndToEndAudit

#eval IO.println "CHECKPOINT AUDIT END TournamentTM2MasterEndToEndAudit"

open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments in
example :
    ∃ (machine : Turing.TM2ComputableAux Computability.Γ' Computability.Γ')
      (answer : Tolerance → Input → List ℕ),
      ∀ ε : Tolerance, ∃ bound : Polynomial ℕ,
        ∀ input : Input,
          let word := encodeInput ε input
          let result := (answer ε input).flatMap encodeNatural
          Nonempty (Turing.TM2OutputsInTime machine.tm
            (word.map machine.inputAlphabet.symm) (some (result.map machine.outputAlphabet.symm))
            (bound.eval word.length)) ∧
          (IsTournament input →
            ∃ ranking : Equiv.Perm (Fin input.1),
              answer ε input = List.ofFn (fun v : Fin input.1 => (ranking v).val) ∧
                ∀ optimumCandidate : Equiv.Perm (Fin input.1),
                  (cost input.2 ranking : ℚ) ≤ (1 + ε.val) * cost input.2 optimumCandidate) :=
  TournamentTM2MasterCertificate.solution


#print axioms TournamentTM2MemoRow.loop_in_time

#print axioms TournamentTM2MemoRow.commit_in_time

#print axioms TournamentTM2MemoRow.rowPrefix_rowWord

#print axioms TournamentTM2MemoRow.row_in_time

#print axioms TournamentTM2MemoTable.row_run

#print axioms TournamentTM2MemoTable.table_in_time

#print axioms TournamentTM2DenseCandidateMachine.merge

#print axioms TournamentTM2DenseCandidateMachine.cleanup

#print axioms TournamentTM2DenseCandidate.price_eq_branchCost

#print axioms TournamentTM2DenseCandidate.body

#print axioms TournamentTM2DenseCandidate.indexed

#print axioms TournamentTM2DenseCandidate.indexed_exact

#print axioms TournamentTM2DenseCandidate.caller_indexed_exact

#print axioms TournamentTM2DenseCandidate.input_bound

#print axioms TournamentTM2CellTail.budget_polynomial

#print axioms TournamentTM2CellTail.cell_in_time

#print axioms TournamentTM2CellTail.caller_cell

#print axioms TournamentTM2CellTail.built_in_time

#print axioms TournamentTM2CombinedCell.cell_in_time

#print axioms TournamentTM2CombinedCell.built_in_time

#print axioms TournamentTM2CombinedCell.budget_le

#print axioms TournamentTM2CombinedCell.encoded_bound

#print axioms TournamentTM2CombinedCell.original_oracle

#print axioms TournamentTM2MasterMachine.transfer_in_time

#print axioms TournamentTM2MasterMachine.cleanup_code

#print axioms TournamentTM2MasterTransfers.to_table

#print axioms TournamentTM2MasterTransfers.to_output

#print axioms TournamentTM2ParsedPreludeSupport.selected_nodup

#print axioms TournamentTM2ParsedPreludeSupport.outside_empty

#print axioms TournamentTM2ParsedPreludeSupport.selected_words

#print axioms TournamentTM2ParsedPreludeSupport.size_bound

#print axioms TournamentTM2ParsedPreludeSupport.original_outside

#print axioms TournamentTM2ParsedPreludeSupport.original_size_bound

#print axioms TournamentTM2MasterStages.prelude

#print axioms TournamentTM2MasterStages.tableStage

#print axioms TournamentTM2MasterStages.outputStage

#print axioms TournamentTM2MasterCertificate.run

#print axioms TournamentTM2MasterCertificate.budget_le

#print axioms TournamentTM2MasterCertificate.original_run

#print axioms TournamentTM2MasterCertificate.solution

#print axioms TournamentTM2LabelRanking.values_lookup

#print axioms TournamentTM2LabelRanking.record_length_le

#print axioms TournamentTM2LabelRanking.rankBy_eq_ranking

#print axioms TournamentTM2LabelRanking.weightRanks_labels

#print axioms TournamentTM2LabelRanking.elapsed_le

#print axioms TournamentTM2LabelRanking.labels_exact

#print axioms TournamentTM2LabelRanking.labels_in_time

#print axioms TournamentTM2LabelRanking.caller_labels

#print axioms TournamentTM2LabelRanking.assignment_in_time

#print axioms TournamentTM2DenseCandidate.rankStage

#print axioms TournamentTM2DenseCandidateMachine.score

#print axioms TournamentTM2DenseCandidate.later_winner

#print axioms TournamentTM2DenseCandidate.caller_body

#print axioms TournamentTM2DenseCandidate.advance_valid

#print axioms TournamentTM2DenseSearchMachine.initInTime

#print axioms TournamentTM2DenseSearchMachine.cleanup

#print axioms TournamentTM2DenseFold.visits_lookup

#print axioms TournamentTM2DenseFold.full_fold

#print axioms TournamentTM2DenseSearch.final_result

#print axioms TournamentTM2DenseSearch.loop_in_time

#print axioms TournamentTM2DenseSearch.search_in_time

#print axioms TournamentTM2DenseSearch.caller_search

#print axioms TournamentTM2DenseSearch.encoded_bound

#print axioms TournamentTM2MemoRow.write_in_time

#print axioms TournamentTM2MemoRow.clear_in_time

#print axioms TournamentTM2MemoTable.row_exact

#print axioms TournamentTM2MemoTable.prefix_run

#print axioms TournamentTM2TableBuild.bank_ports

#print axioms TournamentTM2TableBuild.bank_other

#print axioms TournamentTM2TableBuild.cells

#print axioms TournamentTM2TableBuild.table_in_time

#print axioms TournamentTM2TableBuild.caller_table_in_time

#print axioms TournamentTM2TableBuild.eval_polynomial

#print axioms TournamentTM2TableBuild.encoded_bound

#print axioms TournamentTM2TableBuild.zero_row

#print axioms TournamentTM2TableBuild.entries

#print axioms TournamentTM2TableBuild.root_entry

#print axioms TournamentTM2FinalMemoOutput.hit_in_time

#print axioms TournamentTM2FinalMemoOutput.full_in_time

#print axioms TournamentTM2FinalMemoOutput.caller_hit

#print axioms TournamentTM2FinalMemoOutput.hit_halt

#print axioms TournamentTM2FinalMemoOutput.original_in_time

#print axioms TournamentTM2FinalMemoOutput.encoded_bound

#print axioms TournamentTM2ParsedPreludeSupport.selected_length

#print axioms TournamentTM2MasterCleanup.keys

#print axioms TournamentTM2MasterCleanup.keys_nodup

#print axioms TournamentTM2MasterCleanup.cleaned_halt

#print axioms TournamentTM2MasterCleanup.budget_eq

#print axioms TournamentTM2MasterCleanup.clean_exact

#print axioms TournamentTM2MasterCleanup.clean_in_time

#print axioms TournamentTM2MasterCleanup.ticks_le

#print axioms TournamentTM2MasterCleanup.full_table_bound

#print axioms NextAudit_TournamentTM2MasterEndToEndAudit.TournamentTM2MasterEndToEndAudit.legal_denominator_tape

#print axioms NextAudit_TournamentTM2MasterEndToEndAudit.TournamentTM2MasterEndToEndAudit.legal_empty_output
