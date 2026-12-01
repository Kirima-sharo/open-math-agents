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
