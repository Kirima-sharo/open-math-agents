import Mathlib.Computability.TuringMachine.Computable

namespace TournamentTM2InputHeader

open Computability Turing

set_option backward.isDefEq.respectTransparency false in
inductive Field where
  | numerator | denominator | vertexCount
  deriving DecidableEq, Fintype

set_option backward.isDefEq.respectTransparency false in
inductive Label where
  | read (field : Field) | afterHeader | malformed
  deriving DecidableEq, Fintype

abbrev Symbol := Computability.Γ'
abbrev Command := TM2.Stmt (fun _ : Option Field => Symbol) Label (Option Symbol)

def afterField : Field → Label
  | .numerator => .read .denominator
  | .denominator => .read .vertexCount
  | .vertexCount => .afterHeader

private def isBit : Option Symbol → Bool
  | some (.bit _) => true
  | _ => false

/-- The input stack is indexed by none; the other three stacks are named
by the fields they collect. A separator jumps directly to the next phase. -/
def scan (f : Field) : Command :=
  .pop none (fun _ s => s)
    (.branch isBit
      (.push (some f) (fun s => s.getD .blank)
        (.load (fun _ => none) (.goto (fun _ => .read f))))
      (.branch (fun s => decide (s = some .comma))
        (.load (fun _ => none) (.goto (fun _ => afterField f)))
        (.load (fun _ => none) (.goto (fun _ => .malformed)))))

def machine : FinTM2 where
  K := Option Field
  k₀ := none
  k₁ := some .vertexCount
  Γ _ := Symbol
  Λ := Label
  main := .read .numerator
  σ := Option Symbol
  initialState := none
  m
    | .read f => scan f
    | .afterHeader | .malformed => .halt

def stackData (input : List Symbol) (fields : Field → List Symbol) : Option Field → List Symbol
  | none => input
  | some f => fields f

def config (label : Label) (input : List Symbol) (fields : Field → List Symbol) : machine.Cfg :=
  ⟨some label, none, stackData input fields⟩

@[simp] private theorem read_input (input fields) : stackData input fields none = input := rfl
@[simp] private theorem read_field (input fields f) : stackData input fields (some f) = fields f := rfl

@[simp] private theorem write_input (input fields xs) :
    Function.update (stackData input fields) none xs = stackData xs fields := by
  funext k
  cases k <;> rfl

@[simp] private theorem write_field (input fields f xs) :
    Function.update (stackData input fields) (some f) xs =
      stackData input (Function.update fields f xs) := by
  funext k
  cases k with
  | none => rfl
  | some g =>
    by_cases h : g = f
    · subst g
      simp
    · simp [Function.update_of_ne, h]

theorem step_bit (f : Field) (b : Bool) (xs fields) :
    machine.step (config (.read f) (.bit b :: xs) fields) =
      some (config (.read f) xs (Function.update fields f (.bit b :: fields f))) := by
  change some (TM2.stepAux (scan f) none (stackData (.bit b :: xs) fields)) = _
  simp [scan, TM2.stepAux, isBit, config]
  rfl

theorem step_comma (f : Field) (xs fields) :
    machine.step (config (.read f) (.comma :: xs) fields) =
      some (config (afterField f) xs fields) := by
  change some (TM2.stepAux (scan f) none (stackData (.comma :: xs) fields)) = _
  simp [scan, TM2.stepAux, isBit, config]
  rfl

abbrev next (c : Option machine.Cfg) := c.bind machine.step

def fieldWord (bits : List Bool) (suffix : List Symbol) : List Symbol :=
  bits.map .bit ++ .comma :: suffix

theorem prefix_exact (f : Field) (bits : List Bool) (suffix fields) :
    next^[bits.length] (some (config (.read f) (bits.map .bit ++ suffix) fields)) =
      some (config (.read f) suffix
        (Function.update fields f ((bits.map .bit).reverse ++ fields f))) := by
  induction bits generalizing fields with
  | nil => simp [Function.update_eq_self]
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change next^[bs.length] (machine.step
      (config (.read f) (.bit b :: (bs.map .bit ++ suffix)) fields)) = _
    rw [step_bit, ih]
    simp [Function.update_idem]

theorem field_exact (f : Field) (bits : List Bool) (suffix fields) :
    next^[bits.length + 1] (some (config (.read f) (fieldWord bits suffix) fields)) =
      some (config (afterField f) suffix
        (Function.update fields f ((bits.map .bit).reverse ++ fields f))) := by
  rw [fieldWord, Function.iterate_succ_apply', prefix_exact]
  exact step_comma _ _ _

def headerWord (a b n : List Bool) (tail : List Symbol) : List Symbol :=
  fieldWord a (fieldWord b (fieldWord n tail))

def savedFields (a b n : List Bool) : Field → List Symbol
  | .numerator => (a.map .bit).reverse
  | .denominator => (b.map .bit).reverse
  | .vertexCount => (n.map .bit).reverse

private theorem initial_config (xs : List Symbol) :
    initList machine xs = config (.read .numerator) xs (fun _ => []) := by
  unfold initList config
  congr 1
  funext k
  cases k <;> rfl

/-- Starting from the bundled machine's actual initial configuration, retain
the complete matrix tail and the three separate reversed fields. The exact
iterate spends one step on each bit and each of the three separators. -/
theorem header_exact (a b n : List Bool) (tail : List Symbol) :
    next^[a.length + b.length + n.length + 3] (some (initList machine (headerWord a b n tail))) =
      some (config .afterHeader tail (savedFields a b n)) := by
  have ht : a.length + b.length + n.length + 3 =
      (n.length + 1) + ((b.length + 1) + (a.length + 1)) := by omega
  rw [ht, initial_config, headerWord,
    Function.iterate_add_apply next (n.length + 1) ((b.length + 1) + (a.length + 1)),
    Function.iterate_add_apply next (b.length + 1) (a.length + 1), field_exact]
  change next^[n.length + 1] (next^[b.length + 1]
    (some (config (.read .denominator) _ _))) = _
  rw [field_exact]
  change next^[n.length + 1] (some (config (.read .vertexCount) _ _)) = _
  rw [field_exact]
  apply congrArg (fun fields => some (config .afterHeader tail fields))
  funext f
  cases f <;> simp [savedFields, Function.update]

def header_in_time (a b n : List Bool) (tail : List Symbol) :
    StateTransition.EvalsToInTime machine.step (initList machine (headerWord a b n tail))
      (some (config .afterHeader tail (savedFields a b n)))
      (a.length + b.length + n.length + 3) where
  steps := a.length + b.length + n.length + 3
  evals_in_steps := header_exact a b n tail
  steps_le_m := le_rfl

#print axioms machine
#print axioms field_exact
#print axioms header_exact
#print axioms header_in_time

end TournamentTM2InputHeader
