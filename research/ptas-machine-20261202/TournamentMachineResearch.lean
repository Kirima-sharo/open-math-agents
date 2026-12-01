/-
Copyright (c) 2026 Kirima-sharo. All rights reserved.
Released under the Apache 2.0 license as described in LICENSE.

Checked partial machine components for the tournament PTAS research.
The complete approximation machine and its runtime proof remain unfinished.
-/
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Computability.Encoding
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Tactic
import Mathlib.Tactic.FinCases

-- Source module: TournamentTM2InputHeader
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

-- Source module: TournamentBinaryDecode
namespace TournamentBinaryDecode

open Computability

/-- One most-significant-first binary digit. -/
def pushDigit (value : ℕ) (b : Bool) : ℕ := value + value + b.toNat

def decodeMSB (bits : List Bool) : ℕ := bits.foldl pushDigit 0

theorem decodeMSB_append_bit (bits : List Bool) (b : Bool) :
    decodeMSB (bits ++ [b]) = pushDigit (decodeMSB bits) b := by
  simp [decodeMSB, List.foldl_append]

theorem decodeMSB_encodePosNum (p : PosNum) :
    decodeMSB (encodePosNum p).reverse = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    simp only [encodePosNum, List.reverse_cons, decodeMSB_append_bit, ih, PosNum.cast_bit0]
    rfl
  | bit1 p ih =>
    simp only [encodePosNum, List.reverse_cons, decodeMSB_append_bit, ih, PosNum.cast_bit1]
    rfl

theorem decodeMSB_encodeNum (u : Num) :
    decodeMSB (encodeNum u).reverse = (u : ℕ) := by
  cases u with
  | zero => rfl
  | pos p => exact decodeMSB_encodePosNum p

/-- The original `encodeNat` emits least-significant-first digits, and zero
is the empty field. Popping and pushing those digits leaves MSB first. -/
theorem decodeMSB_encodeNat (n : ℕ) : decodeMSB (encodeNat n).reverse = n :=
  (decodeMSB_encodeNum (n : Num)).trans (Num.to_of_nat n)

/-- Apply directly to the word held in one of the header machine's field
stacks (all its symbols are bit constructors). -/
theorem decode_header_field (n : ℕ) :
    decodeMSB ((((encodeNat n).map Γ'.bit).reverse).map sectionΓ'Bool) = n := by
  simpa [List.map_reverse, List.map_map, Function.comp_def, sectionΓ'Bool] using decodeMSB_encodeNat n

/-- The accumulator sizes before each digit, in processing order. -/
def prefixValues (initial : ℕ) : List Bool → List ℕ
  | [] => []
  | b :: bs => initial :: prefixValues (pushDigit initial b) bs

/-- Charging the current accumulator once per digit telescopes exactly, even
for noncanonical bit strings (including those with leading zeros). -/
theorem sum_prefixValues (initial : ℕ) (bits : List Bool) :
    (prefixValues initial bits).sum + initial + bits.count true = bits.foldl pushDigit initial := by
  induction bits generalizing initial with
  | nil => simp [prefixValues]
  | cons b bs ih =>
    have h := ih (pushDigit initial b)
    cases b <;> simp [prefixValues, pushDigit] at h ⊢ <;> omega

theorem prefix_sum_encodeNat_le (n : ℕ) :
    (prefixValues 0 (encodeNat n).reverse).sum ≤ n := by
  have h := sum_prefixValues 0 (encodeNat n).reverse
  change _ = decodeMSB (encodeNat n).reverse at h
  rw [decodeMSB_encodeNat] at h
  omega

/-- Sum of specified per-digit charges along the very same accumulator trace. -/
def work (charge : ℕ → Bool → ℕ) (initial : ℕ) : List Bool → ℕ
  | [] => 0
  | b :: bs => charge initial b + work charge (pushDigit initial b) bs

theorem work_le_prefix_sum (charge : ℕ → Bool → ℕ) (c d : ℕ)
    (hc : ∀ v b, charge v b ≤ c * v + d) (initial : ℕ) (bits : List Bool) :
    work charge initial bits ≤ c * (prefixValues initial bits).sum + d * bits.length := by
  induction bits generalizing initial with
  | nil => simp [work, prefixValues]
  | cons b bs ih =>
    have h := Nat.add_le_add (hc initial b) (ih (pushDigit initial b))
    simpa only [work, prefixValues, List.sum_cons, List.length_cons, Nat.mul_add,
      Nat.mul_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

/-- Any unary implementation costing at most c·v+d steps on a single digit
when its input accumulator is v has aggregate charge ≤ c·n+d·bitlength(n).
Instantiation with machine step counts requires a per-digit execution proof. -/
theorem work_encodeNat_le (charge : ℕ → Bool → ℕ) (c d : ℕ)
    (hc : ∀ v b, charge v b ≤ c * v + d) (n : ℕ) :
    work charge 0 (encodeNat n).reverse ≤ c * n + d * (encodeNat n).length := by
  calc
    _ ≤ c * (prefixValues 0 (encodeNat n).reverse).sum + d * (encodeNat n).reverse.length :=
      work_le_prefix_sum charge c d hc _ _
    _ ≤ _ := by
      rw [List.length_reverse]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left c (prefix_sum_encodeNat_le n)) _

#print axioms decodeMSB_encodeNat
#print axioms decode_header_field
#print axioms sum_prefixValues
#print axioms prefix_sum_encodeNat_le
#print axioms work_encodeNat_le

end TournamentBinaryDecode

-- Source module: TournamentTM2UnaryDouble
namespace TournamentTM2UnaryDouble

open Computability Turing

abbrev Symbol := Computability.Γ'
abbrev token : Symbol := .bit true
def unary (n : ℕ) : List Symbol := List.replicate n token

set_option backward.isDefEq.respectTransparency false in
inductive Label where
  | double (bit : Bool) | restore (bit : Bool) | exit
  deriving DecidableEq, Fintype

/-- These two instructions also accept the labels and stack indices of a calling
program. The one-bit register is reset on every outgoing jump. -/
abbrev Command (K Λ : Type) := TM2.Stmt (fun _ : K => Symbol) Λ Bool

def jump {K Λ : Type} (l : Λ) : Command K Λ := .load (fun _ => false) (.goto (fun _ => l))

def doubleStmt {K Λ : Type} (counter aux : K) (again restore : Λ) : Command K Λ :=
  .pop counter (fun _ x => x.isSome) (.branch id
    (.push aux (fun _ => token) (.push aux (fun _ => token) (jump again)))
    (jump restore))

def restoreStmt {K Λ : Type} (counter aux : K) (again exit : Λ) (b : Bool) : Command K Λ :=
  .pop aux (fun _ x => x.isSome) (.branch id
    (.push counter (fun _ => token) (jump again))
    (if b then .push counter (fun _ => token) (jump exit) else jump exit))

/-- In addition to the counter and temporary stack, reserve an arbitrary finite
bank of stacks for the caller. Every one of their contents is preserved. -/
abbrev Stack (m : ℕ) := Option (Option (Fin m))

def machine (m : ℕ) : FinTM2 where
  K := Stack m
  k₀ := none
  k₁ := none
  Γ _ := Symbol
  Λ := Label
  main := .double false
  σ := Bool
  initialState := false
  m
    | .double b => doubleStmt none (some none) (.double b) (.restore b)
    | .restore b => restoreStmt none (some none) (.restore b) .exit b
    | .exit => .halt

def stackData {m : ℕ} (c a : List Symbol) (saved : Fin m → List Symbol) :
    Stack m → List Symbol
  | none => c
  | some none => a
  | some (some i) => saved i

def config {m : ℕ} (l : Label) (c a : List Symbol) (saved : Fin m → List Symbol) :
    (machine m).Cfg := ⟨some l, false, stackData c a saved⟩

@[simp] private theorem read_counter {m} (c a : List Symbol) (saved : Fin m → List Symbol) :
    stackData c a saved none = c := rfl

@[simp] private theorem read_aux {m} (c a : List Symbol) (saved : Fin m → List Symbol) :
    stackData c a saved (some none) = a := rfl

@[simp] private theorem write_counter {m} (c a x : List Symbol) (saved : Fin m → List Symbol) :
    Function.update (stackData c a saved) none x = stackData x a saved := by
  funext i
  rcases i with _ | (_ | i) <;> rfl

@[simp] private theorem write_aux {m} (c a x : List Symbol) (saved : Fin m → List Symbol) :
    Function.update (stackData c a saved) (some none) x = stackData c x saved := by
  funext i
  rcases i with _ | (_ | i) <;> rfl

variable {m : ℕ}

theorem step_double (b : Bool) (n a : ℕ) (saved : Fin m → List Symbol) :
    (machine m).step (config (.double b) (unary (n+1)) (unary a) saved) =
      some (config (.double b) (unary n) (unary (a+2)) saved) := by
  change some (TM2.stepAux (doubleStmt (K := Stack m) none (some none) (Label.double b) (.restore b))
    false (stackData (unary (n+1)) (unary a) saved)) = _
  simp [doubleStmt, jump, TM2.stepAux, config, unary, List.replicate_succ]
  rfl

theorem step_switch (b : Bool) (a : ℕ) (saved : Fin m → List Symbol) :
    (machine m).step (config (.double b) [] (unary a) saved) =
      some (config (.restore b) [] (unary a) saved) := by
  change some (TM2.stepAux (doubleStmt (K := Stack m) none (some none) (Label.double b) (.restore b))
    false (stackData [] (unary a) saved)) = _
  simp [doubleStmt, jump, TM2.stepAux, config]
  rfl

theorem step_restore (b : Bool) (c a : ℕ) (saved : Fin m → List Symbol) :
    (machine m).step (config (.restore b) (unary c) (unary (a+1)) saved) =
      some (config (.restore b) (unary (c+1)) (unary a) saved) := by
  change some (TM2.stepAux (restoreStmt (K := Stack m) none (some none) (Label.restore b) .exit b)
    false (stackData (unary c) (unary (a+1)) saved)) = _
  simp [restoreStmt, jump, TM2.stepAux, config, unary, List.replicate_succ]
  rfl

theorem step_exit (b : Bool) (c : ℕ) (saved : Fin m → List Symbol) :
    (machine m).step (config (.restore b) (unary c) [] saved) =
      some (config .exit (unary (c + b.toNat)) [] saved) := by
  change some (TM2.stepAux (restoreStmt (K := Stack m) none (some none) (Label.restore b) .exit b)
    false (stackData (unary c) [] saved)) = _
  cases b <;> simp [restoreStmt, jump, TM2.stepAux, config, unary, List.replicate_succ] <;> rfl

abbrev next (m : ℕ) (q : Option (machine m).Cfg) : Option (machine m).Cfg := q.bind (machine m).step

theorem double_tokens (b : Bool) (n a : ℕ) (saved : Fin m → List Symbol) :
    (next m)^[n] (some (config (.double b) (unary n) (unary a) saved)) =
      some (config (.double b) [] (unary (2*n+a)) saved) := by
  induction n generalizing a with
  | zero => simp [unary]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change (next m)^[n] ((machine m).step (config (.double b) (unary (n+1)) (unary a) saved)) = _
    rw [step_double, ih, show 2*(n+1)+a = 2*n+(a+2) by omega]

theorem restore_tokens (b : Bool) (a c : ℕ) (saved : Fin m → List Symbol) :
    (next m)^[a] (some (config (.restore b) (unary c) (unary a) saved)) =
      some (config (.restore b) (unary (c+a)) [] saved) := by
  induction a generalizing c with
  | zero => simp [unary]
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    change (next m)^[a] ((machine m).step (config (.restore b) (unary c) (unary (a+1)) saved)) = _
    rw [step_restore, ih, show c+(a+1) = (c+1)+a by omega]

/-- Both empty-stack tests count as TM2 steps. The exit configuration is a live
return label; its subsequent halt is outside the subroutine's exact cost. -/
theorem unary_double_exact (b : Bool) (n : ℕ) (saved : Fin m → List Symbol) :
    (next m)^[3*n+2] (some (config (.double b) (unary n) [] saved)) =
      some (config .exit (unary (2*n + b.toNat)) [] saved) := by
  have phase₁ : (next m)^[n+1] (some (config (.double b) (unary n) [] saved)) =
      some (config (.restore b) [] (unary (2*n)) saved) := by
    rw [Function.iterate_succ_apply']
    have h := double_tokens b n 0 saved
    simp only [Nat.add_zero] at h
    rw [show ([] : List Symbol) = unary 0 from rfl, h]
    exact step_switch b (2*n) saved
  have phase₂ : (next m)^[2*n+1] (some (config (.restore b) [] (unary (2*n)) saved)) =
      some (config .exit (unary (2*n + b.toNat)) [] saved) := by
    rw [Function.iterate_succ_apply']
    have h := restore_tokens b (2*n) 0 saved
    simp only [Nat.zero_add] at h
    rw [show ([] : List Symbol) = unary 0 from rfl, h]
    exact step_exit b (2*n) saved
  rw [show 3*n+2 = (2*n+1)+(n+1) by omega, Function.iterate_add_apply, phase₁, phase₂]

def unary_double_in_time (b : Bool) (n : ℕ) (saved : Fin m → List Symbol) :
    StateTransition.EvalsToInTime (machine m).step (config (.double b) (unary n) [] saved)
      (some (config .exit (unary (2*n + b.toNat)) [] saved)) (3*n+2) where
  steps := 3*n+2
  evals_in_steps := unary_double_exact b n saved
  steps_le_m := le_rfl

/-- An embedding interface for the subroutine in a larger TM2 program. Only
two instructions of the caller are constrained, and return need not halt. -/
def callerConfig {Λ : Type} (l : Λ) (c a : List Symbol) (saved : Fin m → List Symbol) :
    TM2.Cfg (fun _ : Stack m => Symbol) Λ Bool := ⟨some l, false, stackData c a saved⟩

abbrev callerNext {Λ : Type} (M : Λ → Command (Stack m) Λ)
    (q : Option (TM2.Cfg (fun _ : Stack m => Symbol) Λ Bool)) := q.bind (TM2.step M)

private theorem countdown {T : Type} (f : T → T) (q : ℕ → ℕ → T) (d : ℕ)
    (h : ∀ n a, f (q (n+1) a) = q n (a+d)) (n a : ℕ) :
    f^[n] (q n a) = q 0 (a+n*d) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, h, ih]
    simp only [Nat.add_mul, Nat.one_mul]
    ac_rfl

theorem caller_double_exact {Λ : Type} (M : Λ → Command (Stack m) Λ)
    (entry restore exit : Λ) (b : Bool)
    (hentry : M entry = doubleStmt none (some none) entry restore)
    (hrestore : M restore = restoreStmt none (some none) restore exit b)
    (n : ℕ) (saved : Fin m → List Symbol) :
    (callerNext M)^[3*n+2] (some (callerConfig entry (unary n) [] saved)) =
      some (callerConfig exit (unary (2*n+b.toNat)) [] saved) := by
  let d := fun c a => some (callerConfig entry (unary c) (unary a) saved)
  let r := fun a c => some (callerConfig restore (unary c) (unary a) saved)
  have hd (c a : ℕ) : callerNext M (d (c+1) a) = d c (a+2) := by
    simp [d, callerNext, callerConfig, TM2.step, hentry, doubleStmt, jump, TM2.stepAux,
      unary, List.replicate_succ]
  have hs (a : ℕ) : callerNext M (d 0 a) = r a 0 := by
    simp [d, r, callerNext, callerConfig, TM2.step, hentry, doubleStmt, jump, TM2.stepAux, unary]
  have hr (a c : ℕ) : callerNext M (r (a+1) c) = r a (c+1) := by
    simp [r, callerNext, callerConfig, TM2.step, hrestore, restoreStmt, jump, TM2.stepAux,
      unary, List.replicate_succ]
  have hx (c : ℕ) : callerNext M (r 0 c) = some (callerConfig exit (unary (c+b.toNat)) [] saved) := by
    cases b <;> simp [r, callerNext, callerConfig, TM2.step, hrestore, restoreStmt, jump,
      TM2.stepAux, unary, List.replicate_succ]
  have h₁ : (callerNext M)^[n+1] (d n 0) = r (2*n) 0 := by
    rw [Function.iterate_succ_apply', countdown _ d 2 hd n 0, Nat.zero_add, Nat.mul_comm n 2, hs]
  have h₂ : (callerNext M)^[2*n+1] (r (2*n) 0) =
      some (callerConfig exit (unary (2*n+b.toNat)) [] saved) := by
    rw [Function.iterate_succ_apply', countdown _ r 1 hr (2*n) 0, Nat.zero_add, Nat.mul_one, hx]
  change (callerNext M)^[3*n+2] (d n 0) = _
  rw [show 3*n+2 = (2*n+1)+(n+1) by omega, Function.iterate_add_apply, h₁, h₂]

#print axioms machine
#print axioms double_tokens
#print axioms restore_tokens
#print axioms unary_double_exact
#print axioms unary_double_in_time
#print axioms caller_double_exact

end TournamentTM2UnaryDouble

-- Source module: TournamentTM2Decode
namespace TournamentTM2Decode

open Computability Turing TournamentBinaryDecode

abbrev Symbol := Computability.Γ'
abbrev Stack := TournamentTM2UnaryDouble.Stack 2

set_option backward.isDefEq.respectTransparency false in
inductive Label where
  | read | double (b : Bool) | restore (b : Bool) | done | malformed
  deriving DecidableEq, Fintype

abbrev digitsStack : Stack := some (some 0)
abbrev Command := TournamentTM2UnaryDouble.Command Stack Label

private def isBit : Option Symbol → Bool
  | some (.bit _) => true
  | _ => false

/-- Peek for EOF and reject symbols other than digits. For a valid digit, pop
it and dispatch to the encoded bit's doubling phase within this TM2 step. -/
def readStatement : Command :=
  .peek digitsStack (fun _ s => s.isNone)
    (.branch id (TournamentTM2UnaryDouble.jump .done)
      (.peek digitsStack (fun _ s => isBit s)
        (.branch id
          (.pop digitsStack (fun _ s => decide (s = some (.bit true)))
            (.branch id (TournamentTM2UnaryDouble.jump (.double true))
              (TournamentTM2UnaryDouble.jump (.double false))))
          (TournamentTM2UnaryDouble.jump .malformed))))

def program : Label → Command
  | .read => readStatement
  | .double b => TournamentTM2UnaryDouble.doubleStmt none (some none) (.double b) (.restore b)
  | .restore b => TournamentTM2UnaryDouble.restoreStmt none (some none) (.restore b) .read b
  | .done | .malformed => .halt

/-- Four finite-alphabet stacks contain the unary counter, its temporary
copy, the MSB-first digit stream, and a preserved matrix or caller word. -/
def machine : FinTM2 where
  K := Stack
  k₀ := digitsStack
  k₁ := none
  Γ _ := Symbol
  Λ := Label
  main := .read
  σ := Bool
  initialState := false
  m := program

def saved (digits matrix : List Symbol) (i : Fin 2) : List Symbol :=
  if i = 0 then digits else matrix

def config (pc : Label) (digits : List Symbol) (v : ℕ) (matrix : List Symbol) : machine.Cfg :=
  ⟨some pc, false, TournamentTM2UnaryDouble.stackData (TournamentTM2UnaryDouble.unary v) []
    (saved digits matrix)⟩

@[simp] private theorem read_digits (c a xs matrix : List Symbol) :
    TournamentTM2UnaryDouble.stackData c a (saved xs matrix) digitsStack = xs := rfl

@[simp] private theorem write_digits (c a xs ys matrix : List Symbol) :
    Function.update (TournamentTM2UnaryDouble.stackData c a (saved xs matrix)) digitsStack ys =
      TournamentTM2UnaryDouble.stackData c a (saved ys matrix) := by
  funext k
  rcases k with _ | (_ | i)
  · rfl
  · rfl
  · by_cases h : i = 0
    · subst i
      rfl
    · have hne : (some (some i) : Stack) ≠ digitsStack := by simpa [digitsStack] using h
      rw [Function.update_of_ne hne]
      simp [TournamentTM2UnaryDouble.stackData, saved, h]

theorem step_read (b : Bool) (xs : List Symbol) (v : ℕ) (matrix : List Symbol) :
    machine.step (config .read (.bit b :: xs) v matrix) =
      some (config (.double b) xs v matrix) := by
  change some (TM2.stepAux readStatement false
    (TournamentTM2UnaryDouble.stackData (TournamentTM2UnaryDouble.unary v) []
      (saved (.bit b :: xs) matrix))) = _
  cases b <;> simp [readStatement, TournamentTM2UnaryDouble.jump, TM2.stepAux, isBit, config] <;> rfl

theorem step_done (v : ℕ) (matrix : List Symbol) :
    machine.step (config .read [] v matrix) = some (config .done [] v matrix) := by
  rfl

abbrev next (c : Option machine.Cfg) := c.bind machine.step

theorem digit_exact (b : Bool) (xs matrix : List Symbol) (v : ℕ) :
    next^[3*v+2] (some (config (.double b) xs v matrix)) =
      some (config .read xs (pushDigit v b) matrix) := by
  have h := TournamentTM2UnaryDouble.caller_double_exact program
    (.double b) (.restore b) .read b rfl rfl v (saved xs matrix)
  rw [show pushDigit v b = 2*v + b.toNat by rw [pushDigit, two_mul]]
  exact h

def digitCharge (v : ℕ) (_b : Bool) : ℕ := 3*v+3

/-- Every execution counted here uses the actual finite machine's step.
The last step detects EOF, and every digit incurs one dispatch step as well
as the three unary passes and two empty-stack checks in the doubling routine. -/
theorem decode_exact (bits : List Bool) (v : ℕ) (matrix : List Symbol) :
    next^[work digitCharge v bits + 1] (some (config .read (bits.map .bit) v matrix)) =
      some (config .done [] (bits.foldl pushDigit v) matrix) := by
  induction bits generalizing v with
  | nil => exact step_done v matrix
  | cons b bs ih =>
    have htime : work digitCharge v (b :: bs) + 1 =
        (work digitCharge (pushDigit v b) bs + 1) + ((3*v+2)+1) := by
      simp only [work, digitCharge]
      omega
    rw [htime, Function.iterate_add_apply, Function.iterate_succ_apply next (3*v+2)]
    change next^[work digitCharge (pushDigit v b) bs + 1]
      (next^[3*v+2] (machine.step (config .read (.bit b :: bs.map .bit) v matrix))) = _
    rw [step_read, digit_exact, ih]
    rfl

/-- Consume the reversed field exactly as produced by the header scanner,
ending with a unary n, empty input and temporary stacks, and the original
matrix. The return label is live, ready for the next routine. -/
def decode_encoded_in_time (n : ℕ) (matrix : List Symbol) :
    StateTransition.EvalsToInTime machine.step
      (config .read ((encodeNat n).map .bit).reverse 0 matrix)
      (some (config .done [] n matrix)) (3*n + 3*(encodeNat n).length + 1) where
  steps := work digitCharge 0 (encodeNat n).reverse + 1
  evals_in_steps := by
    have h := decode_exact (encodeNat n).reverse 0 matrix
    change _ = some (config .done [] (decodeMSB (encodeNat n).reverse) matrix) at h
    rw [decodeMSB_encodeNat, List.map_reverse] at h
    exact h
  steps_le_m := Nat.add_le_add_right
    (work_encodeNat_le digitCharge 3 3 (fun _ _ => le_rfl) n) 1

private theorem initial_config (xs : List Symbol) :
    initList machine xs = config .read xs 0 [] := by
  unfold initList config
  congr 1
  funext k
  rcases k with _ | (_ | i)
  · rfl
  · rfl
  · by_cases h : i = 0
    · subst i
      rfl
    · simp [machine, digitsStack, TournamentTM2UnaryDouble.stackData, saved, h]

private theorem step_halt_clean (n : ℕ) :
    machine.step (config .done [] n []) = some (haltList machine (TournamentTM2UnaryDouble.unary n)) := by
  change some (⟨none, false, TournamentTM2UnaryDouble.stackData
    (TournamentTM2UnaryDouble.unary n) [] (saved [] [])⟩ : machine.Cfg) = _
  congr 1
  unfold haltList
  congr 1
  funext k
  rcases k with _ | (_ | i)
  · rfl
  · rfl
  · simp [machine, TournamentTM2UnaryDouble.stackData, saved]

private theorem finish_run (xs : List Symbol) (n t : ℕ)
    (h : next^[t] (some (config .read xs 0 [])) = some (config .done [] n [])) :
    next^[t+1] (some (initList machine xs)) = some (haltList machine (TournamentTM2UnaryDouble.unary n)) := by
  rw [Function.iterate_succ_apply', initial_config xs, h]
  exact step_halt_clean n

private def finish_certificate (xs : List Symbol) (n bound : ℕ)
    (h : StateTransition.EvalsToInTime machine.step (config .read xs 0 [])
      (some (config .done [] n [])) bound) :
    TM2OutputsInTime machine xs (some (TournamentTM2UnaryDouble.unary n)) (bound+1) where
  steps := h.steps + 1
  evals_in_steps := finish_run xs n h.steps h.evals_in_steps
  steps_le_m := Nat.succ_le_succ h.steps_le_m

/-- With the framed matrix stack initially empty, a final halt produces the
canonical standalone output configuration. Time is linear in the numerical
value and bit length, including the cost of writing the unary output. -/
def decode_outputs_in_time (n : ℕ) :
    TM2OutputsInTime machine ((encodeNat n).map Computability.Γ'.bit).reverse
      (some (TournamentTM2UnaryDouble.unary n)) (3*n + 3*(encodeNat n).length + 2) :=
  finish_certificate ((encodeNat n).map Computability.Γ'.bit).reverse n
    (3*n + 3*(encodeNat n).length + 1) (decode_encoded_in_time n [])

#print axioms machine
#print axioms digit_exact
#print axioms decode_exact
#print axioms decode_encoded_in_time
#print axioms decode_outputs_in_time

end TournamentTM2Decode

-- Source module: TournamentInputLength
namespace TournamentInputLength

open Computability

/-- The exact integer field representation used by the original target. -/
def encodeNatural (n : ℕ) : List Γ' := (encodeNat n).map Γ'.bit ++ [.comma]

def matrixWord {n : ℕ} (adj : Fin n → Fin n → Bool) : List Γ' :=
  (List.ofFn fun v : Fin n => List.ofFn fun w : Fin n => Γ'.bit (adj v w)).flatten

def word (a b : ℕ) {n : ℕ} (adj : Fin n → Fin n → Bool) : List Γ' :=
  encodeNatural a ++ encodeNatural b ++ encodeNatural n ++ matrixWord adj

theorem matrix_length {n : ℕ} (adj : Fin n → Fin n → Bool) :
    (matrixWord adj).length = n^2 := by
  simp [matrixWord, List.length_flatten, List.map_ofFn, Function.comp_def, List.ofFn_const, pow_two]

theorem word_length (a b : ℕ) {n : ℕ} (adj : Fin n → Fin n → Bool) :
    (word a b adj).length =
      (encodeNat a).length + (encodeNat b).length + (encodeNat n).length + 3 + n^2 := by
  simp only [word, encodeNatural, List.length_append, List.length_map,
    List.length_singleton, matrix_length]
  omega

theorem header_time_le_word (a b : ℕ) {n : ℕ} (adj : Fin n → Fin n → Bool) :
    (encodeNat a).length + (encodeNat b).length + (encodeNat n).length + 3 ≤
      (word a b adj).length := by rw [word_length]; omega

theorem matrix_size_le_word (a b : ℕ) {n : ℕ} (adj : Fin n → Fin n → Bool) :
    n^2 ≤ (word a b adj).length := by rw [word_length]; omega

theorem vertex_count_le_word (a b : ℕ) {n : ℕ} (adj : Fin n → Fin n → Bool) :
    n ≤ (word a b adj).length := by
  apply le_trans _ (matrix_size_le_word a b adj)
  by_cases h : n = 0
  · simp [h]
  · have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h
    nlinarith

theorem eval_mono (p : Polynomial ℕ) {n m : ℕ} (h : n ≤ m) : p.eval n ≤ p.eval m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using add_le_add hp hq
  | monomial d a =>
    simpa only [Polynomial.eval_monomial] using
      Nat.mul_le_mul_left a (Nat.pow_le_pow_left h d)

/-- Any natural-coefficient polynomial bound in the vertex count also bounds
the same quantity as a polynomial in the actual encoded input length. -/
theorem polynomial_bound_transfer (p : Polynomial ℕ) (a b time : ℕ) {n : ℕ}
    (adj : Fin n → Fin n → Bool) (htime : time ≤ p.eval n) :
    time ≤ p.eval (word a b adj).length :=
  htime.trans (eval_mono p (vertex_count_le_word a b adj))

end TournamentInputLength

#print axioms TournamentInputLength.word_length
#print axioms TournamentInputLength.polynomial_bound_transfer

-- Source module: TournamentHeaderSemantics
namespace TournamentHeaderSemantics

open Computability TournamentInputLength TournamentTM2InputHeader

theorem headerWord_eq_word (a b : ℕ) {n : ℕ} (adj : Fin n → Fin n → Bool) :
    headerWord (encodeNat a) (encodeNat b) (encodeNat n) (matrixWord adj) = word a b adj := by
  simp [headerWord, fieldWord, word, encodeNatural, List.append_assoc]

/-- The proved header parser accepts the exact original input encoding and
reaches its continuation label within the length of that input word. -/
def parse_in_input_length (a b : ℕ) {n : ℕ} (adj : Fin n → Fin n → Bool) :
    StateTransition.EvalsToInTime machine.step (Turing.initList machine (word a b adj))
      (some (config .afterHeader (matrixWord adj)
        (savedFields (encodeNat a) (encodeNat b) (encodeNat n)))) (word a b adj).length := by
  have h := header_in_time (encodeNat a) (encodeNat b) (encodeNat n) (matrixWord adj)
  rw [headerWord_eq_word] at h
  exact { h with steps_le_m := h.steps_le_m.trans (header_time_le_word a b adj) }

/-- The three saved words carry the correct numbers, including zero, when
interpreted as MSB-first bits. This is a semantic certificate for the parser;
numeric conversion on the machine is a separate operation. -/
theorem saved_values (a b n : ℕ) :
    let fields := savedFields (encodeNat a) (encodeNat b) (encodeNat n)
    TournamentBinaryDecode.decodeMSB ((fields .numerator).map sectionΓ'Bool) = a ∧
    TournamentBinaryDecode.decodeMSB ((fields .denominator).map sectionΓ'Bool) = b ∧
    TournamentBinaryDecode.decodeMSB ((fields .vertexCount).map sectionΓ'Bool) = n := by
  exact ⟨TournamentBinaryDecode.decode_header_field a,
    TournamentBinaryDecode.decode_header_field b, TournamentBinaryDecode.decode_header_field n⟩

end TournamentHeaderSemantics

#print axioms TournamentHeaderSemantics.headerWord_eq_word
#print axioms TournamentHeaderSemantics.parse_in_input_length
#print axioms TournamentHeaderSemantics.saved_values

-- Source module: TournamentTimedTransfer
namespace TournamentTimedTransfer

open Computability Turing

/-- Transfer a finite run to another dynamics and state space. One-step compatibility
is required only on the first n source states, never at the reached endpoint. -/
theorem iterate_transfer {A B : Type*} (f : A → A) (g : B → B) (embed : A → B)
    (a : A) (n : ℕ)
    (step : ∀ i < n, g (embed (f^[i] a)) = embed (f (f^[i] a))) :
    g^[n] (embed a) = embed (f^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih (fun i hi => step i (Nat.lt_succ_of_lt hi)), step n n.lt_succ_self]

abbrev next {A : Type*} (step : A → Option A) (a : Option A) := a.bind step

/-- Transport a bounded partial transition computation. The new witness uses
the same number of steps, and its final state is the mapped source result. -/
def timed_transfer {A B : Type*} (f : A → Option A) (g : B → Option B) (embed : A → B)
    {a : A} {b : Option A} {m : ℕ} (run : StateTransition.EvalsToInTime f a b m)
    (step : ∀ i < run.steps, ∀ x, (next f)^[i] (some a) = some x →
      g (embed x) = (f x).map embed) :
    StateTransition.EvalsToInTime g (embed a) (b.map embed) m where
  steps := run.steps
  steps_le_m := run.steps_le_m
  evals_in_steps := by
    change (next g)^[run.steps] (some (embed a)) = b.map embed
    have h := iterate_transfer (next f) (next g) (Option.map embed) (some a) run.steps
      (fun i hi => by
        cases hx : (next f)^[i] (some a) with
        | none => rfl
        | some x => exact step i hi x hx)
    exact h.trans (congrArg (Option.map embed) run.evals_in_steps)

section Field

abbrev Symbol := Computability.Γ'
abbrev Command (K Label : Type*) := TM2.Stmt (fun _ : K => Symbol) Label (Option Symbol)
abbrev Config (K Label : Type*) := TM2.Cfg (fun _ : K => Symbol) Label (Option Symbol)

variable {K Label : Type*} [DecidableEq K]

private def isBit : Option Symbol → Bool
  | some (.bit _) => true
  | _ => false

/-- Reusable scanner instruction. Its two stack indices and three jump targets
are supplied by the enclosing program. -/
def scanStatement (input acc : K) (scan after bad : Label) : Command K Label :=
  .pop input (fun _ symbol => symbol)
    (.branch isBit
      (.push acc (fun s => s.getD .blank) (.load (fun _ => none) (.goto (fun _ => scan))))
      (.branch (fun s => decide (s = some .comma))
        (.load (fun _ => none) (.goto (fun _ => after)))
        (.load (fun _ => none) (.goto (fun _ => bad)))))

/-- Supply the two live stacks and retain every other stack of the enclosing program. -/
def stackFrame (base : K → List Symbol) (input acc : K) (xs ys : List Symbol) (k : K) :
    List Symbol := if k = input then xs else if k = acc then ys else base k

def config (l : Label) (base : K → List Symbol) (input acc : K) (xs ys : List Symbol) :
    Config K Label := ⟨some l, none, stackFrame base input acc xs ys⟩

private theorem update_input (base : K → List Symbol) (input acc : K) (xs ys zs : List Symbol) :
    Function.update (stackFrame base input acc xs ys) input zs = stackFrame base input acc zs ys := by
  funext k
  by_cases h : k = input <;> simp [stackFrame, Function.update, h]

private theorem update_acc (base : K → List Symbol) {input acc : K} (hne : input ≠ acc)
    (xs ys zs : List Symbol) :
    Function.update (stackFrame base input acc xs ys) acc zs = stackFrame base input acc xs zs := by
  funext k
  by_cases ha : k = acc
  · subst k
    simp [stackFrame, hne.symm]
  · simp [stackFrame, Function.update, ha]

variable (program : Label → Command K Label) (base : K → List Symbol)
variable {input acc : K} {scan after bad : Label} (hne : input ≠ acc)
variable (entry : program scan = scanStatement input acc scan after bad)

include hne entry in
theorem field_step_bit (bit : Bool) (xs ys : List Symbol) :
    TM2.step program (config scan base input acc (.bit bit :: xs) ys) =
      some (config scan base input acc xs (.bit bit :: ys)) := by
  simp only [config, TM2.step, entry, scanStatement, TM2.stepAux]
  have hi : stackFrame base input acc (.bit bit :: xs) ys input = .bit bit :: xs := by simp [stackFrame]
  have ha : stackFrame base input acc xs ys acc = ys := by simp [stackFrame, hne.symm]
  simp [hi, isBit, update_input, ha, update_acc base hne]

include entry in
theorem field_step_comma (xs ys : List Symbol) :
    TM2.step program (config scan base input acc (.comma :: xs) ys) =
      some (config after base input acc xs ys) := by
  simp only [config, TM2.step, entry, scanStatement, TM2.stepAux]
  have hi : stackFrame base input acc (.comma :: xs) ys input = .comma :: xs := by simp [stackFrame]
  simp [hi, isBit, update_input]

include entry in
theorem field_step_bad (xs ys : List Symbol) (hbit : ∀ b, xs.head? ≠ some (.bit b))
    (hcomma : xs.head? ≠ some .comma) :
    TM2.step program (config scan base input acc xs ys) =
      some (config bad base input acc xs.tail ys) := by
  have h : isBit xs.head? = false := by
    cases hx : xs.head? with
    | none => rfl
    | some x =>
      cases x with
      | bit b => exact False.elim (hbit b hx)
      | _ => rfl
  simp only [config, TM2.step, entry, scanStatement, TM2.stepAux]
  have hi : stackFrame base input acc xs ys input = xs := by simp [stackFrame]
  simp [hi, h, hcomma, update_input]

include hne entry in
theorem field_prefix (bits : List Bool) (xs ys : List Symbol) :
    (next (TM2.step program))^[bits.length]
      (some (config scan base input acc (bits.map .bit ++ xs) ys)) =
      some (config scan base input acc xs ((bits.map .bit).reverse ++ ys)) := by
  induction bits generalizing ys with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (next (TM2.step program))^[bs.length]
      (TM2.step program (config scan base input acc (.bit b :: (bs.map .bit ++ xs)) ys)) = _
    rw [field_step_bit program base hne entry, ih]
    simp

include hne entry in
/-- In the enclosing machine, control reaches the success continuation after
exactly one transition per bit plus one for the separator. -/
theorem field_exact (bits : List Bool) (xs ys : List Symbol) :
    (next (TM2.step program))^[bits.length + 1]
      (some (config scan base input acc (bits.map .bit ++ .comma :: xs) ys)) =
      some (config after base input acc xs ((bits.map .bit).reverse ++ ys)) := by
  rw [Function.iterate_succ_apply', field_prefix program base hne entry]
  exact field_step_comma program base entry _ _

include hne entry in
theorem field_malformed_exact (bits : List Bool) (xs ys : List Symbol)
    (hbit : ∀ b, xs.head? ≠ some (.bit b)) (hcomma : xs.head? ≠ some .comma) :
    (next (TM2.step program))^[bits.length + 1]
      (some (config scan base input acc (bits.map .bit ++ xs) ys)) =
      some (config bad base input acc xs.tail ((bits.map .bit).reverse ++ ys)) := by
  rw [Function.iterate_succ_apply', field_prefix program base hne entry]
  exact field_step_bad program base entry _ _ hbit hcomma

include hne entry in
/-- Continue from the reached label under the same enclosing code, retaining
the continuation's ordinary time bound plus the scanner's exact step count. -/
def field_then (bits : List Bool) (xs ys : List Symbol) {result : Option (Config K Label)} {m : ℕ}
    (later : StateTransition.EvalsToInTime (TM2.step program)
      (config after base input acc xs ((bits.map .bit).reverse ++ ys)) result m) :
    StateTransition.EvalsToInTime (TM2.step program)
      (config scan base input acc (bits.map .bit ++ .comma :: xs) ys) result (m + (bits.length + 1)) :=
  StateTransition.EvalsToInTime.trans _ _ _ _ _ _
    ⟨⟨bits.length + 1, field_exact program base hne entry bits xs ys⟩, le_rfl⟩ later

end Field

end TournamentTimedTransfer

-- Source module: TournamentTM2BoolScan
namespace TournamentTM2BoolScan

open Computability Turing
open TournamentTimedTransfer (stackFrame)
open TournamentTM2UnaryDouble (Symbol Command jump unary token)

abbrev Config (K Label : Type) := TM2.Cfg (fun _ : K => Symbol) Label Bool
abbrev next := @TournamentTimedTransfer.next

variable {K Label : Type} [DecidableEq K]

def config (l : Label) (base : K → List Symbol) (input acc : K) (xs ys : List Symbol) :
    Config K Label := ⟨some l, false, stackFrame base input acc xs ys⟩

private def isBit : Option Symbol → Bool
  | some (.bit _) => true
  | _ => false

private def bitValue : Option Symbol → Bool
  | some (.bit b) => b
  | _ => false

/-- The peek selects the branch before the pop reads the one-bit payload. Both
actions belong to one TM2 instruction. All outgoing jumps reset the register. -/
def scanStatement (input acc : K) (scan after bad : Label) : Command K Label :=
  .peek input (fun _ s => isBit s) (.branch id
    (.pop input (fun _ s => bitValue s) (.push acc .bit (jump scan)))
    (.pop input (fun _ s => decide (s = some .comma)) (.branch id (jump after) (jump bad))))

/-- This is the decoder's restore instruction with the extra-bit switch disabled. -/
def moveStatement (source dest : K) (move after : Label) : Command K Label :=
  TournamentTM2UnaryDouble.restoreStmt dest source move after false

@[simp] theorem frame_input (base : K → List Symbol) (input acc : K) (xs ys : List Symbol) :
    stackFrame base input acc xs ys input = xs := by simp [stackFrame]

theorem frame_acc (base : K → List Symbol) {input acc : K} (hne : input ≠ acc) (xs ys : List Symbol) :
    stackFrame base input acc xs ys acc = ys := by simp [stackFrame, hne.symm]

theorem frame_update_input (base : K → List Symbol) (input acc : K) (xs ys zs : List Symbol) :
    Function.update (stackFrame base input acc xs ys) input zs = stackFrame base input acc zs ys := by
  funext k
  by_cases h : k = input <;> simp [stackFrame, Function.update, h]

theorem frame_update_acc (base : K → List Symbol) {input acc : K} (hne : input ≠ acc)
    (xs ys zs : List Symbol) :
    Function.update (stackFrame base input acc xs ys) acc zs = stackFrame base input acc xs zs := by
  funext k
  by_cases ha : k = acc
  · subst k
    simp [stackFrame, hne.symm]
  · simp [stackFrame, Function.update, ha]

variable (program : Label → Command K Label) (base : K → List Symbol)
variable {input acc : K} {scan after bad : Label} (hne : input ≠ acc)
variable (entry : program scan = scanStatement input acc scan after bad)

include hne entry in
theorem step_bit (b : Bool) (xs ys : List Symbol) :
    TM2.step program (config scan base input acc (.bit b :: xs) ys) =
      some (config scan base input acc xs (.bit b :: ys)) := by
  simp [config, TM2.step, entry, scanStatement, jump, TM2.stepAux, isBit, bitValue,
    frame_update_input, frame_acc base hne, frame_update_acc base hne]

include entry in
theorem step_comma (xs ys : List Symbol) :
    TM2.step program (config scan base input acc (.comma :: xs) ys) =
      some (config after base input acc xs ys) := by
  simp [config, TM2.step, entry, scanStatement, TM2.stepAux, isBit, jump, frame_update_input]

include entry in
theorem step_bad (xs ys : List Symbol) (hbit : ∀ b, xs.head? ≠ some (.bit b))
    (hcomma : xs.head? ≠ some .comma) :
    TM2.step program (config scan base input acc xs ys) =
      some (config bad base input acc xs.tail ys) := by
  have h : isBit xs.head? = false := by
    cases hx : xs.head? with
    | none => rfl
    | some x =>
      cases x with
      | bit b => exact False.elim (hbit b hx)
      | _ => rfl
  simp [config, TM2.step, entry, scanStatement, TM2.stepAux, h, hcomma, jump, frame_update_input]

include hne entry in
theorem field_prefix (bits : List Bool) (xs ys : List Symbol) :
    (next (TM2.step program))^[bits.length]
      (some (config scan base input acc (bits.map .bit ++ xs) ys)) =
      some (config scan base input acc xs ((bits.map .bit).reverse ++ ys)) := by
  induction bits generalizing ys with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (next (TM2.step program))^[bs.length]
      (TM2.step program (config scan base input acc (.bit b :: (bs.map .bit ++ xs)) ys)) = _
    rw [step_bit program base hne entry, ih]
    simp

include hne entry in
/-- Consume the delimiter in the last transition and leave the continuation live. -/
theorem field_exact (bits : List Bool) (xs ys : List Symbol) :
    (next (TM2.step program))^[bits.length + 1]
      (some (config scan base input acc (bits.map .bit ++ .comma :: xs) ys)) =
      some (config after base input acc xs ((bits.map .bit).reverse ++ ys)) := by
  rw [Function.iterate_succ_apply', field_prefix program base hne entry]
  exact step_comma program base entry _ _

include hne entry in
theorem malformed_exact (bits : List Bool) (xs ys : List Symbol)
    (hbit : ∀ b, xs.head? ≠ some (.bit b)) (hcomma : xs.head? ≠ some .comma) :
    (next (TM2.step program))^[bits.length + 1]
      (some (config scan base input acc (bits.map .bit ++ xs) ys)) =
      some (config bad base input acc xs.tail ((bits.map .bit).reverse ++ ys)) := by
  rw [Function.iterate_succ_apply', field_prefix program base hne entry]
  exact step_bad program base entry _ _ hbit hcomma

variable {source dest : K} {move doneLabel : Label} (hd : source ≠ dest)
variable (moveEntry : program move = moveStatement source dest move doneLabel)

include hd moveEntry in
private theorem move_step (n a : ℕ) :
    TM2.step program (config move base source dest (unary (n+1)) (unary a)) =
      some (config move base source dest (unary n) (unary (a+1))) := by
  simp [config, TM2.step, moveEntry, moveStatement, TournamentTM2UnaryDouble.restoreStmt, jump,
    TM2.stepAux, unary, List.replicate_succ, frame_update_input, frame_acc base hd, frame_update_acc base hd]

include moveEntry in
private theorem move_switch (a : ℕ) :
    TM2.step program (config move base source dest [] (unary a)) =
      some (config doneLabel base source dest [] (unary a)) := by
  simp [config, TM2.step, moveEntry, moveStatement, TournamentTM2UnaryDouble.restoreStmt, jump,
    TM2.stepAux, frame_update_input]

include hd moveEntry in
/-- Drain the source unary counter onto a possibly nonempty destination counter.
The final empty-source check moves control to the supplied continuation. -/
theorem move_exact (n a : ℕ) :
    (next (TM2.step program))^[n+1] (some (config move base source dest (unary n) (unary a))) =
      some (config doneLabel base source dest [] (unary (a+n))) := by
  induction n generalizing a with
  | zero => exact move_switch program base moveEntry a
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change (next (TM2.step program))^[n+1]
      (TM2.step program (config move base source dest (unary (n+1)) (unary a))) = _
    rw [move_step program base hd moveEntry, ih, show a + 1 + n = a + (n+1) by omega]

end TournamentTM2BoolScan

-- Source module: TournamentTM2CallerDecode
namespace TournamentTM2CallerDecode

open Computability Turing TournamentBinaryDecode TournamentTM2UnaryDouble
open TournamentTM2Decode (digitCharge)

private def isBit : Option Symbol → Bool
  | some (.bit _) => true
  | _ => false

/-- Read one MSB-first digit from the specified stack. On an invalid symbol
the caller receives control without losing that symbol. -/
def readStmt {K Λ : Type} (digits : K) (dbl : Bool → Λ) (done bad : Λ) : Command K Λ :=
  .peek digits (fun _ s => s.isNone) (.branch id (jump done)
    (.peek digits (fun _ s => isBit s) (.branch id
      (.pop digits (fun _ s => decide (s = some (.bit true)))
        (.branch id (jump (dbl true)) (jump (dbl false))))
      (jump bad))))

variable {m : ℕ} {Λ : Type}

/-- A caller owns every saved stack except the designated digit stream. -/
def digitsConfig (pc : Λ) (d : Fin m) (v : ℕ) (xs : List Symbol) (frame : Fin m → List Symbol) :
    TM2.Cfg (fun _ : Stack m => Symbol) Λ Bool :=
  callerConfig pc (unary v) [] (Function.update frame d xs)

@[simp] private theorem read_digits (c a xs : List Symbol) (frame : Fin m → List Symbol) (d : Fin m) :
    stackData c a (Function.update frame d xs) (some (some d)) = xs := by
  simp [stackData]

@[simp] private theorem write_digits (c a xs ys : List Symbol)
    (frame : Fin m → List Symbol) (d : Fin m) :
    Function.update (stackData c a (Function.update frame d xs)) (some (some d)) ys =
      stackData c a (Function.update frame d ys) := by
  funext k
  rcases k with _ | (_ | i)
  · rfl
  · rfl
  · by_cases h : i = d
    · subst i
      simp [stackData]
    · have hh : (some (some i) : Stack m) ≠ some (some d) := by simpa using h
      simp [Function.update_of_ne, hh, h, stackData]

variable (M : Λ → Command (Stack m) Λ) (d : Fin m)
  (read done bad : Λ) (dbl restore : Bool → Λ)
  (hread : M read = readStmt (some (some d)) dbl done bad)
  (hdbl : ∀ b, M (dbl b) = doubleStmt none (some none) (dbl b) (restore b))
  (hrestore : ∀ b, M (restore b) = restoreStmt none (some none) (restore b) read b)

include hread in
theorem step_bit (b : Bool) (xs : List Symbol) (v : ℕ) (frame : Fin m → List Symbol) :
    TM2.step M (digitsConfig read d v (.bit b :: xs) frame) =
      some (digitsConfig (dbl b) d v xs frame) := by
  cases b <;> simp [digitsConfig, callerConfig, TM2.step, hread, readStmt, TM2.stepAux, isBit, jump]

include hread in
theorem step_done (v : ℕ) (frame : Fin m → List Symbol) :
    TM2.step M (digitsConfig read d v [] frame) = some (digitsConfig done d v [] frame) := by
  simp [digitsConfig, callerConfig, TM2.step, hread, readStmt, TM2.stepAux, jump]

include hread in
theorem step_bad (x : Symbol) (hx : ∀ b, x ≠ .bit b) (xs : List Symbol) (v : ℕ)
    (frame : Fin m → List Symbol) :
    TM2.step M (digitsConfig read d v (x :: xs) frame) =
      some (digitsConfig bad d v (x :: xs) frame) := by
  have hb : isBit (some x) = false := by cases x <;> simp_all [isBit]
  simp [digitsConfig, callerConfig, TM2.step, hread, readStmt, TM2.stepAux, hb, jump]

include hdbl hrestore in
theorem digit_exact (b : Bool) (xs : List Symbol) (v : ℕ) (frame : Fin m → List Symbol) :
    (callerNext M)^[3*v+2] (some (digitsConfig (dbl b) d v xs frame)) =
      some (digitsConfig read d (pushDigit v b) xs frame) := by
  rw [show pushDigit v b = 2*v+b.toNat by rw [pushDigit, two_mul]]
  exact caller_double_exact M (dbl b) (restore b) read b (hdbl b) (hrestore b) v
    (Function.update frame d xs)

include hread hdbl hrestore in
theorem caller_decode_exact (bits : List Bool) (v : ℕ) (frame : Fin m → List Symbol) :
    (callerNext M)^[work digitCharge v bits + 1]
        (some (digitsConfig read d v (bits.map .bit) frame)) =
      some (digitsConfig done d (bits.foldl pushDigit v) [] frame) := by
  induction bits generalizing v with
  | nil => exact step_done M d read done bad dbl hread v frame
  | cons b bs ih =>
    have ht : work digitCharge v (b :: bs) + 1 =
        (work digitCharge (pushDigit v b) bs + 1) + ((3*v+2)+1) := by
      simp only [work, digitCharge]
      omega
    rw [ht, Function.iterate_add_apply, Function.iterate_succ_apply (callerNext M) (3*v+2)]
    change (callerNext M)^[work digitCharge (pushDigit v b) bs + 1]
      ((callerNext M)^[3*v+2] (TM2.step M (digitsConfig read d v (.bit b :: bs.map .bit) frame))) = _
    rw [step_bit M d read done bad dbl hread,
      digit_exact M d read dbl restore hdbl hrestore, ih]
    rfl

include hread hdbl hrestore in
theorem caller_decode_encoded_exact (n : ℕ) (frame : Fin m → List Symbol) :
    (callerNext M)^[work digitCharge 0 (encodeNat n).reverse + 1]
        (some (digitsConfig read d 0 ((encodeNat n).map .bit).reverse frame)) =
      some (digitsConfig done d n [] frame) := by
  have h := caller_decode_exact M d read done bad dbl restore hread hdbl hrestore
    (encodeNat n).reverse 0 frame
  change _ = some (digitsConfig done d (decodeMSB (encodeNat n).reverse) [] frame) at h
  rw [decodeMSB_encodeNat, List.map_reverse] at h
  exact h

include hread hdbl hrestore in
def caller_decode_encoded_in_time (n : ℕ) (frame : Fin m → List Symbol) :
    StateTransition.EvalsToInTime (TM2.step M)
      (digitsConfig read d 0 ((encodeNat n).map .bit).reverse frame)
      (some (digitsConfig done d n [] frame)) (3*n+3*(encodeNat n).length+1) where
  steps := work digitCharge 0 (encodeNat n).reverse + 1
  evals_in_steps := caller_decode_encoded_exact M d read done bad dbl restore hread hdbl hrestore n frame
  steps_le_m := Nat.add_le_add_right (work_encodeNat_le digitCharge 3 3 (fun _ _ => le_rfl) n) 1

#print axioms step_bit
#print axioms step_done
#print axioms step_bad
#print axioms caller_decode_exact
#print axioms caller_decode_encoded_exact
#print axioms caller_decode_encoded_in_time

end TournamentTM2CallerDecode

-- Source module: TournamentTM2NumericHeader
namespace TournamentTM2NumericHeader

open Computability Turing
open TournamentTM2UnaryDouble (unary stackData callerConfig callerNext doubleStmt restoreStmt)
open TournamentTM2BoolScan (scanStatement moveStatement)
open TournamentTM2CallerDecode (readStmt)
open TournamentTM2InputHeader (headerWord fieldWord)

abbrev Symbol := Computability.Γ'
abbrev Field := TournamentTM2InputHeader.Field
abbrev Stack := TournamentTM2UnaryDouble.Stack 4
abbrev inputStack : Stack := some (some 0)
abbrev digitsStack : Stack := some (some 1)
abbrev numeratorStack : Stack := some (some 2)
abbrev denominatorStack : Stack := some (some 3)

set_option backward.isDefEq.respectTransparency false in
inductive Label where
  | scan (f : Field) | read (f : Field)
  | double (f : Field) (b : Bool) | restore (f : Field) (b : Bool)
  | saveNumerator | saveDenominator | afterHeader | malformed
  deriving DecidableEq, Fintype

def decoded : Field → Label
  | .numerator => .saveNumerator
  | .denominator => .saveDenominator
  | .vertexCount => .afterHeader

/-- Every scan, doubling, and transfer runs in this one finite-label program. -/
def program : Label → TournamentTM2UnaryDouble.Command Stack Label
  | .scan f => scanStatement inputStack digitsStack (.scan f) (.read f) .malformed
  | .read f => readStmt digitsStack (.double f) (decoded f) .malformed
  | .double f b => doubleStmt none (some none) (.double f b) (.restore f b)
  | .restore f b => restoreStmt none (some none) (.restore f b) (.read f) b
  | .saveNumerator => moveStatement none numeratorStack .saveNumerator (.scan .denominator)
  | .saveDenominator => moveStatement none denominatorStack .saveDenominator (.scan .vertexCount)
  | .afterHeader | .malformed => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := inputStack
  k₁ := none
  Γ _ := Symbol
  Λ := Label
  main := .scan .numerator
  σ := Bool
  initialState := false
  m := program

def bank (input digits : List Symbol) (a b : ℕ) (i : Fin 4) : List Symbol :=
  match i.val with
  | 0 => input
  | 1 => digits
  | 2 => unary a
  | _ => unary b

/-- The active counter contains v tokens. Its temporary stack is empty.
The numerator and denominator result slots contain a and b tokens. -/
def config (pc : Label) (input digits : List Symbol) (v a b : ℕ) : machine.Cfg :=
  callerConfig pc (unary v) [] (bank input digits a b)

abbrev next (c : Option machine.Cfg) := c.bind machine.step

private theorem seq {p q r : machine.Cfg} {i j : ℕ}
    (h₁ : next^[i] (some p) = some q) (h₂ : next^[j] (some q) = some r) :
    next^[i+j] (some p) = some r := by
  rw [Nat.add_comm i j, Function.iterate_add_apply, h₁, h₂]

private theorem scanConfig (pc : Label) (input digits : List Symbol) (a b : ℕ) :
    TournamentTM2BoolScan.config pc (stackData [] [] (bank [] [] a b))
      inputStack digitsStack input digits = config pc input digits 0 a b := by
  unfold TournamentTM2BoolScan.config config callerConfig
  congr 1
  funext s
  rcases s with _ | (_ | i)
  · rfl
  · rfl
  · fin_cases i <;> rfl

private theorem digitsConfig (pc : Label) (xs digits : List Symbol) (v a b : ℕ) :
    TournamentTM2CallerDecode.digitsConfig pc (1 : Fin 4) v digits (bank xs [] a b) =
      config pc xs digits v a b := by
  unfold TournamentTM2CallerDecode.digitsConfig config callerConfig
  congr 1
  funext s
  rcases s with _ | (_ | i)
  · rfl
  · rfl
  · fin_cases i <;> rfl

private theorem numConfig (pc : Label) (xs : List Symbol) (v a b : ℕ) :
    TournamentTM2BoolScan.config pc (stackData [] [] (bank xs [] 0 b)) none numeratorStack
      (unary v) (unary a) = config pc xs [] v a b := by
  unfold TournamentTM2BoolScan.config config callerConfig
  congr 1
  funext s
  rcases s with _ | (_ | i)
  · rfl
  · rfl
  · fin_cases i <;> rfl

private theorem denConfig (pc : Label) (xs : List Symbol) (v a b : ℕ) :
    TournamentTM2BoolScan.config pc (stackData [] [] (bank xs [] a 0)) none denominatorStack
      (unary v) (unary b) = config pc xs [] v a b := by
  unfold TournamentTM2BoolScan.config config callerConfig
  congr 1
  funext s
  rcases s with _ | (_ | i)
  · rfl
  · rfl
  · fin_cases i <;> rfl

def fieldTime (x : ℕ) :=
  ((encodeNat x).length + 1) +
    (TournamentBinaryDecode.work TournamentTM2Decode.digitCharge 0 (encodeNat x).reverse + 1)

theorem scan_decode_exact (f : Field) (x : ℕ) (xs : List Symbol) (a b : ℕ) :
    next^[fieldTime x] (some (config (.scan f) (fieldWord (encodeNat x) xs) [] 0 a b)) =
      some (config (decoded f) xs [] x a b) := by
  have hs := TournamentTM2BoolScan.field_exact program (stackData [] [] (bank [] [] a b))
    (input := inputStack) (acc := digitsStack) (scan := .scan f) (after := .read f)
    (bad := .malformed) (by decide) rfl (encodeNat x) xs []
  rw [scanConfig, List.append_nil, scanConfig] at hs
  have hd := TournamentTM2CallerDecode.caller_decode_encoded_exact program (1 : Fin 4)
    (.read f) (decoded f) .malformed (.double f) (.restore f)
    rfl (fun _ => rfl) (fun _ => rfl) x (bank xs [] a b)
  rw [digitsConfig, digitsConfig] at hd
  exact seq hs hd

private theorem save_num (v b : ℕ) (xs : List Symbol) :
    next^[v+1] (some (config .saveNumerator xs [] v 0 b)) =
      some (config (.scan .denominator) xs [] 0 v b) := by
  have h := TournamentTM2BoolScan.move_exact program (stackData [] [] (bank xs [] 0 b))
    (source := none) (dest := numeratorStack) (move := .saveNumerator)
    (doneLabel := .scan .denominator) (by decide) rfl v 0
  simp only [Nat.zero_add] at h
  change _ = some (TournamentTM2BoolScan.config _ _ _ _ (unary 0) (unary v)) at h
  rw [numConfig, numConfig] at h
  exact h

private theorem save_den (a v : ℕ) (xs : List Symbol) :
    next^[v+1] (some (config .saveDenominator xs [] v a 0)) =
      some (config (.scan .vertexCount) xs [] 0 a v) := by
  have h := TournamentTM2BoolScan.move_exact program (stackData [] [] (bank xs [] a 0))
    (source := none) (dest := denominatorStack) (move := .saveDenominator)
    (doneLabel := .scan .vertexCount) (by decide) rfl v 0
  simp only [Nat.zero_add] at h
  change _ = some (TournamentTM2BoolScan.config _ _ _ _ (unary 0) (unary v)) at h
  rw [denConfig, denConfig] at h
  exact h

private theorem initial_config (xs : List Symbol) :
    initList machine xs = config (.scan .numerator) xs [] 0 0 0 := by
  unfold initList config callerConfig
  congr 1
  funext s
  rcases s with _ | (_ | i)
  · rfl
  · rfl
  · fin_cases i <;> rfl

def numericTime (a b n : ℕ) : ℕ := fieldTime a + (a+1) + fieldTime b + (b+1) + fieldTime n

/-- From the literal, comma-terminated header the single machine returns
with three unary values, original matrix tail, and no live temporaries. -/
theorem numeric_header_exact (a b n : ℕ) (tail : List Symbol) :
    next^[numericTime a b n] (some (initList machine
      (headerWord (encodeNat a) (encodeNat b) (encodeNat n) tail))) =
      some (config .afterHeader tail [] n a b) := by
  let nword := fieldWord (encodeNat n) tail
  let bword := fieldWord (encodeNat b) nword
  rw [initial_config]
  exact seq (seq (seq (seq (scan_decode_exact .numerator a bword 0 0) (save_num a 0 bword))
    (scan_decode_exact .denominator b nword a 0)) (save_den a b nword))
    (scan_decode_exact .vertexCount n tail a b)

theorem fieldTime_le (x : ℕ) : fieldTime x ≤ 3*x + 4*(encodeNat x).length + 2 := by
  have h := TournamentBinaryDecode.work_encodeNat_le TournamentTM2Decode.digitCharge
    3 3 (fun _ _ => le_rfl) x
  unfold fieldTime
  omega

theorem numericTime_le (a b n : ℕ) :
    numericTime a b n ≤ 4*(a+b+n+(encodeNat a).length+(encodeNat b).length+(encodeNat n).length)+8 := by
  have ha := fieldTime_le a
  have hb := fieldTime_le b
  have hn := fieldTime_le n
  unfold numericTime
  omega

def numeric_header_in_time (a b n : ℕ) (tail : List Symbol) :
    StateTransition.EvalsToInTime machine.step (initList machine
      (headerWord (encodeNat a) (encodeNat b) (encodeNat n) tail))
      (some (config .afterHeader tail [] n a b))
      (4*(a+b+n+(encodeNat a).length+(encodeNat b).length+(encodeNat n).length)+8) where
  steps := numericTime a b n
  evals_in_steps := numeric_header_exact a b n tail
  steps_le_m := numericTime_le a b n

#print axioms machine
#print axioms scan_decode_exact
#print axioms numeric_header_exact
#print axioms numericTime_le
#print axioms numeric_header_in_time

end TournamentTM2NumericHeader

-- Source module: TournamentParserBudget
namespace TournamentParserBudget

open Computability TournamentInputLength

/-- A conservative arithmetic budget for three scans, numeric decoding and
moving their values. A machine must independently establish this budget. -/
def budget (a b n : ℕ) : ℕ :=
  4 * (a + b + n) +
    4 * ((encodeNat a).length + (encodeNat b).length + (encodeNat n).length) + 9

/-- A mathematical time-bound witness; it is not evaluated by the machine. -/
noncomputable def lengthBound (a b : ℕ) : Polynomial ℕ :=
  Polynomial.C (4 * (a + b)) + Polynomial.C 8 * Polynomial.X

theorem budget_le_word (a b : ℕ) {n : ℕ} (adj : Fin n → Fin n → Bool) :
    budget a b n ≤ 4 * (a + b) + 8 * (word a b adj).length := by
  have hn := vertex_count_le_word a b adj
  have hb := header_time_le_word a b adj
  unfold budget
  omega

/-- Accuracy numerator and denominator are fixed when this polynomial is
chosen; vertex count and the adjacency matrix remain variable. -/
theorem budget_le_polynomial (a b : ℕ) {n : ℕ} (adj : Fin n → Fin n → Bool) :
    budget a b n ≤ (lengthBound a b).eval (word a b adj).length := by
  simpa only [lengthBound, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X] using budget_le_word a b adj

end TournamentParserBudget

#print axioms TournamentParserBudget.budget_le_polynomial

-- Source module: TournamentNumericHeaderPolynomial
namespace TournamentNumericHeaderPolynomial

open Computability Turing TournamentInputLength TournamentParserBudget
open TournamentTM2NumericHeader

/-- One fixed finite controller parses and numerically decodes the header of
the original input word, preserving the entire matrix. The polynomial may
depend on the fixed tolerance numerator and denominator. -/
def parse_in_polynomial (a b : ℕ) {n : ℕ} (adj : Fin n → Fin n → Bool) :
    StateTransition.EvalsToInTime machine.step (initList machine (word a b adj))
      (some (config .afterHeader (matrixWord adj) [] n a b))
      ((lengthBound a b).eval (word a b adj).length) := by
  have h := numeric_header_in_time a b n (matrixWord adj)
  rw [TournamentHeaderSemantics.headerWord_eq_word] at h
  have hb : 4 * (a + b + n + (encodeNat a).length + (encodeNat b).length +
      (encodeNat n).length) + 8 ≤ budget a b n := by
    unfold budget
    omega
  exact { h with steps_le_m :=
    h.steps_le_m.trans (hb.trans (budget_le_polynomial a b adj)) }

theorem fixed_parameter_polynomial (a b : ℕ) :
    ∃ p : Polynomial ℕ, ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
      Nonempty (StateTransition.EvalsToInTime machine.step
        (initList machine (word a b adj))
        (some (config .afterHeader (matrixWord adj) [] n a b))
        (p.eval (word a b adj).length)) :=
  ⟨lengthBound a b, fun _ adj => ⟨parse_in_polynomial a b adj⟩⟩

end TournamentNumericHeaderPolynomial

#print axioms TournamentNumericHeaderPolynomial.parse_in_polynomial
#print axioms TournamentNumericHeaderPolynomial.fixed_parameter_polynomial

-- Source module: TournamentAccuracyParameters
namespace TournamentAccuracyParameters

/-- Positive, computable bucket count for a rational requested error. -/
def buckets (δ : ℚ) : ℕ := ⌈2 / δ⌉₊ + 1

/-- A sample has the square of this many entries. -/
def scale (δ : ℚ) : ℕ := ⌈2 * (buckets δ : ℚ) / δ⌉₊ + 1

theorem buckets_pos (δ : ℚ) : 0 < buckets δ := by simp [buckets]
theorem scale_pos (δ : ℚ) : 0 < scale δ := by simp [scale]

theorem buckets_accuracy (δ : ℚ) (hδ : 0 < δ) :
    2 ≤ δ * (buckets δ : ℚ) := by
  have h : 2 / δ ≤ (buckets δ : ℚ) := by
    have hc := Nat.le_ceil (2 / δ)
    dsimp [buckets]
    push_cast
    linarith
  have := (div_le_iff₀ hδ).mp h
  linarith

theorem scale_accuracy (δ : ℚ) (hδ : 0 < δ) :
    2 * (buckets δ : ℚ) ≤ δ * (scale δ : ℚ) := by
  have h : 2 * (buckets δ : ℚ) / δ ≤ (scale δ : ℚ) := by
    have hc := Nat.le_ceil (2 * (buckets δ : ℚ) / δ)
    dsimp [scale]
    push_cast
    linarith
  have := (div_le_iff₀ hδ).mp h
  linarith

theorem total_error_bound (δ : ℚ) (hδ : 0 < δ) (n : ℕ) :
    (n : ℚ)^2 / (2 * buckets δ) +
      (buckets δ : ℚ) * (n : ℚ)^2 / (2 * scale δ) +
      (n : ℚ)^2 / (2 * buckets δ) ≤ δ * (n : ℚ)^2 := by
  have hk : (0 : ℚ) < buckets δ := by exact_mod_cast buckets_pos δ
  have ht : (0 : ℚ) < scale δ := by exact_mod_cast scale_pos δ
  have hb : (1 : ℚ) / (2 * buckets δ) ≤ δ / 4 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [buckets_accuracy δ hδ]
  have hs : (buckets δ : ℚ) / (2 * scale δ) ≤ δ / 4 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [scale_accuracy δ hδ]
  have hbm := mul_le_mul_of_nonneg_right hb (sq_nonneg (n : ℚ))
  have hsm := mul_le_mul_of_nonneg_right hs (sq_nonneg (n : ℚ))
  calc
    _ = (1 / (2 * buckets δ)) * (n : ℚ)^2 +
        ((buckets δ : ℚ) / (2 * scale δ)) * (n : ℚ)^2 +
        (1 / (2 * buckets δ)) * (n : ℚ)^2 := by ring
    _ ≤ δ / 4 * (n : ℚ)^2 + δ / 4 * (n : ℚ)^2 + δ / 4 * (n : ℚ)^2 :=
      add_le_add (add_le_add hbm hsm) hbm
    _ ≤ δ * (n : ℚ)^2 := by nlinarith [sq_nonneg (n : ℚ)]

end TournamentAccuracyParameters

#print axioms TournamentAccuracyParameters.total_error_bound

-- Source module: TournamentAccuracyNatural
namespace TournamentAccuracyNatural

open TournamentAccuracyParameters

/-- Inputs are the two unary values extracted from the accuracy header.
Natural division returns zero at denominator zero, so this program is total. -/
def ceilQuot (x a : ℕ) : ℕ := (x+a-1)/a

def bucketCount (a b : ℕ) : ℕ := ceilQuot (2*b) a + 1

def sampleScale (a b : ℕ) : ℕ := ceilQuot (2*bucketCount a b*b) a + 1

theorem zero_numerator (b : ℕ) : bucketCount 0 b = 1 ∧ sampleScale 0 b = 1 := by
  simp [bucketCount, sampleScale, ceilQuot]

theorem ceilQuot_eq (x a : ℕ) : ceilQuot x a = ⌈(x : ℚ)/a⌉₊ := by
  by_cases hz : a = 0
  · simp [hz, ceilQuot]
  have ha : 0 < a := Nat.pos_of_ne_zero hz
  have ha' : 0 < (a : ℚ) := by exact_mod_cast ha
  change x ⌈/⌉ a = _
  apply eq_of_forall_ge_iff
  intro k
  rw [ceilDiv_le_iff_le_mul ha, Nat.ceil_le, div_le_iff₀ ha', mul_comm (k : ℚ)]
  norm_cast

/-- This equality also holds for non-reduced fractions, and even when either
natural input is zero, under the total division conventions of Lean. -/
theorem parameters_eq (a b : ℕ) :
    bucketCount a b = buckets ((a : ℚ)/b) ∧ sampleScale a b = scale ((a : ℚ)/b) := by
  have hk : bucketCount a b = buckets ((a : ℚ)/b) := by
    unfold bucketCount buckets
    rw [ceilQuot_eq]
    push_cast
    rw [div_div_eq_mul_div]
  refine ⟨hk, ?_⟩
  unfold sampleScale scale
  rw [ceilQuot_eq, hk]
  push_cast
  rw [div_div_eq_mul_div]

/-- Match the absolute numerator and positive denominator used in encodeInput. -/
theorem encoded_parameters_eq (δ : ℚ) (hδ : 0 < δ) :
    bucketCount δ.num.natAbs δ.den = buckets δ ∧ sampleScale δ.num.natAbs δ.den = scale δ := by
  have hnum : (δ.num.natAbs : ℚ) = (δ.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hδ.le)]
  simpa only [hnum, Rat.num_div_den] using parameters_eq δ.num.natAbs δ.den

theorem ceilQuot_primrec : Primrec₂ ceilQuot :=
  Primrec.nat_div.comp (Primrec.nat_sub.comp
    (Primrec.nat_add.comp Primrec.fst Primrec.snd) (Primrec.const 1)) Primrec.snd

theorem bucketCount_primrec : Primrec₂ bucketCount :=
  Primrec.nat_add.comp (ceilQuot_primrec.comp
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) Primrec.fst) (Primrec.const 1)

theorem sampleScale_primrec : Primrec₂ sampleScale :=
  Primrec.nat_add.comp (ceilQuot_primrec.comp (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (bucketCount_primrec.comp Primrec.fst Primrec.snd))
    Primrec.snd) Primrec.fst) (Primrec.const 1)

open Turing

/-- A single code program computes both parameters on two natural inputs.
Its two output numbers use mathlib's list-of-naturals encoding. -/
theorem exists_accuracy_code : ∃ c : ToPartrec.Code, ∀ a b : ℕ,
    c.eval [a,b] = Part.some [bucketCount a b, sampleScale a b] := by
  have scalar {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) : ∃ c : ToPartrec.Code, ∀ a b,
      c.eval [a,b] = Part.some [f a b] := by
    have h : Primrec (fun v : List.Vector ℕ 2 => f (v.get 0) (v.get 1)) :=
      hf.comp (Primrec.vector_get.comp Primrec.id (Primrec.const 0))
        (Primrec.vector_get.comp Primrec.id (Primrec.const 1))
    obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.of_prim h)
    exact ⟨c, fun a b => hc ⟨[a,b], rfl⟩⟩
  obtain ⟨ck, hk⟩ := scalar bucketCount_primrec
  obtain ⟨ct, ht⟩ := scalar sampleScale_primrec
  refine ⟨.cons ck ct, fun a b => ?_⟩
  simp [ToPartrec.Code.eval, hk, ht]

private theorem steps_of_reaches {σ : Type*} {f : σ → Option σ} {u v : σ}
    (h : StateTransition.Reaches f u v) :
    ∃ e : ℕ, (fun q : Option σ => q.bind f)^[e] (some u) = some v := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hy ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨e+1, by rw [Function.iterate_succ_apply', he]; exact hy⟩

/-- This is a raw TM2 execution on the compiler's four private stacks and
binary symbol encoding. Its input and output configurations are init and halt. -/
theorem compiled_accuracy_terminates : ∃ c : ToPartrec.Code, ∀ a b : ℕ,
    ∃ e : ℕ, (fun q : Option PartrecToTM2.Cfg' => q.bind (TM2.step PartrecToTM2.tr))^[e]
      (some (PartrecToTM2.init c [a,b])) =
        some (PartrecToTM2.halt [bucketCount a b, sampleScale a b]) := by
  obtain ⟨c, hc⟩ := exists_accuracy_code
  refine ⟨c, fun a b => ?_⟩
  apply steps_of_reaches
  apply (StateTransition.mem_eval.mp ?_).1
  erw [PartrecToTM2.tr_eval c [a,b], hc]
  simp

/-- A verified caller with the same prelude time on every graph may add that
time as a constant coefficient of its graph-dependent polynomial. The two
executions refer to the same transition function and same intermediate state. -/
theorem fixed_prelude_polynomial {σ I : Type*} (step : σ → Option σ) (size : I → ℕ)
    (start middle : I → σ) (finish : I → Option σ) (e : ℕ) (p : Polynomial ℕ)
    (pre : ∀ i, StateTransition.EvalsToInTime step (start i) (some (middle i)) e)
    (post : ∀ i, StateTransition.EvalsToInTime step (middle i) (finish i) (p.eval (size i))) :
    ∃ poly : Polynomial ℕ, ∀ i, Nonempty
      (StateTransition.EvalsToInTime step (start i) (finish i) (poly.eval (size i))) := by
  refine ⟨p + Polynomial.C e, fun i => ⟨?_⟩⟩
  simpa using StateTransition.EvalsToInTime.trans step e _ _ _ _ (pre i) (post i)

#print axioms encoded_parameters_eq
#print axioms exists_accuracy_code
#print axioms compiled_accuracy_terminates
#print axioms fixed_prelude_polynomial

end TournamentAccuracyNatural
