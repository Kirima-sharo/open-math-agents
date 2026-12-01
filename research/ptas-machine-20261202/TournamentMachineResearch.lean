/-
Copyright (c) 2026 Kirima-sharo. All rights reserved.
Released under the Apache 2.0 license as described in LICENSE.

Checked partial machine components for the tournament PTAS research.
The complete approximation machine and its runtime proof remain unfinished.
-/
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Computability.Encoding
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Tactic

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
