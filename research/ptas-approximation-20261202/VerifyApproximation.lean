import TournamentApproximationResearch

open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
open TournamentIntervalMemoApproximation

#check multiplicative_bound
#print axioms multiplicative_bound
#print axioms algorithm
#print axioms algorithm_eq_reference
#print axioms TournamentIntervalMemo.lookup_build
#print axioms TournamentIntervalMemo.root_eq_solve
#print axioms TournamentIntervalMemo.full_table_entries
#print axioms TournamentIntervalDPApproximation.multiplicative_bound

private def checkRanking (input : Input) : List ℕ × ℕ :=
  let ε : Tolerance := ⟨100000, by norm_num⟩
  let rank := algorithm ε input
  (List.ofFn (fun v => (rank v).val), cost input.2 rank)

-- Both orientations on two vertices, and the empty tournament.
#eval checkRanking ⟨2, fun u v => decide (u < v)⟩
#eval checkRanking ⟨2, fun u v => decide (v < u)⟩
#eval checkRanking ⟨0, fun _ _ => false⟩

-- Three vertices have four empty, three singleton, two pair and one full interval.
#eval TournamentIntervalMemo.entries (TournamentIntervalMemo.build
  (fun u v : Fin 3 => decide (u < v)) (fun _ m _ => Equiv.refl (Fin m)) 4 (by decide))
