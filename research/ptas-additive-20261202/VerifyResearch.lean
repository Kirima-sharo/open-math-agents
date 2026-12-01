import TournamentAdditiveResearch

#print axioms TournamentAdditiveAlgorithm.algorithm
#print axioms TournamentAdditiveAlgorithm.additive_bound
#print axioms TournamentAdditiveAlgorithm.candidate_count_polynomial
#print axioms TournamentTM2FieldScan.scan_field_in_time
#print axioms TournamentTM2FieldScan.scan_malformed_exact

def testArc (a b : Fin 2) : Bool := decide (a.val = 0 ∧ b.val = 1)
#eval (List.finRange 2).map (fun v => (TournamentAdditiveAlgorithm.algorithm 4 testArc v).val)
#eval TournamentBucketCost.cost testArc (TournamentAdditiveAlgorithm.algorithm 4 testArc)
#eval (List.finRange 2).map (fun v =>
  (TournamentAdditiveAlgorithm.algorithm 4 (fun a b => testArc b a) v).val)
#eval TournamentBucketCost.cost (fun a b => testArc b a)
  (TournamentAdditiveAlgorithm.algorithm 4 (fun a b => testArc b a))
#eval (List.finRange 0).map (fun v =>
  (TournamentAdditiveAlgorithm.algorithm 4 (fun (_ _ : Fin 0) => false) v).val)
