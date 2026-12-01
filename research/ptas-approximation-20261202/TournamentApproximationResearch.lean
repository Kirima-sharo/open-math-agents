import Mathlib

-- uses note #907590
-- uses note #907592
-- uses note #907593

/-!
# Multiplicative approximation for feedback arcs in tournaments

The table-backed ranking function and its correctness theorem are
`TournamentIntervalMemoApproximation.algorithm` and
`TournamentIntervalMemoApproximation.multiplicative_bound`.
The reference ranking function and its correctness theorem are
`TournamentIntervalDPApproximation.algorithm` and
`TournamentIntervalDPApproximation.multiplicative_bound`.

Uses: csjune's R1 reduction, commit cd5137adb527f566af53f0f38a92c8bdf50ca0d7.
The excerpt comprises its mathematical declarations through
`interval_dp_approx_bound`. The original challenge contributes its
input, encoding, tournament, and cost definitions.
Uses: lozeio's local-search preprocessor, team notes 907590, 907592, and 907593.
The interval analysis follows Claire Mathieu and Warren Schudy; the indegree
bound follows Don Coppersmith, Lisa Fleischer, and Atri Rudra. The development
also includes the team's executable additive approximation and interval solver.
-/

-- Source module: PTASOriginalStatement
section

namespace OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments

abbrev Input := Σ n : ℕ, Fin n → Fin n → Bool

abbrev Tolerance := {ε : ℚ // 0 < ε}

/-- A tournament is an orientation of the complete simple graph. -/
def IsTournament (input : Input) : Prop :=
  (∀ v, input.2 v v = false) ∧
    (∀ u v, u ≠ v → input.2 u v = !(input.2 v u))

/-- The backward arcs of a ranking form a feedback arc set. -/
def cost {n : ℕ} (adj : Fin n → Fin n → Bool) (ranking : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun e => adj e.1 e.2 = true ∧ ranking e.2 < ranking e.1)).card

/-- A binary integer field followed by a separator. -/
def encodeNatural (n : ℕ) : List Computability.Γ' :=
  (Computability.encodeNat n).map Computability.Γ'.bit ++ [.comma]

/-- The rational accuracy, vertex count, and adjacency matrix in row order. -/
def encodeInput (ε : Tolerance) (input : Input) : List Computability.Γ' :=
  encodeNatural ε.val.num.natAbs ++ encodeNatural ε.val.den ++ encodeNatural input.1 ++
    (List.ofFn fun v : Fin input.1 =>
      List.ofFn fun w : Fin input.1 => Computability.Γ'.bit (input.2 v w)).flatten

end OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments

end

-- Source module: TournamentBucketRounding
section

namespace TournamentBucketCost

/-- The number of backward arcs, using the ranking convention of the problem. -/
def cost {n : ℕ} (adj : Fin n → Fin n → Bool) (ranking : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun e => adj e.1 e.2 = true ∧ ranking e.2 < ranking e.1)).card

/-- All vertices assigned the given label. -/
def bucket {n k : ℕ} (label : Fin n → Fin k) (i : Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun v => label v = i)

/-- In a single bucket each unordered pair has exactly one descending orientation. -/
theorem card_descending_pairs {n : ℕ} (s : Finset (Fin n))
    (ranking : Equiv.Perm (Fin n)) :
    ((s ×ˢ s).filter (fun e => ranking e.2 < ranking e.1)).card = s.card.choose 2 := by
  let positions := s.map ranking.toEmbedding
  let swapRank := (Equiv.prodComm (Fin n) (Fin n)).trans (ranking.prodCongr ranking)
  calc
    _ = ((positions ×ˢ positions).filter (fun e => e.1 < e.2)).card := by
      apply Finset.card_equiv swapRank
      rintro ⟨u, v⟩
      simp [positions, swapRank, and_comm]
    _ = positions.card.choose 2 := Finset.card_product_filter_lt
    _ = s.card.choose 2 := by simp [positions]

/-- Reordering vertices inside buckets increases the backward-arc cost by at most
one per unordered pair of vertices in the same bucket. -/
theorem cost_le_add_bucket_pairs {n k : ℕ} (adj : Fin n → Fin n → Bool)
    (oldRank newRank : Equiv.Perm (Fin n)) (label : Fin n → Fin k)
    (hcross : ∀ u v, label u ≠ label v →
      (newRank v < newRank u ↔ oldRank v < oldRank u)) :
    cost adj newRank ≤ cost adj oldRank + ∑ i, (bucket label i).card.choose 2 := by
  classical
  let backward (r : Equiv.Perm (Fin n)) := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun e => adj e.1 e.2 = true ∧ r e.2 < r e.1)
  let inside (i : Fin k) := ((bucket label i) ×ˢ (bucket label i)).filter
    (fun e => newRank e.2 < newRank e.1)
  have hsub : backward newRank ⊆ backward oldRank ∪ Finset.univ.biUnion inside := by
    rintro ⟨u, v⟩ hmem
    obtain ⟨harc, hlt⟩ := (Finset.mem_filter.mp hmem).2
    by_cases heq : label u = label v
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨label u, Finset.mem_univ _, by simpa [inside, bucket, heq] using hlt⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, harc, (hcross u v heq).mp hlt⟩)
  change (backward newRank).card ≤ (backward oldRank).card + _
  calc
    _ ≤ (backward oldRank ∪ Finset.univ.biUnion inside).card := Finset.card_le_card hsub
    _ ≤ (backward oldRank).card + (Finset.univ.biUnion inside).card := Finset.card_union_le _ _
    _ ≤ (backward oldRank).card + ∑ i, (inside i).card :=
      Nat.add_le_add_left Finset.card_biUnion_le _
    _ = _ := by simp only [inside, card_descending_pairs]

/-- The bucket sizes sum to the number of vertices. -/
theorem sum_bucket_card {n k : ℕ} (label : Fin n → Fin k) :
    (∑ i, (bucket label i).card) = n := by
  simpa [bucket] using
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ label

/-- Balanced buckets give an additive error of at most floor(n² / (2k)). -/
theorem cost_le_add_of_balanced {n k : ℕ} (hk : 0 < k) (adj : Fin n → Fin n → Bool)
    (oldRank newRank : Equiv.Perm (Fin n)) (label : Fin n → Fin k)
    (hcross : ∀ u v, label u ≠ label v →
      (newRank v < newRank u ↔ oldRank v < oldRank u))
    (hsize : ∀ i, (bucket label i).card ≤ n / k + 1) :
    cost adj newRank ≤ cost adj oldRank + n ^ 2 / (2 * k) := by
  apply (cost_le_add_bucket_pairs adj oldRank newRank label hcross).trans
  apply Nat.add_le_add_left
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hk)).2
  have hpairs : (∑ i, (bucket label i).card.choose 2) * 2 ≤ n * (n / k) := by
    calc
      _ = ∑ i, (bucket label i).card.choose 2 * 2 := Finset.sum_mul ..
      _ ≤ ∑ i, (bucket label i).card * (n / k) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Nat.choose_two_right]
        exact (Nat.div_mul_le_self _ _).trans
          (Nat.mul_le_mul_left _ (Nat.sub_le_of_le_add (hsize i)))
      _ = n * (n / k) := by rw [← Finset.sum_mul, sum_bucket_card]
  calc
    (∑ i, (bucket label i).card.choose 2) * (2 * k)
        = ((∑ i, (bucket label i).card.choose 2) * 2) * k := (Nat.mul_assoc ..).symm
    _ ≤ (n * (n / k)) * k := Nat.mul_le_mul_right _ hpairs
    _ = n * (n / k * k) := Nat.mul_assoc ..
    _ ≤ n * n := Nat.mul_le_mul_left _ (Nat.div_mul_le_self n k)
    _ = n ^ 2 := (pow_two n).symm

end TournamentBucketCost

namespace TournamentBucketRanking

variable {n k : ℕ}

private def keyEmbedding (bucket : Fin n → Fin k) : Fin n ↪ Fin k ×ₗ Fin n where
  toFun v := toLex (bucket v, v)
  inj' _ _ h := congrArg (fun p => (ofLex p).2) h

private def keys (bucket : Fin n → Fin k) : Finset (Fin k ×ₗ Fin n) :=
  Finset.univ.map (keyEmbedding bucket)

private theorem keys_card (bucket : Fin n → Fin k) : (keys bucket).card = n := by
  simp [keys]

private def vertexKey (bucket : Fin n → Fin k) : Fin n ≃ ↥(keys bucket) where
  toFun v := ⟨keyEmbedding bucket v, Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
  invFun p := (ofLex p.val).2
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp p.property
    apply Subtype.ext
    change keyEmbedding bucket (ofLex p.val).2 = p.val
    rw [← hv]
    rfl

/-- The position of each vertex in the list sorted by (bucket, vertex number). -/
def ranking (bucket : Fin n → Fin k) : Equiv.Perm (Fin n) :=
  (vertexKey bucket).trans ((keys bucket).orderIsoOfFin (keys_card bucket)).symm.toEquiv

theorem ranking_lt_iff (bucket : Fin n → Fin k) (u v : Fin n) :
    ranking bucket u < ranking bucket v ↔
      bucket u < bucket v ∨ bucket u = bucket v ∧ u < v := by
  let e := ((keys bucket).orderIsoOfFin (keys_card bucket)).symm
  change e (vertexKey bucket u) < e (vertexKey bucket v) ↔ _
  exact e.lt_iff_lt.trans Prod.Lex.toLex_lt_toLex

theorem ranking_lt_iff_of_ne (bucket : Fin n → Fin k) {u v : Fin n}
    (h : bucket u ≠ bucket v) : ranking bucket u < ranking bucket v ↔ bucket u < bucket v := by
  simp [ranking_lt_iff, h]

/-- Cross-bucket comparisons survive sorting vertices by a monotone bucketing
of their old positions. This applies to any choice of contiguous bucket sizes. -/
theorem ranking_comp_lt_iff (π : Equiv.Perm (Fin n)) (block : Fin n → Fin k)
    (hm : Monotone block) {u v : Fin n} (h : block (π u) ≠ block (π v)) :
    ranking (block ∘ π) u < ranking (block ∘ π) v ↔ π u < π v := by
  rw [ranking_lt_iff_of_ne (block ∘ π) (u := u) (v := v) h]
  exact ⟨fun hlt => lt_of_not_ge (fun hge => hlt.not_ge (hm hge)),
    fun hlt => lt_of_le_of_ne (hm hlt.le) h⟩

/-- Assign the zero-based position p to bucket ⌊k p / n⌋. -/
def positionBucket (hk : 0 < k) (p : Fin n) : Fin k :=
  ⟨k * p.val / n, (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt p.isLt)).mpr
    (Nat.mul_lt_mul_of_pos_left p.isLt hk)⟩

theorem positionBucket_monotone (hk : 0 < k) : Monotone (positionBucket (n := n) hk) :=
  fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)

theorem ranking_positionBucket_lt_iff (π : Equiv.Perm (Fin n)) (hk : 0 < k) {u v : Fin n}
    (h : positionBucket hk (π u) ≠ positionBucket hk (π v)) :
    ranking (positionBucket hk ∘ π) u < ranking (positionBucket hk ∘ π) v ↔ π u < π v :=
  ranking_comp_lt_iff π _ (positionBucket_monotone hk) h

/-- Two ordered positions sharing a bucket differ by at most ⌊n/k⌋. -/
theorem positionBucket_gap_le (hk : 0 < k) {p q : Fin n} (hpq : p ≤ q)
    (h : positionBucket hk p = positionBucket hk q) : q.val - p.val ≤ n / k := by
  have hd : k * p.val / n = k * q.val / n := congrArg Fin.val h
  have hn := Nat.zero_lt_of_lt p.isLt
  have hnear : k * q.val < k * p.val + n := calc
    k * q.val < (k * q.val / n + 1) * n :=
      (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
    _ = k * p.val / n * n + n := by rw [← hd, Nat.add_one_mul]
    _ ≤ k * p.val + n := Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hsplit : k * p.val + k * (q.val - p.val) = k * q.val := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hpq]
  have hgap : k * (q.val - p.val) < n := by omega
  exact (Nat.le_div_iff_mul_le hk).mpr ((Nat.mul_comm _ _).trans_le hgap.le)

/-- After any old ranking, each position bucket contains at most ⌊n/k⌋ + 1
vertices. The bound includes empty buckets and the empty tournament. -/
theorem card_positionBucket_fiber_le (π : Equiv.Perm (Fin n)) (hk : 0 < k) (i : Fin k) :
    (Finset.univ.filter (fun v => positionBucket hk (π v) = i)).card ≤ n / k + 1 := by
  let s := Finset.univ.filter (fun v => positionBucket hk (π v) = i)
  change s.card ≤ n / k + 1
  obtain hempty | hs := s.eq_empty_or_nonempty
  · simp [hempty]
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image (fun v => (π v).val) hs
  let offset := fun v => (π v).val - (π a).val
  rw [← Finset.card_range (n / k + 1)]
  apply Finset.card_le_card_of_injOn offset
  · intro v hv
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact positionBucket_gap_le hk (hmin v hv)
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hv).2.symm)
  · intro u hu v hv heq
    have hmu := hmin u hu
    have hmv := hmin v hv
    apply π.injective
    apply Fin.ext
    change (π u).val - (π a).val = (π v).val - (π a).val at heq
    omega


end TournamentBucketRanking

namespace TournamentBucketRounding

open TournamentBucketCost TournamentBucketRanking

/-- Group consecutive positions of π into k buckets, and sort each by vertex number. -/
def roundedRanking {n k : ℕ} (π : Equiv.Perm (Fin n)) (hk : 0 < k) : Equiv.Perm (Fin n) :=
  ranking (positionBucket hk ∘ π)

/-- Bucketing any ranking produces a concrete permutation with this additive cost bound. -/
theorem cost_roundedRanking_le {n k : ℕ} (adj : Fin n → Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (hk : 0 < k) :
    cost adj (roundedRanking π hk) ≤ cost adj π + n ^ 2 / (2 * k) := by
  apply cost_le_add_of_balanced hk adj π _ (positionBucket hk ∘ π)
  · intro u v h
    exact ranking_positionBucket_lt_iff π hk (Ne.symm h)
  · exact card_positionBucket_fiber_le π hk

/-- The same bound in the rational arithmetic of the additive approximation target. -/
theorem cost_roundedRanking_le_rat {n k : ℕ} (adj : Fin n → Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (hk : 0 < k) :
    (cost adj (roundedRanking π hk) : ℚ) ≤ (cost adj π : ℚ) + (n : ℚ) ^ 2 / (2 * k) := by
  calc
    _ ≤ ((cost adj π + n ^ 2 / (2 * k) : ℕ) : ℚ) :=
      Nat.cast_le.mpr (cost_roundedRanking_le adj π hk)
    _ ≤ _ := by
      rw [Nat.cast_add]
      apply add_le_add_right
      simpa only [pow_two, Nat.cast_mul, Nat.cast_ofNat] using
        (Nat.cast_div_le (α := ℚ) (m := n * n) (n := 2 * k))

end TournamentBucketRounding

end

-- Source module: TournamentSamplingStep
section

namespace TournamentSamplingStep

variable {V L A B : Type*}

/-- The exact prefix penalty can depend arbitrarily on the previously chosen labels. -/
theorem noisy_argmin (past truth estimate : L → ℚ) (e : ℚ) (pick other : L)
    (hnear : ∀ a, |estimate a - truth a| ≤ e)
    (hmin : ∀ a, past pick + estimate pick ≤ past a + estimate a) :
    past pick + truth pick ≤ past other + truth other + 2 * e := by
  have h₁ := (abs_le.mp (hnear pick)).1
  have h₂ := (abs_le.mp (hnear other)).2
  linarith [hmin other]

theorem finite_estimated_minimizer [Fintype L] [Nonempty L] (f : L → ℚ) :
    ∃ pick, ∀ a, f pick ≤ f a := by
  obtain ⟨x⟩ := ‹Nonempty L›
  obtain ⟨pick, _, hpick⟩ := Finset.univ.exists_min_image f ⟨x, Finset.mem_univ x⟩
  exact ⟨pick, fun a => hpick a (Finset.mem_univ a)⟩

/-- Sum over list positions, also permitting an empty block or future. -/
def total (f : A → ℚ) : List A → ℚ
  | [] => 0
  | x :: xs => f x + total f xs

@[simp] theorem total_append (f : A → ℚ) (xs ys : List A) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, add_assoc]

theorem total_add (f g : A → ℚ) (xs : List A) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih]; ac_rfl

theorem total_map (g : B → ℚ) (f : A → B) (xs : List A) :
    total g (xs.map f) = total (fun x => g (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih]

theorem total_scale (c : ℚ) (f : A → ℚ) (xs : List A) :
    total (fun x => c * f x) xs = c * total f xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, mul_add]

theorem total_mono (f g : A → ℚ) (xs : List A) (h : ∀ x ∈ xs, f x ≤ g x) :
    total f xs ≤ total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

variable (g : A → A → ℚ)

/-- Each unordered pair of positions contributes once, indexed by its earlier list position. -/
def pairCost : List A → ℚ
  | [] => 0
  | x :: xs => total (g x) xs + pairCost xs

def cross (xs ys : List A) : ℚ := total (fun x => total (g x) ys) xs

def incoming (xs : List A) (x : A) : ℚ := total (fun p => g p x) xs

theorem cross_append_left (xs ys zs : List A) :
    cross g (xs ++ ys) zs = cross g xs zs + cross g ys zs := total_append _ _ _

theorem cross_append_right (xs ys zs : List A) :
    cross g xs (ys ++ zs) = cross g xs ys + cross g xs zs := by
  simp only [cross, total_append, total_add]

theorem cross_incoming (xs ys : List A) :
    cross g xs ys = total (incoming g xs) ys := by
  induction ys with
  | nil =>
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa [cross, total] using ih
  | cons y ys ih =>
    change total (fun x => g x y + total (g x) ys) xs = incoming g xs y + _
    rw [total_add]
    exact congrArg (incoming g xs y + ·) ih

theorem pairCost_append (xs ys : List A) :
    pairCost g (xs ++ ys) = pairCost g xs + pairCost g ys + cross g xs ys := by
  induction xs with
  | nil => simp [pairCost, cross, total]
  | cons x xs ih => simp only [List.cons_append, pairCost, total_append, ih, cross, total]; ac_rfl

/-- Isolate exactly the pair contributions touched by replacing a whole block. -/
theorem pairCost_splice (p b f : List A) :
    pairCost g (p ++ b ++ f) = pairCost g (p ++ f) + pairCost g b +
      total (fun x => incoming g p x + total (g x) f) b := by
  simp only [pairCost_append, cross_append_left, total_add]
  rw [cross_incoming g p b]
  unfold cross
  ac_rfl

theorem internal_bounds (hunit : ∀ x y, 0 ≤ g x y ∧ g x y ≤ 1) (xs : List A) :
    0 ≤ pairCost g xs ∧ pairCost g xs ≤ (xs.length.choose 2 : ℚ) := by
  have row (x : A) (ys : List A) : 0 ≤ total (g x) ys ∧ total (g x) ys ≤ ys.length := by
    induction ys with
    | nil => simp [total]
    | cons y ys ih =>
      simp only [total, List.length_cons, Nat.cast_add, Nat.cast_one]
      exact ⟨add_nonneg (hunit x y).1 ih.1, by linarith [(hunit x y).2, ih.2]⟩
  induction xs with
  | nil => simp [pairCost]
  | cons x xs ih =>
    simp only [pairCost, List.length_cons, Nat.choose_succ_succ' _ 1, Nat.choose_one_right,
      Nat.cast_add]
    exact ⟨add_nonneg (row x xs).1 ih.1, add_le_add (row x xs).2 ih.2⟩

def tag (label : V → L) (v : V) : V × L := (v, label v)

variable (penalty : (V × L) → (V × L) → ℚ)

/-- The estimate concerns only the future side. The past side uses the actual prefix. -/
def StepOK (p f : List (V × L)) (b : List V) (pick : V → L)
    (estimate : V → L → ℚ) (e : V → ℚ) : Prop :=
  ∀ v ∈ b, (∀ a, |estimate v a - total (penalty (v, a)) f| ≤ e v) ∧
    ∀ a, incoming penalty p (v, pick v) + estimate v (pick v) ≤
      incoming penalty p (v, a) + estimate v a

theorem replace_block (hunit : ∀ x y, 0 ≤ penalty x y ∧ penalty x y ≤ 1)
    (p f : List (V × L)) (b : List V) (pick refLabel : V → L)
    (estimate : V → L → ℚ) (e : V → ℚ) (h : StepOK penalty p f b pick estimate e) :
    pairCost penalty (p ++ b.map (tag pick) ++ f) ≤
      pairCost penalty (p ++ b.map (tag refLabel) ++ f) +
      (2 * total e b + (b.length.choose 2 : ℚ)) := by
  let incident := fun (x : V × L) => incoming penalty p x + total (penalty x) f
  have hrow (v) (hv : v ∈ b) : incident (tag pick v) ≤ incident (tag refLabel v) + 2 * e v :=
    noisy_argmin (fun a => incoming penalty p (v, a)) (fun a => total (penalty (v, a)) f)
      (estimate v) (e v) (pick v) (refLabel v) (h v hv).1 (h v hv).2
  have hext := total_mono _ _ b hrow
  rw [total_add (fun v => incident (tag refLabel v)) (fun v => 2 * e v), total_scale] at hext
  have hnew := (internal_bounds penalty hunit (b.map (tag pick))).2
  simp only [List.length_map] at hnew
  have hold := (internal_bounds penalty hunit (b.map (tag refLabel))).1
  rw [pairCost_splice, pairCost_splice]
  change _ + _ + total incident (b.map (tag pick)) ≤
    _ + _ + total incident (b.map (tag refLabel)) + _
  rw [total_map, total_map]
  linarith

/-- Read a local certificate against the actual previously chosen labels and the
reference labels of all strictly later blocks. Estimates may depend on the block. -/
def SweepOK (pick refLabel : V → L) (estimate : List V → V → L → ℚ) (e : V → ℚ)
    (p : List (V × L)) : List (List V) → Prop
  | [] => True
  | b :: bs => StepOK penalty p (bs.flatten.map (tag refLabel)) b pick (estimate b) e ∧
      SweepOK pick refLabel estimate e (p ++ b.map (tag pick)) bs

/-- Telescoping along the mixed solutions incurs the local error and each internal
pair allowance once. No probabilistic independence is assumed in this statement. -/
theorem sweep_bound (hunit : ∀ x y, 0 ≤ penalty x y ∧ penalty x y ≤ 1)
    (pick refLabel : V → L) (estimate : List V → V → L → ℚ) (e : V → ℚ)
    (p : List (V × L)) (blocks : List (List V))
    (h : SweepOK penalty pick refLabel estimate e p blocks) :
    pairCost penalty (p ++ blocks.flatten.map (tag pick)) ≤
      pairCost penalty (p ++ blocks.flatten.map (tag refLabel)) +
        total (fun b : List V => 2 * total e b + (b.length.choose 2 : ℚ)) blocks := by
  induction blocks generalizing p with
  | nil => simp [total]
  | cons b bs ih =>
    obtain ⟨hstep, hrest⟩ := h
    have h₁ := replace_block penalty hunit p (bs.flatten.map (tag refLabel)) b pick refLabel
      (estimate b) e hstep
    have h₂ := ih (p ++ b.map (tag pick)) hrest
    simp only [List.flatten_cons, List.map_append, ← List.append_assoc, total]
    linarith

/-- Contribution of a pair to the order obtained by sorting on (label, vertex ID).
The list enumeration order is arbitrary for distinct vertices. -/
def tournamentPair [LinearOrder V] [LinearOrder L] (arc : V → V → Bool)
    (x y : V × L) : ℚ :=
  if x.1 = y.1 then 0 else
    if x.2 < y.2 ∨ (x.2 = y.2 ∧ x.1 < y.1) then
      if arc y.1 x.1 then 1 else 0
    else if arc x.1 y.1 then 1 else 0

theorem tournamentPair_unit [LinearOrder V] [LinearOrder L] (arc : V → V → Bool)
    (x y : V × L) : 0 ≤ tournamentPair arc x y ∧ tournamentPair arc x y ≤ 1 := by
  unfold tournamentPair
  split_ifs <;> norm_num

theorem tournamentPair_comm [LinearOrder V] [LinearOrder L] (arc : V → V → Bool)
    (x y : V × L) : tournamentPair arc x y = tournamentPair arc y x := by
  unfold tournamentPair
  split_ifs <;> grind

section Sampling

open scoped BigOperators

variable [Fintype A] [Nonempty A]

/-- An iterated finite uniform average. The inner step ranges over every element
of the population for every suffix, implementing sampling with replacement. -/
def wordMean : ℕ → (List A → ℚ) → ℚ
  | 0, score => score []
  | n + 1, score => wordMean n (fun tail => 𝔼 a : A, score (a :: tail))

omit [Nonempty A] in
theorem wordMean_mono (n : ℕ) (f g : List A → ℚ) (h : ∀ w, f w ≤ g w) :
    wordMean n f ≤ wordMean n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih => exact ih _ _ (fun w => Finset.expect_le_expect fun a _ => h (a :: w))

theorem wordMean_const (n : ℕ) (c : ℚ) : wordMean n (fun _ : List A => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [wordMean, Fintype.expect_const] using ih

omit [Nonempty A] in
theorem wordMean_add (n : ℕ) (f g : List A → ℚ) :
    wordMean n (fun w => f w + g w) = wordMean n f + wordMean n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [wordMean, Finset.expect_add_distrib, ih]

omit [Nonempty A] in
theorem wordMean_scale (n : ℕ) (c : ℚ) (f : List A → ℚ) :
    wordMean n (fun w => c * f w) = c * wordMean n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [wordMean, ← Finset.mul_expect, ih]

/-- The second moment of one centered observation, even after adding a fixed offset. -/
theorem centered_one_step (f : A → ℚ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (t : ℚ) :
    (𝔼 a, (f a - (𝔼 x, f x) + t)^2) ≤ 1 / 4 + t^2 := by
  let m := 𝔼 x, f x
  change (𝔼 a, (f a - m + t)^2) ≤ _
  have hlin : (𝔼 a, (f a - m + t)^2) =
      (𝔼 a, (f a)^2) + 2*(t-m)*m + (t-m)^2 := by
    calc
      _ = 𝔼 a, ((f a)^2 + 2*(t-m)*f a + (t-m)^2) :=
        Finset.expect_congr rfl fun _ _ => by ring
      _ = _ := by
        simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const, m]
  have hsq : (𝔼 a, (f a)^2) ≤ m :=
    Finset.expect_le_expect fun a _ => by nlinarith [mul_nonneg (hf a).1 (sub_nonneg.mpr (hf a).2)]
  rw [hlin]
  nlinarith [sq_nonneg (m - 1/2)]

def centeredSum (f : A → ℚ) (w : List A) := total (fun a => f a - (𝔼 x, f x)) w

theorem centered_second_moment (f : A → ℚ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (n : ℕ) :
    wordMean n (fun w => (centeredSum f w)^2) ≤ n / 4 := by
  induction n with
  | zero => simp [wordMean, centeredSum, total]
  | succ n ih =>
    change wordMean n (fun w => 𝔼 a, (f a - (𝔼 x, f x) + centeredSum f w)^2) ≤ _
    have h := wordMean_mono n _ _ (fun w => centered_one_step f hf (centeredSum f w))
    rw [wordMean_add, wordMean_const] at h
    push_cast
    linarith

/-- Square sample sizes give the exact reciprocal-square-root rate over rationals. -/
theorem square_sample_abs_error (f : A → ℚ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1)
    (t : ℕ) (ht : 0 < t) :
    wordMean (t^2) (fun w => |centeredSum f w|) ≤ (t : ℚ) / 2 := by
  have h (w : List A) : (t : ℚ) * |centeredSum f w| ≤
      (centeredSum f w)^2 + ((t : ℚ)/2)^2 := by
    nlinarith [sq_nonneg (|centeredSum f w| - (t : ℚ)/2), sq_abs (centeredSum f w)]
  have hmean := wordMean_mono (t^2) _ _ h
  rw [wordMean_scale, wordMean_add, wordMean_const] at hmean
  have hvar := centered_second_moment f hf (t^2)
  push_cast at hvar
  have ht' : (0 : ℚ) < t := by exact_mod_cast ht
  by_contra! hlarge
  nlinarith [mul_pos ht' (sub_pos.mpr hlarge)]

theorem word_le_mean_bound (n : ℕ) (f : List A → ℚ) (b : ℚ) (h : wordMean n f ≤ b) :
    ∃ w, w.length = n ∧ f w ≤ b := by
  induction n generalizing f with
  | zero => exact ⟨[], rfl, h⟩
  | succ n ih =>
    obtain ⟨w, hlen, hw⟩ := ih _ h
    obtain ⟨a, _, ha⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hw
    exact ⟨a :: w, by simp [hlen], ha⟩

/-- One sample works for a whole list of tests in the aggregate. They may be
arbitrarily correlated, as when all vertices and labels share the block sample. -/
theorem shared_sample (rows : List B) (f : B → A → ℚ)
    (hf : ∀ i a, 0 ≤ f i a ∧ f i a ≤ 1) (t : ℕ) (ht : 0 < t) :
    ∃ w : List A, w.length = t^2 ∧
      total (fun i => |centeredSum (f i) w|) rows ≤ (rows.length : ℚ) * t / 2 := by
  apply word_le_mean_bound
  induction rows with
  | nil => simp [total, wordMean_const]
  | cons i rows ih =>
    simp only [total, wordMean_add, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [square_sample_abs_error (f i) (hf i) t ht]

omit [Nonempty A] in
theorem centeredSum_eq (f : A → ℚ) (w : List A) :
    centeredSum f w = total f w - (w.length : ℚ) * (𝔼 x, f x) := by
  induction w with
  | nil => simp [centeredSum, total]
  | cons x w ih =>
    change f x - (𝔼 a, f a) + centeredSum f w = _
    rw [ih]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, total]
    ring

/-- The estimator is population size times the empirical mean. The bound is
for the sum of all test errors for the very same sample. -/
theorem shared_population_estimate (rows : List B) (f : B → A → ℚ)
    (hf : ∀ i a, 0 ≤ f i a ∧ f i a ≤ 1) (t : ℕ) (ht : 0 < t) :
    ∃ w : List A, w.length = t^2 ∧
      total (fun i => |((Fintype.card A : ℚ) / (t : ℚ)^2) * total (f i) w - ∑ a, f i a|)
        rows ≤ (rows.length : ℚ) * Fintype.card A / (2*t) := by
  obtain ⟨w, hw, hbound⟩ := shared_sample rows f hf t ht
  refine ⟨w, hw, ?_⟩
  have ht' : (0 : ℚ) < t := by exact_mod_cast ht
  let c := (Fintype.card A : ℚ) / (t : ℚ)^2
  have hc : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hdiff (i : B) : c * total (f i) w - ∑ a, f i a = c * centeredSum (f i) w := by
    rw [centeredSum_eq, hw, ← Fintype.card_mul_expect]
    push_cast
    dsimp [c]
    field_simp [ne_of_gt ht']
  change total (fun i => |c * total (f i) w - ∑ a, f i a|) rows ≤ _
  simp only [hdiff, abs_mul, abs_of_nonneg hc, total_scale]
  calc
    _ ≤ c * ((rows.length : ℚ) * t / 2) := mul_le_mul_of_nonneg_left hbound hc
    _ = _ := by
      dsimp [c]
      field_simp [ne_of_gt ht']

end Sampling

section SampledBlock

open scoped BigOperators

private theorem total_indices (q : A → ℚ) (xs : List A) :
    (∑ i : Fin xs.length, q (xs.get i)) = total q xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simpa [Fin.sum_univ_succ, total] using congrArg (q x + ·) ih

private theorem total_nonneg (q : A → ℚ) (hq : ∀ a, 0 ≤ q a) (xs : List A) :
    0 ≤ total q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact add_nonneg (hq x) ih

private theorem term_le_total (q : A → ℚ) (hq : ∀ a, 0 ≤ q a) (xs : List A)
    (a : A) (ha : a ∈ xs) : q a ≤ total q xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | h
    · rw [h]
      exact le_add_of_nonneg_right (total_nonneg q hq xs)
    · exact (ih h).trans (le_add_of_nonneg_left (hq x))

private def tests (vs : List V) (ls : List L) : List (V × L) :=
  vs.flatMap (fun v => ls.map (Prod.mk v))

private theorem total_tests (cost : V × L → ℚ) (vs : List V) (ls : List L) :
    total cost (tests vs ls) = total (fun v => total (fun a => cost (v,a)) ls) vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [tests, total, total_map, tests] at ih ⊢; exact ih

private theorem length_tests (vs : List V) (ls : List L) :
    (tests vs ls).length = vs.length * ls.length := by
  induction vs with
  | nil => simp [tests]
  | cons v vs ih =>
    change (ls.map (Prod.mk v) ++ tests vs ls).length = (vs.length + 1) * _
    simp [ih, Nat.add_mul, Nat.add_comm]

def empirical (f : List (V × L)) (t : ℕ) (sample : List (Fin f.length)) (x : V × L) : ℚ :=
  ((f.length : ℚ) / (t : ℚ)^2) * total (fun i => penalty x (f.get i)) sample

/-- One block admits a single sample for every vertex and candidate label. After
the sample is fixed, every minimizing choice for every prefix has the stated increase.
The nonempty future assumption ensures that samples of positive length exist. -/
theorem sampled_block [Fintype L] [Nonempty L]
    (hunit : ∀ x y, 0 ≤ penalty x y ∧ penalty x y ≤ 1)
    (f : List (V × L)) (hfuture : 0 < f.length) (b : List V) (t : ℕ) (ht : 0 < t)
    (refLabel : V → L) :
    ∃ sample : List (Fin f.length), sample.length = t^2 ∧
      ∀ (p : List (V × L)) (pick : V → L),
        (∀ v a, incoming penalty p (v, pick v) + empirical penalty f t sample (v, pick v) ≤
          incoming penalty p (v, a) + empirical penalty f t sample (v, a)) →
        pairCost penalty (p ++ b.map (tag pick) ++ f) ≤
          pairCost penalty (p ++ b.map (tag refLabel) ++ f) +
          ((b.length : ℚ) * Fintype.card L * f.length / t + (b.length.choose 2 : ℚ)) := by
  classical
  let _ : Nonempty (Fin f.length) := ⟨⟨0, hfuture⟩⟩
  let ls : List L := Finset.univ.toList
  let q := fun (x : V × L) (i : Fin f.length) => penalty x (f.get i)
  obtain ⟨w, hw, herror⟩ := shared_population_estimate (tests b ls) q
    (fun x i => hunit x (f.get i)) t ht
  let err := fun (x : V × L) => |empirical penalty f t w x - total (penalty x) f|
  let e := fun (v : V) => total (fun a => err (v, a)) ls
  have hsum (x : V × L) : (∑ i, q x i) = total (penalty x) f := total_indices _ _
  simp only [Fintype.card_fin, hsum, total_tests, length_tests, Nat.cast_mul] at herror
  have hls : ls.length = Fintype.card L := Finset.length_toList _
  rw [hls] at herror
  have hbudget : total e b ≤ (b.length : ℚ) * Fintype.card L * f.length / (2*t) := herror
  refine ⟨w, hw, fun p pick hpick => ?_⟩
  have hstep : StepOK penalty p f b pick (fun v a => empirical penalty f t w (v,a)) e := by
    intro v _
    refine ⟨fun a => ?_, hpick v⟩
    exact term_le_total (fun l => err (v,l)) (fun _ => abs_nonneg _) ls a
      (Finset.mem_toList.mpr (Finset.mem_univ a))
  have hincrease := replace_block penalty hunit p f b pick refLabel _ e hstep
  have heq : 2 * ((b.length : ℚ) * Fintype.card L * f.length / (2*t)) =
      (b.length : ℚ) * Fintype.card L * f.length / t := by ring
  linarith

private theorem total_zero (xs : List A) : total (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih]

/-- Actual inputs to a greedy block update: a prefix, the number of future
vertices, and a list of guessed vertex-label pairs. -/
def objective (t : ℕ) (p : List (V × L)) (n : ℕ) (s : List (V × L)) (v : V) (a : L) : ℚ :=
  incoming penalty p (v,a) + ((n : ℚ) / (t : ℚ)^2) * total (penalty (v,a)) s

def validSample (t : ℕ) (remaining : List V) (s : List (V × L)) : Prop :=
  s.length = (if remaining.isEmpty then 0 else t^2) ∧ ∀ x ∈ s, x.1 ∈ remaining

variable (rule : List (V × L) → ℕ → List (V × L) → V → L)

/-- The branch generation rule permits every sample of remaining vertex IDs with
arbitrary guessed labels. Each block uses the same prescribed tie-breaking rule. -/
inductive Branch (t : ℕ) : List (V × L) → List (List V) → List (V × L) → Prop
  | nil (p) : Branch t p [] []
  | cons {p b bs s tail} :
      validSample t bs.flatten s →
      Branch t (p ++ b.map (tag (rule p bs.flatten.length s))) bs tail →
      Branch t p (b :: bs) (b.map (tag (rule p bs.flatten.length s)) ++ tail)

def budget (k t : ℕ) : List (List V) → ℚ
  | [] => 0
  | b :: bs => (b.length : ℚ) * k * bs.flatten.length / t + (b.length.choose 2 : ℚ) +
      budget k t bs

theorem good_branch [Fintype L] [Nonempty L]
    (hunit : ∀ x y, 0 ≤ penalty x y ∧ penalty x y ≤ 1) (t : ℕ) (ht : 0 < t)
    (hrule : ∀ p n s v a, objective penalty t p n s v (rule p n s v) ≤ objective penalty t p n s v a)
    (refLabel : V → L) (p : List (V × L)) (blocks : List (List V)) :
    ∃ out, Branch rule t p blocks out ∧
      pairCost penalty (p ++ out) ≤ pairCost penalty (p ++ blocks.flatten.map (tag refLabel)) +
        budget (Fintype.card L) t blocks := by
  induction blocks generalizing p with
  | nil => exact ⟨[], .nil p, by simp [budget]⟩
  | cons b bs ih =>
    let vs := bs.flatten
    let f := vs.map (tag refLabel)
    have localStep : ∃ s, validSample t vs s ∧
        pairCost penalty (p ++ b.map (tag (rule p vs.length s)) ++ f) ≤
        pairCost penalty (p ++ b.map (tag refLabel) ++ f) +
          ((b.length : ℚ) * Fintype.card L * vs.length / t + (b.length.choose 2 : ℚ)) := by
      by_cases hnil : vs = []
      · refine ⟨[], by simp [validSample, hnil], ?_⟩
        have h : StepOK penalty p [] b (rule p 0 []) (fun _ _ => 0) (fun _ => 0) := by
          intro v _
          refine ⟨by simp [total], fun a => ?_⟩
          simpa [objective, total] using hrule p 0 [] v a
        have hr := replace_block penalty hunit p [] b (rule p 0 []) refLabel _ _ h
        simpa [f, hnil, total_zero] using hr
      · have hpos : 0 < f.length := by simpa [f] using List.length_pos_iff.mpr hnil
        obtain ⟨w, hw, hg⟩ := sampled_block penalty hunit f hpos b t ht refLabel
        let s := w.map f.get
        refine ⟨s, ?_, ?_⟩
        · constructor
          · simp [s, hw, hnil]
          · intro x hx
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
            have hi : f.get i ∈ f := List.get_mem f i
            obtain ⟨v, hv, heq⟩ := List.mem_map.mp hi
            exact congrArg Prod.fst heq ▸ hv
        · have hm (v : V) (a : L) := hrule p vs.length s v a
          have hx := hg p (rule p vs.length s) (fun v a => by
            simpa [objective, empirical, s, total_map, f] using hm v a)
          simpa [f] using hx
    obtain ⟨s, hs, hstep⟩ := localStep
    obtain ⟨out, hout, htail⟩ := ih (p ++ b.map (tag (rule p vs.length s)))
    refine ⟨b.map (tag (rule p vs.length s)) ++ out, .cons hs hout, ?_⟩
    simp only [List.flatten_cons, List.map_append, ← List.append_assoc, budget]
    dsimp [f, vs] at hstep
    dsimp [vs] at htail ⊢
    linarith

end SampledBlock

end TournamentSamplingStep

end

-- Source module: TournamentCandidateSearch
section

namespace TournamentCandidateSearch

variable {α : Type*}

/-- A finite deterministic scan, with a fallback candidate ensuring nonemptiness. -/
def best (score : α → ℕ) (base : α) (candidates : List α) : α :=
  (List.argmin score (base :: candidates)).getD base

theorem best_mem_argmin (score : α → ℕ) (base : α) (candidates : List α) :
    best score base candidates ∈ List.argmin score (base :: candidates) := by
  unfold best
  cases h : List.argmin score (base :: candidates) with
  | none => simp only [List.argmin_eq_none] at h; cases h
  | some a => simp

theorem best_mem (score : α → ℕ) (base : α) (candidates : List α) :
    best score base candidates ∈ base :: candidates :=
  List.argmin_mem (best_mem_argmin score base candidates)

theorem best_le (score : α → ℕ) (base : α) (candidates : List α)
    {a : α} (ha : a ∈ base :: candidates) :
    score (best score base candidates) ≤ score a :=
  List.le_of_mem_argmin ha (best_mem_argmin score base candidates)

theorem best_le_of_good_candidate (score : α → ℕ) (base : α) (candidates : List α)
    {bound : ℕ} (h : ∃ a ∈ base :: candidates, score a ≤ bound) :
    score (best score base candidates) ≤ bound := by
  obtain ⟨a, ha, hb⟩ := h
  exact (best_le score base candidates ha).trans hb

/-- Enumerating d sampled vertices and their k labels has polynomial size in n
when k and d are fixed. This does not enumerate all n-vertex labelings. -/
theorem sample_space_card (n k d : ℕ) :
    Fintype.card (Fin d → Fin n × Fin k) = (n * k) ^ d := by
  simp

/-- Enumerate all ordered samples with replacement. The length is part of the
sample type, so a candidate builder can directly index its draws. -/
def samples (alphabet : List α) : (d : ℕ) → List (Fin d → α)
  | 0 => [Fin.elim0]
  | d + 1 => (alphabet ×ˢ samples alphabet d).map (fun p => Fin.cons p.1 p.2)

theorem mem_samples_iff (alphabet : List α) {d : ℕ} (sample : Fin d → α) :
    sample ∈ samples alphabet d ↔ ∀ i, sample i ∈ alphabet := by
  induction d with
  | zero =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _
      have heq : sample = Fin.elim0 := funext (fun i => Fin.elim0 i)
      simp [samples, heq]
  | succ d ih =>
    constructor
    · intro h
      obtain ⟨⟨a, tail⟩, hpair, rfl⟩ := List.mem_map.mp h
      obtain ⟨ha, htail⟩ := List.mem_product.mp hpair
      exact Fin.cases ha (fun i => (ih tail).mp htail i)
    · intro h
      exact List.mem_map.mpr ⟨(sample 0, Fin.tail sample),
        List.mem_product.mpr ⟨h 0, (ih _).mpr (fun i => h i.succ)⟩, Fin.cons_self_tail sample⟩

theorem length_samples (alphabet : List α) (d : ℕ) :
    (samples alphabet d).length = alphabet.length ^ d := by
  induction d with
  | zero => simp [samples]
  | succ d ih => simp [samples, List.length_product, ih, Nat.pow_succ, Nat.mul_comm]

/-- Each draw guesses the sampled vertex and its label. -/
def vertexLabels (n k : ℕ) : List (Fin n × Fin k) :=
  List.finRange n ×ˢ List.finRange k

theorem mem_vertexLabel_samples {n k d : ℕ} (sample : Fin d → Fin n × Fin k) :
    sample ∈ samples (vertexLabels n k) d := by
  apply (mem_samples_iff _ _).mpr
  intro i
  exact List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩

theorem length_vertexLabel_samples (n k d : ℕ) :
    (samples (vertexLabels n k) d).length = (n * k) ^ d := by
  simp [length_samples, vertexLabels, List.length_product]

/-- For fixed label count and number of draws, the exact branch count is the
evaluation of one polynomial in the number of vertices. -/
theorem sample_count_polynomial (k d : ℕ) :
    ∃ p : Polynomial ℕ, ∀ n, (samples (vertexLabels n k) d).length = p.eval n := by
  refine ⟨(Polynomial.X * Polynomial.C k) ^ d, ?_⟩
  intro n
  simp [length_vertexLabel_samples]

/-- Enumerate the sample branches, build each candidate, and scan for a minimum.
The fallback handles an empty alphabet with positive draw count. -/
def search {n k d : ℕ} (build : (Fin d → Fin n × Fin k) → α)
    (score : α → ℕ) (base : α) : α :=
  best score base ((samples (vertexLabels n k) d).map build)

theorem search_le {n k d : ℕ} (build : (Fin d → Fin n × Fin k) → α)
    (score : α → ℕ) (base : α) (sample : Fin d → Fin n × Fin k) :
    score (search build score base) ≤ score (build sample) := by
  apply best_le
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨sample, mem_vertexLabel_samples sample, rfl⟩)

theorem search_le_of_good_sample {n k d bound : ℕ} (build : (Fin d → Fin n × Fin k) → α)
    (score : α → ℕ) (base : α) (h : ∃ sample, score (build sample) ≤ bound) :
    score (search build score base) ≤ bound := by
  obtain ⟨sample, hscore⟩ := h
  exact (search_le build score base sample).trans hscore

end TournamentCandidateSearch

end

-- Source module: TournamentPairCostBridge
section

namespace TournamentPairCostBridge

open TournamentSamplingStep TournamentBucketCost TournamentBucketRanking

private theorem total_eq_sum {V : Type*} [DecidableEq V] (f : V → ℚ) (xs : List V)
    (hn : xs.Nodup) : total f xs = ∑ v ∈ xs.toFinset, f v := by
  induction xs with
  | nil => simp [total]
  | cons v xs ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hn
    simp [total, hnot, ih htail]

/-- A list counts each unordered pair once. If the penalty splits into the two
directed contributions and the diagonal vanishes, it gives the full double sum. -/
theorem pairCost_eq_sum {V A : Type*} [DecidableEq V] (g : A → A → ℚ) (label : V → A)
    (directed : V → V → ℚ) (hdiag : ∀ v, directed v v = 0)
    (hsplit : ∀ u v, g (label u) (label v) = directed u v + directed v u)
    (xs : List V) (hn : xs.Nodup) :
    pairCost g (xs.map label) = ∑ u ∈ xs.toFinset, ∑ v ∈ xs.toFinset, directed u v := by
  induction xs with
  | nil => simp [pairCost]
  | cons x xs ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hn
    have hf : x ∉ xs.toFinset := by simpa using hnot
    simp only [List.map_cons, pairCost, total_map, total_eq_sum _ _ htail, ih htail,
      List.toFinset_cons, Finset.sum_insert hf, hdiag, zero_add, hsplit, Finset.sum_add_distrib]
    ac_rfl

private def backward {n : ℕ} (adj : Fin n → Fin n → Bool) (r : Equiv.Perm (Fin n))
    (u v : Fin n) : ℚ := if adj u v = true ∧ r v < r u then 1 else 0

private theorem split_tournamentPair {n k : ℕ} (adj : Fin n → Fin n → Bool)
    (label : Fin n → Fin k) (u v : Fin n) :
    tournamentPair adj (tag label u) (tag label v) =
      backward adj (ranking label) u v + backward adj (ranking label) v u := by
  by_cases huv : u = v
  · subst v
    simp [tournamentPair, tag, backward]
  · by_cases h : ranking label u < ranking label v
    · have hkey := (ranking_lt_iff label u v).mp h
      cases ha : adj v u <;> simp [tournamentPair, tag, backward, huv, hkey, h, not_lt_of_ge h.le, ha]
    · have hr : ranking label v < ranking label u :=
        lt_of_le_of_ne (le_of_not_gt h) (fun heq => huv ((ranking label).injective heq.symm))
      have hkey := mt (ranking_lt_iff label u v).mpr h
      cases ha : adj u v <;> simp [tournamentPair, tag, backward, huv, hkey, h, hr, ha]

/-- For any complete, duplicate-free enumeration of the vertices, the pair
penalty equals the question's backward-arc count for the label ranking. -/
theorem pairCost_eq_cost_of_enumeration {n k : ℕ} (adj : Fin n → Fin n → Bool)
    (label : Fin n → Fin k) (xs : List (Fin n)) (hn : xs.Nodup)
    (hall : ∀ v, v ∈ xs) :
    pairCost (tournamentPair adj) (xs.map (tag label)) = (cost adj (ranking label) : ℚ) := by
  have hset : xs.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun v => by simpa using hall v)
  rw [pairCost_eq_sum (tournamentPair adj) (tag label) (backward adj (ranking label))
    (fun v => by simp [backward]) (split_tournamentPair adj label) xs hn, hset]
  unfold cost
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type]
  rfl

/-- Equality for the increasing vertex-ID enumeration, including an empty graph. -/
theorem pairCost_finRange_eq_cost {n k : ℕ} (adj : Fin n → Fin n → Bool)
    (label : Fin n → Fin k) :
    pairCost (tournamentPair adj) ((List.finRange n).map (fun v => (v, label v))) =
      (cost adj (ranking label) : ℚ) :=
  pairCost_eq_cost_of_enumeration adj label _ (List.nodup_finRange n) List.mem_finRange

end TournamentPairCostBridge

end

-- Source module: TournamentBranchEnumeration
section

namespace TournamentBranchEnumeration

open TournamentSamplingStep TournamentCandidateSearch

variable {V A : Type*} {k : ℕ}

/-- Compute a minimum with first-occurrence tie-breaking. On a nonempty list
the default has no effect. Both the label scan and the output scan use this function. -/
def least (f : A → ℚ) (fallback : A) (xs : List A) : A :=
  (xs.argmin f).getD fallback

theorem least_spec (f : A → ℚ) (fallback : A) {xs : List A} {a : A} (ha : a ∈ xs) :
    least f fallback xs ∈ xs ∧ f (least f fallback xs) ≤ f a := by
  have hmin : least f fallback xs ∈ xs.argmin f := by
    unfold least
    cases h : xs.argmin f with
    | none => exact False.elim (by simp [List.argmin_eq_none.mp h] at ha)
    | some b => simp
  exact ⟨List.argmin_mem hmin, List.le_of_mem_argmin ha hmin⟩

variable (penalty : (V × Fin k) → (V × Fin k) → ℚ)

def greedy [NeZero k] (t : ℕ) (p : List (V × Fin k)) (n : ℕ)
    (s : List (V × Fin k)) (v : V) : Fin k :=
  least (objective penalty t p n s v) 0 (List.finRange k)

theorem greedy_min [NeZero k] (t : ℕ) (p : List (V × Fin k)) (n : ℕ)
    (s : List (V × Fin k)) (v : V) (a : Fin k) :
    objective penalty t p n s v (greedy penalty t p n s v) ≤ objective penalty t p n s v a :=
  (least_spec _ 0 (List.mem_finRange a)).2

/-- Enumerate ordered samples of vertex IDs and guessed labels with replacement.
An empty future has one sample, the empty list. -/
def sampleOptions (k t : ℕ) (vs : List V) : List (List (V × Fin k)) :=
  (samples (vs ×ˢ List.finRange k) (if vs.isEmpty then 0 else t^2)).map List.ofFn

theorem mem_sampleOptions (t : ℕ) (vs : List V) (s : List (V × Fin k)) :
    s ∈ sampleOptions k t vs ↔ validSample t vs s := by
  constructor
  · intro hs
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hs
    refine ⟨List.length_ofFn, fun x hx => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (List.mem_product.mp ((mem_samples_iff _ _).mp hw i)).1
  · rintro ⟨hlen, hmem⟩
    unfold sampleOptions
    rw [← hlen]
    apply List.mem_map.mpr
    refine ⟨s.get, (mem_samples_iff _ _).mpr (fun i => ?_), List.ofFn_get s⟩
    exact List.mem_product.mpr ⟨hmem _ (List.get_mem s i), List.mem_finRange _⟩

abbrev Rule (V : Type*) (k : ℕ) :=
  List (V × Fin k) → ℕ → List (V × Fin k) → V → Fin k

/-- Expand every allowed block sample, append this rule's chosen vertex labels,
then enumerate the remaining blocks with the updated prefix. -/
def enumerate (rule : Rule V k) (t : ℕ) (p : List (V × Fin k)) :
    List (List V) → List (List (V × Fin k))
  | [] => [[]]
  | b :: bs => (sampleOptions k t bs.flatten).flatMap fun s =>
      let tagged := b.map (tag (rule p bs.flatten.length s))
      (enumerate rule t (p ++ tagged) bs).map (tagged ++ ·)

theorem mem_enumerate (rule : Rule V k) (t : ℕ) (p : List (V × Fin k))
    (blocks : List (List V)) (out : List (V × Fin k)) :
    out ∈ enumerate rule t p blocks ↔ Branch rule t p blocks out := by
  induction blocks generalizing p out with
  | nil =>
    constructor
    · intro h
      have : out = [] := by simpa [enumerate] using h
      exact this ▸ Branch.nil p
    · intro h
      cases h
      simp [enumerate]
  | cons b bs ih =>
    constructor
    · intro hout
      obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp hout
      obtain ⟨rest, hr, rfl⟩ := List.mem_map.mp h
      exact .cons ((mem_sampleOptions t _ _).mp hs) ((ih _ _).mp hr)
    · intro h
      cases h with
      | cons hs htail =>
        exact List.mem_flatMap.mpr ⟨_, (mem_sampleOptions t _ _).mpr hs,
          List.mem_map.mpr ⟨_, (ih _ _).mpr htail, rfl⟩⟩

theorem branch_vertices (rule : Rule V k) (t : ℕ) {p : List (V × Fin k)}
    {blocks : List (List V)} {out : List (V × Fin k)} (h : Branch rule t p blocks out) :
    out.map Prod.fst = blocks.flatten := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [List.map_append, List.map_map, Function.comp_def, tag, ih]

/-- The implementation scans the true costs of every enumerated candidate. -/
def solve [NeZero k] (t : ℕ) (p : List (V × Fin k)) (blocks : List (List V)) :
    List (V × Fin k) :=
  least (fun out => pairCost penalty (p ++ out)) [] (enumerate (greedy penalty t) t p blocks)

theorem solve_spec [NeZero k] (hunit : ∀ x y, 0 ≤ penalty x y ∧ penalty x y ≤ 1)
    (t : ℕ) (ht : 0 < t) (p : List (V × Fin k)) (blocks : List (List V))
    (refLabel : V → Fin k) :
    (solve penalty t p blocks).map Prod.fst = blocks.flatten ∧
      pairCost penalty (p ++ solve penalty t p blocks) ≤
        pairCost penalty (p ++ blocks.flatten.map (tag refLabel)) + budget k t blocks := by
  obtain ⟨out, hbranch, hbound⟩ :=
    good_branch penalty (greedy penalty t) hunit t ht (greedy_min penalty t) refLabel p blocks
  have hout := (mem_enumerate _ _ _ _ _).mpr hbranch
  have hleast := least_spec (fun x => pairCost penalty (p ++ x)) [] hout
  exact ⟨branch_vertices _ _ ((mem_enumerate _ _ _ _ _).mp hleast.1),
    hleast.2.trans (by simpa using hbound)⟩

theorem length_sampleOptions (k t : ℕ) (vs : List V) :
    (sampleOptions k t vs).length = (vs.length * k) ^ (if vs.isEmpty then 0 else t^2) := by
  simp [sampleOptions, length_samples, List.length_product]

def count (k t : ℕ) : List (List V) → ℕ
  | [] => 1
  | _ :: bs => (sampleOptions k t bs.flatten).length * count k t bs

theorem length_enumerate (rule : Rule V k) (t : ℕ) (p : List (V × Fin k)) (blocks : List (List V)) :
    (enumerate rule t p blocks).length = count k t blocks := by
  induction blocks generalizing p with
  | nil => rfl
  | cons b bs ih =>
    unfold enumerate count
    generalize sampleOptions k t bs.flatten = options
    induction options with
    | nil => simp
    | cons s ss hs =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, ih, hs,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Bound all leaves, with duplicates counted, for any decomposition of at most n vertices. -/
theorem count_bound (k t n : ℕ) (blocks : List (List V)) (h : blocks.flatten.length ≤ n) :
    count k t blocks ≤ (max 1 (n*k)) ^ (blocks.length * t^2) := by
  induction blocks with
  | nil => simp [count]
  | cons b bs ih =>
    have htail : bs.flatten.length ≤ n := by
      simp only [List.flatten_cons, List.length_append] at h
      omega
    have hone : 0 < max 1 (n*k) := by omega
    have hbase : bs.flatten.length * k ≤ max 1 (n*k) :=
      (Nat.mul_le_mul_right k htail).trans (Nat.le_max_right _ _)
    have hlocal : (sampleOptions k t bs.flatten).length ≤ (max 1 (n*k))^(t^2) := by
      rw [length_sampleOptions]
      split
      · simp only [pow_zero]
        exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hone))
      · exact Nat.pow_le_pow_left hbase _
    calc
      count k t (b :: bs) ≤ (max 1 (n*k))^(t^2) * (max 1 (n*k))^(bs.length*t^2) :=
        Nat.mul_le_mul hlocal (ih htail)
      _ = _ := by rw [← pow_add, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

end TournamentBranchEnumeration

end

-- Source module: TournamentBlockBudget
section

namespace TournamentBlockBudget

open TournamentSamplingStep

variable {V : Type*}

def pairs : List (List V) → ℕ
  | [] => 0
  | b :: bs => b.length.choose 2 + pairs bs

def crossWeight : List (List V) → ℚ
  | [] => 0
  | b :: bs => (b.length : ℚ) * bs.flatten.length + crossWeight bs

theorem pairs_twice_le (blocks : List (List V)) (q : ℕ)
    (h : ∀ b ∈ blocks, b.length ≤ q + 1) :
    pairs blocks * 2 ≤ blocks.flatten.length * q := by
  induction blocks with
  | nil => simp [pairs]
  | cons b bs ih =>
    have hb : b.length.choose 2 * 2 ≤ b.length * q := by
      rw [Nat.choose_two_right]
      exact (Nat.div_mul_le_self _ _).trans
        (Nat.mul_le_mul_left _ (Nat.sub_le_of_le_add (h b List.mem_cons_self)))
    have htail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [pairs, List.flatten_cons, List.length_append]
    nlinarith

theorem balanced_pairs_bound (blocks : List (List V)) {r : ℕ} (hr : 0 < r)
    (h : ∀ b ∈ blocks, b.length ≤ blocks.flatten.length / r + 1) :
    (pairs blocks : ℚ) ≤ (blocks.flatten.length : ℚ)^2 / (2 * r) := by
  have hp := pairs_twice_le blocks (blocks.flatten.length / r) h
  have hd := Nat.div_mul_le_self blocks.flatten.length r
  have hn : pairs blocks * 2 * r ≤ blocks.flatten.length ^ 2 := by
    have hmul := Nat.mul_le_mul_right r hp
    have hmul2 := Nat.mul_le_mul_left blocks.flatten.length hd
    nlinarith
  apply (le_div_iff₀ (by positivity : (0 : ℚ) < 2 * r)).2
  exact_mod_cast (by simpa only [Nat.mul_assoc] using hn :
    pairs blocks * (2 * r) ≤ blocks.flatten.length ^ 2)

theorem crossWeight_le_square (blocks : List (List V)) :
    2 * crossWeight blocks ≤ (blocks.flatten.length : ℚ)^2 := by
  induction blocks with
  | nil => simp [crossWeight]
  | cons b bs ih =>
    simp only [crossWeight, List.flatten_cons, List.length_append, Nat.cast_add]
    nlinarith [sq_nonneg (b.length : ℚ)]

theorem budget_eq (k t : ℕ) (blocks : List (List V)) :
    budget k t blocks = (k : ℚ) / t * crossWeight blocks + pairs blocks := by
  induction blocks with
  | nil => simp [budget, crossWeight, pairs]
  | cons b bs ih =>
    simp only [budget, crossWeight, pairs, Nat.cast_add, ih]
    ring

theorem budget_bound (k t : ℕ) (blocks : List (List V)) {r : ℕ} (hr : 0 < r)
    (h : ∀ b ∈ blocks, b.length ≤ blocks.flatten.length / r + 1) :
    budget k t blocks ≤
      (k : ℚ) * (blocks.flatten.length : ℚ)^2 / (2*t) +
      (blocks.flatten.length : ℚ)^2 / (2*r) := by
  rw [budget_eq]
  have hc : crossWeight blocks ≤ (blocks.flatten.length : ℚ)^2 / 2 := by
    linarith [crossWeight_le_square blocks]
  have hm := mul_le_mul_of_nonneg_left hc
    (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg t))
  have hp := balanced_pairs_bound blocks hr h
  calc
    _ ≤ (k : ℚ) / t * ((blocks.flatten.length : ℚ)^2 / 2) +
        (blocks.flatten.length : ℚ)^2 / (2*r) := add_le_add hm hp
    _ = _ := by ring

end TournamentBlockBudget

end

-- Source module: TournamentAccuracyParameters
section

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

end

-- Source module: TournamentBalancedBlocks
section

namespace TournamentBalancedBlocks

open TournamentBucketRanking

/-- The vertices assigned to bucket i, in increasing vertex-ID order. -/
def block (n : ℕ) {r : ℕ} (hr : 0 < r) (i : Fin r) : List (Fin n) :=
  (List.finRange n).filter (fun v => positionBucket hr v = i)

/-- The r position buckets, retaining empty buckets. -/
def blocks (n : ℕ) {r : ℕ} (hr : 0 < r) : List (List (Fin n)) :=
  (List.finRange r).map (block n hr)

theorem mem_block {n r : ℕ} (hr : 0 < r) (i : Fin r) (v : Fin n) :
    v ∈ block n hr i ↔ positionBucket hr v = i := by
  simp [block, List.mem_finRange]

theorem blocks_length (n : ℕ) {r : ℕ} (hr : 0 < r) : (blocks n hr).length = r := by
  simp [blocks]

theorem mem_flatten {n r : ℕ} (hr : 0 < r) (v : Fin n) : v ∈ (blocks n hr).flatten := by
  let i := positionBucket hr v
  exact List.mem_flatten.mpr ⟨block n hr i,
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, (mem_block hr i v).mpr rfl⟩

/-- Concatenating retains the strict ordering of the original enumeration. -/
theorem flatten_strictly_sorted (n : ℕ) {r : ℕ} (hr : 0 < r) :
    (blocks n hr).flatten.Pairwise (· < ·) := by
  apply List.pairwise_flatten.mpr
  constructor
  · intro b hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    exact (List.pairwise_lt_finRange n).filter _
  · apply List.pairwise_map.mpr
    apply (List.pairwise_lt_finRange r).imp
    intro i j hij u hu v hv
    have h : positionBucket hr u < positionBucket hr v := by
      simpa only [(mem_block hr i u).mp hu, (mem_block hr j v).mp hv] using hij
    exact lt_of_not_ge (fun hge => h.not_ge (positionBucket_monotone hr hge))

theorem flatten_nodup (n : ℕ) {r : ℕ} (hr : 0 < r) : (blocks n hr).flatten.Nodup :=
  (flatten_strictly_sorted n hr).imp (fun h => ne_of_lt h)

/-- The concatenation is exactly the increasing enumeration of all vertices. -/
theorem flatten_eq_finRange (n : ℕ) {r : ℕ} (hr : 0 < r) :
    (blocks n hr).flatten = List.finRange n := by
  apply List.Perm.eq_of_pairwise' ((flatten_strictly_sorted n hr).imp (fun h => le_of_lt h))
    (List.pairwise_le_finRange n)
  apply (List.perm_ext_iff_of_nodup (flatten_nodup n hr) (List.nodup_finRange n)).mpr
  exact fun v => ⟨fun _ => List.mem_finRange v, fun _ => mem_flatten hr v⟩

theorem flatten_length (n : ℕ) {r : ℕ} (hr : 0 < r) : (blocks n hr).flatten.length = n := by
  simp [flatten_eq_finRange]

theorem block_length_le (n : ℕ) {r : ℕ} (hr : 0 < r) (i : Fin r) :
    (block n hr i).length ≤ n / r + 1 := by
  have hn : (block n hr i).Nodup := (List.nodup_finRange n).filter _
  have hset : (block n hr i).toFinset = Finset.univ.filter (fun v => positionBucket hr v = i) := by
    ext v
    simp [mem_block]
  rw [← List.toFinset_card_of_nodup hn, hset]
  exact card_positionBucket_fiber_le (Equiv.refl (Fin n)) hr i

theorem length_le_of_mem_blocks {n r : ℕ} (hr : 0 < r) {b : List (Fin n)}
    (hb : b ∈ blocks n hr) : b.length ≤ n / r + 1 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
  exact block_length_le n hr i

/-- The sampling sweep's total error allowance specialized to the concrete blocks. -/
theorem budget_le (n k t : ℕ) {r : ℕ} (hr : 0 < r) :
    TournamentSamplingStep.budget k t (blocks n hr) ≤
      (k : ℚ) * (n : ℚ)^2 / (2*t) + (n : ℚ)^2 / (2*r) := by
  have h := TournamentBlockBudget.budget_bound k t (blocks n hr) hr
    (fun _ hb => by simpa only [flatten_length] using length_le_of_mem_blocks hr hb)
  simpa only [flatten_length] using h

end TournamentBalancedBlocks

end

-- Source module: TournamentOutputRanking
section

namespace TournamentOutputRanking

open TournamentSamplingStep TournamentBranchEnumeration TournamentBucketRanking

abbrev originalCost := @TournamentBucketCost.cost

variable {V : Type*} {n k : ℕ}

/-- Look up the label chosen for a vertex. Zero is the default on absent vertices. -/
def labelOf [DecidableEq V] [NeZero k] : List (V × Fin k) → V → Fin k
  | [], _ => 0
  | x :: xs, v => if v = x.1 then x.2 else labelOf xs v

theorem labelOf_mem [DecidableEq V] [NeZero k] (xs : List (V × Fin k))
    (hn : (xs.map Prod.fst).Nodup) {x : V × Fin k} (hx : x ∈ xs) :
    labelOf xs x.1 = x.2 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [labelOf]
    · have hne : x.1 ≠ y.1 := fun heq => hnot (heq ▸ List.mem_map_of_mem hx)
      simpa [labelOf, hne] using ih htail hx

theorem tagged_lookup [DecidableEq V] [NeZero k] (xs : List (V × Fin k))
    (hn : (xs.map Prod.fst).Nodup) : (xs.map Prod.fst).map (tag (labelOf xs)) = xs := by
  calc
    _ = xs.map id := by
      rw [List.map_map]
      exact List.map_congr_left fun x hx => Prod.ext rfl (labelOf_mem xs hn hx)
    _ = xs := List.map_id xs

variable (adj : Fin n → Fin n → Bool)

/-- The selected labels and their ranking are computed independently of any comparator. -/
def outputLabels (k : ℕ) [NeZero k] (t : ℕ) (blocks : List (List (Fin n))) : Fin n → Fin k :=
  labelOf (solve (tournamentPair adj) t [] blocks)

def outputRanking (k : ℕ) [NeZero k] (t : ℕ) (blocks : List (List (Fin n))) :
    Equiv.Perm (Fin n) := ranking (outputLabels adj k t blocks)

theorem output_eq_map [NeZero k] (t : ℕ) (ht : 0 < t) (blocks : List (List (Fin n)))
    (hn : blocks.flatten.Nodup) :
    solve (tournamentPair adj) t [] blocks = blocks.flatten.map (tag (outputLabels adj k t blocks)) := by
  let out := solve (tournamentPair adj (L := Fin k)) t [] blocks
  have hverts : out.map Prod.fst = blocks.flatten :=
    (solve_spec _ (tournamentPair_unit adj) t ht [] blocks (fun _ => (0 : Fin k))).1
  have hnodup : (out.map Prod.fst).Nodup := hverts ▸ hn
  exact (hverts ▸ tagged_lookup out hnodup).symm

/-- The rational cost of the actual selected list agrees with the exact original
natural-number cost of its permutation, for every full duplicate-free enumeration. -/
theorem output_cost_eq [NeZero k] (t : ℕ) (ht : 0 < t) (blocks : List (List (Fin n)))
    (hn : blocks.flatten.Nodup) (hall : ∀ v, v ∈ blocks.flatten) :
    pairCost (tournamentPair adj) (solve (tournamentPair adj (L := Fin k)) t [] blocks) =
      (originalCost adj (outputRanking adj k t blocks) : ℚ) := by
  rw [output_eq_map adj t ht blocks hn]
  exact TournamentPairCostBridge.pairCost_eq_cost_of_enumeration adj _ _ hn hall

theorem output_cost_le_labels [NeZero k] (t : ℕ) (ht : 0 < t) (blocks : List (List (Fin n)))
    (hn : blocks.flatten.Nodup) (hall : ∀ v, v ∈ blocks.flatten) (refLabel : Fin n → Fin k) :
    (originalCost adj (outputRanking adj k t blocks) : ℚ) ≤
      originalCost adj (ranking refLabel) + budget k t blocks := by
  have h := (solve_spec (tournamentPair adj) (tournamentPair_unit adj) t ht [] blocks refLabel).2
  simp only [List.nil_append] at h
  rw [output_cost_eq adj t ht blocks hn hall,
    TournamentPairCostBridge.pairCost_eq_cost_of_enumeration adj refLabel _ hn hall] at h
  exact h

/-- Against any permutation in the original problem, the computed ranking pays
the reference rounding loss plus the explicit budget of the supplied blocks. -/
theorem output_cost_le_perm [NeZero k] (t : ℕ) (ht : 0 < t) (blocks : List (List (Fin n)))
    (hn : blocks.flatten.Nodup) (hall : ∀ v, v ∈ blocks.flatten) (π : Equiv.Perm (Fin n)) :
    (originalCost adj (outputRanking adj k t blocks) : ℚ) ≤
      (originalCost adj π : ℚ) + (n : ℚ)^2 / (2*k) + budget k t blocks := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h := output_cost_le_labels adj t ht blocks hn hall (positionBucket hk ∘ π)
  exact h.trans (add_le_add (TournamentBucketRounding.cost_roundedRanking_le_rat adj π hk) le_rfl)

end TournamentOutputRanking

end

-- Source module: TournamentAdditiveAlgorithm
section

namespace TournamentAdditiveAlgorithm

open TournamentAccuracyParameters TournamentBalancedBlocks TournamentBranchEnumeration
open TournamentOutputRanking TournamentSamplingStep

local instance (δ : ℚ) : NeZero (buckets δ) := ⟨Nat.ne_of_gt (buckets_pos δ)⟩

/-- The deterministic map from a requested accuracy and an adjacency matrix
to a vertex ranking. It does not take a comparator or any external samples. -/
def algorithm (δ : ℚ) {n : ℕ} (adj : Fin n → Fin n → Bool) : Equiv.Perm (Fin n) :=
  outputRanking adj (buckets δ) (scale δ) (blocks n (buckets_pos δ))

/-- Against every comparator, the returned permutation's backward-arc count
has additive error at most δ n². The matrix may be arbitrary. -/
theorem additive_bound (δ : ℚ) (hδ : 0 < δ) {n : ℕ} (adj : Fin n → Fin n → Bool)
    (π : Equiv.Perm (Fin n)) :
    (TournamentBucketCost.cost adj (algorithm δ adj) : ℚ) ≤
      (TournamentBucketCost.cost adj π : ℚ) + δ * (n : ℚ)^2 := by
  have hraw := output_cost_le_perm (k := buckets δ) adj (scale δ) (scale_pos δ)
    (blocks n (buckets_pos δ)) (flatten_nodup n _) (mem_flatten _) π
  have hbudget := budget_le n (buckets δ) (scale δ) (buckets_pos δ)
  have htotal := total_error_bound δ hδ n
  unfold algorithm
  unfold originalCost at hraw
  linarith

/-- For each fixed accuracy, one natural-coefficient polynomial bounds the number of
complete candidates examined by the actual list enumeration, counting duplicates. -/
theorem candidate_count_polynomial (δ : ℚ) :
    ∃ p : Polynomial ℕ, ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
      (enumerate (greedy (tournamentPair adj (L := Fin (buckets δ))) (scale δ))
        (scale δ) [] (blocks n (buckets_pos δ))).length ≤ p.eval n := by
  refine ⟨(1 + Polynomial.X * Polynomial.C (buckets δ)) ^ (buckets δ * (scale δ)^2), ?_⟩
  intro n adj
  rw [length_enumerate]
  have h := count_bound (buckets δ) (scale δ) n (blocks n (buckets_pos δ)) (by rw [flatten_length])
  rw [blocks_length] at h
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]
  apply h.trans
  apply Nat.pow_le_pow_left
  omega

end TournamentAdditiveAlgorithm

end

-- Source module: TeammateTournamentLocal
section

-- Uses: lozeio, Left to Solve team notes 907590, 907592, 907593 (2026-12-02). Only the import path is adapted for local verification.


namespace TournamentLocal

open Equiv

/-- Delete the chosen vertex from the ranking, then reinsert it at the indicated rank. -/
def relocate {n : ℕ} (π : Perm (Fin n)) (u k : Fin n) : Perm (Fin n) :=
  match n with
  | 0 => π
  | _ + 1 => π.trans ((finSuccEquiv' (π u)).trans (finSuccEquiv' k).symm)

def SameOtherOrder {n : ℕ} (π σ : Perm (Fin n)) (u : Fin n) : Prop :=
  ∀ x y : Fin n, x ≠ u → y ≠ u → (σ x < σ y ↔ π x < π y)

theorem relocate_complete {n : ℕ} (π σ : Perm (Fin n)) (u : Fin n)
    (h : SameOtherOrder π σ u) : σ = relocate π u (σ u) := by
  cases n with
  | zero => exact Fin.elim0 u
  | succ n =>
    let vertex (i : Fin n) := π.symm ((π u).succAbove i)
    have rank (i : Fin n) : π (vertex i) = (π u).succAbove i := π.apply_symm_apply _
    have other (i : Fin n) : vertex i ≠ u := by
      intro e
      exact Fin.succAbove_ne (π u) i ((rank i).symm.trans (congrArg π e))
    let f (i : Fin n) := σ (vertex i)
    have mono : StrictMono f := by
      intro i j hij
      apply (h _ _ (other i) (other j)).2
      simpa only [rank] using (Fin.strictMono_succAbove (π u) hij)
    have ranges : Set.range f = Set.range (σ u).succAbove := by
      rw [Fin.range_succAbove]
      ext v
      change (∃ i, f i = v) ↔ v ≠ σ u
      constructor
      · rintro ⟨i, rfl⟩ eqv
        exact other i (σ.injective eqv)
      · intro hv
        have hh : σ.symm v ≠ u := by
          intro eqv
          exact hv ((σ.apply_symm_apply v).symm.trans (congrArg σ eqv))
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (π.injective.ne hh)
        exact ⟨i, by simp [f, vertex, hi]⟩
    have eqf := (mono.range_inj (Fin.strictMono_succAbove (σ u))).mp ranges
    ext x
    by_cases hx : x = u
    · subst x
      simp [relocate]
    · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (π.injective.ne hx)
      have hxv : x = vertex i := by simp [vertex, hi]
      have hs : σ x = (σ u).succAbove i := hxv ▸ congrFun eqf i
      simpa [relocate, ← hi] using congrArg Fin.val hs

end TournamentLocal

namespace TournamentLocal
open Equiv

theorem relocate_preserves {n : ℕ} (π : Perm (Fin n)) (u k : Fin n) :
    SameOtherOrder π (relocate π u k) u := by
  cases n with
  | zero => exact Fin.elim0 u
  | succ n =>
    intro x y hx hy
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (π.injective.ne hx)
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (π.injective.ne hy)
    simp [relocate, ← hi, ← hj]

/-- One relocation for each pair consisting of a vertex and its new index. -/
def candidates {n : ℕ} (π : Perm (Fin n)) : List (Perm (Fin n)) :=
  ((List.finRange n) ×ˢ (List.finRange n)).map fun (u, k) => relocate π u k

theorem candidate_count {n : ℕ} (π : Perm (Fin n)) : (candidates π).length = n*n := by
  simp [candidates, List.length_product]

theorem mem_candidates {n : ℕ} (π σ : Perm (Fin n)) :
    σ ∈ candidates π ↔ ∃ u, SameOtherOrder π σ u := by
  constructor
  · rintro h
    obtain ⟨⟨u,k⟩, _, h⟩ := List.mem_map.mp h
    exact ⟨u, h ▸ relocate_preserves π u k⟩
  · rintro ⟨u, hu⟩
    change σ ∈ List.map _ _
    apply List.mem_map.mpr
    exact ⟨(u, σ u), by simp, (relocate_complete π σ u hu).symm⟩

/-- Take the first strictly improving relocation, using a fixed scan order. -/
def improve {n : ℕ} (cost : Perm (Fin n) → ℕ) (π : Perm (Fin n)) :=
  (candidates π).find? fun σ => decide (cost σ < cost π)

def search {n : ℕ} (cost : Perm (Fin n) → ℕ) : ℕ → Perm (Fin n) → Perm (Fin n)
  | 0, π => π
  | k+1, π => match improve cost π with
    | none => π
    | some σ => search cost k σ

theorem search_spec {n : ℕ} (cost : Perm (Fin n) → ℕ) (fuel : ℕ)
    (π : Perm (Fin n)) (enough : cost π ≤ fuel) :
    cost (search cost fuel π) ≤ cost π ∧
    ∀ (u : Fin n) (σ : Perm (Fin n)), SameOtherOrder (search cost fuel π) σ u →
        cost (search cost fuel π) ≤ cost σ := by
  induction fuel generalizing π with
  | zero =>
    simp only [search]
    exact ⟨le_rfl, fun _ _ _ => enough.trans (Nat.zero_le _)⟩
  | succ fuel ih =>
    cases h : improve cost π with
    | none =>
      simp only [search, h]
      refine ⟨le_rfl, ?_⟩
      intro u σ ho
      have hmem := (mem_candidates π σ).mpr ⟨u, ho⟩
      have hno := List.find?_eq_none.mp h σ hmem
      simpa using hno
    | some σ =>
      have hb : decide (cost σ < cost π) = true :=
        List.find?_some (p := fun τ => decide (cost τ < cost π)) h
      have hlt : cost σ < cost π := of_decide_eq_true hb
      obtain ⟨hle, hmin⟩ := ih σ (by omega)
      simpa only [search, h] using And.intro (hle.trans hlt.le) hmin

end TournamentLocal

namespace TournamentLocal
open Equiv

/-- Ties between vertices of equal weight are broken by vertex number. -/
def key {n : ℕ} (w : Fin n → ℕ) : Fin n ↪ ℕ ×ₗ Fin n where
  toFun v := toLex (w v, v)
  inj' _ _ h := congrArg (fun x => (ofLex x).2) h

def keySet {n : ℕ} (w : Fin n → ℕ) := Finset.univ.map (key w)

theorem card_keySet {n : ℕ} (w : Fin n → ℕ) : (keySet w).card = n := by
  simp [keySet]

def keyEquiv {n : ℕ} (w : Fin n → ℕ) : Fin n ≃ ↥(keySet w) where
  toFun v := ⟨key w v, Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩
  invFun x := (ofLex x.val).2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x, hx⟩
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
    rfl

/-- The inverse of the sorted enumeration sends each vertex to its rank. -/
def rankBy {n : ℕ} (w : Fin n → ℕ) : Perm (Fin n) :=
  (keyEquiv w).trans ((keySet w).orderIsoOfFin (card_keySet w)).symm.toEquiv

theorem rankBy_sorted {n : ℕ} (w : Fin n → ℕ) (u v : Fin n)
    (h : rankBy w u < rankBy w v) : w u ≤ w v := by
  let e := (keySet w).orderIsoOfFin (card_keySet w)
  have hh := e.strictMono h
  change e (e.symm (keyEquiv w u)) < e (e.symm (keyEquiv w v)) at hh
  simp only [OrderIso.apply_symm_apply] at hh
  change toLex (w u, u) < toLex (w v, v) at hh
  exact (Prod.Lex.toLex_lt_toLex.mp hh).elim le_of_lt (fun h' => h'.1.le)

end TournamentLocal

namespace TournamentLocal
open Equiv OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments

def indegree {n : ℕ} (adj : Fin n → Fin n → Bool) (v : Fin n) :=
  (Finset.univ.filter fun u : Fin n => adj u v = true).card

theorem cost_le_square {n : ℕ} (adj : Fin n → Fin n → Bool) (π : Perm (Fin n)) :
    cost adj π ≤ n*n := by
  unfold cost
  simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin n × Fin n)))
    (fun e => adj e.1 e.2 = true ∧ π e.2 < π e.1)

/-- Start from indegree order and keep the first strict single-vertex improvement. -/
def localRank (input : Input) : Perm (Fin input.1) :=
  search (cost input.2) (input.1*input.1) (rankBy (indegree input.2))

def localAnswer (input : Input) : List ℕ := List.ofFn fun v => ((localRank input) v).val

theorem preprocessor_correct (input : Input) :
    ∃ π_loc π_deg : Perm (Fin input.1),
      localAnswer input = List.ofFn (fun v : Fin input.1 => (π_loc v).val) ∧
      cost input.2 π_loc ≤ cost input.2 π_deg ∧
      (∀ u v : Fin input.1, π_deg u < π_deg v → indegree input.2 u ≤ indegree input.2 v) ∧
      ∀ (u : Fin input.1) (π' : Perm (Fin input.1)),
        (∀ x y : Fin input.1, x ≠ u → y ≠ u → (π' x < π' y ↔ π_loc x < π_loc y)) →
          cost input.2 π_loc ≤ cost input.2 π' := by
  let π := rankBy (indegree input.2)
  have h := search_spec (cost input.2) (input.1*input.1) π (cost_le_square _ _)
  exact ⟨localRank input, π, rfl, h.1, rankBy_sorted _, h.2⟩

end TournamentLocal

end

-- Source module: TournamentIntervalDPPinnedCheck
section

-- Credit: @csjune (formalizing Claire Mathieu and Warren Schudy, How to Rank with Fewer Errors:
--   A PTAS for Feedback Arc Set in Tournaments, STOC 2007 / J. ACM, deterministic Section 6, and
--   Don Coppersmith, Lisa Fleischer, and Atri Rudra, SODA 2006; thanks to @anywheredoor for
--   desk notes #793772 and #794354 on the interval-memoization interface)

open scoped BigOperators

namespace OMA.R_opg_ptas_for_feedback_arc_set_in_tournaments_R1

open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments

/-! ### 1. Basic Tournament & Cost Lemmas -/

lemma isTournament_irrefl_adj {n : ℕ} {adj : Fin n → Fin n → Bool}
    (ht : IsTournament ⟨n, adj⟩) (u : Fin n) : adj u u = false :=
  ht.1 u

lemma isTournament_antisymm_adj {n : ℕ} {adj : Fin n → Fin n → Bool}
    (ht : IsTournament ⟨n, adj⟩) {u v : Fin n} (huv : u ≠ v) :
    adj u v = !(adj v u) :=
  ht.2 u v huv

lemma isTournament_sub {n : ℕ} {adj : Fin n → Fin n → Bool}
    (ht : IsTournament ⟨n, adj⟩) {m : ℕ} (emb : Fin m ↪ Fin n) :
    IsTournament ⟨m, fun i j => adj (emb i) (emb j)⟩ :=
  ⟨fun i => ht.1 (emb i), fun i j hij => ht.2 (emb i) (emb j) (emb.injective.ne hij)⟩

lemma cost_conj {n : ℕ} (adj : Fin n → Fin n → Bool) (π τ : Equiv.Perm (Fin n)) :
    cost adj (π.trans τ) = cost (fun i j => adj (π.symm i) (π.symm j)) τ := by
  unfold cost
  refine Finset.card_bij (fun e _ => (π e.1, π e.2)) ?_ ?_ ?_
  · intro ⟨u, v⟩ h
    have h' := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Equiv.trans_apply] using h'⟩
  · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (π.injective h.1) (π.injective h.2)
  · intro ⟨i, j⟩ h
    have h' := (Finset.mem_filter.mp h).2
    refine ⟨(π.symm i, π.symm j), ?_, by simp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Equiv.trans_apply] using h'⟩

/-! ### 2. Diaconis-Graham Double Inequality (`K ≤ F ≤ 2 K`) -/

lemma rank_eq_card_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    (σ v).val = (Finset.univ.filter (fun u : Fin n => σ u < σ v)).card := by
  have hbij : (Finset.univ.filter (fun u : Fin n => σ u < σ v)).card =
      (Finset.univ.filter (fun i : Fin n => i < σ v)).card := by
    refine Finset.card_bij (fun u _ => σ u) ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu
    · intro u₁ _ u₂ _ h; exact σ.injective h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨σ.symm i, by simp [hi], by simp⟩
  rw [hbij]
  have hcard : (Finset.univ.filter (fun i : Fin n => i < σ v)) = Finset.Iio (σ v) := by
    ext i; simp
  rw [hcard, Fin.card_Iio]

lemma natAbs_card_sub_le_symmDiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    Int.natAbs ((A.card : ℤ) - (B.card : ℤ)) ≤
      (A \ B).card + (B \ A).card := by
  have hdA : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
  have hA : A.card = (A \ B).card + (A ∩ B).card := by
    rw [← Finset.card_union_of_disjoint hdA, Finset.sdiff_union_inter]
  have hdB : Disjoint (B \ A) (B ∩ A) := Finset.disjoint_sdiff_inter B A
  have hB : B.card = (B \ A).card + (A ∩ B).card := by
    rw [Finset.inter_comm, ← Finset.card_union_of_disjoint hdB, Finset.sdiff_union_inter]
  omega

/-- Right Diaconis-Graham inequality: `∑ v, |σ v - ρ v| ≤ 2 * K(σ, ρ)`. -/
lemma footrule_le_two_kendallTau {n : ℕ} (σ ρ : Equiv.Perm (Fin n)) :
    (∑ v : Fin n, Int.natAbs ((σ v : ℤ) - (ρ v : ℤ))) ≤
      2 * ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => σ e.1 < σ e.2 ∧ ρ e.2 < ρ e.1)).card := by
  have hpoint : ∀ v : Fin n,
      Int.natAbs ((σ v : ℤ) - (ρ v : ℤ)) ≤
        (Finset.univ.filter (fun u : Fin n => σ u < σ v ∧ ρ v < ρ u)).card +
        (Finset.univ.filter (fun u : Fin n => ρ u < ρ v ∧ σ v < σ u)).card := by
    intro v
    let A := Finset.univ.filter (fun u : Fin n => σ u < σ v)
    let B := Finset.univ.filter (fun u : Fin n => ρ u < ρ v)
    have h1 : Int.natAbs ((σ v : ℤ) - (ρ v : ℤ)) ≤ (A \ B).card + (B \ A).card := by
      rw [rank_eq_card_lt σ v, rank_eq_card_lt ρ v]
      exact natAbs_card_sub_le_symmDiff A B
    have hAB : A \ B ⊆ Finset.univ.filter (fun u : Fin n => σ u < σ v ∧ ρ v < ρ u) := by
      intro u hu
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt] at hu ⊢
      refine ⟨hu.1, lt_of_le_of_ne hu.2 ?_⟩
      intro heq
      have huv : u = v := ρ.injective heq.symm
      subst huv
      exact lt_irrefl _ hu.1
    have hBA : B \ A ⊆ Finset.univ.filter (fun u : Fin n => ρ u < ρ v ∧ σ v < σ u) := by
      intro u hu
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt] at hu ⊢
      refine ⟨hu.1, lt_of_le_of_ne hu.2 ?_⟩
      intro heq
      have huv : u = v := σ.injective heq.symm
      subst huv
      exact lt_irrefl _ hu.1
    exact le_trans h1 (Nat.add_le_add (Finset.card_le_card hAB) (Finset.card_le_card hBA))
  let K := ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun e => σ e.1 < σ e.2 ∧ ρ e.2 < ρ e.1)).card
  change (∑ v : Fin n, Int.natAbs ((σ v : ℤ) - (ρ v : ℤ))) ≤ 2 * K
  calc ∑ v : Fin n, Int.natAbs ((σ v : ℤ) - (ρ v : ℤ))
      ≤ ∑ v : Fin n,
          ((Finset.univ.filter (fun u : Fin n => σ u < σ v ∧ ρ v < ρ u)).card +
           (Finset.univ.filter (fun u : Fin n => ρ u < ρ v ∧ σ v < σ u)).card) :=
        Finset.sum_le_sum (fun v _ => hpoint v)
    _ = (∑ v : Fin n, (Finset.univ.filter (fun u : Fin n => σ u < σ v ∧ ρ v < ρ u)).card) +
        (∑ v : Fin n, (Finset.univ.filter (fun u : Fin n => ρ u < ρ v ∧ σ v < σ u)).card) :=
        Finset.sum_add_distrib
    _ = K + K := by
        dsimp only [K]
        congr 1
        · rw [← Finset.card_sigma]
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro ⟨v, u⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
            exact hp
          · intro ⟨v₁, u₁⟩ _ ⟨v₂, u₂⟩ _ h
            simp only [Prod.mk.injEq] at h
            exact Sigma.ext h.2 (heq_of_eq h.1)
          · intro ⟨u, v⟩ hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact ⟨⟨v, u⟩, by simp [hp], rfl⟩
        · rw [← Finset.card_sigma]
          refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
          · intro ⟨v, u⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
            exact ⟨hp.2, hp.1⟩
          · intro ⟨v₁, u₁⟩ _ ⟨v₂, u₂⟩ _ h
            simp only [Prod.mk.injEq] at h
            exact Sigma.ext h.1 (heq_of_eq h.2)
          · intro ⟨v, u⟩ hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact ⟨⟨v, u⟩, by simp [hp.2, hp.1], rfl⟩
    _ = 2 * K := by omega

/-- Left Diaconis-Graham inequality against `1`: `K(τ, 1) ≤ F(τ, 1)`. -/
lemma kendallTau_one_le_footrule_one {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun e => τ e.1 < τ e.2 ∧ e.2 < e.1)).card ≤
      ∑ v : Fin n, Int.natAbs ((τ v : ℤ) - (v : ℤ)) := by
  suffices h : ∀ d : ℕ, ∀ τ : Equiv.Perm (Fin n),
      (Finset.univ.filter (fun i : Fin n => τ i ≠ i)).card ≤ d →
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun e => τ e.1 < τ e.2 ∧ e.2 < e.1)).card ≤
        ∑ v : Fin n, Int.natAbs ((τ v : ℤ) - (v : ℤ)) by
    exact h _ τ le_rfl
  intro d
  induction d with
  | zero =>
    intro τ hd
    have hfix : ∀ i : Fin n, τ i = i := by
      intro i
      by_contra hne
      have hpos : 0 < (Finset.univ.filter (fun j : Fin n => τ j ≠ j)).card :=
        Finset.card_pos.mpr ⟨i, by simp [hne]⟩
      omega
    have hK : ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => τ e.1 < τ e.2 ∧ e.2 < e.1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨i, j⟩ _
      simp only [hfix, not_and]
      intro hij hji
      exact absurd (lt_trans hij hji) (lt_irrefl _)
    omega
  | succ d ih =>
    intro τ hd
    let S := Finset.univ.filter (fun i : Fin n => τ i ≠ i)
    have hdS : S.card ≤ d + 1 := hd
    by_cases hS : S.Nonempty
    · let r : Fin n := S.min' hS
      have hr_mem : r ∈ S := Finset.min'_mem S hS
      have hr_ne : τ r ≠ r := (Finset.mem_filter.mp hr_mem).2
      have h_lt_fix : ∀ i : Fin n, i < r → τ i = i := by
        intro i hi
        by_contra hne
        exact not_le_of_gt hi (Finset.min'_le S i (by simp [S, hne]))
      have hr_lt_tr : r < τ r := by
        rcases lt_trichotomy (τ r) r with hlt | heq | hgt
        · exact absurd (τ.injective (by rw [h_lt_fix (τ r) hlt])) hr_ne
        · exact absurd heq hr_ne
        · exact hgt
      let u : Fin n := τ.symm r
      have htu : τ u = r := Equiv.apply_symm_apply τ r
      have hr_lt_u : r < u := by
        rcases lt_trichotomy u r with hlt | heq | hgt
        · exfalso
          have hfix := h_lt_fix u hlt
          rw [htu] at hfix
          exact (ne_of_lt hlt) hfix.symm
        · exfalso
          rw [heq] at htu
          exact hr_ne htu
        · exact hgt
      let τ' : Equiv.Perm (Fin n) := (Equiv.swap r u).trans τ
      have hτ'_r : τ' r = r := by simp [τ', Equiv.swap_apply_left, htu]
      have hτ'_u : τ' u = τ r := by simp [τ', Equiv.swap_apply_right]
      have hτ'_other : ∀ x : Fin n, x ≠ r → x ≠ u → τ' x = τ x := by
        intro x hxr hxu
        simp [τ', Equiv.swap_apply_of_ne_of_ne hxr hxu]
      have hS'_sub : Finset.univ.filter (fun i : Fin n => τ' i ≠ i) ⊆ S.erase r := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxr : x ≠ r := fun h => by subst h; exact hx hτ'_r
        refine Finset.mem_erase.mpr ⟨hxr, ?_⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro htx
        by_cases hxu : x = u
        · rw [hxu] at htx
          rw [htu] at htx
          exact (ne_of_lt hr_lt_u) htx
        · exact hx (by rw [hτ'_other x hxr hxu, htx])
      have hd' : (Finset.univ.filter (fun i : Fin n => τ' i ≠ i)).card ≤ d := by
        have h1 := Finset.card_le_card hS'_sub
        have h2 := Finset.card_erase_of_mem hr_mem
        have hpos : 0 < S.card := Finset.card_pos.mpr hS
        omega
      have hih := ih τ' hd'
      have hF_diff :
          ((∑ v : Fin n, Int.natAbs ((τ' v : ℤ) - (v : ℤ)) : ℕ) : ℤ) +
            2 * min ((τ r : ℤ) - r) ((u : ℤ) - r) =
          ((∑ v : Fin n, Int.natAbs ((τ v : ℤ) - (v : ℤ)) : ℕ) : ℤ) := by
        have hsum_eq : ∀ f : Fin n → ℕ,
            (∑ v : Fin n, (f v : ℤ)) =
              (f r : ℤ) + (f u : ℤ) + ∑ v ∈ (Finset.univ.erase r).erase u, (f v : ℤ) := by
          intro f
          have hru : u ∈ Finset.univ.erase r :=
            Finset.mem_erase.mpr ⟨(ne_of_lt hr_lt_u).symm, Finset.mem_univ u⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
            ← Finset.add_sum_erase _ _ hru]
          ring
        simp only [Nat.cast_sum]
        rw [hsum_eq (fun v => Int.natAbs ((τ' v : ℤ) - (v : ℤ))),
          hsum_eq (fun v => Int.natAbs ((τ v : ℤ) - (v : ℤ)))]
        have hrest :
            (∑ v ∈ (Finset.univ.erase r).erase u,
              (Int.natAbs ((τ' v : ℤ) - (v : ℤ)) : ℤ)) =
            (∑ v ∈ (Finset.univ.erase r).erase u,
              (Int.natAbs ((τ v : ℤ) - (v : ℤ)) : ℤ)) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
          rw [hτ'_other v hv.2 hv.1]
        rw [hrest, hτ'_r, hτ'_u, htu]
        have h1 : (r : ℤ) < (τ r : ℤ) := by exact_mod_cast hr_lt_tr
        have h2 : (r : ℤ) < (u : ℤ) := by exact_mod_cast hr_lt_u
        omega
      let W := Finset.univ.filter (fun w : Fin n => r < w ∧ w < u ∧ τ w < τ r)
      have hW_le1 : W.card ≤ (u : ℕ) - (r : ℕ) - 1 := by
        have hsub : W.image Fin.val ⊆ Finset.Ioo (r : ℕ) (u : ℕ) := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact Finset.mem_Ioo.mpr ⟨hw.1, hw.2.1⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ioo] at hcard
        exact hcard
      have hW_le2 : W.card ≤ (τ r : ℕ) - (r : ℕ) - 1 := by
        let g : Fin n → ℕ := fun w => (τ w).val
        have hg_inj : Function.Injective g := Fin.val_injective.comp τ.injective
        have hsub : W.image g ⊆ Finset.Ioo (r : ℕ) (τ r : ℕ) := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
          simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          refine Finset.mem_Ioo.mpr ⟨?_, hw.2.2⟩
          rcases lt_trichotomy (τ w) r with hlt | heq | hgt
          · exfalso
            have hfix := h_lt_fix (τ w) hlt
            have htw : w = τ w := τ.injective (by rw [hfix])
            exact absurd (htw ▸ hlt) (not_lt_of_gt hw.1)
          · exfalso
            have hwu : w = u := τ.injective (heq.trans htu.symm)
            exact (ne_of_lt hw.2.1) hwu
          · exact hgt
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hg_inj, Nat.card_Ioo] at hcard
        exact hcard
      let Inv := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => τ e.1 < τ e.2 ∧ e.2 < e.1)
      let Inv' := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => τ' e.1 < τ' e.2 ∧ e.2 < e.1)
      let Rem := ({(u, r)} : Finset (Fin n × Fin n)) ∪
        W.image (fun w => (u, w)) ∪ W.image (fun w => (w, r))
      let Rest := Inv \ Rem
      have hRest_le : Rest.card ≤ Inv'.card := by
        let φ : Fin n × Fin n → Fin n × Fin n := fun e => if e.2 = r then (e.1, u) else e
        refine Finset.card_le_card_of_injOn φ ?_ ?_
        · intro ⟨x, y⟩ hxy
          simp only [Finset.mem_coe, Rest, Rem, Inv, Finset.mem_sdiff, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
            Prod.mk.injEq, not_or, not_exists, not_and] at hxy
          rcases hxy with ⟨⟨htxy, hyx⟩, ⟨⟨hne_ur, hnot_uw⟩, hnot_wr⟩⟩
          have hxr : x ≠ r := by
            intro h; subst h
            have hy_fix := h_lt_fix y hyx
            rw [hy_fix] at htxy
            exact absurd (lt_trans (lt_trans hyx hr_lt_tr) htxy) (lt_irrefl _)
          have hyu : y ≠ u := by
            intro h
            have htx_lt_r : τ x < r := by rw [h, htu] at htxy; exact htxy
            have hfix := h_lt_fix (τ x) htx_lt_r
            have hx_eq : x = τ x := τ.injective (by rw [hfix])
            have hux : u < x := by rw [← h]; exact hyx
            exact absurd (lt_trans hr_lt_u hux) (not_lt_of_gt (hx_eq ▸ htx_lt_r))
          simp only [Finset.mem_coe]
          by_cases hyr : y = r
          · subst hyr
            have hxu : x ≠ u := fun h => hne_ur h rfl
            have hux : u < x := by
              rcases lt_trichotomy x u with hlt | heq | hgt
              · exfalso
                exact hnot_wr x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx, hlt, htxy⟩) rfl rfl
              · exact absurd heq hxu
              · exact hgt
            simp only [φ, ↓reduceIte, Inv', Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hτ'_other x hxr hxu, hτ'_u]
            exact ⟨htxy, hux⟩
          · simp only [φ, if_neg hyr, Inv', Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hxu : x = u
            · have hy_lt_u : y < u := by rw [← hxu]; exact hyx
              have hty_gt_r : r < τ y := by rw [hxu, htu] at htxy; exact htxy
              have hry : r < y := by
                rcases lt_trichotomy y r with hlt | heq | hgt
                · exfalso
                  rw [h_lt_fix y hlt] at hty_gt_r
                  exact absurd (lt_trans hty_gt_r hlt) (lt_irrefl _)
                · exact absurd heq hyr
                · exact hgt
              have htr_lt_ty : τ r < τ y := by
                rcases lt_trichotomy (τ y) (τ r) with hlt | heq | hgt
                · exfalso
                  exact hnot_uw y
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hry, hy_lt_u, hlt⟩) hxu.symm rfl
                · exact absurd (τ.injective heq) hyr
                · exact hgt
              rw [hxu, hτ'_u, hτ'_other y hyr hyu]
              exact ⟨htr_lt_ty, hy_lt_u⟩
            · rw [hτ'_other x hxr hxu, hτ'_other y hyr hyu]
              exact ⟨htxy, hyx⟩
        · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
          have hyu_of_mem : ∀ {x y : Fin n}, (x, y) ∈ (Rest : Set (Fin n × Fin n)) → y ≠ u := by
            intro x y hmem h
            simp only [Finset.mem_coe, Rest, Finset.mem_sdiff, Inv, Finset.mem_filter,
              Finset.mem_univ, true_and] at hmem
            have htx_lt_r : τ x < r := by have := hmem.1.1; rwa [h, htu] at this
            have hfix := h_lt_fix (τ x) htx_lt_r
            have hx_eq : x = τ x := τ.injective (by rw [hfix])
            have hux : u < x := by have := hmem.1.2; rwa [h] at this
            exact absurd (lt_trans hr_lt_u hux) (not_lt_of_gt (hx_eq ▸ htx_lt_r))
          have hyu₁ := hyu_of_mem h₁
          have hyu₂ := hyu_of_mem h₂
          by_cases hy₁ : y₁ = r <;> by_cases hy₂ : y₂ = r <;>
            simp only [φ, hy₁, hy₂, ↓reduceIte, Prod.mk.injEq] at heq
          · exact Prod.ext heq.1 (hy₁.trans hy₂.symm)
          · exact absurd heq.2.symm hyu₂
          · exact absurd heq.2 hyu₁
          · exact Prod.ext heq.1 heq.2
      have hRem_le : Rem.card ≤ 1 + 2 * W.card := by
        have hc1 : ({(u, r)} : Finset (Fin n × Fin n)).card = 1 := Finset.card_singleton _
        have hc2 : (W.image (fun w => (u, w))).card ≤ W.card := Finset.card_image_le
        have hc3 : (W.image (fun w => (w, r))).card ≤ W.card := Finset.card_image_le
        calc Rem.card
            ≤ ({(u, r)} ∪ W.image (fun w => (u, w))).card +
                (W.image (fun w => (w, r))).card := Finset.card_union_le _ _
          _ ≤ ({(u, r)} : Finset (Fin n × Fin n)).card +
                (W.image (fun w => (u, w))).card + (W.image (fun w => (w, r))).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ 1 + 2 * W.card := by omega
      have hInv_le : Inv.card ≤ Rest.card + Rem.card := by
        have hsub : Inv ⊆ Rest ∪ Rem := by
          intro e he
          by_cases hrem : e ∈ Rem
          · exact Finset.mem_union_right _ hrem
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, hrem⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      change Inv.card ≤ ∑ v : Fin n, Int.natAbs ((τ v : ℤ) - (v : ℤ))
      change Inv'.card ≤ ∑ v : Fin n, Int.natAbs ((τ' v : ℤ) - (v : ℤ)) at hih
      have hr_lt_tr' : (r : ℕ) < (τ r : ℕ) := hr_lt_tr
      have hr_lt_u' : (r : ℕ) < (u : ℕ) := hr_lt_u
      omega
    · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      have hS0 : S.card = 0 := by rw [hEmpty]; rfl
      exact ih τ (by dsimp only [S] at hS0; omega)

/-- General left Diaconis-Graham inequality: `K(σ, ρ) ≤ F(σ, ρ)`. -/
lemma kendallTau_le_footrule {n : ℕ} (σ ρ : Equiv.Perm (Fin n)) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun e => σ e.1 < σ e.2 ∧ ρ e.2 < ρ e.1)).card ≤
      ∑ v : Fin n, Int.natAbs ((σ v : ℤ) - (ρ v : ℤ)) := by
  let τ : Equiv.Perm (Fin n) := ρ.symm.trans σ
  have hK : ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun e => σ e.1 < σ e.2 ∧ ρ e.2 < ρ e.1)).card =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun e => τ e.1 < τ e.2 ∧ e.2 < e.1)).card := by
    refine Finset.card_bij (fun e _ => (ρ e.1, ρ e.2)) ?_ ?_ ?_
    · intro ⟨u, v⟩ h
      have h' := (Finset.mem_filter.mp h).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [τ, Equiv.trans_apply] using h'⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (ρ.injective h.1) (ρ.injective h.2)
    · intro ⟨i, j⟩ h
      have h' := (Finset.mem_filter.mp h).2
      refine ⟨(ρ.symm i, ρ.symm j), ?_, by simp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [τ, Equiv.trans_apply] using h'⟩
  have hF : (∑ v : Fin n, Int.natAbs ((σ v : ℤ) - (ρ v : ℤ))) =
      ∑ i : Fin n, Int.natAbs ((τ i : ℤ) - (i : ℤ)) := by
    refine (Equiv.sum_comp ρ.symm
      (fun v => Int.natAbs ((σ v : ℤ) - (ρ v : ℤ)))).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [τ]
  rw [hK, hF]
  exact kendallTau_one_le_footrule_one τ

/-- On a tournament, `K(σ, ρ) ≤ cost adj σ + cost adj ρ`. -/
lemma kendallTau_le_cost_add_cost {n : ℕ} {adj : Fin n → Fin n → Bool}
    (ht : IsTournament ⟨n, adj⟩) (σ ρ : Equiv.Perm (Fin n)) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun e => σ e.1 < σ e.2 ∧ ρ e.2 < ρ e.1)).card ≤
      cost adj σ + cost adj ρ := by
  let D := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => σ e.1 < σ e.2 ∧ ρ e.2 < ρ e.1)
  let Bσ := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => adj e.1 e.2 = true ∧ σ e.2 < σ e.1)
  let Bρ := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => adj e.1 e.2 = true ∧ ρ e.2 < ρ e.1)
  let D₁ := D.filter (fun e => adj e.1 e.2 = true)
  let D₂ := D.filter (fun e => adj e.1 e.2 = false)
  have hpart : D.card = D₁.card + D₂.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [D₁, D₂, Finset.mem_union, Finset.mem_filter]
      cases adj e.1 e.2 <;> simp
    · rw [Finset.disjoint_filter]; intro e _ h1 h2; rw [h1] at h2; cases h2
  have h1 : D₁.card ≤ Bρ.card := by
    refine Finset.card_le_card fun e he => ?_
    simp only [D₁, D, Bρ, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨he.2, he.1.2⟩
  have h2 : D₂.card ≤ Bσ.card := by
    refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
    · intro ⟨u, v⟩ he
      simp only [Finset.mem_coe, D₂, D, Bσ, Finset.mem_filter, Finset.mem_univ,
        true_and, Prod.swap] at he ⊢
      have huv : u ≠ v := fun h => by subst h; exact lt_irrefl _ he.1.1
      have hvu : adj v u = true := by
        have hanti : adj u v = !(adj v u) := isTournament_antisymm_adj ht huv
        rw [he.2] at hanti
        cases hvu' : adj v u <;> simp [hvu'] at hanti ⊢
      exact ⟨hvu, he.1.1⟩
    · intro a _ b _ h; exact Prod.swap_injective h
  unfold cost
  change D.card ≤ Bσ.card + Bρ.card
  omega

/-- Coppersmith-Fleischer-Rudra Lemma 3: `cost adj ρ ≤ cost adj σ + K(σ, ρ)` on any digraph. -/
lemma cost_le_cost_add_kendallTau {n : ℕ} (adj : Fin n → Fin n → Bool)
    (σ ρ : Equiv.Perm (Fin n)) :
    cost adj ρ ≤ cost adj σ +
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => σ e.1 < σ e.2 ∧ ρ e.2 < ρ e.1)).card := by
  unfold cost
  let Bσ := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => adj e.1 e.2 = true ∧ σ e.2 < σ e.1)
  let Bρ := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => adj e.1 e.2 = true ∧ ρ e.2 < ρ e.1)
  let D := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => σ e.1 < σ e.2 ∧ ρ e.2 < ρ e.1)
  have hsub : Bρ ⊆ Bσ ∪ D := by
    intro ⟨u, v⟩ h
    simp only [Bρ, Bσ, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    rcases lt_trichotomy (σ u) (σ v) with hlt | heq | hgt
    · right; exact ⟨hlt, h.2⟩
    · exfalso
      have huv : u = v := σ.injective heq
      subst huv
      exact lt_irrefl _ h.2
    · left; exact ⟨h.1, hgt⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le Bσ D)

/-! ### 3. Coppersmith-Fleischer-Rudra 5-Approximation of Borda / Indegree Sort -/

/-- Coppersmith-Fleischer-Rudra Lemma 1:
`∑ v, |σ v - indeg v| ≤ 2 * cost adj σ` in any tournament. -/
lemma cfr_lemma1 {n : ℕ} {adj : Fin n → Fin n → Bool} (ht : IsTournament ⟨n, adj⟩)
    (σ : Equiv.Perm (Fin n)) :
    (∑ v : Fin n,
      Int.natAbs ((σ v : ℤ) - ((Finset.univ.filter (fun u : Fin n => adj u v = true)).card : ℤ))) ≤
      2 * cost adj σ := by
  have hpoint : ∀ v : Fin n,
      Int.natAbs ((σ v : ℤ) - ((Finset.univ.filter (fun u : Fin n => adj u v = true)).card : ℤ)) ≤
        (Finset.univ.filter (fun u : Fin n => σ u < σ v ∧ adj v u = true)).card +
        (Finset.univ.filter (fun u : Fin n => σ v < σ u ∧ adj u v = true)).card := by
    intro v
    let WL_in := (Finset.univ.filter (fun u : Fin n => σ u < σ v ∧ adj u v = true)).card
    let WL_out := (Finset.univ.filter (fun u : Fin n => σ u < σ v ∧ adj v u = true)).card
    let WR_in := (Finset.univ.filter (fun u : Fin n => σ v < σ u ∧ adj u v = true)).card
    have hindeg : (Finset.univ.filter (fun u : Fin n => adj u v = true)).card = WL_in + WR_in := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro huv
          have hne : u ≠ v := by
            intro h; subst h
            rw [isTournament_irrefl_adj ht u] at huv
            cases huv
          rcases lt_trichotomy (σ u) (σ v) with hlt | heq | hgt
          · left; exact ⟨hlt, huv⟩
          · exact absurd (σ.injective heq) hne
          · right; exact ⟨hgt, huv⟩
        · rintro (⟨_, huv⟩ | ⟨_, huv⟩) <;> exact huv
      · rw [Finset.disjoint_filter]
        intro u _ h1 h2
        exact absurd (lt_trans h1.1 h2.1) (lt_irrefl _)
    have hrank : (σ v).val = WL_in + WL_out := by
      rw [rank_eq_card_lt σ v, ← Finset.card_union_of_disjoint]
      · congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hlt
          have hne : u ≠ v := fun h => by subst h; exact lt_irrefl _ hlt
          have hanti : adj u v = !(adj v u) := isTournament_antisymm_adj ht hne
          cases hvu : adj v u
          · left; refine ⟨hlt, ?_⟩; rw [hvu] at hanti; exact hanti
          · right; exact ⟨hlt, rfl⟩
        · rintro (⟨hlt, _⟩ | ⟨hlt, _⟩) <;> exact hlt
      · rw [Finset.disjoint_filter]
        intro u _ h1 h2
        have hne : u ≠ v := fun h => by subst h; exact lt_irrefl _ h1.1
        have hanti : adj u v = !(adj v u) := isTournament_antisymm_adj ht hne
        rw [h1.2, h2.2] at hanti
        cases hanti
    change Int.natAbs ((σ v : ℤ) - _) ≤ WL_out + WR_in
    rw [hindeg]
    have hrv : ((σ v : ℤ)) = (WL_in : ℤ) + WL_out := by exact_mod_cast hrank
    rw [hrv]
    omega
  let B := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => adj e.1 e.2 = true ∧ σ e.2 < σ e.1)
  change (∑ v : Fin n, Int.natAbs _) ≤ 2 * B.card
  calc (∑ v : Fin n, Int.natAbs ((σ v : ℤ) - ((Finset.univ.filter (fun u => adj u v = true)).card : ℤ)))
      ≤ ∑ v : Fin n,
          ((Finset.univ.filter (fun u : Fin n => σ u < σ v ∧ adj v u = true)).card +
           (Finset.univ.filter (fun u : Fin n => σ v < σ u ∧ adj u v = true)).card) :=
        Finset.sum_le_sum (fun v _ => hpoint v)
    _ = (∑ v : Fin n, (Finset.univ.filter (fun u : Fin n => σ u < σ v ∧ adj v u = true)).card) +
        (∑ v : Fin n, (Finset.univ.filter (fun u : Fin n => σ v < σ u ∧ adj u v = true)).card) :=
        Finset.sum_add_distrib
    _ = B.card + B.card := by
        congr 1
        · rw [← Finset.card_sigma]
          refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
          · intro ⟨v, u⟩ hp
            simp only [B, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
            exact ⟨hp.2, hp.1⟩
          · intro ⟨v₁, u₁⟩ _ ⟨v₂, u₂⟩ _ h
            simp only [Prod.mk.injEq] at h
            exact Sigma.ext h.1 (heq_of_eq h.2)
          · intro ⟨v, u⟩ hp
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact ⟨⟨v, u⟩, by simp [hp.2, hp.1], rfl⟩
        · rw [← Finset.card_sigma]
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro ⟨v, u⟩ hp
            simp only [B, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
            exact ⟨hp.2, hp.1⟩
          · intro ⟨v₁, u₁⟩ _ ⟨v₂, u₂⟩ _ h
            simp only [Prod.mk.injEq] at h
            exact Sigma.ext h.2 (heq_of_eq h.1)
          · intro ⟨u, v⟩ hp
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact ⟨⟨v, u⟩, by simp [hp.2, hp.1], rfl⟩
    _ = 2 * B.card := by omega

/-- Coppersmith-Fleischer-Rudra Lemma 2 (L1 rearrangement inequality):
Any permutation `π_deg` that sorts `a : Fin n → ℤ` in non-decreasing order minimizes
`∑ v, |(σ v : ℤ) - a v|` over all `σ : Equiv.Perm (Fin n)`. -/
lemma cfr_lemma2 {n : ℕ} (a : Fin n → ℤ) (π_deg σ : Equiv.Perm (Fin n))
    (hdeg : ∀ u v : Fin n, π_deg u < π_deg v → a u ≤ a v) :
    (∑ v : Fin n, Int.natAbs ((π_deg v : ℤ) - a v)) ≤
      ∑ v : Fin n, Int.natAbs ((σ v : ℤ) - a v) := by
  let b : Fin n → ℤ := fun i => a (π_deg.symm i)
  have hb_mono : ∀ i j : Fin n, i < j → b i ≤ b j := by
    intro i j hij
    exact hdeg (π_deg.symm i) (π_deg.symm j) (by simpa using hij)
  have hrew : ∀ ρ : Equiv.Perm (Fin n),
      (∑ v : Fin n, Int.natAbs ((ρ v : ℤ) - a v)) =
        ∑ i : Fin n, Int.natAbs (((π_deg.symm.trans ρ) i : ℤ) - b i) := by
    intro ρ
    refine (Equiv.sum_comp π_deg.symm
      (fun v => Int.natAbs ((ρ v : ℤ) - a v))).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [b]
  rw [hrew π_deg, hrew σ]
  have hid' : ∀ i : Fin n, (π_deg.symm.trans π_deg) i = i := fun i => by simp
  suffices hmain : ∀ d : ℕ, ∀ τ : Equiv.Perm (Fin n),
      (Finset.univ.filter (fun i : Fin n => τ i ≠ i)).card ≤ d →
      (∑ i : Fin n, Int.natAbs ((i : ℤ) - b i)) ≤
        ∑ i : Fin n, Int.natAbs ((τ i : ℤ) - b i) by
    simpa [hid'] using hmain _ (π_deg.symm.trans σ) le_rfl
  intro d
  induction d with
  | zero =>
    intro τ hd
    have hfix : ∀ i : Fin n, τ i = i := by
      intro i
      by_contra hne
      have hpos : 0 < (Finset.univ.filter (fun j : Fin n => τ j ≠ j)).card :=
        Finset.card_pos.mpr ⟨i, by simp [hne]⟩
      omega
    simp [hfix]
  | succ d ih =>
    intro τ hd
    let S := Finset.univ.filter (fun i : Fin n => τ i ≠ i)
    have hdS : S.card ≤ d + 1 := hd
    by_cases hS : S.Nonempty
    · let r : Fin n := S.min' hS
      have hr_mem : r ∈ S := Finset.min'_mem S hS
      have hr_ne : τ r ≠ r := (Finset.mem_filter.mp hr_mem).2
      have h_lt_fix : ∀ i : Fin n, i < r → τ i = i := by
        intro i hi
        by_contra hne
        exact not_le_of_gt hi (Finset.min'_le S i (by simp [S, hne]))
      have hr_lt_tr : r < τ r := by
        rcases lt_trichotomy (τ r) r with hlt | heq | hgt
        · exact absurd (τ.injective (by rw [h_lt_fix (τ r) hlt])) hr_ne
        · exact absurd heq hr_ne
        · exact hgt
      let u : Fin n := τ.symm r
      have htu : τ u = r := Equiv.apply_symm_apply τ r
      have hr_lt_u : r < u := by
        rcases lt_trichotomy u r with hlt | heq | hgt
        · exfalso
          have hfix := h_lt_fix u hlt
          rw [htu] at hfix
          exact (ne_of_lt hlt) hfix.symm
        · exfalso
          rw [heq] at htu
          exact hr_ne htu
        · exact hgt
      have hbru : b r ≤ b u := hb_mono r u hr_lt_u
      let τ' : Equiv.Perm (Fin n) := (Equiv.swap r u).trans τ
      have hτ'_r : τ' r = r := by simp [τ', Equiv.swap_apply_left, htu]
      have hτ'_u : τ' u = τ r := by simp [τ', Equiv.swap_apply_right]
      have hτ'_other : ∀ x : Fin n, x ≠ r → x ≠ u → τ' x = τ x := by
        intro x hxr hxu; simp [τ', Equiv.swap_apply_of_ne_of_ne hxr hxu]
      have hS'_sub : Finset.univ.filter (fun i : Fin n => τ' i ≠ i) ⊆ S.erase r := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxr : x ≠ r := fun h => by subst h; exact hx hτ'_r
        refine Finset.mem_erase.mpr ⟨hxr, ?_⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro htx
        by_cases hxu : x = u
        · rw [hxu] at htx
          rw [htu] at htx
          exact (ne_of_lt hr_lt_u) htx
        · exact hx (by rw [hτ'_other x hxr hxu, htx])
      have hd' : (Finset.univ.filter (fun i : Fin n => τ' i ≠ i)).card ≤ d := by
        have h1 := Finset.card_le_card hS'_sub
        have h2 := Finset.card_erase_of_mem hr_mem
        have hpos : 0 < S.card := Finset.card_pos.mpr hS
        omega
      refine le_trans (ih τ' hd') ?_
      have hsum_eq : ∀ f : Fin n → ℕ,
          ∑ v : Fin n, f v = f r + f u + ∑ v ∈ (Finset.univ.erase r).erase u, f v := by
        intro f
        have hru : u ∈ Finset.univ.erase r :=
          Finset.mem_erase.mpr ⟨(ne_of_lt hr_lt_u).symm, Finset.mem_univ u⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
          ← Finset.add_sum_erase _ _ hru, add_assoc]
      rw [hsum_eq (fun v => Int.natAbs ((τ' v : ℤ) - b v)),
        hsum_eq (fun v => Int.natAbs ((τ v : ℤ) - b v))]
      have hrest :
          (∑ v ∈ (Finset.univ.erase r).erase u, Int.natAbs ((τ' v : ℤ) - b v)) =
          (∑ v ∈ (Finset.univ.erase r).erase u, Int.natAbs ((τ v : ℤ) - b v)) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
        rw [hτ'_other v hv.2 hv.1]
      rw [hrest, hτ'_r, hτ'_u, htu]
      have hpq : (r : ℤ) < (τ r : ℤ) := by exact_mod_cast hr_lt_tr
      omega
    · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      have hS0 : S.card = 0 := by rw [hEmpty]; rfl
      exact ih τ (by dsimp only [S] at hS0; omega)

/-- **Coppersmith-Fleischer-Rudra Theorem 1 (2006)**:
Any permutation `π_deg` sorting a tournament in non-decreasing order of indegree is a
5-approximation to every ranking `σ`: `cost adj π_deg ≤ 5 * cost adj σ`. -/
lemma cost_borda_le_five_mul_cost {n : ℕ} {adj : Fin n → Fin n → Bool}
    (ht : IsTournament ⟨n, adj⟩) (π_deg σ : Equiv.Perm (Fin n))
    (hdeg : ∀ u v : Fin n, π_deg u < π_deg v →
      (Finset.univ.filter (fun x : Fin n => adj x u = true)).card ≤
      (Finset.univ.filter (fun x : Fin n => adj x v = true)).card) :
    cost adj π_deg ≤ 5 * cost adj σ := by
  let indeg : Fin n → ℤ :=
    fun v => ((Finset.univ.filter (fun x : Fin n => adj x v = true)).card : ℤ)
  have hdegZ : ∀ u v : Fin n, π_deg u < π_deg v → indeg u ≤ indeg v := by
    intro u v huv
    dsimp only [indeg]
    exact_mod_cast hdeg u v huv
  have h1 : (∑ v : Fin n, Int.natAbs ((σ v : ℤ) - indeg v)) ≤ 2 * cost adj σ :=
    cfr_lemma1 ht σ
  have h2 : (∑ v : Fin n, Int.natAbs ((π_deg v : ℤ) - indeg v)) ≤
      ∑ v : Fin n, Int.natAbs ((σ v : ℤ) - indeg v) :=
    cfr_lemma2 indeg π_deg σ hdegZ
  have htri : (∑ v : Fin n, Int.natAbs ((σ v : ℤ) - (π_deg v : ℤ))) ≤
      (∑ v : Fin n, Int.natAbs ((σ v : ℤ) - indeg v)) +
      (∑ v : Fin n, Int.natAbs ((π_deg v : ℤ) - indeg v)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    omega
  have h3 := cost_le_cost_add_kendallTau adj σ π_deg
  have h4 := kendallTau_le_footrule σ π_deg
  omega

/-! ### 1. Block Concatenation & Respecting Split of Permutations -/

lemma exists_concatPerm {m k : ℕ} (hk : k ≤ m)
    (τ_L : Equiv.Perm (Fin k)) (τ_R : Equiv.Perm (Fin (m - k))) :
    ∃ τ_cat : Equiv.Perm (Fin m),
      (∀ i : Fin m, ∀ hi : i.val < k, (τ_cat i).val = (τ_L ⟨i.val, hi⟩).val) ∧
      (∀ i : Fin m, ∀ hi : k ≤ i.val,
        (τ_cat i).val = k + (τ_R ⟨i.val - k, by omega⟩).val) := by
  let toF : Fin m → Fin m := fun i =>
    if hi : i.val < k then
      ⟨(τ_L ⟨i.val, hi⟩).val, lt_of_lt_of_le (τ_L ⟨i.val, hi⟩).isLt hk⟩
    else
      ⟨k + (τ_R ⟨i.val - k, by omega⟩).val, by have := (τ_R ⟨i.val - k, by omega⟩).isLt; omega⟩
  let invF : Fin m → Fin m := fun j =>
    if hj : j.val < k then
      ⟨(τ_L.symm ⟨j.val, hj⟩).val, lt_of_lt_of_le (τ_L.symm ⟨j.val, hj⟩).isLt hk⟩
    else
      ⟨k + (τ_R.symm ⟨j.val - k, by omega⟩).val,
        by have := (τ_R.symm ⟨j.val - k, by omega⟩).isLt; omega⟩
  refine ⟨⟨toF, invF, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    ext
    by_cases hi : i.val < k
    · have h1 : (toF i).val < k := by
        dsimp [toF]; rw [dif_pos hi]; exact (τ_L ⟨i.val, hi⟩).isLt
      dsimp [invF, toF]
      rw [dif_pos h1]
      simp only [dif_pos hi, Fin.eta, Equiv.symm_apply_apply]
    · have h1 : ¬ (toF i).val < k := by
        dsimp [toF]; rw [dif_neg hi]; simp only [Fin.val_mk]; omega
      dsimp [invF, toF]
      rw [dif_neg h1]
      simp only [dif_neg hi, Fin.val_mk]
      have hsub : k + (τ_R ⟨i.val - k, by omega⟩).val - k =
          (τ_R ⟨i.val - k, by omega⟩).val := by omega
      have heq : (⟨k + (τ_R ⟨i.val - k, by omega⟩).val - k, by omega⟩ : Fin (m - k)) =
          τ_R ⟨i.val - k, by omega⟩ := Fin.ext hsub
      rw [heq, Equiv.symm_apply_apply]
      dsimp
      omega
  · intro j
    ext
    by_cases hj : j.val < k
    · have h1 : (invF j).val < k := by
        dsimp [invF]; rw [dif_pos hj]; exact (τ_L.symm ⟨j.val, hj⟩).isLt
      dsimp [toF, invF]
      rw [dif_pos h1]
      simp only [dif_pos hj, Fin.eta, Equiv.apply_symm_apply]
    · have h1 : ¬ (invF j).val < k := by
        dsimp [invF]; rw [dif_neg hj]; simp only [Fin.val_mk]; omega
      dsimp [toF, invF]
      rw [dif_neg h1]
      simp only [dif_neg hj, Fin.val_mk]
      have hsub : k + (τ_R.symm ⟨j.val - k, by omega⟩).val - k =
          (τ_R.symm ⟨j.val - k, by omega⟩).val := by omega
      have heq : (⟨k + (τ_R.symm ⟨j.val - k, by omega⟩).val - k, by omega⟩ : Fin (m - k)) =
          τ_R.symm ⟨j.val - k, by omega⟩ := Fin.ext hsub
      rw [heq, Equiv.apply_symm_apply]
      dsimp
      omega
  · intro i hi
    change (toF i).val = _
    dsimp [toF]; rw [dif_pos hi]
  · intro i hi
    have hnot : ¬ i.val < k := by omega
    change (toF i).val = _
    dsimp [toF]; rw [dif_neg hnot]

lemma exists_split_of_respects {m k : ℕ} (hk : k ≤ m) (π : Equiv.Perm (Fin m))
    (hresp : ∀ i : Fin m, (π i).val < k ↔ i.val < k) :
    ∃ (π_L : Equiv.Perm (Fin k)) (π_R : Equiv.Perm (Fin (m - k))),
      (∀ i : Fin m, ∀ hi : i.val < k, (π i).val = (π_L ⟨i.val, hi⟩).val) ∧
      (∀ i : Fin m, ∀ hi : k ≤ i.val,
        (π i).val = k + (π_R ⟨i.val - k, by omega⟩).val) := by
  have hsymm : ∀ j : Fin m, (π.symm j).val < k ↔ j.val < k := by
    intro j
    have h := hresp (π.symm j)
    simpa using h.symm
  let π_L : Equiv.Perm (Fin k) :=
    { toFun := fun i => ⟨(π ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).val,
        (hresp ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).mpr i.isLt⟩
      invFun := fun j => ⟨(π.symm ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).val,
        (hsymm ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).mpr j.isLt⟩
      left_inv := fun i => by ext; simp
      right_inv := fun j => by ext; simp }
  let π_R : Equiv.Perm (Fin (m - k)) :=
    { toFun := fun i => ⟨(π ⟨k + i.val, by omega⟩).val - k, by
        have h1 : ¬ (⟨k + i.val, by omega⟩ : Fin m).val < k := by simp
        have h2 : ¬ (π ⟨k + i.val, by omega⟩).val < k := mt (hresp _).mp h1
        have h3 := (π ⟨k + i.val, by omega⟩).isLt
        omega⟩
      invFun := fun j => ⟨(π.symm ⟨k + j.val, by omega⟩).val - k, by
        have h1 : ¬ (⟨k + j.val, by omega⟩ : Fin m).val < k := by simp
        have h2 : ¬ (π.symm ⟨k + j.val, by omega⟩).val < k := mt (hsymm _).mp h1
        have h3 := (π.symm ⟨k + j.val, by omega⟩).isLt
        omega⟩
      left_inv := fun i => by
        ext; dsimp
        have h1 : ¬ (⟨k + i.val, by omega⟩ : Fin m).val < k := by simp
        have h2 : ¬ (π ⟨k + i.val, by omega⟩).val < k := mt (hresp _).mp h1
        have heq : (⟨k + ((π ⟨k + i.val, by omega⟩).val - k), by omega⟩ : Fin m) =
            π ⟨k + i.val, by omega⟩ := by ext; dsimp; omega
        rw [heq, Equiv.symm_apply_apply]; dsimp; omega
      right_inv := fun j => by
        ext; dsimp
        have h1 : ¬ (⟨k + j.val, by omega⟩ : Fin m).val < k := by simp
        have h2 : ¬ (π.symm ⟨k + j.val, by omega⟩).val < k := mt (hsymm _).mp h1
        have heq : (⟨k + ((π.symm ⟨k + j.val, by omega⟩).val - k), by omega⟩ : Fin m) =
            π.symm ⟨k + j.val, by omega⟩ := by ext; dsimp; omega
        rw [heq, Equiv.apply_symm_apply]; dsimp; omega }
  refine ⟨π_L, π_R, ?_, ?_⟩
  · intro i hi; rfl
  · intro i hi
    dsimp [π_R]
    have hnot : ¬ i.val < k := by omega
    have hpi : ¬ (π i).val < k := mt (hresp i).mp hnot
    have hi_eq : (⟨k + (i.val - k), by omega⟩ : Fin m) = i := by ext; dsimp; omega
    rw [hi_eq]
    omega

/-! ### 2. Exact Two-Block Cut Cost Identity -/

lemma cost_concat_eq {m k : ℕ} (hk : k ≤ m) (adj : Fin m → Fin m → Bool)
    (τ_L : Equiv.Perm (Fin k)) (τ_R : Equiv.Perm (Fin (m - k)))
    (τ : Equiv.Perm (Fin m))
    (hL : ∀ i : Fin m, ∀ hi : i.val < k, (τ i).val = (τ_L ⟨i.val, hi⟩).val)
    (hR : ∀ i : Fin m, ∀ hi : k ≤ i.val,
      (τ i).val = k + (τ_R ⟨i.val - k, by omega⟩).val) :
    cost adj τ =
      cost (fun i j : Fin k => adj ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
        ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) τ_L +
      cost (fun i j : Fin (m - k) => adj ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩) τ_R +
      ((Finset.univ : Finset (Fin k × Fin (m - k))).filter
        (fun p => adj ⟨k + p.2.val, by omega⟩
          ⟨p.1.val, lt_of_lt_of_le p.1.isLt hk⟩ = true)).card := by
  let B := (Finset.univ : Finset (Fin m × Fin m)).filter
    (fun e => adj e.1 e.2 = true ∧ τ e.2 < τ e.1)
  let B_LL := B.filter (fun e => e.1.val < k ∧ e.2.val < k)
  let B_RR := B.filter (fun e => k ≤ e.1.val ∧ k ≤ e.2.val)
  let B_RL := B.filter (fun e => k ≤ e.1.val ∧ e.2.val < k)
  have hB_union : B = B_LL ∪ B_RR ∪ B_RL := by
    ext ⟨u, v⟩
    simp only [B, B_LL, B_RR, B_RL, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hadj, hlt⟩
      by_cases hu : u.val < k <;> by_cases hv : v.val < k
      · left; left; exact ⟨⟨hadj, hlt⟩, hu, hv⟩
      · exfalso
        have hv' : k ≤ v.val := by omega
        have htu := hL u hu
        have htv := hR v hv'
        have hul := (τ_L ⟨u.val, hu⟩).isLt
        have hlt_val : (τ v).val < (τ u).val := hlt
        omega
      · right; exact ⟨⟨hadj, hlt⟩, by omega, hv⟩
      · left; right; exact ⟨⟨hadj, hlt⟩, by omega, by omega⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hdisj1 : Disjoint B_LL B_RR := by
    rw [Finset.disjoint_filter]; intro e _ h1 h2; omega
  have hdisj2 : Disjoint (B_LL ∪ B_RR) B_RL := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩ <;> rw [Finset.disjoint_filter] <;> intro e _ h1 h2 <;> omega
  have hcardB : B.card = B_LL.card + B_RR.card + B_RL.card := by
    rw [hB_union, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have hcLL : B_LL.card =
      cost (fun i j : Fin k => adj ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
        ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) τ_L := by
    unfold cost
    refine Finset.card_bij (fun e he =>
      (⟨e.1.val, (Finset.mem_filter.mp he).2.1⟩, ⟨e.2.val, (Finset.mem_filter.mp he).2.2⟩))
      ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      simp only [B_LL, B, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rcases he with ⟨⟨hadj, hlt⟩, hu, hv⟩
      refine ⟨hadj, ?_⟩
      change (τ_L ⟨v.val, hv⟩).val < (τ_L ⟨u.val, hu⟩).val
      rw [← hL v hv, ← hL u hu]
      exact hlt
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    · intro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      refine ⟨(⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ⟨j.val, lt_of_lt_of_le j.isLt hk⟩), ?_, by simp⟩
      simp only [B_LL, B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_mk]
      refine ⟨⟨hij.1, ?_⟩, i.isLt, j.isLt⟩
      change (τ ⟨j.val, _⟩).val < (τ ⟨i.val, _⟩).val
      rw [hL _ j.isLt, hL _ i.isLt]
      exact hij.2
  have hcRR : B_RR.card =
      cost (fun i j : Fin (m - k) => adj ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩) τ_R := by
    unfold cost
    refine Finset.card_bij (fun e he =>
      (⟨e.1.val - k, by have := (Finset.mem_filter.mp he).2.1; omega⟩,
       ⟨e.2.val - k, by have := (Finset.mem_filter.mp he).2.2; omega⟩))
      ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      simp only [B_RR, B, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rcases he with ⟨⟨hadj, hlt⟩, hu, hv⟩
      have hu_eq : (⟨k + (u.val - k), by omega⟩ : Fin m) = u := by ext; dsimp; omega
      have hv_eq : (⟨k + (v.val - k), by omega⟩ : Fin m) = v := by ext; dsimp; omega
      rw [hu_eq, hv_eq]
      refine ⟨hadj, ?_⟩
      have htu := hR u hu
      have htv := hR v hv
      have hlt_val : (τ v).val < (τ u).val := hlt
      change (τ_R ⟨v.val - k, _⟩).val < (τ_R ⟨u.val - k, _⟩).val
      omega
    · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ h
      dsimp at h
      have hu₁ : k ≤ u₁.val := by simpa using (Finset.mem_filter.mp h₁).2.1
      have hv₁ : k ≤ v₁.val := by simpa using (Finset.mem_filter.mp h₁).2.2
      have hu₂ : k ≤ u₂.val := by simpa using (Finset.mem_filter.mp h₂).2.1
      have hv₂ : k ≤ v₂.val := by simpa using (Finset.mem_filter.mp h₂).2.2
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      ext <;> dsimp <;> omega
    · intro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      refine ⟨(⟨k + i.val, by omega⟩, ⟨k + j.val, by omega⟩), ?_, ?_⟩
      · simp only [B_RR, B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_mk]
        refine ⟨⟨hij.1, ?_⟩, by omega, by omega⟩
        change (τ ⟨k + j.val, _⟩).val < (τ ⟨k + i.val, _⟩).val
        rw [hR ⟨k + j.val, by omega⟩ (by simp),
          hR ⟨k + i.val, by omega⟩ (by simp)]
        have hij_val : (τ_R j).val < (τ_R i).val := hij.2
        have hi_sub : (⟨(⟨k + i.val, by omega⟩ : Fin m).val - k, by omega⟩ : Fin (m - k)) = i := by
          ext; simp
        have hj_sub : (⟨(⟨k + j.val, by omega⟩ : Fin m).val - k, by omega⟩ : Fin (m - k)) = j := by
          ext; simp
        rw [hi_sub, hj_sub]
        omega
      · ext <;> simp
  have hcRL : B_RL.card =
      ((Finset.univ : Finset (Fin k × Fin (m - k))).filter
        (fun p => adj ⟨k + p.2.val, by omega⟩
          ⟨p.1.val, lt_of_lt_of_le p.1.isLt hk⟩ = true)).card := by
    refine Finset.card_bij (fun e he =>
      (⟨e.2.val, (Finset.mem_filter.mp he).2.2⟩,
       ⟨e.1.val - k, by have := (Finset.mem_filter.mp he).2.1; omega⟩))
      ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      simp only [B_RL, B, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rcases he with ⟨⟨hadj, _⟩, hu, _⟩
      have hu_eq : (⟨k + (u.val - k), by omega⟩ : Fin m) = u := by ext; dsimp; omega
      rwa [hu_eq]
    · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ h
      dsimp at h
      have hu₁ : k ≤ u₁.val := by simpa using (Finset.mem_filter.mp h₁).2.1
      have hu₂ : k ≤ u₂.val := by simpa using (Finset.mem_filter.mp h₂).2.1
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      ext <;> dsimp <;> omega
    · intro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      refine ⟨(⟨k + j.val, by omega⟩, ⟨i.val, lt_of_lt_of_le i.isLt hk⟩), ?_, ?_⟩
      · simp only [B_RL, B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_mk]
        refine ⟨⟨hij, ?_⟩, by omega, i.isLt⟩
        change (τ ⟨i.val, _⟩).val < (τ ⟨k + j.val, _⟩).val
        rw [hL ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ i.isLt,
          hR ⟨k + j.val, by omega⟩ (by simp)]
        have hi_lt := (τ_L i).isLt
        omega
      · ext <;> simp
  change B.card = _
  rw [hcardB, hcLL, hcRR, hcRL]

/-- Corollary: `cost adj 1` equals `c_L + c_R + cross_arcs`, so `c_L + c_R ≤ c_S`. -/
lemma cost_one_split_eq {m k : ℕ} (hk : k ≤ m) (adj : Fin m → Fin m → Bool) :
    cost adj 1 =
      cost (fun i j : Fin k => adj ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
        ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) 1 +
      cost (fun i j : Fin (m - k) => adj ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩) 1 +
      ((Finset.univ : Finset (Fin k × Fin (m - k))).filter
        (fun p => adj ⟨k + p.2.val, by omega⟩
          ⟨p.1.val, lt_of_lt_of_le p.1.isLt hk⟩ = true)).card := by
  refine cost_concat_eq hk adj 1 1 1 (fun i _ => rfl) (fun i hi => ?_)
  simp only [Equiv.Perm.one_apply, Fin.val_mk]; omega

/-! ### 3. Contiguous-Interval Inheritance of Single-Vertex-Move Local Optimality -/

lemma interval_local_opt {n a m : ℕ} (ha : a + m ≤ n) (A : Fin n → Fin n → Bool)
    (hloc : ∀ (u : Fin n) (π' : Equiv.Perm (Fin n)),
      (∀ x y : Fin n, x ≠ u → y ≠ u → (π' x < π' y ↔ x < y)) →
      cost A 1 ≤ cost A π') :
    let sub : Fin m → Fin m → Bool :=
      fun i j => A ⟨a + i.val, by omega⟩ ⟨a + j.val, by omega⟩
    ∀ (u₀ : Fin m) (τ : Equiv.Perm (Fin m)),
      (∀ x y : Fin m, x ≠ u₀ → y ≠ u₀ → (τ x < τ y ↔ x < y)) →
      cost sub 1 ≤ cost sub τ := by
  intro sub u₀ τ hτ_ord
  let toF : Fin n → Fin n := fun idx =>
    if h1 : idx.val < a then idx
    else if h2 : idx.val < a + m then
      ⟨a + (τ ⟨idx.val - a, by omega⟩).val, by have := (τ ⟨idx.val - a, by omega⟩).isLt; omega⟩
    else idx
  let invF : Fin n → Fin n := fun idx =>
    if h1 : idx.val < a then idx
    else if h2 : idx.val < a + m then
      ⟨a + (τ.symm ⟨idx.val - a, by omega⟩).val,
        by have := (τ.symm ⟨idx.val - a, by omega⟩).isLt; omega⟩
    else idx
  let π' : Equiv.Perm (Fin n) :=
    { toFun := toF
      invFun := invF
      left_inv := fun idx => by
        ext
        by_cases h1 : idx.val < a
        · simp [invF, toF, h1]
        · by_cases h2 : idx.val < a + m
          · have ht1 : ¬ (toF idx).val < a := by
              dsimp [toF]; rw [dif_neg h1, dif_pos h2]; dsimp; omega
            have ht2 : (toF idx).val < a + m := by
              dsimp [toF]; rw [dif_neg h1, dif_pos h2]; dsimp
              have := (τ ⟨idx.val - a, by omega⟩).isLt; omega
            dsimp [invF, toF]
            rw [dif_neg ht1, dif_pos ht2]
            simp only [dif_neg h1, dif_pos h2]
            have heq : (⟨a + (τ ⟨idx.val - a, by omega⟩).val - a, by omega⟩ : Fin m) =
                τ ⟨idx.val - a, by omega⟩ := by ext; simp
            rw [heq, Equiv.symm_apply_apply]; dsimp; omega
          · have ht1 : ¬ (toF idx).val < a := by dsimp [toF]; rw [dif_neg h1, dif_neg h2]; exact h1
            have ht2 : ¬ (toF idx).val < a + m := by dsimp [toF]; rw [dif_neg h1, dif_neg h2]; exact h2
            dsimp [invF, toF]; rw [dif_neg ht1, dif_neg ht2, dif_neg h1, dif_neg h2]
      right_inv := fun idx => by
        ext
        by_cases h1 : idx.val < a
        · simp [toF, invF, h1]
        · by_cases h2 : idx.val < a + m
          · have ht1 : ¬ (invF idx).val < a := by
              dsimp [invF]; rw [dif_neg h1, dif_pos h2]; dsimp; omega
            have ht2 : (invF idx).val < a + m := by
              dsimp [invF]; rw [dif_neg h1, dif_pos h2]; dsimp
              have := (τ.symm ⟨idx.val - a, by omega⟩).isLt; omega
            dsimp [toF, invF]
            rw [dif_neg ht1, dif_pos ht2]
            simp only [dif_neg h1, dif_pos h2]
            have heq : (⟨a + (τ.symm ⟨idx.val - a, by omega⟩).val - a, by omega⟩ : Fin m) =
                τ.symm ⟨idx.val - a, by omega⟩ := by ext; simp
            rw [heq, Equiv.apply_symm_apply]; dsimp; omega
          · have ht1 : ¬ (invF idx).val < a := by dsimp [invF]; rw [dif_neg h1, dif_neg h2]; exact h1
            have ht2 : ¬ (invF idx).val < a + m := by dsimp [invF]; rw [dif_neg h1, dif_neg h2]; exact h2
            dsimp [toF, invF]; rw [dif_neg ht1, dif_neg ht2, dif_neg h1, dif_neg h2] }
  let u : Fin n := ⟨a + u₀.val, by omega⟩
  have hπ'_ord : ∀ x y : Fin n, x ≠ u → y ≠ u → (π' x < π' y ↔ x < y) := by
    intro x y hxu hyu
    change (toF x).val < (toF y).val ↔ x.val < y.val
    by_cases hx1 : x.val < a <;> by_cases hy1 : y.val < a
    · simp [toF, hx1, hy1]
    · by_cases hy2 : y.val < a + m
      · simp only [toF, dif_pos hx1, dif_neg hy1, dif_pos hy2, Fin.val_mk]; omega
      · simp [toF, hx1, hy1, hy2]
    · by_cases hx2 : x.val < a + m
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_pos hy1, Fin.val_mk]; omega
      · simp [toF, hx1, hx2, hy1]
    · by_cases hx2 : x.val < a + m <;> by_cases hy2 : y.val < a + m
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_pos hy2, Fin.val_mk]
        let x₀ : Fin m := ⟨x.val - a, by omega⟩
        let y₀ : Fin m := ⟨y.val - a, by omega⟩
        have hx₀ : x₀ ≠ u₀ := fun h => hxu (by
          ext; have := congr_arg Fin.val h; simp only [x₀, u, Fin.val_mk] at *; omega)
        have hy₀ : y₀ ≠ u₀ := fun h => hyu (by
          ext; have := congr_arg Fin.val h; simp only [y₀, u, Fin.val_mk] at *; omega)
        have hrel : (τ x₀).val < (τ y₀).val ↔ x₀.val < y₀.val := hτ_ord x₀ y₀ hx₀ hy₀
        simp only [x₀, y₀, Fin.val_mk] at hrel
        omega
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_neg hy2, Fin.val_mk]
        have := (τ ⟨x.val - a, by omega⟩).isLt
        omega
      · simp only [toF, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_pos hy2, Fin.val_mk]
        have := (τ ⟨y.val - a, by omega⟩).isLt
        omega
      · simp [toF, hx1, hx2, hy1, hy2]
  have hmain := hloc u π' hπ'_ord
  have hcost_decomp : ∀ (σ : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin m)),
      (∀ x : Fin n, x.val < a ∨ a + m ≤ x.val → σ x = x) →
      (∀ i : Fin m, σ ⟨a + i.val, by omega⟩ = ⟨a + (ρ i).val, by omega⟩) →
      cost A σ = cost sub ρ +
        ((Finset.univ : Finset (Fin n × Fin n)).filter
          (fun e => ¬((a ≤ e.1.val ∧ e.1.val < a + m) ∧ (a ≤ e.2.val ∧ e.2.val < a + m)) ∧
            A e.1 e.2 = true ∧ e.2 < e.1)).card := by
    intro σ ρ hout hin
    have hsigma_range : ∀ x : Fin n, a ≤ x.val ∧ x.val < a + m →
        a ≤ (σ x).val ∧ (σ x).val < a + m := by
      intro x hx
      have hx_eq : x = ⟨a + (x.val - a), by omega⟩ := by ext; dsimp; omega
      rw [hx_eq, hin ⟨x.val - a, by omega⟩]
      simp only [Fin.val_mk]
      have := (ρ ⟨x.val - a, by omega⟩).isLt
      omega
    let B := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => A e.1 e.2 = true ∧ σ e.2 < σ e.1)
    let Bin := B.filter (fun e => (a ≤ e.1.val ∧ e.1.val < a + m) ∧ (a ≤ e.2.val ∧ e.2.val < a + m))
    let Bout := B.filter (fun e => ¬((a ≤ e.1.val ∧ e.1.val < a + m) ∧ (a ≤ e.2.val ∧ e.2.val < a + m)))
    have hB_card : B.card = Bin.card + Bout.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e
        simp only [Bin, Bout, Finset.mem_union, Finset.mem_filter]
        by_cases hp : (a ≤ e.1.val ∧ e.1.val < a + m) ∧ (a ≤ e.2.val ∧ e.2.val < a + m) <;>
          simp [hp]
      · rw [Finset.disjoint_filter]; intro e _ h1 h2; exact h2 h1
    have hBin : Bin.card = cost sub ρ := by
      unfold cost
      refine Finset.card_bij (fun e he =>
        (⟨e.1.val - a, by have := (Finset.mem_filter.mp he).2.1; omega⟩,
         ⟨e.2.val - a, by have := (Finset.mem_filter.mp he).2.2; omega⟩))
        ?_ ?_ ?_
      · intro ⟨x, y⟩ he
        simp only [Bin, B, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        rcases he with ⟨⟨hA, hlt⟩, hx, hy⟩
        have hx_eq : (⟨a + (x.val - a), by omega⟩ : Fin n) = x := by ext; dsimp; omega
        have hy_eq : (⟨a + (y.val - a), by omega⟩ : Fin n) = y := by ext; dsimp; omega
        dsimp [sub]
        rw [hx_eq, hy_eq]
        refine ⟨hA, ?_⟩
        have hsx := hin ⟨x.val - a, by omega⟩
        have hsy := hin ⟨y.val - a, by omega⟩
        rw [hx_eq] at hsx; rw [hy_eq] at hsy
        have hlt_val : (σ y).val < (σ x).val := hlt
        rw [hsx, hsy] at hlt_val
        simp only [Fin.val_mk] at hlt_val
        exact Fin.lt_def.mpr (by omega)
      · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ h
        dsimp at h
        have hx₁ : a ≤ x₁.val ∧ x₁.val < a + m := by simpa using (Finset.mem_filter.mp h₁).2.1
        have hy₁ : a ≤ y₁.val ∧ y₁.val < a + m := by simpa using (Finset.mem_filter.mp h₁).2.2
        have hx₂ : a ≤ x₂.val ∧ x₂.val < a + m := by simpa using (Finset.mem_filter.mp h₂).2.1
        have hy₂ : a ≤ y₂.val ∧ y₂.val < a + m := by simpa using (Finset.mem_filter.mp h₂).2.2
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        ext <;> dsimp <;> omega
      · intro ⟨i, j⟩ hij
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
        refine ⟨(⟨a + i.val, by omega⟩, ⟨a + j.val, by omega⟩), ?_, ?_⟩
        · simp only [Bin, B, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_mk]
          refine ⟨⟨hij.1, ?_⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
          rw [hin i, hin j]
          have hij_val : (ρ j).val < (ρ i).val := hij.2
          exact Fin.lt_def.mpr (by simp only [Fin.val_mk]; omega)
        · ext <;> simp
    have hBout : Bout = (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => ¬((a ≤ e.1.val ∧ e.1.val < a + m) ∧ (a ≤ e.2.val ∧ e.2.val < a + m)) ∧
          A e.1 e.2 = true ∧ e.2 < e.1) := by
      ext ⟨x, y⟩
      simp only [Bout, B, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hA, hlt⟩, hnot⟩
        refine ⟨hnot, hA, ?_⟩
        have hlt_val : (σ y).val < (σ x).val := hlt
        by_cases hx : a ≤ x.val ∧ x.val < a + m
        · have hy_out : y.val < a ∨ a + m ≤ y.val := by omega
          rw [hout y hy_out] at hlt_val
          have hsx := hsigma_range x hx
          exact Fin.lt_def.mpr (by omega)
        · have hx_out : x.val < a ∨ a + m ≤ x.val := by omega
          rw [hout x hx_out] at hlt_val
          by_cases hy : a ≤ y.val ∧ y.val < a + m
          · have hsy := hsigma_range y hy
            exact Fin.lt_def.mpr (by omega)
          · have hy_out : y.val < a ∨ a + m ≤ y.val := by omega
            rw [hout y hy_out] at hlt_val
            exact Fin.lt_def.mpr hlt_val
      · rintro ⟨hnot, hA, hlt⟩
        refine ⟨⟨hA, ?_⟩, hnot⟩
        have hlt_val : y.val < x.val := hlt
        change (σ y).val < (σ x).val
        by_cases hx : a ≤ x.val ∧ x.val < a + m
        · have hy_out : y.val < a ∨ a + m ≤ y.val := by omega
          rw [hout y hy_out]
          have hsx := hsigma_range x hx
          omega
        · have hx_out : x.val < a ∨ a + m ≤ x.val := by omega
          rw [hout x hx_out]
          by_cases hy : a ≤ y.val ∧ y.val < a + m
          · have hsy := hsigma_range y hy
            omega
          · have hy_out : y.val < a ∨ a + m ≤ y.val := by omega
            rw [hout y hy_out]
            exact hlt_val
    change B.card = _
    rw [hB_card, hBin, hBout]
  have hc1 := hcost_decomp 1 1 (fun _ _ => rfl) (fun _ => rfl)
  have hc2 := hcost_decomp π' τ
    (fun x hx => by
      change toF x = x
      rcases hx with h1 | h2
      · dsimp [toF]; rw [dif_pos h1]
      · have h1 : ¬ x.val < a := by omega
        have h2' : ¬ x.val < a + m := by omega
        dsimp [toF]; rw [dif_neg h1, dif_neg h2'])
    (fun i => by
      change toF ⟨a + i.val, by omega⟩ = _
      have h1 : ¬ (⟨a + i.val, by omega⟩ : Fin n).val < a := by simp
      have h2 : (⟨a + i.val, by omega⟩ : Fin n).val < a + m := by simp [i.isLt]
      dsimp [toF]; rw [dif_neg h1, dif_pos h2]
      ext
      simp only [Fin.val_mk]
      have heq : (⟨a + i.val - a, by omega⟩ : Fin m) = i := by ext; simp
      rw [heq])
  omega

/-! ### 1. Ranking Extraction from Injective Integer Orderings -/

lemma exists_perm_order_cost {m : ℕ} (adj : Fin m → Fin m → Bool)
    (σ : Fin m → ℤ) (hσ : Function.Injective σ) :
    ∃ π : Equiv.Perm (Fin m),
      (∀ u v : Fin m, π u < π v ↔ σ u < σ v) ∧
      cost adj π =
        ((Finset.univ : Finset (Fin m × Fin m)).filter
          (fun e => adj e.1 e.2 = true ∧ σ e.2 < σ e.1)).card := by
  let s : Finset ℤ := Finset.univ.image σ
  have hs : s.card = m := by
    rw [Finset.card_image_of_injective _ hσ, Finset.card_fin]
  let e₁ : Fin m ≃ s := Equiv.ofBijective
    (fun u => ⟨σ u, Finset.mem_image_of_mem σ (Finset.mem_univ u)⟩)
    ⟨fun u v h => hσ (Subtype.ext_iff.mp h), fun ⟨y, hy⟩ => by
      rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩
      exact ⟨u, rfl⟩⟩
  let iso : s ≃o Fin m := (s.orderIsoOfFin hs).symm
  let π : Equiv.Perm (Fin m) := e₁.trans iso.toEquiv
  have hord : ∀ u v : Fin m, π u < π v ↔ σ u < σ v := by
    intro u v
    change iso (e₁ u) < iso (e₁ v) ↔ σ u < σ v
    rw [OrderIso.lt_iff_lt]
    rfl
  refine ⟨π, hord, ?_⟩
  unfold cost
  congr 1
  ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hord]

/-! ### 2. Unordered Pair Decomposition & Fast 3-Case Proof of Lemma 3.4 -/

lemma costOrd_eq_sum_lt {m : ℕ} (adj : Fin m → Fin m → Bool)
    (σ : Fin m → ℤ) (hσ_irrefl : ∀ u : Fin m, adj u u = false) :
    (((Finset.univ : Finset (Fin m × Fin m)).filter
      (fun e => adj e.1 e.2 = true ∧ σ e.2 < σ e.1)).card : ℤ) =
      ∑ e ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun e => e.1 < e.2),
        ((if adj e.1 e.2 = true ∧ σ e.2 < σ e.1 then (1 : ℤ) else 0) +
         (if adj e.2 e.1 = true ∧ σ e.1 < σ e.2 then (1 : ℤ) else 0)) := by
  let B := (Finset.univ : Finset (Fin m × Fin m)).filter
    (fun e => adj e.1 e.2 = true ∧ σ e.2 < σ e.1)
  let B₁ := B.filter (fun e => e.1 < e.2)
  let B₂ := B.filter (fun e => e.2 < e.1)
  have hB : B = B₁ ∪ B₂ := by
    ext ⟨u, v⟩
    simp only [B, B₁, B₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hadj, hlt⟩
      rcases lt_trichotomy u v with huv | rfl | hvu
      · left; exact ⟨⟨hadj, hlt⟩, huv⟩
      · rw [hσ_irrefl u] at hadj; cases hadj
      · right; exact ⟨⟨hadj, hlt⟩, hvu⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_filter]
    intro ⟨u, v⟩ _ h1 h2
    exact absurd (lt_trans h1 h2) (lt_irrefl _)
  have hcard : (B.card : ℤ) = (B₁.card : ℤ) + (B₂.card : ℤ) := by
    rw [hB, Finset.card_union_of_disjoint hdisj]; omega
  let Pairs := (Finset.univ : Finset (Fin m × Fin m)).filter (fun e => e.1 < e.2)
  have hc1 : (B₁.card : ℤ) =
      ∑ e ∈ Pairs, (if adj e.1 e.2 = true ∧ σ e.2 < σ e.1 then (1 : ℤ) else 0) := by
    have heq : B₁ = Pairs.filter (fun e => adj e.1 e.2 = true ∧ σ e.2 < σ e.1) := by
      ext e; simp [B₁, B, Pairs, and_comm, and_assoc]
    rw [heq, Finset.sum_boole]
  have hc2 : (B₂.card : ℤ) =
      ∑ e ∈ Pairs, (if adj e.2 e.1 = true ∧ σ e.1 < σ e.2 then (1 : ℤ) else 0) := by
    have hbij : B₂.card = (Pairs.filter (fun e => adj e.2 e.1 = true ∧ σ e.1 < σ e.2)).card := by
      refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
      · intro ⟨u, v⟩ h
        have h' := (Finset.mem_filter.mp h)
        have hB' := (Finset.mem_filter.mp h'.1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.2⟩, hB'⟩
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro ⟨u, v⟩ h
        have h' := Finset.mem_filter.mp h
        have hP := (Finset.mem_filter.mp h'.1).2
        refine ⟨(v, u), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.2⟩, hP⟩
    rw [hbij, Finset.sum_boole]
  change (B.card : ℤ) = _
  rw [hcard, hc1, hc2, ← Finset.sum_add_distrib]

/-- Helper for `pair_delta_bound`: if `x ≠ y`, `w x y` depends only on `decide (x < y)`. -/
lemma w_eq_of_lt_iff (f12 f21 x₁ y₁ x₂ y₂ : ℤ)
    (hne₁ : x₁ ≠ y₁) (hne₂ : x₂ ≠ y₂) (hiff : x₁ < y₁ ↔ x₂ < y₂) :
    (if y₁ < x₁ then f12 else 0) + (if x₁ < y₁ then f21 else 0) =
      (if y₂ < x₂ then f12 else 0) + (if x₂ < y₂ then f21 else 0) := by
  have hrev : y₁ < x₁ ↔ y₂ < x₂ := by omega
  by_cases h : x₁ < y₁
  · have h' : x₂ < y₂ := hiff.mp h
    have hn1 : ¬ y₁ < x₁ := by omega
    have hn2 : ¬ y₂ < x₂ := by omega
    simp [h, h', hn1, hn2]
  · have h' : ¬ x₂ < y₂ := mt hiff.mpr h
    have hp1 : y₁ < x₁ := by omega
    have hp2 : y₂ < x₂ := by omega
    simp [h, h', hp1, hp2]

/-- Fast 3-case cancellation for Mathieu-Schudy Lemma 3.4 (Figure 4). -/
lemma pair_delta_bound (au bu av bv c f12 f21 : ℤ)
    (hf12 : 0 ≤ f12 ∧ f12 ≤ 1) (hf21 : 0 ≤ f21 ∧ f21 ≤ 1)
    (hd1 : au ≠ av) (hd2 : au ≠ bv) (hd3 : bu ≠ av) (hd4 : bu ≠ bv)
    (hcu1 : au ≠ c) (hcu2 : bu ≠ c) (hcv1 : av ≠ c) (hcv2 : bv ≠ c) :
    let cr_u : Bool := decide ((au < c ∧ c < bu) ∨ (bu < c ∧ c < au))
    let cr_v : Bool := decide ((av < c ∧ c < bv) ∨ (bv < c ∧ c < av))
    let gu : ℤ := if cr_u = true then bu else au
    let gv : ℤ := if cr_v = true then bv else av
    let w (x y : ℤ) : ℤ := (if y < x then f12 else 0) + (if x < y then f21 else 0)
    let is_cross : Bool := decide (
      max (min au bu) (min av bv) < min (max au bu) (max av bv) ∧
      ¬(min au bu ≤ min av bv ∧ max av bv ≤ max au bu) ∧
      ¬(min av bv ≤ min au bu ∧ max au bu ≤ max av bv))
    let is_cut_cross : Prop := is_cross = true ∧ (cr_u = true ∨ cr_v = true)
    w gu gv - w au av -
      (if cr_u = true then w bu bv - w au bv else 0) -
      (if cr_v = true then w bu bv - w bu av else 0) ≤
      if is_cut_cross then 4 else 0 := by
  intro cr_u cr_v gu gv w is_cross is_cut_cross
  have hw_bounds : ∀ x y : ℤ, x ≠ y → 0 ≤ w x y ∧ w x y ≤ 1 := by
    intro x y hne
    dsimp [w]
    by_cases h : x < y
    · have hn : ¬ y < x := by omega
      simp [h, hn]; omega
    · have hp : y < x := by omega
      simp [h, hp]; omega
  have hgu_ne_gv : gu ≠ gv := by
    dsimp [gu, gv]
    cases cr_u <;> cases cr_v <;> simp [hd1, hd2, hd3, hd4]
  by_cases hcc : is_cut_cross
  · rw [if_pos hcc]
    have b1 := hw_bounds gu gv hgu_ne_gv
    have b2 := hw_bounds au av hd1
    have b3 := hw_bounds bu bv hd4
    have b4 := hw_bounds au bv hd2
    have b5 := hw_bounds bu av hd3
    cases cr_u <;> cases cr_v <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · rw [if_neg hcc]
    cases hcu : cr_u <;> cases hcv : cr_v
    · -- Case 1: neither `u` nor `v` crosses `c`!
      simp [gu, gv, hcu, hcv]
    · have hnot_cr : ¬ (
          max (min au bu) (min av bv) < min (max au bu) (max av bv) ∧
          ¬(min au bu ≤ min av bv ∧ max av bv ≤ max au bu) ∧
          ¬(min av bv ≤ min au bu ∧ max au bu ≤ max av bv)) := by
        intro hc
        exact hcc ⟨decide_eq_true hc, Or.inr hcv⟩
      have hcu_prop : ¬ ((au < c ∧ c < bu) ∨ (bu < c ∧ c < au)) := by
        simpa [cr_u] using hcu
      have hcv_prop : (av < c ∧ c < bv) ∨ (bv < c ∧ c < av) := by
        simpa [cr_v] using hcv
      have h1 : w au bv = w bu bv :=
        w_eq_of_lt_iff f12 f21 au bv bu bv hd2 hd4 (by omega)
      have h2 : w au av = w bu av :=
        w_eq_of_lt_iff f12 f21 au av bu av hd1 hd3 (by omega)
      simp only [gu, gv, hcu, hcv, Bool.false_eq_true, ↓reduceIte]
      linarith
    · have hnot_cr : ¬ (
          max (min au bu) (min av bv) < min (max au bu) (max av bv) ∧
          ¬(min au bu ≤ min av bv ∧ max av bv ≤ max au bu) ∧
          ¬(min av bv ≤ min au bu ∧ max au bu ≤ max av bv)) := by
        intro hc
        exact hcc ⟨decide_eq_true hc, Or.inl hcu⟩
      have hcu_prop : (au < c ∧ c < bu) ∨ (bu < c ∧ c < au) := by
        simpa [cr_u] using hcu
      have hcv_prop : ¬ ((av < c ∧ c < bv) ∨ (bv < c ∧ c < av)) := by
        simpa [cr_v] using hcv
      have h1 : w bu av = w bu bv :=
        w_eq_of_lt_iff f12 f21 bu av bu bv hd3 hd4 (by omega)
      have h2 : w au av = w au bv :=
        w_eq_of_lt_iff f12 f21 au av au bv hd1 hd2 (by omega)
      simp only [gu, gv, hcu, hcv, Bool.false_eq_true, ↓reduceIte]
      linarith
    · have hnot_cr : ¬ (
          max (min au bu) (min av bv) < min (max au bu) (max av bv) ∧
          ¬(min au bu ≤ min av bv ∧ max av bv ≤ max au bu) ∧
          ¬(min av bv ≤ min au bu ∧ max au bu ≤ max av bv)) := by
        intro hc
        exact hcc ⟨decide_eq_true hc, Or.inl hcu⟩
      have hcu_prop : (au < c ∧ c < bu) ∨ (bu < c ∧ c < au) := by
        simpa [cr_u] using hcu
      have hcv_prop : (av < c ∧ c < bv) ∨ (bv < c ∧ c < av) := by
        simpa [cr_v] using hcv
      have hnest : (min au bu ≤ min av bv ∧ max av bv ≤ max au bu) ∨
          (min av bv ≤ min au bu ∧ max au bu ≤ max av bv) := by
        omega
      simp only [gu, gv, hcu, hcv, ↓reduceIte]
      rcases hnest with hv_in_u | hu_in_v
      · have h1 : w bu av = w bu bv :=
          w_eq_of_lt_iff f12 f21 bu av bu bv hd3 hd4 (by omega)
        have h2 : w au av = w au bv :=
          w_eq_of_lt_iff f12 f21 au av au bv hd1 hd2 (by omega)
        linarith
      · have h1 : w au bv = w bu bv :=
          w_eq_of_lt_iff f12 f21 au bv bu bv hd2 hd4 (by omega)
        have h2 : w au av = w bu av :=
          w_eq_of_lt_iff f12 f21 au av bu av hd1 hd3 (by omega)
        linarith

/-! ### 3. Footrule Level-Set Quadratic Bound (Mathieu-Schudy Lemma 3.6) -/

lemma level_set_sq_le_two_sum {m : ℕ} (ξ : ℕ → ℕ)
    (h0 : ξ 0 = 0) (hm : ξ m = 0)
    (hlip : ∀ j < m, (ξ j : ℤ) - ξ (j + 1) ≤ 2 ∧ (ξ (j + 1) : ℤ) - ξ j ≤ 2) :
    ∀ i ≤ m, (ξ i) ^ 2 ≤ 2 * ∑ j ∈ Finset.range m, ξ j := by
  intro i hi
  by_cases hxi : ξ i = 0
  · simp [hxi]
  have hleft_step : ∀ r ≤ i, (ξ i : ℤ) - 2 * (r : ℤ) ≤ ξ (i - r) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ihr =>
      have h1 := ihr (by omega)
      have h2 := (hlip (i - (r + 1)) (by omega)).2
      have heq : i - (r + 1) + 1 = i - r := by omega
      rw [heq] at h2
      omega
  have hright_step : ∀ r, i + r ≤ m → (ξ i : ℤ) - 2 * (r : ℤ) ≤ ξ (i + r) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ihr =>
      have h1 := ihr (by omega)
      have h2 := (hlip (i + r) (by omega)).1
      have heq : i + r + 1 = i + (r + 1) := by omega
      rw [heq] at h2
      omega
  let t : ℕ := (ξ i + 1) / 2
  have ht_pos : 1 ≤ t := by dsimp [t]; omega
  have ht_le_i : t ≤ i := by
    by_contra hgt
    have h1 := hleft_step i le_rfl
    rw [Nat.sub_self, h0] at h1
    dsimp [t] at hgt
    omega
  have ht_le_mi : i + (t - 1) < m := by
    by_contra hge
    have h1 := hright_step (m - i) (by omega)
    have heq : i + (m - i) = m := by omega
    rw [heq, hm] at h1
    dsimp [t] at hge
    omega
  let J := Finset.Ico (i - (t - 1)) (i + t)
  have hJ_sub : J ⊆ Finset.range m := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_range]
    omega
  have hsum_ge : ∑ j ∈ J, ξ j ≤ ∑ j ∈ Finset.range m, ξ j :=
    Finset.sum_le_sum_of_subset hJ_sub
  let L := (Finset.Ico 1 t).image (fun r => i - r)
  let R := (Finset.Ico 1 t).image (fun r => i + r)
  have hLR_sub : insert i (L ∪ R) ⊆ J := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_union, L, R, Finset.mem_image, Finset.mem_Ico, J] at hj ⊢
    rcases hj with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;> omega
  have hi_not_LR : i ∉ L ∪ R := by
    simp only [Finset.mem_union, L, R, Finset.mem_image, Finset.mem_Ico, not_or, not_exists, not_and]
    refine ⟨fun r hr h => by omega, fun r hr h => by omega⟩
  have hdisj_LR : Disjoint L R := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨r₂, hr₂, rfl⟩
    rw [Finset.mem_Ico] at hr₁ hr₂
    omega
  have hsum_L : ∑ r ∈ Finset.Ico 1 t, (ξ i - 2 * r) ≤ ∑ j ∈ L, ξ j := by
    rw [Finset.sum_image (fun r₁ hr₁ r₂ hr₂ h => by
      have h1 := Finset.mem_Ico.mp hr₁
      have h2 := Finset.mem_Ico.mp hr₂
      omega)]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [Finset.mem_Ico] at hr
    have hstep := hleft_step r (by omega)
    omega
  have hsum_R : ∑ r ∈ Finset.Ico 1 t, (ξ i - 2 * r) ≤ ∑ j ∈ R, ξ j := by
    rw [Finset.sum_image (fun r₁ _ r₂ _ h => by omega)]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [Finset.mem_Ico] at hr
    have hstep := hright_step r (by omega)
    omega
  have harith : ∀ q : ℕ, 1 ≤ q →
      q ^ 2 ≤ 2 * (q + 2 * ∑ r ∈ Finset.Ico 1 ((q + 1) / 2), (q - 2 * r)) := by
    intro q hq
    have hsum_formula : ∀ k : ℕ, 2 * k < q →
        2 * (q + 2 * ∑ r ∈ Finset.Ico 1 (k + 1), (q - 2 * r)) =
          2 * (2 * k + 1) * q - 4 * k * (k + 1) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_Ico_succ_top (by omega)]
        have ih := ihk (by omega)
        have hle1 : 4 * k * (k + 1) ≤ 2 * (2 * k + 1) * q := by nlinarith
        have hle2 : 2 * (k + 1) ≤ q := by omega
        have hle3 : 4 * (k + 1) * (k + 2) ≤ 2 * (2 * (k + 1) + 1) * q := by nlinarith
        zify [hle1, hle2, hle3] at ih ⊢
        linear_combination ih
    let k := (q + 1) / 2 - 1
    have htk : (q + 1) / 2 = k + 1 := by dsimp [k]; omega
    have hk_lt : 2 * k < q := by dsimp [k]; omega
    rw [htk, hsum_formula k hk_lt]
    have hqk : q = 2 * k + 1 ∨ q = 2 * k + 2 := by dsimp [k]; omega
    have hle : 4 * k * (k + 1) ≤ 2 * (2 * k + 1) * q := by nlinarith
    zify [hle]
    rcases hqk with h1 | h2
    · have h1Z : (q : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast h1
      rw [h1Z]; nlinarith
    · have h2Z : (q : ℤ) = 2 * (k : ℤ) + 2 := by exact_mod_cast h2
      rw [h2Z]; nlinarith
  have hJ_lower : ξ i + 2 * ∑ r ∈ Finset.Ico 1 t, (ξ i - 2 * r) ≤ ∑ j ∈ J, ξ j := by
    calc ξ i + 2 * ∑ r ∈ Finset.Ico 1 t, (ξ i - 2 * r)
        ≤ ξ i + ((∑ j ∈ L, ξ j) + (∑ j ∈ R, ξ j)) := by omega
      _ = ∑ j ∈ insert i (L ∪ R), ξ j := by
          rw [Finset.sum_insert hi_not_LR, Finset.sum_union hdisj_LR]
      _ ≤ ∑ j ∈ J, ξ j := Finset.sum_le_sum_of_subset hLR_sub
  have hmain_q := harith (ξ i) (by omega)
  dsimp only [t] at hJ_lower
  omega

/-! ### 4. Full Deterministic Lemma 2.6 of Mathieu-Schudy -/

lemma middle_third_card_bound {m : ℕ} (hm : 2 ≤ m) :
    m ≤ 4 * (Finset.Icc ((m + 2) / 3) ((2 * m) / 3)).card := by
  rw [Nat.card_Icc]
  omega

/-- **Deterministic Keystone Lemma (Mathieu-Schudy Lemma 2.6, with `β = 0`)**. -/
lemma exists_good_middle_split {m : ℕ} (hm : 2 ≤ m)
    {adj : Fin m → Fin m → Bool} (ht : IsTournament ⟨m, adj⟩)
    (hloc : ∀ (u : Fin m) (τ : Equiv.Perm (Fin m)),
      (∀ x y : Fin m, x ≠ u → y ≠ u → (τ x < τ y ↔ x < y)) →
      cost adj 1 ≤ cost adj τ)
    (π_star : Equiv.Perm (Fin m))
    (hfoot : (∑ u : Fin m, Int.natAbs ((u : ℤ) - (π_star u : ℤ))) ≤ 4 * cost adj 1) :
    ∃ (k : ℕ) (π_good : Equiv.Perm (Fin m)),
      (m + 2) / 3 ≤ k ∧ k ≤ (2 * m) / 3 ∧
      (∀ u : Fin m, (π_good u).val < k ↔ u.val < k) ∧
      (cost adj π_good : ℝ) ≤ (cost adj π_star : ℝ) +
        (400 / (m : ℝ)) * (cost adj 1 : ℝ) * Real.sqrt (cost adj 1) := by
  let σ_loc : Fin m → ℤ := fun u => 4 * (u.val : ℤ) + 3
  let σ_star : Fin m → ℤ := fun u => 4 * ((π_star u).val : ℤ) + 2
  let crosses : Fin m → ℕ → Bool := fun u j =>
    decide ((σ_star u < 4 * (j : ℤ) ∧ 4 * (j : ℤ) < σ_loc u) ∨
            (σ_loc u < 4 * (j : ℤ) ∧ 4 * (j : ℤ) < σ_star u))
  have hcross_iff : ∀ (u : Fin m) (j : ℕ),
      crosses u j = true ↔
        ((π_star u).val < j ∧ j ≤ u.val) ∨ (u.val < j ∧ j ≤ (π_star u).val) := by
    intro u j
    dsimp [crosses, σ_loc, σ_star]
    rw [decide_eq_true_iff]
    omega
  let F : ℕ := ∑ u : Fin m, Int.natAbs ((u : ℤ) - (π_star u : ℤ))
  let ξ : ℕ → ℕ := fun j => (Finset.univ.filter (fun u : Fin m => crosses u j = true)).card
  have hξ0 : ξ 0 = 0 := by
    dsimp [ξ]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; rw [hcross_iff]; omega
  have hξm : ξ m = 0 := by
    dsimp [ξ]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; rw [hcross_iff]
    have := u.isLt; have := (π_star u).isLt; omega
  have hξ_sum : ∑ j ∈ Finset.range m, ξ j = F := by
    have hξ_eq : ∀ j : ℕ, (ξ j : ℤ) =
        ∑ u : Fin m, if crosses u j = true then (1 : ℤ) else 0 := by
      intro j; simp [ξ, Finset.sum_boole]
    have hsumZ : (∑ j ∈ Finset.range m, (ξ j : ℤ)) = (F : ℤ) := by
      simp_rw [hξ_eq]
      rw [Finset.sum_comm]
      dsimp [F]
      simp only [Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have heq_set : (Finset.range m).filter (fun j => crosses u j = true) =
          Finset.Ioc (min u.val (π_star u).val) (max u.val (π_star u).val) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, hcross_iff, Finset.mem_Ioc]
        have := u.isLt; have := (π_star u).isLt
        omega
      rw [Finset.sum_boole, heq_set, Nat.card_Ioc]
      omega
    exact_mod_cast hsumZ
  have hξ_lip : ∀ j < m, (ξ j : ℤ) - ξ (j + 1) ≤ 2 ∧ (ξ (j + 1) : ℤ) - ξ j ≤ 2 := by
    intro j hj
    let A := Finset.univ.filter (fun u : Fin m => crosses u j = true)
    let B := Finset.univ.filter (fun u : Fin m => crosses u (j + 1) = true)
    let u₁ : Fin m := ⟨j, hj⟩
    let u₂ : Fin m := π_star.symm ⟨j, hj⟩
    have hAB : A \ B ⊆ {u₁, u₂} := by
      intro u hu
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        hcross_iff, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      have hpu : (π_star u₂).val = j := by simp [u₂]
      by_cases h1 : u = u₁
      · left; exact h1
      · right
        apply π_star.injective
        ext
        have hu1_val : u.val ≠ j := fun h => h1 (Fin.ext h)
        rw [hpu]; omega
    have hBA : B \ A ⊆ {u₁, u₂} := by
      intro u hu
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        hcross_iff, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      have hpu : (π_star u₂).val = j := by simp [u₂]
      by_cases h1 : u = u₁
      · left; exact h1
      · right
        apply π_star.injective
        ext
        have hu1_val : u.val ≠ j := fun h => h1 (Fin.ext h)
        rw [hpu]; omega
    have hcpair : ({u₁, u₂} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
    have hdA : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
    have hcardA : A.card = (A \ B).card + (A ∩ B).card := by
      rw [← Finset.card_union_of_disjoint hdA, Finset.sdiff_union_inter]
    have hdB : Disjoint (B \ A) (B ∩ A) := Finset.disjoint_sdiff_inter B A
    have hcardB : B.card = (B \ A).card + (A ∩ B).card := by
      rw [Finset.inter_comm, ← Finset.card_union_of_disjoint hdB, Finset.sdiff_union_inter]
    have hle1 : (A \ B).card ≤ 2 := le_trans (Finset.card_le_card hAB) hcpair
    have hle2 : (B \ A).card ≤ 2 := le_trans (Finset.card_le_card hBA) hcpair
    change (A.card : ℤ) - B.card ≤ 2 ∧ (B.card : ℤ) - A.card ≤ 2
    omega
  have hξ_sq : ∀ i ≤ m, (ξ i : ℝ) ≤ Real.sqrt (2 * (F : ℝ)) := by
    intro i hi
    have hsq_nat : (ξ i) ^ 2 ≤ 2 * F := by
      rw [← hξ_sum]
      exact level_set_sq_le_two_sum ξ hξ0 hξm hξ_lip i hi
    have hsq_real : ((ξ i : ℝ)) ^ 2 ≤ 2 * (F : ℝ) := by exact_mod_cast hsq_nat
    exact Real.le_sqrt_of_sq_le hsq_real
  let isCross : Fin m → Fin m → Bool := fun u v =>
    decide (
      max (min (σ_star u) (σ_loc u)) (min (σ_star v) (σ_loc v)) <
        min (max (σ_star u) (σ_loc u)) (max (σ_star v) (σ_loc v)) ∧
      ¬(min (σ_star u) (σ_loc u) ≤ min (σ_star v) (σ_loc v) ∧
        max (σ_star v) (σ_loc v) ≤ max (σ_star u) (σ_loc u)) ∧
      ¬(min (σ_star v) (σ_loc v) ≤ min (σ_star u) (σ_loc u) ∧
        max (σ_star u) (σ_loc u) ≤ max (σ_star v) (σ_loc v)))
  have hcdeg : ∀ u : Fin m,
      ((Finset.univ.filter (fun v : Fin m => isCross u v = true)).card : ℝ) ≤
        2 * Real.sqrt (2 * (F : ℝ)) := by
    intro u
    let j₁ : ℕ := u.val + 1
    let j₂ : ℕ := (π_star u).val
    have hsub : Finset.univ.filter (fun v : Fin m => isCross u v = true) ⊆
        Finset.univ.filter (fun v : Fin m => crosses v j₁ = true) ∪
        Finset.univ.filter (fun v : Fin m => crosses v j₂ = true) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCross, decide_eq_true_iff,
        Finset.mem_union, crosses, σ_loc, σ_star, j₁, j₂] at hv ⊢
      omega
    have hcard_le : (Finset.univ.filter (fun v : Fin m => isCross u v = true)).card ≤
        ξ j₁ + ξ j₂ :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h1 : (ξ j₁ : ℝ) ≤ Real.sqrt (2 * (F : ℝ)) := hξ_sq j₁ (by have := u.isLt; omega)
    have h2 : (ξ j₂ : ℝ) ≤ Real.sqrt (2 * (F : ℝ)) := hξ_sq j₂ (by have := (π_star u).isLt; omega)
    have hcard_real : ((Finset.univ.filter (fun v : Fin m => isCross u v = true)).card : ℝ) ≤
        (ξ j₁ : ℝ) + (ξ j₂ : ℝ) := by exact_mod_cast hcard_le
    linarith
  let Kset := Finset.Icc ((m + 2) / 3) ((2 * m) / 3)
  have hK_card : m ≤ 4 * Kset.card := middle_third_card_bound hm
  have hK_ne : Kset.Nonempty := Finset.card_pos.mp (by omega)
  let σ_good : ℕ → Fin m → ℤ := fun k u =>
    if crosses u k = true then σ_loc u else σ_star u
  let costOrd : (Fin m → ℤ) → ℕ := fun σ =>
    ((Finset.univ : Finset (Fin m × Fin m)).filter
      (fun e => adj e.1 e.2 = true ∧ σ e.2 < σ e.1)).card
  have hcost_loc : costOrd σ_loc = cost adj 1 := by
    dsimp [costOrd, cost, σ_loc]
    congr 1; ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.one_apply, Fin.lt_def]
    constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨h1, by omega⟩
  have hcost_star : costOrd σ_star = cost adj π_star := by
    dsimp [costOrd, cost, σ_star]
    congr 1; ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨h1, by omega⟩
  let σ_move : Fin m → Fin m → ℤ := fun u v => if v = u then σ_star u else σ_loc v
  have hmove_opt : ∀ u : Fin m, costOrd σ_loc ≤ costOrd (σ_move u) := by
    intro u
    have hinj : Function.Injective (σ_move u) := by
      intro x y hxy
      dsimp [σ_move, σ_loc, σ_star] at hxy
      by_cases hx : x = u <;> by_cases hy : y = u
      · exact hx.trans hy.symm
      · simp only [hx, hy, ↓reduceIte] at hxy; omega
      · simp only [hx, hy, ↓reduceIte] at hxy; omega
      · simp only [hx, hy, ↓reduceIte] at hxy; exact Fin.ext (by omega)
    obtain ⟨τ, hord, hcost_τ⟩ := exists_perm_order_cost adj (σ_move u) hinj
    have hrel : ∀ x y : Fin m, x ≠ u → y ≠ u → (τ x < τ y ↔ x < y) := by
      intro x y hxu hyu
      rw [hord]
      dsimp [σ_move, σ_loc]
      rw [if_neg hxu, if_neg hyu, Fin.lt_def]
      omega
    rw [hcost_loc]
    dsimp only [costOrd]
    rw [← hcost_τ]
    exact hloc u τ hrel
  let Pairs := (Finset.univ : Finset (Fin m × Fin m)).filter (fun e => e.1 < e.2)
  have hk_bound : ∀ k ∈ Kset,
      ((costOrd (σ_good k) : ℤ) - (costOrd σ_star : ℤ)) ≤
        4 * ((Pairs.filter (fun e =>
          isCross e.1 e.2 = true ∧ (crosses e.1 k = true ∨ crosses e.2 k = true))).card : ℤ) := by
    intro k hk
    let T_k : ℤ := ∑ u : Fin m,
      if crosses u k = true then (costOrd σ_loc : ℤ) - (costOrd (σ_move u) : ℤ) else 0
    have hT_nonpos : T_k ≤ 0 := by
      refine Finset.sum_nonpos fun u _ => ?_
      split_ifs with hcr
      · have := hmove_opt u; omega
      · rfl
    let wPair (σ : Fin m → ℤ) (e : Fin m × Fin m) : ℤ :=
      (if adj e.1 e.2 = true ∧ σ e.2 < σ e.1 then 1 else 0) +
      (if adj e.2 e.1 = true ∧ σ e.1 < σ e.2 then 1 else 0)
    have hirrefl : ∀ u : Fin m, adj u u = false := ht.1
    have hT_pairs : T_k = ∑ e ∈ Pairs,
        ((if crosses e.1 k = true then wPair σ_loc e - wPair (σ_move e.1) e else 0) +
         (if crosses e.2 k = true then wPair σ_loc e - wPair (σ_move e.2) e else 0)) := by
      dsimp [T_k]
      have hdiff_u : ∀ u : Fin m,
          (costOrd σ_loc : ℤ) - (costOrd (σ_move u) : ℤ) =
            ∑ e ∈ Pairs,
              ((if e.1 = u then wPair σ_loc e - wPair (σ_move u) e else 0) +
               (if e.2 = u then wPair σ_loc e - wPair (σ_move u) e else 0)) := by
        intro u
        rw [costOrd_eq_sum_lt adj σ_loc hirrefl,
            costOrd_eq_sum_lt adj (σ_move u) hirrefl, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ⟨x, y⟩ hxy => ?_
        have hlt : x < y := (Finset.mem_filter.mp hxy).2
        have hne : x ≠ y := ne_of_lt hlt
        by_cases hxu : x = u <;> by_cases hyu : y = u
        · exact absurd (hxu.trans hyu.symm) hne
        · simp [hxu, hyu, wPair]
        · simp [hxu, hyu, wPair]
        · simp [hxu, hyu, wPair, σ_move]
      have hterm : ∀ u : Fin m,
          (if crosses u k = true then (costOrd σ_loc : ℤ) - (costOrd (σ_move u) : ℤ) else 0) =
            ∑ e ∈ Pairs,
              ((if e.1 = u ∧ crosses u k = true then wPair σ_loc e - wPair (σ_move u) e else 0) +
               (if e.2 = u ∧ crosses u k = true then wPair σ_loc e - wPair (σ_move u) e else 0)) := by
        intro u
        by_cases hcr : crosses u k = true
        · simp only [hcr, ↓reduceIte, and_true, hdiff_u u]
        · simp [hcr]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single e.1]
        · simp
        · intro u _ hue; simp [hue.symm]
        · intro h; exact absurd (Finset.mem_univ e.1) h
      · rw [Finset.sum_eq_single e.2]
        · simp
        · intro u _ hue; simp [hue.symm]
        · intro h; exact absurd (Finset.mem_univ e.2) h
    have hdiff_le : (costOrd (σ_good k) : ℤ) - (costOrd σ_star : ℤ) - T_k ≤
        ∑ e ∈ Pairs,
          if isCross e.1 e.2 = true ∧ (crosses e.1 k = true ∨ crosses e.2 k = true) then 4 else 0 := by
      rw [costOrd_eq_sum_lt adj (σ_good k) hirrefl,
          costOrd_eq_sum_lt adj σ_star hirrefl, hT_pairs,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun ⟨u, v⟩ huv => ?_
      have hlt : u < v := (Finset.mem_filter.mp huv).2
      have hne : u ≠ v := ne_of_lt hlt
      have hpne : π_star u ≠ π_star v := π_star.injective.ne hne
      have hd1 : σ_star u ≠ σ_star v := by
        dsimp [σ_star]; intro h; exact hpne (Fin.ext (by omega))
      have hd2 : σ_star u ≠ σ_loc v := by dsimp [σ_star, σ_loc]; omega
      have hd3 : σ_loc u ≠ σ_star v := by dsimp [σ_star, σ_loc]; omega
      have hd4 : σ_loc u ≠ σ_loc v := by
        dsimp [σ_loc]; intro h; exact hne (Fin.ext (by omega))
      have hcu1 : σ_star u ≠ 4 * (k : ℤ) := by dsimp [σ_star]; omega
      have hcu2 : σ_loc u ≠ 4 * (k : ℤ) := by dsimp [σ_loc]; omega
      have hcv1 : σ_star v ≠ 4 * (k : ℤ) := by dsimp [σ_star]; omega
      have hcv2 : σ_loc v ≠ 4 * (k : ℤ) := by dsimp [σ_loc]; omega
      let f12 : ℤ := if adj u v = true then 1 else 0
      let f21 : ℤ := if adj v u = true then 1 else 0
      have hf12 : 0 ≤ f12 ∧ f12 ≤ 1 := by dsimp [f12]; split_ifs <;> omega
      have hf21 : 0 ≤ f21 ∧ f21 ≤ 1 := by dsimp [f21]; split_ifs <;> omega
      have hpdb := pair_delta_bound (σ_star u) (σ_loc u) (σ_star v) (σ_loc v) (4 * (k : ℤ))
        f12 f21 hf12 hf21 hd1 hd2 hd3 hd4 hcu1 hcu2 hcv1 hcv2
      have hw_eq : ∀ σ : Fin m → ℤ,
          wPair σ (u, v) = (if σ v < σ u then f12 else 0) + (if σ u < σ v then f21 else 0) := by
        intro σ
        dsimp [wPair, f12, f21]
        cases h12 : adj u v <;> cases h21 : adj v u <;> simp
      have hmove1 : wPair (σ_move u) (u, v) =
          (if σ_loc v < σ_star u then f12 else 0) + (if σ_star u < σ_loc v then f21 else 0) := by
        rw [hw_eq]; simp [σ_move, hne.symm]
      have hmove2 : wPair (σ_move v) (u, v) =
          (if σ_star v < σ_loc u then f12 else 0) + (if σ_loc u < σ_star v then f21 else 0) := by
        rw [hw_eq]; simp [σ_move, hne]
      change wPair (σ_good k) (u, v) - wPair σ_star (u, v) -
        ((if crosses u k = true then wPair σ_loc (u, v) - wPair (σ_move u) (u, v) else 0) +
         (if crosses v k = true then wPair σ_loc (u, v) - wPair (σ_move v) (u, v) else 0)) ≤
        if isCross u v = true ∧ (crosses u k = true ∨ crosses v k = true) then 4 else 0
      rw [hw_eq (σ_good k), hw_eq σ_star, hw_eq σ_loc, hmove1, hmove2, sub_add_eq_sub_sub]
      exact hpdb
    have hsum_boole :
        (∑ e ∈ Pairs,
          if isCross e.1 e.2 = true ∧ (crosses e.1 k = true ∨ crosses e.2 k = true) then (4 : ℤ) else 0) =
        4 * ((Pairs.filter (fun e =>
          isCross e.1 e.2 = true ∧ (crosses e.1 k = true ∨ crosses e.2 k = true))).card : ℤ) := by
      have h1 : ∀ P : Fin m × Fin m → Prop, [DecidablePred P] →
          (∑ e ∈ Pairs, if P e then (4 : ℤ) else 0) = 4 * ((Pairs.filter P).card : ℤ) := by
        intro P _
        have heq : (∑ e ∈ Pairs, if P e then (4 : ℤ) else 0) =
            ∑ e ∈ Pairs, (4 : ℤ) * (if P e then 1 else 0) := by
          refine Finset.sum_congr rfl fun e _ => by split_ifs <;> rfl
        rw [heq, ← Finset.mul_sum, Finset.sum_boole]
      exact h1 _
    omega
  have hsum_K :
      (∑ k ∈ Kset, ((costOrd (σ_good k) : ℝ) - (costOrd σ_star : ℝ))) ≤
        (Kset.card : ℝ) * ((400 / (m : ℝ)) * (cost adj 1 : ℝ) * Real.sqrt (cost adj 1)) := by
    have hcount_u : ∀ u : Fin m,
        (Kset.filter (fun k => crosses u k = true)).card ≤ Int.natAbs ((u : ℤ) - (π_star u : ℤ)) := by
      intro u
      have hsub : Kset.filter (fun k => crosses u k = true) ⊆
          Finset.Ioc (min u.val (π_star u).val) (max u.val (π_star u).val) := by
        intro k hk
        simp only [Finset.mem_filter, hcross_iff, Finset.mem_Ioc] at hk ⊢
        omega
      have hc := Finset.card_le_card hsub
      rw [Nat.card_Ioc] at hc
      omega
    have hpair_sum_le :
        (∑ k ∈ Kset,
          ((Pairs.filter (fun e =>
            isCross e.1 e.2 = true ∧ (crosses e.1 k = true ∨ crosses e.2 k = true))).card : ℝ)) ≤
        ∑ u : Fin m,
          ((Kset.filter (fun k => crosses u k = true)).card : ℝ) *
          ((Finset.univ.filter (fun v : Fin m => isCross u v = true)).card : ℝ) := by
      have hisCross_symm : ∀ u v : Fin m, isCross u v = isCross v u := by
        intro u v
        dsimp [isCross]
        rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
        omega
      have h_per_k : ∀ k : ℕ,
          (Pairs.filter (fun e =>
            isCross e.1 e.2 = true ∧ (crosses e.1 k = true ∨ crosses e.2 k = true))).card ≤
          ((Finset.univ : Finset (Fin m × Fin m)).filter
            (fun e => crosses e.1 k = true ∧ isCross e.1 e.2 = true)).card := by
        intro k
        let f : Fin m × Fin m → Fin m × Fin m := fun e =>
          if crosses e.1 k = true then e else (e.2, e.1)
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro ⟨u, v⟩ huv
          simp only [Finset.mem_coe, Pairs, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
          rcases huv with ⟨hlt, hcr_pair, hcr_or⟩
          cases h1 : crosses u k
          · rcases hcr_or with h1' | h2
            · rw [h1] at h1'; cases h1'
            · rw [hisCross_symm] at hcr_pair
              simp [f, h1, h2, hcr_pair]
          · simp [f, h1, hcr_pair]
        · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
          simp only [Finset.mem_coe, Pairs, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          have hlt₁ := h₁.1; have hlt₂ := h₂.1
          cases hc₁ : crosses u₁ k <;> cases hc₂ : crosses u₂ k <;>
            simp only [f, hc₁, hc₂, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
          · exact Prod.ext heq.2 heq.1
          · exfalso; rw [heq.1, heq.2] at hlt₁; exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
          · exfalso; rw [heq.1, heq.2] at hlt₁; exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
          · exact Prod.ext heq.1 heq.2
      have hcard_prod : ∀ k : ℕ,
          ((Finset.univ : Finset (Fin m × Fin m)).filter
            (fun e => crosses e.1 k = true ∧ isCross e.1 e.2 = true)).card =
          ∑ u : Fin m,
            (if crosses u k = true then
              (Finset.univ.filter (fun v : Fin m => isCross u v = true)).card else 0) := by
        intro k
        have h1 : (((Finset.univ : Finset (Fin m × Fin m)).filter
            (fun e => crosses e.1 k = true ∧ isCross e.1 e.2 = true)).card : ℤ) =
            ∑ u : Fin m, ∑ v : Fin m,
              if crosses u k = true ∧ isCross u v = true then (1 : ℤ) else 0 := by
          rw [← Finset.sum_boole]
          exact Fintype.sum_prod_type _
        have h2 : ∀ u : Fin m,
            (∑ v : Fin m, if crosses u k = true ∧ isCross u v = true then (1 : ℤ) else 0) =
              if crosses u k = true then
                ((Finset.univ.filter (fun v : Fin m => isCross u v = true)).card : ℤ) else 0 := by
          intro u
          by_cases hcu : crosses u k = true
          · simp [hcu, Finset.sum_boole]
          · simp [hcu]
        simp_rw [h2] at h1
        exact_mod_cast h1
      calc (∑ k ∈ Kset,
            ((Pairs.filter (fun e =>
              isCross e.1 e.2 = true ∧ (crosses e.1 k = true ∨ crosses e.2 k = true))).card : ℝ))
          ≤ ∑ k ∈ Kset,
              (((Finset.univ : Finset (Fin m × Fin m)).filter
                (fun e => crosses e.1 k = true ∧ isCross e.1 e.2 = true)).card : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact_mod_cast h_per_k k
        _ = ∑ k ∈ Kset, ∑ u : Fin m,
              (if crosses u k = true then
                ((Finset.univ.filter (fun v : Fin m => isCross u v = true)).card : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hcard_prod k]; push_cast; refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
        _ = ∑ u : Fin m,
              ((Kset.filter (fun k => crosses u k = true)).card : ℝ) *
              ((Finset.univ.filter (fun v : Fin m => isCross u v = true)).card : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hstep1 :
        (∑ k ∈ Kset, ((costOrd (σ_good k) : ℝ) - (costOrd σ_star : ℝ))) ≤
        4 * ∑ k ∈ Kset,
          ((Pairs.filter (fun e =>
            isCross e.1 e.2 = true ∧ (crosses e.1 k = true ∨ crosses e.2 k = true))).card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkb := hk_bound k hk
      exact_mod_cast hkb
    have hstep2 :
        4 * (∑ u : Fin m,
          ((Kset.filter (fun k => crosses u k = true)).card : ℝ) *
          ((Finset.univ.filter (fun v : Fin m => isCross u v = true)).card : ℝ)) ≤
        4 * ((F : ℝ) * (2 * Real.sqrt (2 * (F : ℝ)))) := by
      have hinner :
          (∑ u : Fin m,
            ((Kset.filter (fun k => crosses u k = true)).card : ℝ) *
            ((Finset.univ.filter (fun v : Fin m => isCross u v = true)).card : ℝ)) ≤
          ∑ u : Fin m,
            (Int.natAbs ((u : ℤ) - (π_star u : ℤ)) : ℝ) * (2 * Real.sqrt (2 * (F : ℝ))) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have ha : ((Kset.filter (fun k => crosses u k = true)).card : ℝ) ≤
            (Int.natAbs ((u : ℤ) - (π_star u : ℤ)) : ℝ) := by exact_mod_cast hcount_u u
        exact mul_le_mul ha (hcdeg u) (Nat.cast_nonneg _) (by positivity)
      rw [← Finset.sum_mul] at hinner
      have hF_eq : (∑ u : Fin m, (Int.natAbs ((u : ℤ) - (π_star u : ℤ)) : ℝ)) = (F : ℝ) := by
        dsimp [F]; push_cast; rfl
      rw [hF_eq] at hinner
      linarith
    let c : ℝ := (cost adj 1 : ℝ)
    have hc_nn : 0 ≤ c := Nat.cast_nonneg _
    have hF_le_4c : (F : ℝ) ≤ 4 * c := by
      dsimp only [F, c]
      exact_mod_cast hfoot
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hK_real : (m : ℝ) ≤ 4 * (Kset.card : ℝ) := by exact_mod_cast hK_card
    have h_const_384 : 8 * (F : ℝ) * Real.sqrt (2 * (F : ℝ)) ≤ 100 * c * Real.sqrt c := by
      have hsqrt_le : Real.sqrt (2 * (F : ℝ)) ≤ Real.sqrt (8 * c) :=
        Real.sqrt_le_sqrt (by linarith)
      have hsqrt8 : Real.sqrt (8 * c) ≤ 3 * Real.sqrt c := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
        have h8_le_9 : Real.sqrt 8 ≤ 3 := by
          rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3)]
          norm_num
        exact mul_le_mul_of_nonneg_right h8_le_9 (Real.sqrt_nonneg c)
      have hF_nn : 0 ≤ (F : ℝ) := Nat.cast_nonneg _
      have hsq_nn : 0 ≤ Real.sqrt (2 * (F : ℝ)) := Real.sqrt_nonneg _
      nlinarith [Real.sqrt_nonneg c]
    have h100_le : 100 * c * Real.sqrt c ≤
        (Kset.card : ℝ) * ((400 / (m : ℝ)) * c * Real.sqrt c) := by
      have hprod_nn : 0 ≤ c * Real.sqrt c := mul_nonneg hc_nn (Real.sqrt_nonneg c)
      have hdiv : (100 : ℝ) ≤ (Kset.card : ℝ) * (400 / (m : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hm_pos]
        linarith
      nlinarith
    linarith
  obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image Kset (fun k => costOrd (σ_good k)) hK_ne
  have hk_le_avg :
      (Kset.card : ℝ) * ((costOrd (σ_good k) : ℝ) - (costOrd σ_star : ℝ)) ≤
        ∑ j ∈ Kset, ((costOrd (σ_good j) : ℝ) - (costOrd σ_star : ℝ)) := by
    have hle_each : ∀ j ∈ Kset,
        (costOrd (σ_good k) : ℝ) - (costOrd σ_star : ℝ) ≤
          (costOrd (σ_good j) : ℝ) - (costOrd σ_star : ℝ) := by
      intro j hj
      have : costOrd (σ_good k) ≤ costOrd (σ_good j) := hk_min j hj
      have h_r : (costOrd (σ_good k) : ℝ) ≤ (costOrd (σ_good j) : ℝ) := by exact_mod_cast this
      linarith
    have hconst : (∑ _j ∈ Kset, ((costOrd (σ_good k) : ℝ) - (costOrd σ_star : ℝ))) =
        (Kset.card : ℝ) * ((costOrd (σ_good k) : ℝ) - (costOrd σ_star : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [← hconst]
    exact Finset.sum_le_sum hle_each
  have hgood_bound :
      (costOrd (σ_good k) : ℝ) - (costOrd σ_star : ℝ) ≤
        (400 / (m : ℝ)) * (cost adj 1 : ℝ) * Real.sqrt (cost adj 1) := by
    have hK_pos : (0 : ℝ) < (Kset.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hK_ne
    nlinarith
  have hgood_inj : Function.Injective (σ_good k) := by
    intro u v huv
    dsimp [σ_good, σ_loc, σ_star] at huv
    cases hu : crosses u k <;> cases hv : crosses v k <;>
      simp only [hu, hv, Bool.false_eq_true, ↓reduceIte] at huv
    · exact π_star.injective (Fin.ext (by omega))
    · omega
    · omega
    · exact Fin.ext (by omega)
  obtain ⟨π_good, hord_good, hcost_good⟩ := exists_perm_order_cost adj (σ_good k) hgood_inj
  rw [Finset.mem_Icc] at hk_mem
  refine ⟨k, π_good, hk_mem.1, hk_mem.2, ?_, ?_⟩
  · have hside : ∀ v : Fin m, σ_good k v < 4 * (k : ℤ) ↔ v.val < k := by
      intro v
      by_cases hcv : crosses v k = true
      · have hcv' := (hcross_iff v k).mp hcv
        dsimp [σ_good, σ_loc]; rw [if_pos hcv]; omega
      · have hcv_f : ¬ (((π_star v).val < k ∧ k ≤ v.val) ∨ (v.val < k ∧ k ≤ (π_star v).val)) :=
          mt (hcross_iff v k).mpr hcv
        dsimp [σ_good, σ_star]; rw [if_neg hcv]; omega
    have hrank_good : ∀ u : Fin m,
        (π_good u).val = (Finset.univ.filter (fun v : Fin m => σ_good k v < σ_good k u)).card := by
      intro u
      have hbij : (Finset.univ.filter (fun v : Fin m => π_good v < π_good u)).card =
          (Finset.univ.filter (fun i : Fin m => i < π_good u)).card := by
        refine Finset.card_bij (fun v _ => π_good v) ?_ ?_ ?_
        · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
        · intro v₁ _ v₂ _ h; exact π_good.injective h
        · intro i hi
          exact ⟨π_good.symm i,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hi).2⟩,
            by simp⟩
      have hiio : (Finset.univ.filter (fun i : Fin m => i < π_good u)) = Finset.Iio (π_good u) := by
        ext i; simp
      have h1 : (π_good u).val = (Finset.univ.filter (fun v : Fin m => π_good v < π_good u)).card := by
        rw [hbij, hiio, Fin.card_Iio]
      rw [h1]
      congr 1; ext v; simp [hord_good]
    let Lset := Finset.univ.filter (fun v : Fin m => v.val < k)
    have hL_card : Lset.card = k := by
      have hk_le_m : k ≤ m := by omega
      refine Finset.card_bij (fun v hv => (⟨v.val, (Finset.mem_filter.mp hv).2⟩ : Fin k))
        (fun _ _ => Finset.mem_univ _)
        (fun v₁ _ v₂ _ h => Fin.ext (Fin.mk.injEq _ _ _ _ |>.mp h))
        (fun i _ => ⟨⟨i.val, lt_of_lt_of_le i.isLt hk_le_m⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, by ext; rfl⟩) |>.trans (Finset.card_fin k)
    intro u
    rw [hrank_good u]
    by_cases hu : u.val < k
    · have hu_lt : σ_good k u < 4 * (k : ℤ) := (hside u).mpr hu
      have hsub : Finset.univ.filter (fun v : Fin m => σ_good k v < σ_good k u) ⊆ Lset.erase u := by
        intro v hv
        rw [Finset.mem_filter] at hv
        refine Finset.mem_erase.mpr ⟨fun h => by subst h; exact lt_irrefl _ hv.2, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hside v).mp (lt_trans hv.2 hu_lt)⟩
      have hu_mem : u ∈ Lset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      have hc1 := Finset.card_le_card hsub
      have hc2 : (Lset.erase u).card + 1 = Lset.card := Finset.card_erase_add_one hu_mem
      omega
    · have hu_ge : 4 * (k : ℤ) ≤ σ_good k u := not_lt.mp (mt (hside u).mp hu)
      have hsub : Lset ⊆ Finset.univ.filter (fun v : Fin m => σ_good k v < σ_good k u) := by
        intro v hv
        have hv_lt : σ_good k v < 4 * (k : ℤ) := (hside v).mpr (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hv_lt hu_ge⟩
      have hc1 := Finset.card_le_card hsub
      omega
  · rw [hcost_good]
    change (costOrd (σ_good k) : ℝ) ≤ _
    rw [← hcost_star]
    linarith

/-! ### 1. Mathieu-Schudy Lemma 4.2 & Lemma 4.1 via Pure `Real.sqrt` Algebra -/

lemma split_ratio_lower_bound {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : (1 : ℝ) / 3 ≤ y) (hy1 : y ≤ 2 / 3) :
    (4 : ℝ) / 3 ≤ x * Real.sqrt x / y + (1 - x) * Real.sqrt (1 - x) / (1 - y) := by
  let a : ℝ := Real.sqrt x
  let b : ℝ := Real.sqrt (1 - x)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg x
  have hb0 : 0 ≤ b := Real.sqrt_nonneg (1 - x)
  have ha2 : a ^ 2 = x := Real.sq_sqrt hx0
  have hb2 : b ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have hab2 : a ^ 2 + b ^ 2 = 1 := by linarith
  have hy_pos : 0 < y := by linarith
  have h1y_pos : 0 < 1 - y := by linarith
  have hprod_pos : 0 < y * (1 - y) := mul_pos hy_pos h1y_pos
  have ha3 : x * Real.sqrt x = a ^ 3 :=
    calc x * Real.sqrt x = a ^ 2 * a := by rw [ha2]
      _ = a ^ 3 := by ring
  have hb3 : (1 - x) * Real.sqrt (1 - x) = b ^ 3 :=
    calc (1 - x) * Real.sqrt (1 - x) = b ^ 2 * b := by rw [hb2]
      _ = b ^ 3 := by ring
  rw [ha3, hb3]
  have h_ay_le : a * y + b * (1 - y) ≤ 3 / 4 := by
    have hsq_id : (a * y + b * (1 - y)) ^ 2 + (a * (1 - y) - b * y) ^ 2 =
        (a ^ 2 + b ^ 2) * (y ^ 2 + (1 - y) ^ 2) := by ring
    have hy_quad : y ^ 2 + (1 - y) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith
    have hsq_le : (a * y + b * (1 - y)) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      have hnn : 0 ≤ (a * (1 - y) - b * y) ^ 2 := sq_nonneg _
      nlinarith
    have hnn_lhs : 0 ≤ a * y + b * (1 - y) := by positivity
    nlinarith
  let S : ℝ := a ^ 3 / y + b ^ 3 / (1 - y)
  have hS_nn : 0 ≤ S := by dsimp [S]; positivity
  have hcs_prod : 1 ≤ S * (a * y + b * (1 - y)) := by
    have hS_clear : S * (y * (1 - y)) = a ^ 3 * (1 - y) + b ^ 3 * y := by
      dsimp [S]
      field_simp [ne_of_gt hy_pos, ne_of_gt h1y_pos]
    have hid2 : (a ^ 3 * (1 - y) + b ^ 3 * y) * (a * y + b * (1 - y)) -
        y * (1 - y) * (a ^ 2 + b ^ 2) ^ 2 =
        a * b * (a * (1 - y) - b * y) ^ 2 := by ring
    have hrhs_nn : 0 ≤ a * b * (a * (1 - y) - b * y) ^ 2 := by positivity
    rw [hab2, one_pow, mul_one] at hid2
    have hmul : y * (1 - y) ≤ (S * (y * (1 - y))) * (a * y + b * (1 - y)) := by
      rw [hS_clear]
      linarith
    nlinarith
  change (4 : ℝ) / 3 ≤ S
  nlinarith

lemma upward_potential_step {m k : ℕ} {η c_S c_L c_R : ℝ}
    (hm : 2 ≤ m) (hk1 : (m + 2) / 3 ≤ k) (hk2 : k ≤ (2 * m) / 3)
    (hη : 0 < η) (hcL : 0 ≤ c_L) (hcR : 0 ≤ c_R) (hc_sum : c_L + c_R ≤ c_S)
    (hcS_sparse : c_S ≤ (η ^ 2 / (350 * 400 ^ 2)) * (m : ℝ) ^ 2) :
    let r : ℕ := m - k
    ((7 / 8) * η * c_L - (1200 / (k : ℝ)) * c_L * Real.sqrt c_L) +
      ((7 / 8) * η * c_R - (1200 / (r : ℝ)) * c_R * Real.sqrt c_R) +
      (400 / (m : ℝ)) * c_S * Real.sqrt c_S ≤
      (7 / 8) * η * c_S - (1200 / (m : ℝ)) * c_S * Real.sqrt c_S := by
  intro r
  have hk_bounds : 1 ≤ k ∧ k < m ∧ 3 * k ≥ m ∧ 3 * k ≤ 2 * m := by omega
  have hr_bounds : 1 ≤ r ∧ 3 * r ≥ m ∧ k + r = m := by dsimp [r]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_bounds.1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_bounds.1
  by_cases hcS0 : c_S ≤ 0
  · have hcS_eq : c_S = 0 := le_antisymm hcS0 (by linarith)
    have hcL_eq : c_L = 0 := le_antisymm (by linarith) hcL
    have hcR_eq : c_R = 0 := le_antisymm (by linarith) hcR
    simp [hcS_eq, hcL_eq, hcR_eq]
  have hcS_pos : 0 < c_S := lt_of_not_ge hcS0
  let x₂ : ℝ := c_S - c_L
  have hx₂_ge_cR : c_R ≤ x₂ := by dsimp [x₂]; linarith
  have hx₂_le_cS : x₂ ≤ c_S := by dsimp [x₂]; linarith
  have hx₂_nn : 0 ≤ x₂ := le_trans hcR hx₂_ge_cR
  let u : ℝ := Real.sqrt c_R
  let v : ℝ := Real.sqrt x₂
  let s : ℝ := Real.sqrt c_S
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hv_ge_u : u ≤ v := Real.sqrt_le_sqrt hx₂_ge_cR
  have hs_ge_v : v ≤ s := Real.sqrt_le_sqrt hx₂_le_cS
  have hu2 : u ^ 2 = c_R := Real.sq_sqrt hcR
  have hv2 : v ^ 2 = x₂ := Real.sq_sqrt hx₂_nn
  have hs2 : s ^ 2 = c_S := Real.sq_sqrt (le_of_lt hcS_pos)
  have hdiff_cubic : x₂ * Real.sqrt x₂ - c_R * Real.sqrt c_R ≤
      (3 / 2) * s * (c_S - c_L - c_R) := by
    have hv3 : x₂ * Real.sqrt x₂ = v ^ 3 :=
      calc x₂ * Real.sqrt x₂ = v ^ 2 * v := by rw [hv2]
        _ = v ^ 3 := by ring
    have hu3 : c_R * Real.sqrt c_R = u ^ 3 :=
      calc c_R * Real.sqrt c_R = u ^ 2 * u := by rw [hu2]
        _ = u ^ 3 := by ring
    have hv2u2 : c_S - c_L - c_R = v ^ 2 - u ^ 2 := by rw [hv2, hu2]
    rw [hv3, hu3, hv2u2]
    have hid : (3 / 2) * s * (v ^ 2 - u ^ 2) - (v ^ 3 - u ^ 3) =
        (v - u) * (v * (s - v) + (1 / 2) * v * (s - u) + (1 / 2) * u * (s - v) + u * (s - u)) := by
      ring
    have hfac1 : 0 ≤ v - u := by linarith
    have hfac2 : 0 ≤ v * (s - v) + (1 / 2) * v * (s - u) + (1 / 2) * u * (s - v) + u * (s - u) := by
      have : u ≤ s := le_trans hv_ge_u hs_ge_v
      have : 0 ≤ v := le_trans hu_nn hv_ge_u
      nlinarith
    nlinarith
  have hs_bound : s ≤ (η / (18 * 400)) * (m : ℝ) := by
    have h324 : (18 * 400 : ℝ) ^ 2 ≤ 350 * 400 ^ 2 := by norm_num
    have hκ_le : η ^ 2 / (350 * 400 ^ 2) ≤ (η / (18 * 400)) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg η) (by norm_num) h324
    have hsq : s ^ 2 ≤ ((η / (18 * 400)) * (m : ℝ)) ^ 2 := by
      rw [hs2, mul_pow]
      exact le_trans hcS_sparse (mul_le_mul_of_nonneg_right hκ_le (sq_nonneg _))
    have hrhs_nn : 0 ≤ (η / (18 * 400)) * (m : ℝ) := by positivity
    nlinarith [Real.sqrt_nonneg c_S]
  have hr_ge_third : (m : ℝ) / 3 ≤ (r : ℝ) := by
    have h3r : (m : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hr_bounds.2.1
    linarith
  have h400_diff :
      (400 / (r : ℝ)) * x₂ * Real.sqrt x₂ - (400 / (r : ℝ)) * c_R * Real.sqrt c_R ≤
        (1 / 4) * η * (c_S - c_L - c_R) := by
    have hrem_nn : 0 ≤ c_S - c_L - c_R := by linarith
    have h1 : x₂ * Real.sqrt x₂ - c_R * Real.sqrt c_R ≤
        (3 / 2) * ((η / (18 * 400)) * (m : ℝ)) * (c_S - c_L - c_R) := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs_bound (by norm_num : (0 : ℝ) ≤ 3 / 2)) hrem_nn
      linarith
    have h2 : 400 * (x₂ * Real.sqrt x₂ - c_R * Real.sqrt c_R) ≤
        (1 / 4) * η * (c_S - c_L - c_R) * (r : ℝ) := by
      have h3 : 400 * ((3 / 2) * ((η / (18 * 400)) * (m : ℝ)) * (c_S - c_L - c_R)) =
          (1 / 4) * η * (c_S - c_L - c_R) * ((m : ℝ) / 3) := by ring
      have h4 : (1 / 4) * η * (c_S - c_L - c_R) * ((m : ℝ) / 3) ≤
          (1 / 4) * η * (c_S - c_L - c_R) * (r : ℝ) :=
        mul_le_mul_of_nonneg_left hr_ge_third (by positivity)
      linarith
    have hdiv_eq :
        (400 / (r : ℝ)) * x₂ * Real.sqrt x₂ - (400 / (r : ℝ)) * c_R * Real.sqrt c_R =
          400 * (x₂ * Real.sqrt x₂ - c_R * Real.sqrt c_R) / (r : ℝ) := by ring
    rw [hdiv_eq]
    exact (div_le_iff₀ hr_pos).mpr h2
  let x : ℝ := c_L / c_S
  let y : ℝ := (k : ℝ) / (m : ℝ)
  have hx0 : 0 ≤ x := div_nonneg hcL (le_of_lt hcS_pos)
  have hx1 : x ≤ 1 := (div_le_one hcS_pos).mpr (by linarith)
  have hy0 : (1 : ℝ) / 3 ≤ y := by
    dsimp [y]; rw [le_div_iff₀ hm_pos]
    have : (m : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hk_bounds.2.2.1
    linarith
  have hy1 : y ≤ 2 / 3 := by
    dsimp [y]; rw [div_le_iff₀ hm_pos]
    have : 3 * (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hk_bounds.2.2.2
    linarith
  have hl42 := split_ratio_lower_bound hx0 hx1 hy0 hy1
  have h1x : 1 - x = x₂ / c_S := by
    dsimp [x, x₂]; field_simp [ne_of_gt hcS_pos]
  have h1y : 1 - y = (r : ℝ) / (m : ℝ) := by
    have hkr : (k : ℝ) + (r : ℝ) = (m : ℝ) := by exact_mod_cast hr_bounds.2.2
    dsimp [y]; field_simp [ne_of_gt hm_pos]; linarith
  have htermL : (x * Real.sqrt x / y) * (c_S * Real.sqrt c_S / (m : ℝ)) =
      c_L * Real.sqrt c_L / (k : ℝ) := by
    dsimp [x, y]
    rw [Real.sqrt_div hcL]
    have hs_pos : 0 < Real.sqrt c_S := Real.sqrt_pos.mpr hcS_pos
    field_simp [ne_of_gt hcS_pos, ne_of_gt hs_pos, ne_of_gt hm_pos, ne_of_gt hk_pos]
  have htermR : ((1 - x) * Real.sqrt (1 - x) / (1 - y)) * (c_S * Real.sqrt c_S / (m : ℝ)) =
      x₂ * Real.sqrt x₂ / (r : ℝ) := by
    rw [h1x, h1y, Real.sqrt_div hx₂_nn]
    have hs_pos : 0 < Real.sqrt c_S := Real.sqrt_pos.mpr hcS_pos
    field_simp [ne_of_gt hcS_pos, ne_of_gt hs_pos, ne_of_gt hm_pos, ne_of_gt hr_pos]
  have hscale :
      (4 / 3 : ℝ) * (c_S * Real.sqrt c_S / (m : ℝ)) ≤
        c_L * Real.sqrt c_L / (k : ℝ) + x₂ * Real.sqrt x₂ / (r : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hl42
      (div_nonneg (mul_nonneg (le_of_lt hcS_pos) (Real.sqrt_nonneg c_S)) (le_of_lt hm_pos))
    rw [add_mul, htermL, htermR] at hmul
    exact hmul
  have h1600 :
      (1600 / (m : ℝ)) * c_S * Real.sqrt c_S ≤
        (1200 / (k : ℝ)) * c_L * Real.sqrt c_L + (1200 / (r : ℝ)) * x₂ * Real.sqrt x₂ := by
    have hmul := mul_le_mul_of_nonneg_left hscale (by norm_num : (0 : ℝ) ≤ 1200)
    have hlhs : 1200 * ((4 / 3 : ℝ) * (c_S * Real.sqrt c_S / (m : ℝ))) =
        (1600 / (m : ℝ)) * c_S * Real.sqrt c_S := by ring
    have hrhs : 1200 * (c_L * Real.sqrt c_L / (k : ℝ) + x₂ * Real.sqrt x₂ / (r : ℝ)) =
        (1200 / (k : ℝ)) * c_L * Real.sqrt c_L + (1200 / (r : ℝ)) * x₂ * Real.sqrt x₂ := by ring
    linarith
  have h1200_diff :
      (1200 / (r : ℝ)) * x₂ * Real.sqrt x₂ - (1200 / (r : ℝ)) * c_R * Real.sqrt c_R ≤
        (3 / 4) * η * (c_S - c_L - c_R) := by
    have hmul3 := mul_le_mul_of_nonneg_left h400_diff (by norm_num : (0 : ℝ) ≤ 3)
    have hl : 3 * ((400 / (r : ℝ)) * x₂ * Real.sqrt x₂ - (400 / (r : ℝ)) * c_R * Real.sqrt c_R) =
        (1200 / (r : ℝ)) * x₂ * Real.sqrt x₂ - (1200 / (r : ℝ)) * c_R * Real.sqrt c_R := by ring
    have hr' : 3 * ((1 / 4) * η * (c_S - c_L - c_R)) = (3 / 4) * η * (c_S - c_L - c_R) := by ring
    linarith
  have hrem_nn : 0 ≤ c_S - c_L - c_R := by linarith
  have hη_rem : (3 / 4) * η * (c_S - c_L - c_R) ≤ (7 / 8) * η * (c_S - c_L - c_R) :=
    mul_le_mul_of_nonneg_right (by linarith) hrem_nn
  have hη_split : (7 / 8) * η * c_L + (7 / 8) * η * c_R + (7 / 8) * η * (c_S - c_L - c_R) =
      (7 / 8) * η * c_S := by ring
  have h1600_eq : (1600 / (m : ℝ)) * c_S * Real.sqrt c_S =
      (1200 / (m : ℝ)) * c_S * Real.sqrt c_S + (400 / (m : ℝ)) * c_S * Real.sqrt c_S := by ring
  linarith

lemma upward_potential_leaf {m : ℕ} {η c : ℝ}
    (hm : 1 ≤ m) (hη : 0 < η) (hc : 0 ≤ c)
    (hc_bound : c ≤ 9 * (η ^ 2 / (350 * 400 ^ 2)) * (m : ℝ) ^ 2) :
    (1 / 4) * η * c ≤ (7 / 8) * η * c - (1200 / (m : ℝ)) * c * Real.sqrt c := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsqrt_c : Real.sqrt c ≤ 3 * (η / (18 * 400)) * (m : ℝ) := by
    have h324 : (18 * 400 : ℝ) ^ 2 ≤ 350 * 400 ^ 2 := by norm_num
    have hκ_le : η ^ 2 / (350 * 400 ^ 2) ≤ (η / (18 * 400)) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg η) (by norm_num) h324
    have hsq : c ≤ (3 * (η / (18 * 400)) * (m : ℝ)) ^ 2 := by
      have h9 : 9 * (η / (18 * 400)) ^ 2 * (m : ℝ) ^ 2 =
          (3 * (η / (18 * 400)) * (m : ℝ)) ^ 2 := by ring
      rw [← h9]
      exact le_trans hc_bound
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ_le (by norm_num)) (sq_nonneg _))
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have h1200 : (1200 / (m : ℝ)) * c * Real.sqrt c ≤ (1 / 2) * η * c := by
    have h1 : (1200 / (m : ℝ)) * c * (3 * (η / (18 * 400)) * (m : ℝ)) = (1 / 2) * η * c := by
      field_simp [ne_of_gt hm_pos]; ring
    rw [← h1]
    exact mul_le_mul_of_nonneg_left hsqrt_c (by positivity)
  have hquarter_le : (1 / 4) * (η * c) ≤ (7 / 8) * (η * c) - (1 / 2) * (η * c) := by
    have : 0 ≤ η * c := by positivity
    linarith
  linarith

/-! ### 2. Exact `encodeInput` Length Lower Bound -/

lemma encodeNatural_length_pos (k : ℕ) : 1 ≤ (encodeNatural k).length := by
  simp [encodeNatural]

lemma encodeInput_length_ge (ε : Tolerance) (input : Input) :
    input.1 ^ 2 + 3 ≤ (encodeInput ε input).length := by
  unfold encodeInput
  simp only [List.length_append]
  have h1 := encodeNatural_length_pos ε.val.num.natAbs
  have h2 := encodeNatural_length_pos ε.val.den
  have h3 := encodeNatural_length_pos input.1
  have hflat :
      (List.ofFn fun v : Fin input.1 =>
        List.ofFn fun w : Fin input.1 => Computability.Γ'.bit (input.2 v w)).flatten.length =
      input.1 ^ 2 := by
    rw [List.length_flatten, List.map_ofFn]
    have hfn : (Function.comp List.length fun v : Fin input.1 =>
        List.ofFn fun w : Fin input.1 => Computability.Γ'.bit (input.2 v w)) =
        fun _ : Fin input.1 => input.1 := by
      ext v; simp
    rw [hfn, List.sum_ofFn, Finset.sum_const, Finset.card_fin, smul_eq_mul, sq]
  omega

/-! ### 5. Complete Deterministic Interval-DP Approximation Theorem (Sections 4 & 6) -/

lemma cost_eq_zero_of_le_one {m : ℕ} (hm : m ≤ 1) (adj : Fin m → Fin m → Bool)
    (σ : Equiv.Perm (Fin m)) : cost adj σ = 0 := by
  unfold cost
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨u, v⟩ _
  simp only [not_and]
  intro _ hlt
  have hu := (σ u).isLt
  have hv := (σ v).isLt
  have hlt_val : (σ v).val < (σ u).val := hlt
  omega

/-- **Complete Deterministic Interval-DP Approximation Theorem (Mathieu-Schudy Sections 4 & 6)**:
For any tournament `A` on `Fin n` whose identity permutation `1` is single-vertex-move locally
optimal, any family `dp` satisfying the Figure 6 dense-leaf and middle-third split recurrence
achieves `cost A (dp 0 n _) ≤ cost A opt + (ε / 5) * cost A 1` for every `opt`. -/
lemma interval_dp_approx_bound {n : ℕ} {A : Fin n → Fin n → Bool}
    (htA : IsTournament ⟨n, A⟩)
    (hlocA : ∀ (u : Fin n) (π' : Equiv.Perm (Fin n)),
      (∀ x y : Fin n, x ≠ u → y ≠ u → (π' x < π' y ↔ x < y)) →
      cost A 1 ≤ cost A π')
    (ε : Tolerance)
    (dp : ∀ (a m : ℕ), a + m ≤ n → Equiv.Perm (Fin m))
    (hdense : ∀ (a m : ℕ) (ha : a + m ≤ n),
      let sub : Fin m → Fin m → Bool :=
        fun i j => A ⟨a + i.val, by omega⟩ ⟨a + j.val, by omega⟩
      let η : ℚ := ε.val / 5
      let κ : ℚ := η ^ 2 / (350 * 400 ^ 2)
      let δ : ℚ := (η / 4) * κ
      κ * (m : ℚ) ^ 2 ≤ (cost sub 1 : ℚ) →
      ∀ opt_S : Equiv.Perm (Fin m),
        (cost sub (dp a m ha) : ℚ) ≤ (cost sub opt_S : ℚ) + δ * (m : ℚ) ^ 2)
    (hsplit : ∀ (a m : ℕ) (ha : a + m ≤ n),
      let sub : Fin m → Fin m → Bool :=
        fun i j => A ⟨a + i.val, by omega⟩ ⟨a + j.val, by omega⟩
      let η : ℚ := ε.val / 5
      let κ : ℚ := η ^ 2 / (350 * 400 ^ 2)
      (hm2 : 2 ≤ m) → (cost sub 1 : ℚ) < κ * (m : ℚ) ^ 2 →
      ∀ (k : ℕ), (m + 2) / 3 ≤ k → (hk2 : k ≤ (2 * m) / 3) →
        ∀ τ_cat : Equiv.Perm (Fin m),
          (∀ (i : Fin m) (hi : i.val < k),
            (τ_cat i).val = (dp a k (by omega) ⟨i.val, hi⟩).val) →
          (∀ (i : Fin m) (hik : k ≤ i.val),
            (τ_cat i).val = k +
              (dp (a + k) (m - k) (by omega) ⟨i.val - k, by omega⟩).val) →
          cost sub (dp a m ha) ≤ cost sub τ_cat)
    (opt : Equiv.Perm (Fin n)) :
    (cost A (dp 0 n (Nat.zero_add n).le) : ℝ) ≤
      (cost A opt : ℝ) + ((ε.val / 5 : ℚ) : ℝ) * (cost A 1 : ℝ) := by
  let ηQ : ℚ := ε.val / 5
  let κQ : ℚ := ηQ ^ 2 / (350 * 400 ^ 2)
  let δQ : ℚ := (ηQ / 4) * κQ
  let η : ℝ := (ηQ : ℝ)
  let κ : ℝ := (κQ : ℝ)
  have hε_pos : (0 : ℚ) < ε.val := ε.property
  have hηQ_pos : 0 < ηQ := by dsimp [ηQ]; positivity
  have hη_pos : 0 < η := by dsimp [η]; exact_mod_cast hηQ_pos
  have hκ_eq : κ = η ^ 2 / (350 * 400 ^ 2) := by
    dsimp [κ, κQ, η]; push_cast; norm_num
  have hroot_sub : (fun i j : Fin n =>
      A ⟨0 + i.val, by omega⟩ ⟨0 + j.val, by omega⟩) = A := by
    ext i j
    have hi : (⟨0 + i.val, by omega⟩ : Fin n) = i := by ext; simp
    have hj : (⟨0 + j.val, by omega⟩ : Fin n) = j := by ext; simp
    rw [hi, hj]
  by_cases hn1 : n ≤ 1
  · rw [cost_eq_zero_of_le_one hn1, cost_eq_zero_of_le_one hn1, cost_eq_zero_of_le_one hn1]
    simp
  have hn2 : 2 ≤ n := by omega
  by_cases hroot_dense : κQ * (n : ℚ) ^ 2 ≤ (cost A 1 : ℚ)
  · have hd0 := hdense 0 n (Nat.zero_add n).le
    dsimp only at hd0
    rw [hroot_sub] at hd0
    have hq : (cost A (dp 0 n (Nat.zero_add n).le) : ℚ) ≤
        (cost A opt : ℚ) + δQ * (n : ℚ) ^ 2 := hd0 hroot_dense opt
    have hq' : (cost A (dp 0 n (Nat.zero_add n).le) : ℚ) ≤
        (cost A opt : ℚ) + ηQ * (cost A 1 : ℚ) := by
      have h1 : δQ * (n : ℚ) ^ 2 = (ηQ / 4) * (κQ * (n : ℚ) ^ 2) := by dsimp [δQ]; ring
      have h2 : (ηQ / 4) * (κQ * (n : ℚ) ^ 2) ≤ (ηQ / 4) * (cost A 1 : ℚ) :=
        mul_le_mul_of_nonneg_left hroot_dense (by positivity)
      have h3 : (ηQ / 4) * (cost A 1 : ℚ) ≤ ηQ * (cost A 1 : ℚ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      linarith
    have hr : (cost A (dp 0 n (Nat.zero_add n).le) : ℝ) ≤
        (((cost A opt : ℚ) + ηQ * (cost A 1 : ℚ) : ℚ) : ℝ) := by exact_mod_cast hq'
    push_cast at hr
    exact hr
  have hstrong : ∀ m : ℕ, 1 ≤ m → ∀ a : ℕ, ∀ ha : a + m ≤ n,
      let sub : Fin m → Fin m → Bool :=
        fun i j => A ⟨a + i.val, by omega⟩ ⟨a + j.val, by omega⟩
      (cost sub 1 : ℝ) ≤ 9 * κ * (m : ℝ) ^ 2 →
      ∀ opt_S : Equiv.Perm (Fin m),
        (cost sub (dp a m ha) : ℝ) - (cost sub opt_S : ℝ) ≤
          (7 / 8) * η * (cost sub 1 : ℝ) -
            (1200 / (m : ℝ)) * (cost sub 1 : ℝ) * Real.sqrt (cost sub 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm1 a ha sub hc_inv opt_S
      by_cases hm_eq1 : m ≤ 1
      · rw [cost_eq_zero_of_le_one hm_eq1, cost_eq_zero_of_le_one hm_eq1,
            cost_eq_zero_of_le_one hm_eq1]
        simp
      have hm2 : 2 ≤ m := by omega
      by_cases h_is_dense : κQ * (m : ℚ) ^ 2 ≤ (cost sub 1 : ℚ)
      · have hd_q : (cost sub (dp a m ha) : ℚ) ≤
            (cost sub opt_S : ℚ) + δQ * (m : ℚ) ^ 2 := hdense a m ha h_is_dense opt_S
        have hd_q' : (cost sub (dp a m ha) : ℚ) - (cost sub opt_S : ℚ) ≤
            (1 / 4) * ηQ * (cost sub 1 : ℚ) := by
          have h1 : δQ * (m : ℚ) ^ 2 = (1 / 4) * ηQ * (κQ * (m : ℚ) ^ 2) := by
            dsimp [δQ]; ring
          have h2 : (1 / 4) * ηQ * (κQ * (m : ℚ) ^ 2) ≤ (1 / 4) * ηQ * (cost sub 1 : ℚ) :=
            mul_le_mul_of_nonneg_left h_is_dense (by positivity)
          linarith
        have hd_r : (cost sub (dp a m ha) : ℝ) - (cost sub opt_S : ℝ) ≤
            (1 / 4) * η * (cost sub 1 : ℝ) := by
          have hcast : (((cost sub (dp a m ha) : ℚ) - (cost sub opt_S : ℚ) : ℚ) : ℝ) ≤
              (((1 / 4) * ηQ * (cost sub 1 : ℚ) : ℚ) : ℝ) := by exact_mod_cast hd_q'
          push_cast at hcast
          exact hcast
        have hleaf := upward_potential_leaf hm1 hη_pos (Nat.cast_nonneg (cost sub 1))
          (by rwa [← hκ_eq])
        linarith
      · have hsparse_q : (cost sub 1 : ℚ) < κQ * (m : ℚ) ^ 2 := lt_of_not_ge h_is_dense
        have hsparse_r : (cost sub 1 : ℝ) ≤ κ * (m : ℝ) ^ 2 := by
          have hle_q : (cost sub 1 : ℚ) ≤ κQ * (m : ℚ) ^ 2 := le_of_lt hsparse_q
          have hcast : ((cost sub 1 : ℚ) : ℝ) ≤ ((κQ * (m : ℚ) ^ 2 : ℚ) : ℝ) := by
            exact_mod_cast hle_q
          simpa [κ] using hcast
        let emb : Fin m ↪ Fin n :=
          ⟨fun i => ⟨a + i.val, by omega⟩, fun i j h => by
            simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩
        have htsub : IsTournament ⟨m, sub⟩ := isTournament_sub htA emb
        have hloc_sub := interval_local_opt ha A hlocA
        obtain ⟨π_star, _, hstar_min⟩ :=
          Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin m)))
            (cost sub) Finset.univ_nonempty
        have hstar_le_opt : cost sub π_star ≤ cost sub opt_S :=
          hstar_min opt_S (Finset.mem_univ _)
        have hstar_le_one : cost sub π_star ≤ cost sub 1 :=
          hstar_min 1 (Finset.mem_univ _)
        have hfoot : (∑ u : Fin m, Int.natAbs ((u : ℤ) - (π_star u : ℤ))) ≤ 4 * cost sub 1 := by
          have hf1 := footrule_le_two_kendallTau (1 : Equiv.Perm (Fin m)) π_star
          have hf2 := kendallTau_le_cost_add_cost htsub 1 π_star
          have hf1' : (∑ u : Fin m, Int.natAbs ((u : ℤ) - (π_star u : ℤ))) ≤
              2 * ((Finset.univ : Finset (Fin m × Fin m)).filter
                (fun e => (1 : Equiv.Perm (Fin m)) e.1 < (1 : Equiv.Perm (Fin m)) e.2 ∧
                  π_star e.2 < π_star e.1)).card := hf1
          omega
        obtain ⟨k, π_good, hk1, hk2, hresp, hgood_cost⟩ :=
          exists_good_middle_split hm2 htsub hloc_sub π_star hfoot
        have hk_le_m : k ≤ m := by omega
        have hk_bounds : 1 ≤ k ∧ k < m ∧ 1 ≤ m - k ∧ m - k < m ∧
            m ≤ 3 * k ∧ m ≤ 3 * (m - k) := by omega
        obtain ⟨π_L, π_R, hgoodL, hgoodR⟩ := exists_split_of_respects hk_le_m π_good hresp
        let τ_L := dp a k (by omega)
        let τ_R := dp (a + k) (m - k) (by omega)
        obtain ⟨τ_cat, hcatL, hcatR⟩ := exists_concatPerm hk_le_m τ_L τ_R
        have hdp_le_cat : cost sub (dp a m ha) ≤ cost sub τ_cat :=
          hsplit a m ha hm2 hsparse_q k hk1 hk2 τ_cat hcatL hcatR
        let sub_L : Fin k → Fin k → Bool :=
          fun i j => A ⟨a + i.val, by omega⟩ ⟨a + j.val, by omega⟩
        let sub_R : Fin (m - k) → Fin (m - k) → Bool :=
          fun i j => A ⟨(a + k) + i.val, by omega⟩ ⟨(a + k) + j.val, by omega⟩
        have hsubL_eq :
            (fun i j : Fin k => sub ⟨i.val, lt_of_lt_of_le i.isLt hk_le_m⟩
              ⟨j.val, lt_of_lt_of_le j.isLt hk_le_m⟩) = sub_L := rfl
        have hsubR_eq :
            (fun i j : Fin (m - k) => sub ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩) = sub_R := by
          ext i j
          dsimp [sub, sub_R]
          have hi : (⟨a + (k + i.val), by omega⟩ : Fin n) = ⟨(a + k) + i.val, by omega⟩ := by
            ext; dsimp; omega
          have hj : (⟨a + (k + j.val), by omega⟩ : Fin n) = ⟨(a + k) + j.val, by omega⟩ := by
            ext; dsimp; omega
          rw [hi, hj]
        have hcost_good_eq := cost_concat_eq hk_le_m sub π_L π_R π_good hgoodL hgoodR
        have hcost_cat_eq := cost_concat_eq hk_le_m sub τ_L τ_R τ_cat hcatL hcatR
        have hcost_one_eq := cost_one_split_eq hk_le_m sub
        rw [hsubL_eq, hsubR_eq] at hcost_good_eq hcost_cat_eq hcost_one_eq
        have hdiff_dp :
            (cost sub (dp a m ha) : ℝ) - (cost sub π_good : ℝ) ≤
              ((cost sub_L τ_L : ℝ) - (cost sub_L π_L : ℝ)) +
              ((cost sub_R τ_R : ℝ) - (cost sub_R π_R : ℝ)) := by
          have hnat : cost sub (dp a m ha) + (cost sub_L π_L + cost sub_R π_R) ≤
              cost sub π_good + (cost sub_L τ_L + cost sub_R τ_R) := by
            omega
          have hreal : ((cost sub (dp a m ha) + (cost sub_L π_L + cost sub_R π_R) : ℕ) : ℝ) ≤
              ((cost sub π_good + (cost sub_L τ_L + cost sub_R τ_R) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          push_cast at hreal
          linarith
        have hc_sum_nat : cost sub_L 1 + cost sub_R 1 ≤ cost sub 1 := by omega
        have hcL_inv : (cost sub_L 1 : ℝ) ≤ 9 * κ * (k : ℝ) ^ 2 := by
          have hcL_le : (cost sub_L 1 : ℝ) ≤ (cost sub 1 : ℝ) := by
            exact_mod_cast le_trans (Nat.le_add_right _ _) hc_sum_nat
          have hm_3k : (m : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hk_bounds.2.2.2.2.1
          have hsq : (m : ℝ) ^ 2 ≤ 9 * (k : ℝ) ^ 2 := by
            have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            nlinarith
          have hκ_nn : 0 ≤ κ := by rw [hκ_eq]; positivity
          have h1 : κ * (m : ℝ) ^ 2 ≤ 9 * κ * (k : ℝ) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hsq hκ_nn
            linarith
          linarith
        have hcR_inv : (cost sub_R 1 : ℝ) ≤ 9 * κ * ((m - k : ℕ) : ℝ) ^ 2 := by
          have hcR_le : (cost sub_R 1 : ℝ) ≤ (cost sub 1 : ℝ) := by
            exact_mod_cast le_trans (Nat.le_add_left _ _) hc_sum_nat
          have hm_3r : (m : ℝ) ≤ 3 * ((m - k : ℕ) : ℝ) := by exact_mod_cast hk_bounds.2.2.2.2.2
          have hsq : (m : ℝ) ^ 2 ≤ 9 * ((m - k : ℕ) : ℝ) ^ 2 := by
            have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            nlinarith
          have hκ_nn : 0 ≤ κ := by rw [hκ_eq]; positivity
          have h1 : κ * (m : ℝ) ^ 2 ≤ 9 * κ * ((m - k : ℕ) : ℝ) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hsq hκ_nn
            linarith
          linarith
        have ihL : (cost sub_L τ_L : ℝ) - (cost sub_L π_L : ℝ) ≤
            (7 / 8) * η * (cost sub_L 1 : ℝ) -
              (1200 / (k : ℝ)) * (cost sub_L 1 : ℝ) * Real.sqrt (cost sub_L 1) :=
          ih k hk_bounds.2.1 hk_bounds.1 a (by omega) hcL_inv π_L
        have ihR : (cost sub_R τ_R : ℝ) - (cost sub_R π_R : ℝ) ≤
            (7 / 8) * η * (cost sub_R 1 : ℝ) -
              (1200 / ((m - k : ℕ) : ℝ)) * (cost sub_R 1 : ℝ) * Real.sqrt (cost sub_R 1) :=
          ih (m - k) hk_bounds.2.2.2.1 hk_bounds.2.2.1 (a + k) (by omega) hcR_inv π_R
        have hc_sum_r : (cost sub_L 1 : ℝ) + (cost sub_R 1 : ℝ) ≤ (cost sub 1 : ℝ) := by
          exact_mod_cast hc_sum_nat
        have hpot :
            ((7 / 8) * η * (cost sub_L 1 : ℝ) -
              (1200 / (k : ℝ)) * (cost sub_L 1 : ℝ) * Real.sqrt (cost sub_L 1)) +
            ((7 / 8) * η * (cost sub_R 1 : ℝ) -
              (1200 / ((m - k : ℕ) : ℝ)) * (cost sub_R 1 : ℝ) * Real.sqrt (cost sub_R 1)) +
            (400 / (m : ℝ)) * (cost sub 1 : ℝ) * Real.sqrt (cost sub 1) ≤
            (7 / 8) * η * (cost sub 1 : ℝ) -
              (1200 / (m : ℝ)) * (cost sub 1 : ℝ) * Real.sqrt (cost sub 1) :=
          upward_potential_step hm2 hk1 hk2 hη_pos
            (Nat.cast_nonneg _) (Nat.cast_nonneg _) hc_sum_r (by rwa [← hκ_eq])
        have hstar_opt_r : (cost sub π_star : ℝ) ≤ (cost sub opt_S : ℝ) := by
          exact_mod_cast hstar_le_opt
        linarith
  have hroot_sparse_r : (cost A 1 : ℝ) ≤ 9 * κ * (n : ℝ) ^ 2 := by
    have hlt_q : (cost A 1 : ℚ) < κQ * (n : ℚ) ^ 2 := lt_of_not_ge hroot_dense
    have hcast : ((cost A 1 : ℚ) : ℝ) ≤ ((κQ * (n : ℚ) ^ 2 : ℚ) : ℝ) := by
      exact_mod_cast le_of_lt hlt_q
    have h1 : (cost A 1 : ℝ) ≤ κ * (n : ℝ) ^ 2 := by simpa [κ] using hcast
    have hκ_nn : 0 ≤ κ * (n : ℝ) ^ 2 := by rw [hκ_eq]; positivity
    linarith
  have hmain_root := hstrong n (by omega) 0 (Nat.zero_add n).le
    (by rw [hroot_sub]; exact hroot_sparse_r) opt
  rw [hroot_sub] at hmain_root
  have hterm_nn : 0 ≤ (1200 / (n : ℝ)) * (cost A 1 : ℝ) * Real.sqrt (cost A 1) := by positivity
  have hη_le : (7 / 8) * η * (cost A 1 : ℝ) ≤ η * (cost A 1 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  linarith

end OMA.R_opg_ptas_for_feedback_arc_set_in_tournaments_R1

end

-- Source module: TournamentIntervalDP
section

namespace TournamentIntervalDP

open TournamentBucketCost TournamentCandidateSearch

abbrev Rank (m : ℕ) := Equiv.Perm (Fin m)
abbrev Adjacency (m : ℕ) := Fin m → Fin m → Bool

/-- A consecutive interval in the coordinates of the preprocessing permutation. -/
def slice {n : ℕ} (A : Adjacency n) (a m : ℕ) (ha : a + m ≤ n) : Adjacency m :=
  fun i j => A ⟨a + i.val, by omega⟩ ⟨a + j.val, by omega⟩

private def coordinates {k m : ℕ} (hk : k ≤ m) : Fin k ⊕ Fin (m-k) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Place the left ranking before the right ranking, with right ranks shifted by k. -/
def join {m k : ℕ} (hk : k ≤ m) (left : Rank k) (right : Rank (m-k)) : Rank m :=
  (coordinates hk).symm.trans ((left.sumCongr right).trans (coordinates hk))

theorem join_left {m k : ℕ} (hk : k ≤ m) (left : Rank k) (right : Rank (m-k))
    (i : Fin m) (hi : i.val < k) :
    (join hk left right i).val = (left ⟨i.val, hi⟩).val := by
  let u : Fin k := ⟨i.val, hi⟩
  have heq : coordinates hk (Sum.inl u) = i := Fin.ext rfl
  change ((coordinates hk) ((left.sumCongr right) ((coordinates hk).symm i))).val = (left u).val
  rw [← heq, Equiv.symm_apply_apply]
  rfl

theorem join_right {m k : ℕ} (hk : k ≤ m) (left : Rank k) (right : Rank (m-k))
    (i : Fin m) (hi : k ≤ i.val) :
    (join hk left right i).val = k + (right ⟨i.val-k, by omega⟩).val := by
  let v : Fin (m-k) := ⟨i.val-k, by omega⟩
  have heq : coordinates hk (Sum.inr v) = i := by
    apply Fin.ext
    change k + (i.val-k) = i.val
    omega
  change ((coordinates hk) ((left.sumCongr right) ((coordinates hk).symm i))).val = k + (right v).val
  rw [← heq, Equiv.symm_apply_apply]
  rfl

/-- The two pointwise equations in the reduction's sparse clause characterize the candidate. -/
theorem eq_join_of_parts {m k : ℕ} (hk : k ≤ m) (left : Rank k) (right : Rank (m-k))
    (c : Rank m)
    (hl : ∀ i : Fin m, ∀ hi : i.val < k, (c i).val = (left ⟨i.val, hi⟩).val)
    (hr : ∀ i : Fin m, ∀ hi : k ≤ i.val, (c i).val = k + (right ⟨i.val-k, by omega⟩).val) :
    c = join hk left right := by
  ext i
  by_cases hi : i.val < k
  · exact (hl i hi).trans (join_left hk left right i hi).symm
  · exact (hr i (by omega)).trans (join_right hk left right i (by omega)).symm

abbrev Children (m : ℕ) :=
  ∀ (k : ℕ), 0 < k → k < m → Rank k × Rank (m-k)

private def candidate {m : ℕ} (children : Children m) (i : Fin m) : Rank m :=
  if hp : 0 < i.val then
    let parts := children i.val hp i.isLt
    join i.isLt.le parts.1 parts.2
  else Equiv.refl _

/-- Minimize over the dense candidate and all proper splits. The zero index
contributes identity, including it as an additional fallback when m is positive. -/
def cell {m : ℕ} (A : Adjacency m) (dense : Rank m) (children : Children m) : Rank m :=
  best (cost A) dense ((List.finRange m).map (candidate children))

theorem cell_le_dense {m : ℕ} (A : Adjacency m) (dense : Rank m) (children : Children m) :
    cost A (cell A dense children) ≤ cost A dense := best_le _ _ _ List.mem_cons_self

theorem cell_le_join {m : ℕ} (A : Adjacency m) (dense : Rank m) (children : Children m)
    (k : ℕ) (hpos : 0 < k) (hlt : k < m) :
    cost A (cell A dense children) ≤
      cost A (join hlt.le (children k hpos hlt).1 (children k hpos hlt).2) := by
  apply best_le
  apply List.mem_cons_of_mem
  apply List.mem_map.mpr
  exact ⟨⟨k, hlt⟩, List.mem_finRange _, by simp [candidate, hpos]⟩

/-- Executable reference recurrence. The representation here is recursive.
A table implementation may cache its values by interval endpoints. -/
def solve {n : ℕ} (A : Adjacency n)
    (oracle : ∀ a m, a+m ≤ n → Rank m) (a m : ℕ) (h : a+m ≤ n) : Rank m :=
  cell (slice A a m h) (oracle a m h) (fun k hpos hlt =>
    (solve A oracle a k (by omega), solve A oracle (a+k) (m-k) (by omega)))
termination_by m
decreasing_by all_goals omega

theorem solve_le_oracle {n : ℕ} (A : Adjacency n) (oracle : ∀ a m, a+m ≤ n → Rank m)
    (a m : ℕ) (h : a+m ≤ n) :
    cost (slice A a m h) (solve A oracle a m h) ≤ cost (slice A a m h) (oracle a m h) := by
  rw [solve]
  apply cell_le_dense

/-- The actual recurrence dominates every comparator obeying the two child equations.
It covers the entire range of cuts quantified by R1.H3. -/
theorem solve_split {n : ℕ} (A : Adjacency n) (oracle : ∀ a m, a+m ≤ n → Rank m)
    (a m : ℕ) (h : a+m ≤ n) (hm : 2 ≤ m) (k : ℕ)
    (hk1 : (m+2)/3 ≤ k) (hk2 : k ≤ (2*m)/3) (c : Rank m)
    (hl : ∀ i : Fin m, ∀ hi : i.val < k,
      (c i).val = (solve A oracle a k (by omega) ⟨i.val, hi⟩).val)
    (hr : ∀ i : Fin m, ∀ hi : k ≤ i.val,
      (c i).val = k + (solve A oracle (a+k) (m-k) (by omega) ⟨i.val-k, by omega⟩).val) :
    cost (slice A a m h) (solve A oracle a m h) ≤ cost (slice A a m h) c := by
  have hlt : k < m := by omega
  rw [eq_join_of_parts hlt.le (solve A oracle a k (by omega))
    (solve A oracle (a+k) (m-k) (by omega)) c hl hr]
  conv_lhs => rw [solve]
  exact cell_le_join _ _ _ k (by omega) hlt

/-- Use the deterministic additive algorithm on each induced interval. -/
def denseOracle {n : ℕ} (δ : ℚ) (A : Adjacency n) (a m : ℕ) (h : a+m ≤ n) : Rank m :=
  TournamentAdditiveAlgorithm.algorithm δ (slice A a m h)

theorem solve_additive_on_interval {n : ℕ} (δ : ℚ) (hδ : 0 < δ) (A : Adjacency n)
    (a m : ℕ) (h : a+m ≤ n) (p : Rank m) :
    (cost (slice A a m h) (solve A (denseOracle δ A) a m h) : ℚ) ≤
      (cost (slice A a m h) p : ℚ) + δ * (m : ℚ)^2 := by
  apply le_trans (Nat.cast_le.mpr (solve_le_oracle A (denseOracle δ A) a m h))
  exact TournamentAdditiveAlgorithm.additive_bound δ hδ _ p

end TournamentIntervalDP

end

-- Source module: TournamentIntervalDPApproximation
section

/-!
This integration uses csjune's R1 reduction at commit
cd5137adb527f566af53f0f38a92c8bdf50ca0d7 and lozeio's local-search
preprocessor, recorded in research notes 907590, 907592, and 907593.
The deterministic interval approximation analysis follows Mathieu and Schudy.
The five-approximation by indegree order follows Coppersmith, Fleischer, and Rudra.
-/

namespace TournamentIntervalDPApproximation

open TournamentIntervalDP
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
open OMA.R_opg_ptas_for_feedback_arc_set_in_tournaments_R1

def precision (ε : Tolerance) : ℚ :=
  ((ε.val / 5) / 4) * ((ε.val / 5) ^ 2 / (350 * 400 ^ 2))

theorem precision_pos (ε : Tolerance) : 0 < precision ε := by
  have h := ε.property
  unfold precision
  positivity

def intervalRank {n : ℕ} (ε : Tolerance) (A : Adjacency n) : Rank n :=
  solve A (denseOracle (precision ε) A) 0 n (Nat.zero_add n).le

/-- Instantiate both recurrence premises of the pinned reduction with our computed
interval ranks, under identity local optimality in these coordinates. -/
theorem interval_guarantee {n : ℕ} (A : Adjacency n) (ht : IsTournament ⟨n, A⟩)
    (hloc : ∀ (u : Fin n) (τ : Rank n),
      (∀ x y, x ≠ u → y ≠ u → (τ x < τ y ↔ x < y)) → cost A 1 ≤ cost A τ)
    (ε : Tolerance) (p : Rank n) :
    (cost A (intervalRank ε A) : ℝ) ≤
      (cost A p : ℝ) + ((ε.val / 5 : ℚ) : ℝ) * (cost A 1 : ℝ) := by
  apply interval_dp_approx_bound ht hloc ε (solve A (denseOracle (precision ε) A))
  · intro a m ha
    dsimp only
    intro _ opt
    exact solve_additive_on_interval (precision ε) (precision_pos ε) A a m ha opt
  · intro a m ha
    dsimp only
    intro hm _ k hk1 hk2 c hl hr
    exact solve_split A (denseOracle (precision ε) A) a m ha hm k hk1 hk2 c hl hr

/-- Compute the local-search starting order, solve intervals in those coordinates,
and translate the resulting ranking back to the original vertex numbering. -/
def algorithm (ε : Tolerance) (input : Input) : Rank input.1 :=
  let π := TournamentLocal.localRank input
  let A := fun i j => input.2 (π.symm i) (π.symm j)
  π.trans (intervalRank ε A)

/-- Correctness of the finite reference algorithm, without a machine runtime claim. -/
theorem multiplicative_bound (ε : Tolerance) (input : Input) (ht : IsTournament input)
    (opt : Rank input.1) :
    (cost input.2 (algorithm ε input) : ℚ) ≤ (1 + ε.val) * (cost input.2 opt : ℚ) := by
  let π := TournamentLocal.localRank input
  let A := fun i j => input.2 (π.symm i) (π.symm j)
  let optA := π.symm.trans opt
  obtain ⟨reported, degreeOrder, henc, hdegree, hsorted, hlocal⟩ :=
    TournamentLocal.preprocessor_correct input
  have heq : π = reported := by
    ext i
    exact congrFun (List.ofFn_injective henc) i
  subst reported
  have htA : IsTournament ⟨input.1, A⟩ :=
    isTournament_sub ht ⟨π.symm, π.symm.injective⟩
  have hlocalCost : cost A 1 = cost input.2 π := by
    have hid : π.trans (1 : Rank input.1) = π := by ext; rfl
    simpa only [hid] using (cost_conj input.2 π 1).symm
  have hlocalA (u : Fin input.1) (τ : Rank input.1)
      (hτ : ∀ x y, x ≠ u → y ≠ u → (τ x < τ y ↔ x < y)) : cost A 1 ≤ cost A τ := by
    rw [hlocalCost, ← cost_conj input.2 π τ]
    apply hlocal (π.symm u)
    intro x y hx hy
    apply hτ
    · exact fun h => hx (π.injective (h.trans (π.apply_symm_apply u).symm))
    · exact fun h => hy (π.injective (h.trans (π.apply_symm_apply u).symm))
  have hborda := cost_borda_le_five_mul_cost ht degreeOrder opt hsorted
  have hfive : (cost A 1 : ℝ) ≤ 5 * (cost input.2 opt : ℝ) := by
    rw [hlocalCost]
    exact_mod_cast hdegree.trans hborda
  have hresult := interval_guarantee A htA hlocalA ε optA
  have hanswer : cost input.2 (algorithm ε input) = cost A (intervalRank ε A) :=
    cost_conj input.2 π _
  have hopt : cost A optA = cost input.2 opt := by
    have halt : π.trans optA = opt := by ext v; simp [optA]
    simpa only [halt] using (cost_conj input.2 π optA).symm
  rw [hopt] at hresult
  rw [hanswer]
  have heps : (0 : ℝ) < (ε.val : ℝ) := by exact_mod_cast ε.property
  have hmul := mul_le_mul_of_nonneg_left hfive (show 0 ≤ (ε.val : ℝ) / 5 by positivity)
  have hfinal : (cost A (intervalRank ε A) : ℝ) ≤
      (1 + (ε.val : ℝ)) * (cost input.2 opt : ℝ) := by
    push_cast at hresult
    linarith
  exact_mod_cast hfinal

end TournamentIntervalDPApproximation

end

-- Source module: TournamentIntervalMemo
section

namespace TournamentIntervalMemo

open TournamentIntervalDP

/-- Each row records its interval length and one permutation for each possible
starting position. The most recently built row comes first. -/
abbrev Table := List (Σ m : ℕ, List (Rank m))

/-- Return the stored ranking if both row and column exist. -/
def lookup? (a m : ℕ) : Table → Option (Rank m)
  | [] => none
  | ⟨width, row⟩ :: older =>
    if eq : width = m then ((eq ▸ row) : List (Rank m))[a]? else lookup? a m older

def read (table : Table) (a m : ℕ) : Rank m :=
  (lookup? a m table).getD (Equiv.refl _)

abbrev Oracle (n : ℕ) := ∀ a m, a+m ≤ n → Rank m

/-- A complete new row. Computing a cell reads its two smaller children from the table. -/
def makeRow {n : ℕ} (A : Adjacency n) (oracle : Oracle n) (m : ℕ) (hm : m ≤ n)
    (previous : Table) : List (Rank m) :=
  List.ofFn (fun a : Fin (n+1-m) =>
    cell (slice A a.val m (by omega)) (oracle a.val m (by omega))
      (fun k _ _ => (read previous a.val k, read previous (a.val+k) (m-k))))

/-- Build the rows with widths strictly below layers. Each recursive result is bound
once and shared while constructing and storing the next row. -/
def build {n : ℕ} (A : Adjacency n) (oracle : Oracle n) :
    (layers : ℕ) → layers ≤ n+1 → Table
  | 0, _ => []
  | m+1, h =>
    let previous := build A oracle m (by omega)
    ⟨m, makeRow A oracle m (by omega) previous⟩ :: previous

/-- Every legal interval in a completed row has an actual entry, equal as a
permutation to the reference recurrence including its tie-breaking. -/
theorem lookup_build {n : ℕ} (A : Adjacency n) (oracle : Oracle n) (layers : ℕ)
    (hlayers : layers ≤ n+1) (a m : ℕ) (h : a+m ≤ n) (done_ : m < layers) :
    lookup? a m (build A oracle layers hlayers) = some (solve A oracle a m h) := by
  induction layers generalizing a m with
  | zero => omega
  | succ d ih =>
    have hd : d ≤ n := by omega
    by_cases eq : d = m
    · subst m
      have ha : a < n+1-d := by omega
      simp [build, lookup?, makeRow, ha]
      rw [solve]
      congr 1
      funext k hp hk
      have left := ih (by omega) a k (by omega) hk
      have right := ih (by omega) (a+k) (d-k) (by omega) (by omega)
      simp only [read, left, right, Option.getD_some]
    · simp only [build, lookup?, dif_neg eq]
      exact ih (by omega) a m h (by omega)

/-- Materialize all n+1 rows, then read the root interval. -/
def root {n : ℕ} (A : Adjacency n) (oracle : Oracle n) : Rank n :=
  read (build A oracle (n+1) le_rfl) 0 n

theorem root_eq_solve {n : ℕ} (A : Adjacency n) (oracle : Oracle n) :
    root A oracle = solve A oracle 0 n (Nat.zero_add n).le := by
  simp only [root, read, lookup_build A oracle (n+1) le_rfl 0 n (by omega) (by omega),
    Option.getD_some]

/-- Count permutation entries in the physical list of rows. -/
def entries (table : Table) : ℕ := (table.map (fun r => r.2.length)).sum

theorem entries_build {n : ℕ} (A : Adjacency n) (oracle : Oracle n) (layers : ℕ)
    (h : layers ≤ n+1) :
    entries (build A oracle layers h) = ∑ m ∈ Finset.range layers, (n+1-m) := by
  induction layers with
  | zero => simp [build, entries]
  | succ d ih =>
    change (makeRow A oracle d (by omega) (build A oracle d (by omega))).length +
      entries (build A oracle d (by omega)) = _
    rw [ih, Finset.sum_range_succ]
    simp [makeRow, Nat.add_comm]

theorem full_table_entries {n : ℕ} (A : Adjacency n) (oracle : Oracle n) :
    entries (build A oracle (n+1) le_rfl) = (n+2).choose 2 := by
  rw [entries_build]
  calc
    _ = ∑ m ∈ Finset.range (n+1), ((n+1-1-m)+1) := by
      apply Finset.sum_congr rfl
      intro m hm
      have := Finset.mem_range.mp hm
      omega
    _ = ∑ m ∈ Finset.range (n+1), (m+1) := Finset.sum_range_reflect (fun m => m+1) _
    _ = (n+2).choose 2 := by simpa using Nat.sum_range_add_choose n 1

end TournamentIntervalMemo

end

-- Source module: TournamentIntervalMemoApproximation
section

namespace TournamentIntervalMemoApproximation

open TournamentIntervalDP
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments

/-- The memoized ranking algorithm, with the original input and tolerance types. -/
def algorithm (ε : Tolerance) (input : Input) : Rank input.1 :=
  let π := TournamentLocal.localRank input
  let A := fun i j => input.2 (π.symm i) (π.symm j)
  π.trans (TournamentIntervalMemo.root A (denseOracle (TournamentIntervalDPApproximation.precision ε) A))

/-- The table implementation returns the same ranking, including all tie breaks. -/
theorem algorithm_eq_reference (ε : Tolerance) (input : Input) :
    algorithm ε input = TournamentIntervalDPApproximation.algorithm ε input := by
  simp only [algorithm, TournamentIntervalDPApproximation.algorithm,
    TournamentIntervalDPApproximation.intervalRank, TournamentIntervalMemo.root_eq_solve]

/-- The multiplicative guarantee passes to the implementation that stores every interval. -/
theorem multiplicative_bound (ε : Tolerance) (input : Input) (ht : IsTournament input)
    (opt : Rank input.1) :
    (cost input.2 (algorithm ε input) : ℚ) ≤ (1 + ε.val) * (cost input.2 opt : ℚ) := by
  rw [algorithm_eq_reference]
  exact TournamentIntervalDPApproximation.multiplicative_bound ε input ht opt

end TournamentIntervalMemoApproximation

end
