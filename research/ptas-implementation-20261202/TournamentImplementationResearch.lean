import Mathlib

-- uses note #907590
-- uses note #907592
-- uses note #907593

/-!
# Feedback arcs in tournaments: executable approximation and finite machine components

`TournamentNaturalAnswer.original_quality` proves the multiplicative guarantee
for the serialized ranking's underlying list. `TournamentTM2ParsedSquare.parsed_square_in_time`
certifies execution of a finite machine from the original input word to a
state holding the parsed parameters, the matrix and the square of its order.

Uses lozeio's preprocessor (notes 907590, 907592 and 907593) and the mathematical
section of csjune's R1 reduction (commit cd5137adb527f566af53f0f38a92c8bdf50ca0d7). The interval analysis is
due to Claire Mathieu and Warren Schudy; the indegree bound is due to
Don Coppersmith, Lisa Fleischer and Atri Rudra. See README.txt for scope,
credits and reproduction.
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

-- Source module: TournamentTM2InputHeader
section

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


end TournamentTM2InputHeader

end

-- Source module: TournamentBinaryDecode
section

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


end TournamentBinaryDecode

end

-- Source module: TournamentTM2UnaryDouble
section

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


end TournamentTM2UnaryDouble

end

-- Source module: TournamentTM2Decode
section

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


end TournamentTM2Decode

end

-- Source module: TournamentInputLength
section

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

end

-- Source module: TournamentHeaderSemantics
section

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

end

-- Source module: TournamentTimedTransfer
section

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

end

-- Source module: TournamentTM2BoolScan
section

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

end

-- Source module: TournamentTM2CallerDecode
section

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


end TournamentTM2CallerDecode

end

-- Source module: TournamentTM2NumericHeader
section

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


end TournamentTM2NumericHeader

end

-- Source module: TournamentParserBudget
section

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

end

-- Source module: TournamentNumericHeaderPolynomial
section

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

end

-- Source module: TournamentAccuracyNatural
section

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


end TournamentAccuracyNatural

end

-- Source module: TournamentNaturalScoring
section

namespace TournamentNaturalScoring

open TournamentSamplingStep TournamentBranchEnumeration

variable {V L X : Type*}

/-- The integer contribution of a pair to the ranking ordered by label, then vertex ID. -/
def arcScore [LinearOrder V] [LinearOrder L] (adj : V → V → Bool) (x y : V × L) : ℕ :=
  if x.1 = y.1 then 0 else
    if x.2 < y.2 ∨ (x.2 = y.2 ∧ x.1 < y.1) then
      if adj y.1 x.1 then 1 else 0
    else if adj x.1 y.1 then 1 else 0

theorem arcScore_cast [LinearOrder V] [LinearOrder L] (adj : V → V → Bool) (x y : V × L) :
    (arcScore adj x y : ℚ) = tournamentPair adj x y := by
  unfold arcScore tournamentPair
  split_ifs <;> norm_num

theorem arcScore_le_one [LinearOrder V] [LinearOrder L] (adj : V → V → Bool) (x y : V × L) :
    arcScore adj x y ≤ 1 := by unfold arcScore; split_ifs <;> decide

def sumNat (f : X → ℕ) : List X → ℕ
  | [] => 0
  | x :: xs => f x + sumNat f xs

theorem sumNat_cast (f : X → ℕ) (xs : List X) :
    (sumNat f xs : ℚ) = total (fun x => (f x : ℚ)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumNat, total, ih]

theorem sumNat_le_length (f : X → ℕ) (h : ∀ x, f x ≤ 1) (xs : List X) :
    sumNat f xs ≤ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa [sumNat, Nat.add_comm] using Nat.add_le_add (h x) ih

variable [LinearOrder V] [LinearOrder L] (adj : V → V → Bool)

def prefixScore (p : List (V × L)) (x : V × L) : ℕ := sumNat (fun y => arcScore adj y x) p

def sampleScore (s : List (V × L)) (x : V × L) : ℕ := sumNat (arcScore adj x) s

/-- A single natural score suffices for every candidate label in the same update. -/
def score (t : ℕ) (p : List (V × L)) (n : ℕ) (s : List (V × L)) (v : V) (a : L) : ℕ :=
  t^2 * prefixScore adj p (v,a) + n * sampleScore adj s (v,a)

theorem score_cast (t : ℕ) (ht : 0 < t) (p : List (V × L)) (n : ℕ)
    (s : List (V × L)) (v : V) (a : L) :
    (score adj t p n s v a : ℚ) = (t : ℚ)^2 * objective (tournamentPair adj) t p n s v a := by
  simp only [score, prefixScore, sampleScore, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, sumNat_cast,
    arcScore_cast, objective, incoming]
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp [ht']

theorem score_le_iff (t : ℕ) (ht : 0 < t) (p : List (V × L)) (n : ℕ)
    (s : List (V × L)) (v : V) (a b : L) :
    score adj t p n s v a ≤ score adj t p n s v b ↔
      objective (tournamentPair adj) t p n s v a ≤ objective (tournamentPair adj) t p n s v b := by
  calc
    _ ↔ (score adj t p n s v a : ℚ) ≤ (score adj t p n s v b : ℚ) := Nat.cast_le.symm
    _ ↔ _ := by
      rw [score_cast adj t ht, score_cast adj t ht]
      exact mul_le_mul_iff_right₀ (by positivity)

theorem score_eq_iff (t : ℕ) (ht : 0 < t) (p : List (V × L)) (n : ℕ)
    (s : List (V × L)) (v : V) (a b : L) :
    score adj t p n s v a = score adj t p n s v b ↔
      objective (tournamentPair adj) t p n s v a = objective (tournamentPair adj) t p n s v b := by
  simp only [le_antisymm_iff, score_le_iff adj t ht]

theorem score_empty_future (t : ℕ) (p s : List (V × L)) (v : V) (a : L) :
    score adj t p 0 s v a = t^2 * prefixScore adj p (v,a) := by simp [score]

theorem score_empty_sample (t n : ℕ) (p : List (V × L)) (v : V) (a : L) :
    score adj t p n [] v a = t^2 * prefixScore adj p (v,a) := by simp [score, sampleScore, sumNat]

theorem objective_empty_future (t : ℕ) (p s : List (V × L)) (v : V) (a : L) :
    objective (tournamentPair adj) t p 0 s v a = (prefixScore adj p (v,a) : ℚ) := by
  simp [objective, incoming, prefixScore, sumNat_cast, arcScore_cast]

theorem score_le_size (t : ℕ) (p : List (V × L)) (n : ℕ)
    (s : List (V × L)) (v : V) (a : L) :
    score adj t p n s v a ≤ t^2 * p.length + n * s.length :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (sumNat_le_length _ (fun y => arcScore_le_one adj y (v,a)) p))
    (Nat.mul_le_mul_left _ (sumNat_le_length _ (arcScore_le_one adj (v,a)) s))

private theorem same_argmin {α : Type*} (f : α → ℕ) (g : α → ℚ)
    (h : ∀ a b, f a < f b ↔ g a < g b) (xs : List α) : xs.argmin f = xs.argmin g := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a ih =>
    rw [List.argmin_concat, List.argmin_concat, ih]
    cases xs.argmin g with
    | none => rfl
    | some x => simp only [h]

variable {k : ℕ}

def greedyNat [NeZero k] (t : ℕ) (p : List (V × Fin k)) (n : ℕ)
    (s : List (V × Fin k)) (v : V) : Fin k :=
  ((List.finRange k).argmin (score adj t p n s v)).getD 0

theorem greedyNat_eq [NeZero k] (t : ℕ) (ht : 0 < t) (p : List (V × Fin k)) (n : ℕ)
    (s : List (V × Fin k)) (v : V) :
    greedyNat adj t p n s v = greedy (tournamentPair adj) t p n s v := by
  unfold greedyNat greedy least
  apply congrArg (fun o : Option (Fin k) => o.getD 0)
  apply same_argmin
  intro a b
  exact (not_le.symm.trans (not_congr (score_le_iff adj t ht p n s v b a))).trans not_le

/-- Actual branch quality is the sum of the natural pair contributions. -/
def branchCost {L : Type*} [LinearOrder L] : List (V × L) → ℕ
  | [] => 0
  | x :: xs => sampleScore adj xs x + branchCost xs

theorem branchCost_cast (xs : List (V × L)) :
    (branchCost adj xs : ℚ) = pairCost (tournamentPair adj) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [branchCost, Nat.cast_add, sampleScore, sumNat_cast, arcScore_cast, pairCost, ih]

theorem branchCost_le_pairs (xs : List (V × L)) : branchCost adj xs ≤ xs.length.choose 2 := by
  have h := (internal_bounds (tournamentPair adj) (tournamentPair_unit adj) xs).2
  rw [← branchCost_cast] at h
  exact_mod_cast h

/-- Both the per-label comparison and the final branch comparison run on natural numbers. -/
def solveNat [NeZero k] (t : ℕ) (p : List (V × Fin k)) (blocks : List (List V)) : List (V × Fin k) :=
  ((enumerate (greedyNat adj t) t p blocks).argmin (fun out => branchCost adj (p ++ out))).getD []

theorem solveNat_eq [NeZero k] (t : ℕ) (ht : 0 < t) (p : List (V × Fin k)) (blocks : List (List V)) :
    solveNat adj t p blocks = solve (tournamentPair adj) t p blocks := by
  have hgreedy : greedyNat (k := k) adj t = greedy (tournamentPair adj) t :=
    funext (fun p => funext (fun n => funext (fun s => funext (greedyNat_eq adj t ht p n s))))
  unfold solveNat solve least
  rw [hgreedy]
  apply congrArg (fun o : Option (List (V × Fin k)) => o.getD [])
  apply same_argmin
  intro a b
  rw [← branchCost_cast, ← branchCost_cast, Nat.cast_lt]

end TournamentNaturalScoring

end

-- Source module: TournamentNaturalAdditiveAlgorithm
section

namespace TournamentNaturalAdditiveAlgorithm

open TournamentAccuracyNatural TournamentAccuracyParameters TournamentBalancedBlocks
open TournamentBucketRanking TournamentOutputRanking TournamentNaturalScoring
open TournamentIntervalDP
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (Input Tolerance IsTournament)

/-- Compute a ranking with integer label and branch scores, for supplied positive
bucket count and sample scale. Only the count is needed for totality of this function. -/
def withParameters {n : ℕ} (adj : Adjacency n) (k t : ℕ) (hk : 0 < k) : Rank n :=
  letI : NeZero k := ⟨hk.ne'⟩
  ranking (labelOf (solveNat (k := k) adj t [] (blocks n hk)))

/-- Both parameters come from the two natural fields of the tolerance header.
No rational operations enter the computation of this ranking. -/
def algorithm (a b : ℕ) {n : ℕ} (adj : Adjacency n) : Rank n :=
  withParameters adj (bucketCount a b) (sampleScale a b) (by simp [bucketCount])

private theorem eq_of_parameters {n : ℕ} (a b : ℕ) (δ : ℚ) (adj : Adjacency n)
    (hk : bucketCount a b = buckets δ) (ht : sampleScale a b = scale δ) :
    algorithm a b adj = TournamentAdditiveAlgorithm.algorithm δ adj := by
  have h (k t : ℕ) (hkpos : 0 < k) (heq : k = buckets δ) (hteq : t = scale δ) :
      withParameters adj k t hkpos = TournamentAdditiveAlgorithm.algorithm δ adj := by
    subst k
    subst t
    let _ : NeZero (buckets δ) := ⟨(buckets_pos δ).ne'⟩
    unfold withParameters TournamentAdditiveAlgorithm.algorithm outputRanking outputLabels
    rw [solveNat_eq adj (scale δ) (scale_pos δ)]
  exact h _ _ _ hk ht

/-- All natural inputs, including unreduced fractions and either field being zero. -/
theorem algorithm_eq_fraction (a b : ℕ) {n : ℕ} (adj : Adjacency n) :
    algorithm a b adj = TournamentAdditiveAlgorithm.algorithm ((a : ℚ) / b) adj :=
  eq_of_parameters a b _ adj (parameters_eq a b).1 (parameters_eq a b).2

/-- In particular the exact two fields emitted by the problem encoder suffice. -/
theorem algorithm_eq_encoded (δ : ℚ) (hδ : 0 < δ) {n : ℕ} (adj : Adjacency n) :
    algorithm δ.num.natAbs δ.den adj = TournamentAdditiveAlgorithm.algorithm δ adj :=
  eq_of_parameters _ _ δ adj (encoded_parameters_eq δ hδ).1 (encoded_parameters_eq δ hδ).2

/-- A drop-in rational-argument interface. The old total function uses one bucket
and unit sample scale for every nonpositive tolerance. -/
def atRational (δ : ℚ) {n : ℕ} (adj : Adjacency n) : Rank n :=
  algorithm (if 0 < δ then δ.num.natAbs else 0) δ.den adj

theorem atRational_eq (δ : ℚ) {n : ℕ} (adj : Adjacency n) :
    atRational δ adj = TournamentAdditiveAlgorithm.algorithm δ adj := by
  by_cases h : 0 < δ
  · simpa only [atRational, if_pos h] using algorithm_eq_encoded δ h adj
  · simp only [atRational, if_neg h]
    have hb : buckets δ = 1 := by
      rw [buckets, Nat.ceil_eq_zero.mpr (div_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt h))]
    have hs : scale δ = 1 := by
      rw [scale, Nat.ceil_eq_zero.mpr (div_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt h))]
    exact eq_of_parameters _ _ _ _ ((zero_numerator _).1.trans hb.symm) ((zero_numerator _).2.trans hs.symm)

/-- Bound for the raw natural fields, without any fraction-reduction requirement. -/
theorem additive_bound_fraction (a b : ℕ) (hab : 0 < (a : ℚ) / b) {n : ℕ}
    (adj : Adjacency n) (p : Rank n) :
    (TournamentBucketCost.cost adj (algorithm a b adj) : ℚ) ≤
      (TournamentBucketCost.cost adj p : ℚ) + ((a : ℚ) / b) * (n : ℚ)^2 := by
  rw [algorithm_eq_fraction]
  exact TournamentAdditiveAlgorithm.additive_bound _ hab adj p

theorem additive_bound (δ : ℚ) (hδ : 0 < δ) {n : ℕ} (adj : Adjacency n) (p : Rank n) :
    (TournamentBucketCost.cost adj (algorithm δ.num.natAbs δ.den adj) : ℚ) ≤
      (TournamentBucketCost.cost adj p : ℚ) + δ * (n : ℚ)^2 := by
  rw [algorithm_eq_encoded δ hδ]
  exact TournamentAdditiveAlgorithm.additive_bound δ hδ adj p

/-- The unreduced numerator and denominator of R1's dense tolerance. -/
def denseNumerator (a : ℕ) := a^3
def denseDenominator (b : ℕ) := (5^3 * 4 * 350 * 400^2) * b^3

theorem precision_eq_fraction (ε : Tolerance) (a b : ℕ) (h : (a : ℚ)/b = ε.val) :
    (denseNumerator a : ℚ) / (denseDenominator b : ℚ) = TournamentIntervalDPApproximation.precision ε := by
  have hb : b ≠ 0 := by
    intro hz
    have hz' : ε.val = 0 := by simpa [hz] using h.symm
    exact ε.property.ne' hz'
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  unfold denseNumerator denseDenominator TournamentIntervalDPApproximation.precision
  rw [← h]
  push_cast
  field_simp [hb']
  ring

theorem header_fraction (ε : Tolerance) :
    (ε.val.num.natAbs : ℚ) / ε.val.den = ε.val := by
  have hn : (ε.val.num.natAbs : ℚ) = (ε.val.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr ε.property.le)]
  simpa only [hn] using Rat.num_div_den ε.val

/-- Compute the actual memoized approximation using only the natural tolerance fields,
the matrix, and natural-valued scores. The local preprocessing is lozeio's algorithm. -/
def memoAlgorithm (a b : ℕ) (input : Input) : Rank input.1 :=
  let π := TournamentLocal.localRank input
  let A := fun i j => input.2 (π.symm i) (π.symm j)
  let oracle : TournamentIntervalMemo.Oracle input.1 := fun start width h =>
    algorithm (denseNumerator a) (denseDenominator b) (slice A start width h)
  π.trans (TournamentIntervalMemo.root A oracle)

theorem memo_eq_fraction (ε : Tolerance) (a b : ℕ) (h : (a : ℚ)/b = ε.val) (input : Input) :
    memoAlgorithm a b input = TournamentIntervalMemoApproximation.algorithm ε input := by
  unfold memoAlgorithm TournamentIntervalMemoApproximation.algorithm
  simp only [algorithm_eq_fraction, precision_eq_fraction ε a b h]
  rfl

theorem memo_eq_encoded (ε : Tolerance) (input : Input) :
    memoAlgorithm ε.val.num.natAbs ε.val.den input =
      TournamentIntervalMemoApproximation.algorithm ε input :=
  memo_eq_fraction ε _ _ (header_fraction ε) input

theorem multiplicative_bound (ε : Tolerance) (input : Input) (ht : IsTournament input)
    (p : Rank input.1) :
    (OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments.cost input.2
      (memoAlgorithm ε.val.num.natAbs ε.val.den input) : ℚ) ≤ (1 + ε.val) *
        (OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments.cost input.2 p : ℚ) := by
  rw [memo_eq_encoded]
  exact TournamentIntervalMemoApproximation.multiplicative_bound ε input ht p

end TournamentNaturalAdditiveAlgorithm

end

-- Source module: TournamentRankingEncoding
section

namespace TournamentRankingEncoding

open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
open Computability

/-- Entry `v` gives the rank of vertex `v`, as in the original output contract. -/
def encode {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun v => (π v).val

private theorem ofFn_val (n : ℕ) : List.ofFn (fun v : Fin n => v.val) = List.range n := by
  apply List.ext_getElem (by simp)
  simp

theorem encode_perm_range {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (encode π).Perm (List.range n) := by
  rw [← ofFn_val]
  exact π.ofFn_comp_perm Fin.val

/-- Forward evaluation indexes the list. Inverse evaluation searches for the rank. -/
def ofPermRange {n : ℕ} (ranks : List ℕ) (h : ranks.Perm (List.range n)) :
    Equiv.Perm (Fin n) :=
  have len : ranks.length = n := h.length_eq.trans (List.length_range)
  have member (v : Fin n) : v.val ∈ ranks := h.mem_iff.mpr (List.mem_range.mpr v.isLt)
  have bound (i : ℕ) (hi : i < ranks.length) : ranks[i] < n :=
    List.mem_range.mp (h.mem_iff.mp (List.getElem_mem hi))
  have inverseBound (v : Fin n) : ranks.idxOf v.val < ranks.length :=
    List.idxOf_lt_length_iff.mpr (member v)
  { toFun := fun v => ⟨ranks[v.val]'(len ▸ v.isLt), bound _ _⟩
    invFun := fun v => ⟨ranks.idxOf v.val, len ▸ inverseBound v⟩
    left_inv := fun v => Fin.ext ((h.nodup_iff.mpr (List.nodup_range)).idxOf_getElem v.val _)
    right_inv := fun v => Fin.ext (List.getElem_idxOf (inverseBound v)) }

/-- Reject a list unless it contains each number in `0, …, n-1` exactly once. -/
def decode (n : ℕ) (ranks : List ℕ) : Option (Equiv.Perm (Fin n)) :=
  if h : ranks.Perm (List.range n) then some (ofPermRange ranks h) else none

theorem encode_ofPermRange {n : ℕ} (xs : List ℕ) (h : xs.Perm (List.range n)) :
    encode (ofPermRange xs h) = xs := by
  apply List.ext_getElem (by simpa [encode] using h.length_eq.symm)
  intro i hi hj
  simp [encode, ofPermRange]

theorem decode_encode {n : ℕ} (π : Equiv.Perm (Fin n)) : decode n (encode π) = some π := by
  rw [decode, dif_pos (encode_perm_range π)]
  apply congrArg some
  apply Equiv.ext
  intro v
  apply Fin.ext
  simp [ofPermRange, encode]

theorem decode_eq_some_iff {n : ℕ} (xs : List ℕ) (π : Equiv.Perm (Fin n)) :
    decode n xs = some π ↔ encode π = xs := by
  constructor
  · intro ok
    by_cases h : xs.Perm (List.range n)
    · rw [decode, dif_pos h, Option.some.injEq] at ok
      exact ok ▸ encode_ofPermRange xs h
    · simp [decode, h] at ok
  · rintro rfl
    exact decode_encode π

/-- The adjacency suffix of the challenge's input word, in row-major order. -/
def matrixSymbols {n : ℕ} (adj : Fin n → Fin n → Bool) : List Γ' :=
  (List.ofFn fun u : Fin n => List.ofFn fun v : Fin n => Γ'.bit (adj u v)).flatten

theorem encodeInput_eq (ε : Tolerance) (x : Input) :
    encodeInput ε x = encodeNatural ε.val.num.natAbs ++ encodeNatural ε.val.den ++
      encodeNatural x.1 ++ matrixSymbols x.2 := rfl

private theorem getRect {α : Type*} {m n : ℕ} (f : Fin m → Fin n → α)
    (u : Fin m) (v : Fin n) :
    (List.ofFn (fun i => List.ofFn (f i))).flatten[u.val*n + v.val]? = some (f u v) := by
  induction m with
  | zero => exact u.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun i => ?_) u
    · simp only [List.ofFn_succ, List.flatten_cons, Fin.val_zero, Nat.zero_mul, Nat.zero_add]
      rw [List.getElem?_append_left (by simp)]
      simp [v.isLt]
    · simp only [List.ofFn_succ, List.flatten_cons, Fin.val_succ, Nat.succ_mul]
      rw [List.getElem?_append_right (by simp; omega), List.length_ofFn,
        show i.val*n+n+v.val-n = i.val*n+v.val by omega]
      exact ih (fun j => f j.succ) i

/-- Total word lookup. A missing cell or a symbol other than `bit true` contributes no arc. -/
def arcAt (n : ℕ) (matrix : List Γ') (u v : ℕ) : Bool :=
  decide (matrix[u*n+v]? = some (.bit true))

theorem arcAt_matrix {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n) :
    arcAt n (matrixSymbols adj) u v = adj u v := by
  unfold arcAt matrixSymbols
  rw [getRect (fun i j => Γ'.bit (adj i j)) u v]
  cases adj u v <;> rfl

def rankAt (ranks : List ℕ) (v : ℕ) : ℕ := ranks[v]?.getD 0

theorem rankAt_encode {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n) :
    rankAt (encode π) u.val = (π u).val := by simp [rankAt, encode, u.isLt]

/-- List composition in the order used by `Equiv.trans`. -/
def compose (first second : List ℕ) : List ℕ := first.map (rankAt second)

theorem compose_encode {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    compose (encode π) (encode σ) = encode (π.trans σ) := by
  change (List.ofFn (fun v => (π v).val)).map (rankAt (encode σ)) = _
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun v => rankAt_encode σ (π v))

theorem idxOf_encode {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    (encode π).idxOf v.val = (π.symm v).val := by
  have nodup := (encode_perm_range π).nodup_iff.mpr List.nodup_range
  simpa [encode] using nodup.idxOf_getElem (π.symm v).val (by simp [encode])

/-- Enumerate inverse images by searching the forward list once per target rank. -/
def inverse (ranks : List ℕ) : List ℕ := (List.range ranks.length).map ranks.idxOf

theorem inverse_encode {n : ℕ} (π : Equiv.Perm (Fin n)) :
    inverse (encode π) = encode π.symm := by
  rw [inverse, show (encode π).length = n by simp [encode], ← ofFn_val, List.map_ofFn]
  exact congrArg List.ofFn (funext fun v => idxOf_encode π v)

/-- Read an arc after relabeling the vertices by a forward ranking. -/
def relabeledArc (n : ℕ) (matrix : List Γ') (ranks : List ℕ) (u v : ℕ) : Bool :=
  arcAt n matrix (ranks.idxOf u) (ranks.idxOf v)

theorem relabeledArc_encode {n : ℕ} (adj : Fin n → Fin n → Bool)
    (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    relabeledArc n (matrixSymbols adj) (encode π) u v = adj (π.symm u) (π.symm v) := by
  rw [relabeledArc, idxOf_encode, idxOf_encode, arcAt_matrix]

/-- Count directed backward arcs using two ranges, word and list lookups, and integer addition. -/
def listCost (n : ℕ) (matrix : List Γ') (ranks : List ℕ) : ℕ :=
  ((List.range n).map fun u => ((List.range n).map fun v =>
    if arcAt n matrix u v = true ∧ rankAt ranks v < rankAt ranks u then 1 else 0).sum).sum

private theorem sum_range_map (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [← ofFn_val, List.map_ofFn, List.sum_ofFn]
  rfl

theorem listCost_encode {n : ℕ} (adj : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n)) :
    listCost n (matrixSymbols adj) (encode π) = cost adj π := by
  unfold listCost cost
  simp only [sum_range_map, arcAt_matrix, rankAt_encode]
  calc
    _ = ∑ e : Fin n × Fin n, if adj e.1 e.2 = true ∧ π e.2 < π e.1 then (1 : ℕ) else 0 :=
      (Fintype.sum_prod_type _).symm
    _ = _ := Finset.sum_boole (R := ℕ) _ _

/-- Compute the answer from the parsed vertex count and matrix suffix. The local
search and interval solver supply rankings. Their interface uses natural lists,
with inverse-image lookup for the matrix and forward composition for the result. -/
def answer (ε : Tolerance) (n : ℕ) (matrix : List Γ') : List ℕ :=
  let adj := fun u v : Fin n => arcAt n matrix u v
  let ranks := TournamentLocal.localAnswer ⟨n, adj⟩
  let reindexed := fun u v : Fin n => relabeledArc n matrix ranks u v
  let oracle := TournamentIntervalDP.denseOracle (TournamentIntervalDPApproximation.precision ε) reindexed
  compose ranks (encode (TournamentIntervalMemo.root reindexed oracle))

theorem answer_eq_algorithm (ε : Tolerance) (n : ℕ) (matrix : List Γ') :
    answer ε n matrix = encode (TournamentIntervalMemoApproximation.algorithm ε
      ⟨n, fun u v => arcAt n matrix u v⟩) := by
  let adj := fun u v : Fin n => arcAt n matrix u v
  let π := TournamentLocal.localRank ⟨n, adj⟩
  have h : (fun u v : Fin n => relabeledArc n matrix (encode π) u v) =
      (fun u v => adj (π.symm u) (π.symm v)) := by
    funext u v
    rw [relabeledArc, idxOf_encode π u, idxOf_encode π v]
  let reindexed := fun u v : Fin n => relabeledArc n matrix (encode π) u v
  change compose (encode π) (encode (TournamentIntervalMemo.root reindexed
    (TournamentIntervalDP.denseOracle (TournamentIntervalDPApproximation.precision ε) reindexed))) = _
  rw [compose_encode]
  dsimp only [reindexed]
  rw [h]
  rfl

theorem answer_matrix (ε : Tolerance) (x : Input) :
    answer ε x.1 (matrixSymbols x.2) = encode (TournamentIntervalMemoApproximation.algorithm ε x) := by
  rcases x with ⟨n, adj⟩
  have h : (fun u v : Fin n => arcAt n (matrixSymbols adj) u v) = adj :=
    funext fun u => funext fun v => arcAt_matrix adj u v
  rw [answer_eq_algorithm]
  change encode (TournamentIntervalMemoApproximation.algorithm ε
    ⟨n, fun u v => arcAt n (matrixSymbols adj) u v⟩) = _
  rw [h]

theorem answer_contract (ε : Tolerance) (x : Input) (ht : IsTournament x) :
    ∃ π : Equiv.Perm (Fin x.1),
      answer ε x.1 (matrixSymbols x.2) = List.ofFn (fun v => (π v).val) ∧
      ∀ opt : Equiv.Perm (Fin x.1),
        (listCost x.1 (matrixSymbols x.2) (answer ε x.1 (matrixSymbols x.2)) : ℚ) ≤
          (1 + ε.val) * cost x.2 opt := by
  refine ⟨TournamentIntervalMemoApproximation.algorithm ε x, answer_matrix ε x, ?_⟩
  intro opt
  rw [answer_matrix, listCost_encode]
  exact TournamentIntervalMemoApproximation.multiplicative_bound ε x ht opt

/-- List-only comparison against any candidate that passes the permutation test. -/
theorem listCost_multiplicative_bound (ε : Tolerance) (x : Input) (ht : IsTournament x)
    (candidate : List ℕ) (valid : candidate.Perm (List.range x.1)) :
    (listCost x.1 (matrixSymbols x.2) (answer ε x.1 (matrixSymbols x.2)) : ℚ) ≤
      (1 + ε.val) * listCost x.1 (matrixSymbols x.2) candidate := by
  rw [answer_matrix, listCost_encode, ← encode_ofPermRange candidate valid, listCost_encode]
  exact TournamentIntervalMemoApproximation.multiplicative_bound ε x ht (ofPermRange candidate valid)

end TournamentRankingEncoding

end

-- Source module: TournamentNaturalAnswer
section

namespace TournamentNaturalAnswer

open Computability
open TournamentRankingEncoding
open TournamentNaturalAdditiveAlgorithm
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments

/-- List output from the three parsed natural fields and the remaining matrix symbols. -/
def answerNat (a b n : ℕ) (matrix : List Γ') : List ℕ :=
  let adj := fun u v : Fin n => arcAt n matrix u v
  let ranks := TournamentLocal.localAnswer ⟨n, adj⟩
  let reindexed := fun u v : Fin n => relabeledArc n matrix ranks u v
  let oracle : TournamentIntervalMemo.Oracle n := fun start width h =>
    algorithm (denseNumerator a) (denseDenominator b) (TournamentIntervalDP.slice reindexed start width h)
  compose ranks (encode (TournamentIntervalMemo.root reindexed oracle))

/-- The executable list interfaces implement the natural-parameter memo recurrence,
even for zero fields or a matrix suffix whose length is different from `n*n`. -/
theorem answerNat_eq_memo (a b n : ℕ) (matrix : List Γ') :
    answerNat a b n matrix = encode (memoAlgorithm a b ⟨n, fun u v => arcAt n matrix u v⟩) := by
  let adj := fun u v : Fin n => arcAt n matrix u v
  let π := TournamentLocal.localRank ⟨n, adj⟩
  have h : (fun u v : Fin n => relabeledArc n matrix (encode π) u v) =
      (fun u v => adj (π.symm u) (π.symm v)) := by
    funext u v
    rw [relabeledArc, idxOf_encode π u, idxOf_encode π v]
  let reindexed := fun u v : Fin n => relabeledArc n matrix (encode π) u v
  change compose (encode π) (encode (TournamentIntervalMemo.root reindexed
    (fun start width h => algorithm (denseNumerator a) (denseDenominator b)
      (TournamentIntervalDP.slice reindexed start width h)))) = _
  rw [compose_encode]
  dsimp only [reindexed]
  rw [h]
  rfl

theorem answerNat_encoded (ε : Tolerance) (input : Input) :
    answerNat ε.val.num.natAbs ε.val.den input.1 (matrixSymbols input.2) =
      encode (TournamentIntervalMemoApproximation.algorithm ε input) := by
  rw [answerNat_eq_memo, memo_eq_encoded]
  rcases input with ⟨n, adj⟩
  have h : (fun u v : Fin n => arcAt n (matrixSymbols adj) u v) = adj :=
    funext fun u => funext fun v => arcAt_matrix adj u v
  change encode (TournamentIntervalMemoApproximation.algorithm ε
    ⟨n, fun u v => arcAt n (matrixSymbols adj) u v⟩) = _
  rw [h]

/-- An answer of the exact type quantified over by the original statement. -/
def originalAnswer (ε : Tolerance) (input : Input) : List ℕ :=
  answerNat ε.val.num.natAbs ε.val.den input.1 (matrixSymbols input.2)

/-- The ranking witness and universal comparison in the original quality clause. -/
theorem original_quality (ε : Tolerance) (input : Input) (ht : IsTournament input) :
    ∃ π : Equiv.Perm (Fin input.1),
      originalAnswer ε input = List.ofFn (fun v : Fin input.1 => (π v).val) ∧
      ∀ candidate : Equiv.Perm (Fin input.1),
        (cost input.2 π : ℚ) ≤ (1 + ε.val) * cost input.2 candidate := by
  exact ⟨TournamentIntervalMemoApproximation.algorithm ε input, answerNat_encoded ε input,
    TournamentIntervalMemoApproximation.multiplicative_bound ε input ht⟩

private theorem posBits_le (p : PosNum) : (encodePosNum p).length ≤ (p : ℕ) := by
  induction p with
  | one => decide
  | bit0 p ih =>
    have := PosNum.to_nat_pos p
    simp only [encodePosNum, List.length_cons, PosNum.cast_bit0]
    omega
  | bit1 p ih =>
    simp only [encodePosNum, List.length_cons, PosNum.cast_bit1]
    omega

theorem bitLength_le (n : ℕ) : (encodeNat n).length ≤ n := by
  have h (x : Num) : (encodeNum x).length ≤ (x : ℕ) := by
    cases x with
    | zero => decide
    | pos p => exact posBits_le p
  exact (h (n : Num)).trans_eq (Num.to_of_nat n)

theorem field_length_le (v : ℕ) : (encodeNatural v).length ≤ v+1 := by
  simpa [encodeNatural] using Nat.add_le_add_right (bitLength_le v) 1

theorem answerNat_perm_range (a b n : ℕ) (matrix : List Γ') :
    (answerNat a b n matrix).Perm (List.range n) := by
  rw [answerNat_eq_memo]
  exact encode_perm_range _

/-- All rankings on the same set of vertices have identical serialized length. -/
theorem output_length_eq (a b n : ℕ) (matrix : List Γ') :
    ((answerNat a b n matrix).flatMap encodeNatural).length =
      ((List.range n).flatMap encodeNatural).length :=
  (List.Perm.flatMap_right encodeNatural (answerNat_perm_range a b n matrix)).length_eq

/-- There are `n` fields. Each rank is below `n` and its delimiter is included. -/
theorem output_length_le_square (a b n : ℕ) (matrix : List Γ') :
    ((answerNat a b n matrix).flatMap encodeNatural).length ≤ n^2 := by
  rw [output_length_eq]
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
    have h := field_length_le n
    nlinarith

/-- The output word fits in the matrix portion of the input. The original word
also contains a delimiter for each of its three header fields. -/
theorem original_output_length (ε : Tolerance) (input : Input) :
    ((originalAnswer ε input).flatMap encodeNatural).length + 3 ≤ (encodeInput ε input).length := by
  have hs := output_length_le_square ε.val.num.natAbs ε.val.den input.1 (matrixSymbols input.2)
  have hi := OMA.R_opg_ptas_for_feedback_arc_set_in_tournaments_R1.encodeInput_length_ge ε input
  exact (Nat.add_le_add_right hs 3).trans hi

end TournamentNaturalAnswer

end

-- Source module: TournamentListLocalSearch
section

/-!
Natural-list implementation of lozeio's deterministic preprocessor from
team notes 907590, 907592, and 907593. Both algorithms rank ties by vertex ID,
scan relocations in the same order, and accept the first strict decrease.
The rank-count identity and five-approximation bound use csjune's R1 reduction.
-/
namespace TournamentListLocalSearch

open Computability
open TournamentRankingEncoding
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments (cost)

abbrev Rank (n : ℕ) := Equiv.Perm (Fin n)

private theorem map_range {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun v : Fin n => f v.val) := by
  apply List.ext_getElem (by simp)
  simp

private def count (n : ℕ) (p : ℕ → Bool) : ℕ :=
  ((List.range n).map (fun u => if p u then 1 else 0)).sum

private theorem count_eq (n : ℕ) (p : ℕ → Bool) :
    count n p = (Finset.univ.filter (fun u : Fin n => p u.val = true)).card := by
  rw [count, map_range, List.sum_ofFn]
  exact Finset.sum_boole _ _

/-- Assign each vertex the number of strictly smaller (weight, ID) keys. -/
def weightRanks (n : ℕ) (weight : ℕ → ℕ) : List ℕ :=
  (List.range n).map (fun v => count n (fun u =>
    decide (weight u < weight v ∨ (weight u = weight v ∧ u < v))))

theorem weightRanks_encode (n : ℕ) (weight : ℕ → ℕ) :
    weightRanks n weight = encode (TournamentLocal.rankBy (fun i : Fin n => weight i.val)) := by
  rw [weightRanks, map_range, encode]
  apply congrArg List.ofFn
  funext v
  rw [count_eq, OMA.R_opg_ptas_for_feedback_arc_set_in_tournaments_R1.rank_eq_card_lt]
  apply congrArg Finset.card
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  let w := fun i : Fin n => weight i.val
  let e := ((TournamentLocal.keySet w).orderIsoOfFin (TournamentLocal.card_keySet w)).symm
  change _ ↔ e (TournamentLocal.keyEquiv w u) < e (TournamentLocal.keyEquiv w v)
  rw [e.lt_iff_lt]
  exact (Prod.Lex.toLex_lt_toLex (x := (w u, u)) (y := (w v, v))).symm

/-- Store all indegrees once and rank the resulting keys. -/
def borda (n : ℕ) (matrix : List Γ') : List ℕ :=
  let degrees := (List.range n).map (fun v => count n (fun u => arcAt n matrix u v))
  weightRanks n (rankAt degrees)

theorem borda_encode (n : ℕ) (matrix : List Γ') :
    borda n matrix = encode (TournamentLocal.rankBy
      (TournamentLocal.indegree (fun i j : Fin n => arcAt n matrix i j))) := by
  simp only [borda, weightRanks_encode, map_range]
  congr 2
  funext v
  simp [rankAt, v.isLt, count_eq, TournamentLocal.indegree]

private def insertAt (new shortened : ℕ) := if shortened < new then shortened else shortened+1

/-- Delete the old position, close that gap, then open a gap at the new position. -/
def shift (old new position : ℕ) : ℕ :=
  if position = old then new else insertAt new (if position < old then position else position-1)

def relocate (ranks : List ℕ) (u k : ℕ) : List ℕ :=
  ranks.map (shift (rankAt ranks u) k)

private theorem shift_other {n : ℕ} (old new : Fin (n+1)) (j : Fin n) :
    shift old.val new.val (old.succAbove j).val = (new.succAbove j).val := by
  have val (p : Fin (n+1)) : (p.succAbove j).val = if j.val < p.val then j.val else j.val+1 := by
    by_cases h : j.val < p.val
    · rw [Fin.succAbove_of_castSucc_lt _ _ (show j.castSucc < p from h), if_pos h]
      rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (show p ≤ j.castSucc from Nat.le_of_not_gt h), if_neg h]
      rfl
  rw [val, val]
  unfold shift insertAt
  split_ifs <;> omega

theorem relocate_encode {n : ℕ} (π : Rank n) (u k : Fin n) :
    relocate (encode π) u.val k.val = encode (TournamentLocal.relocate π u k) := by
  rw [relocate, rankAt_encode]
  unfold encode
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext x
  cases n with
  | zero => exact u.elim0
  | succ n =>
    change shift (π u).val k.val (π x).val = ((finSuccEquiv' k).symm ((finSuccEquiv' (π u)) (π x))).val
    by_cases eq : π x = π u
    · simp [eq, shift]
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq eq
      rw [← hj, finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]
      exact shift_other _ _ _

/-- Row-major enumeration of the vertex to move and its destination rank. -/
def candidates (n : ℕ) (ranks : List ℕ) : List (List ℕ) :=
  ((List.range n) ×ˢ (List.range n)).map (fun p => relocate ranks p.1 p.2)

theorem candidates_length (n : ℕ) (ranks : List ℕ) : (candidates n ranks).length = n*n := by
  simp [candidates, List.length_product]

private theorem map_product {A B C D E : Type*} (xs : List A) (ys : List B)
    (f : A → C) (g : B → D) (h : C × D → E) :
    ((xs.map f) ×ˢ (ys.map g)).map h = (xs ×ˢ ys).map (fun p => h (f p.1, g p.2)) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.product_cons, List.map_map, Function.comp_def, ih]

theorem candidates_encode {n : ℕ} (π : Rank n) :
    candidates n (encode π) = (TournamentLocal.candidates π).map encode := by
  have hr : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem (by simp)
    simp
  rw [candidates, hr, map_product]
  simp [TournamentLocal.candidates, List.map_map, Function.comp_def, relocate_encode]

private theorem listCost_raw (n : ℕ) (matrix : List Γ') (π : Rank n) :
    listCost n matrix (encode π) = cost (fun i j : Fin n => arcAt n matrix i j) π := by
  unfold listCost cost
  simp only [map_range, List.sum_ofFn, rankAt_encode]
  rw [Finset.card_eq_sum_ones]
  rw [← Fintype.sum_prod_type']
  simp

/-- Choose the first strictly cheaper relocation, comparing natural list costs. -/
def improve (n : ℕ) (matrix : List Γ') (ranks : List ℕ) : Option (List ℕ) :=
  let value := listCost n matrix ranks
  (candidates n ranks).find? fun candidate => decide (listCost n matrix candidate < value)

theorem improve_encode (n : ℕ) (matrix : List Γ') (π : Rank n) :
    improve n matrix (encode π) =
      (TournamentLocal.improve (cost (fun i j : Fin n => arcAt n matrix i j)) π).map encode := by
  simp [improve, TournamentLocal.improve, candidates_encode, List.find?_map, listCost_raw]

def search (n : ℕ) (matrix : List Γ') : ℕ → List ℕ → List ℕ
  | 0, ranks => ranks
  | fuel+1, ranks => match improve n matrix ranks with
    | none => ranks
    | some better => search n matrix fuel better

theorem search_encode (n : ℕ) (matrix : List Γ') (fuel : ℕ) (π : Rank n) :
    search n matrix fuel (encode π) =
      encode (TournamentLocal.search (cost (fun i j : Fin n => arcAt n matrix i j)) fuel π) := by
  induction fuel generalizing π with
  | zero => rfl
  | succ fuel ih =>
    simp only [search, TournamentLocal.search, improve_encode]
    cases TournamentLocal.improve (cost (fun i j : Fin n => arcAt n matrix i j)) π with
    | none => rfl
    | some σ => exact ih σ

/-- The complete preprocessor on a vertex count and the row-major matrix suffix. -/
def algorithm (n : ℕ) (matrix : List Γ') : List ℕ := search n matrix (n*n) (borda n matrix)

theorem algorithm_eq_answer (n : ℕ) (matrix : List Γ') :
    algorithm n matrix = TournamentLocal.localAnswer ⟨n, fun i j => arcAt n matrix i j⟩ := by
  rw [algorithm, borda_encode, search_encode]
  rfl

theorem algorithm_matrix {n : ℕ} (adj : Fin n → Fin n → Bool) :
    algorithm n (matrixSymbols adj) = TournamentLocal.localAnswer ⟨n, adj⟩ := by
  rw [algorithm_eq_answer]
  have heq : (fun i j : Fin n => arcAt n (matrixSymbols adj) i j) = adj :=
    funext fun i => funext fun j => arcAt_matrix adj i j
  rw [heq]

theorem algorithm_valid (n : ℕ) (matrix : List Γ') :
    (algorithm n matrix).Perm (List.range n) := by
  rw [algorithm_eq_answer]
  exact encode_perm_range _

/-- The original local-optimality certificate expressed using list input and cost. -/
theorem local_optimal {n : ℕ} (adj : Fin n → Fin n → Bool) :
    ∃ π : Rank n, algorithm n (matrixSymbols adj) = encode π ∧
      ∀ u (σ : Rank n), TournamentLocal.SameOtherOrder π σ u →
        listCost n (matrixSymbols adj) (encode π) ≤ listCost n (matrixSymbols adj) (encode σ) := by
  obtain ⟨π, _, henc, _, _, hopt⟩ := TournamentLocal.preprocessor_correct ⟨n,adj⟩
  refine ⟨π, (algorithm_matrix adj).trans henc, fun u σ hσ => ?_⟩
  simpa only [listCost_encode] using hopt u σ hσ

theorem cost_le_five {n : ℕ} (adj : Fin n → Fin n → Bool)
    (ht : OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments.IsTournament ⟨n,adj⟩)
    (candidate : List ℕ) (valid : candidate.Perm (List.range n)) :
    listCost n (matrixSymbols adj) (algorithm n (matrixSymbols adj)) ≤
      5 * listCost n (matrixSymbols adj) candidate := by
  obtain ⟨π, deg, henc, hdeg, hsorted, _⟩ := TournamentLocal.preprocessor_correct ⟨n,adj⟩
  change TournamentLocal.localAnswer ⟨n,adj⟩ = encode π at henc
  rw [algorithm_matrix, henc, ← encode_ofPermRange candidate valid, listCost_encode, listCost_encode]
  exact hdeg.trans
    (OMA.R_opg_ptas_for_feedback_arc_set_in_tournaments_R1.cost_borda_le_five_mul_cost ht deg _ hsorted)

end TournamentListLocalSearch

end

-- Source module: TournamentTM2Embedding
section

namespace TournamentTM2Embedding

open Turing

variable {K E L L' S G : Type} [DecidableEq K] [DecidableEq E]

/-- Add private caller bank and rename labels, without changing primitive
instructions or the register type. -/
def liftStmt (label : L → L') : TM2.Stmt (fun _ : K => G) L S →
    TM2.Stmt (fun _ : K ⊕ E => G) L' S
  | .push k f q => .push (.inl k) f (liftStmt label q)
  | .peek k f q => .peek (.inl k) f (liftStmt label q)
  | .pop k f q => .pop (.inl k) f (liftStmt label q)
  | .load f q => .load f (liftStmt label q)
  | .branch f p q => .branch f (liftStmt label p) (liftStmt label q)
  | .goto f => .goto (label ∘ f)
  | .halt => .halt

def frame (bank : K → List G) (extra : E → List G) : K ⊕ E → List G :=
  Sum.elim bank extra

def liftCfg (label : L → L') (extra : E → List G)
    (c : TM2.Cfg (fun _ : K => G) L S) : TM2.Cfg (fun _ : K ⊕ E => G) L' S :=
  ⟨c.l.map label, c.var, frame c.stk extra⟩

theorem frame_update (bank : K → List G) (extra : E → List G) (k : K) (xs : List G) :
    Function.update (frame bank extra) (.inl k) xs =
      frame (Function.update bank k xs) extra := by
  funext i
  cases i with
  | inl j => simp [frame, Function.update]
  | inr j => simp [frame, Function.update]

theorem stepAux_lift (label : L → L') (extra : E → List G)
    (q : TM2.Stmt (fun _ : K => G) L S) (v : S) (bank : K → List G) :
    TM2.stepAux (liftStmt label q) v (frame bank extra) =
      liftCfg label extra (TM2.stepAux q v bank) := by
  induction q generalizing v bank with
  | push k f q ih => simp only [liftStmt, TM2.stepAux, frame_update]; exact ih _ _
  | peek k f q ih => simp only [liftStmt, TM2.stepAux]; exact ih _ _
  | pop k f q ih => simp only [liftStmt, TM2.stepAux, frame_update]; exact ih _ _
  | load f q ih => simp only [liftStmt, TM2.stepAux]; exact ih _ _
  | branch f p q ihp ihq => cases h : f v <;> simp [liftStmt, TM2.stepAux, h, ihp, ihq]
  | goto f => rfl
  | halt => rfl

theorem step_lift (label : L → L') (extra : E → List G)
    (source : L → TM2.Stmt (fun _ : K => G) L S)
    (target : L' → TM2.Stmt (fun _ : K ⊕ E => G) L' S)
    (c : TM2.Cfg (fun _ : K => G) L S)
    (code : ∀ l, c.l = some l → target (label l) = liftStmt label (source l)) :
    TM2.step target (liftCfg label extra c) = (TM2.step source c).map (liftCfg label extra) := by
  rcases c with ⟨l,v,bank⟩
  cases l with
  | none => rfl
  | some l =>
    simp only [liftCfg, Option.map_some, TM2.step]
    rw [code l rfl, stepAux_lift]
    rfl

/-- A source terminal label whose instruction is halt cannot occur before a
run ending at that same live label. Thus the caller may replace its behavior. -/
theorem terminal_not_earlier
    (source : L → TM2.Stmt (fun _ : K => G) L S) (terminal : L)
    (halt : source terminal = .halt)
    (start finish : TM2.Cfg (fun _ : K => G) L S) (n : ℕ)
    (finish_label : finish.l = some terminal)
    (run : (TournamentTimedTransfer.next (TM2.step source))^[n] (some start) = some finish)
    (i : ℕ) (hi : i < n) (c : TM2.Cfg (fun _ : K => G) L S)
    (at_i : (TournamentTimedTransfer.next (TM2.step source))^[i] (some start) = some c) :
    c.l ≠ some terminal := by
  intro hc
  have first : TM2.step source c = some ⟨none,c.var,c.stk⟩ := by
    rcases c with ⟨l,v,bank⟩
    simp only at hc
    simp [TM2.step, hc, halt, TM2.stepAux]
  have rest : (TournamentTimedTransfer.next (TM2.step source))^[n-i] (some c) = some finish := by
    rw [← at_i, ← Function.iterate_add_apply]
    simpa [Nat.sub_add_cancel hi.le] using run
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n-i ≠ 0 by omega)
  rw [hj, Function.iterate_succ_apply] at rest
  change (TournamentTimedTransfer.next (TM2.step source))^[j] (TM2.step source c) = _ at rest
  rw [first] at rest
  cases j with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at rest
    have := congrArg TM2.Cfg.l rest
    simp [finish_label] at this
  | succ j =>
    rw [Function.iterate_succ_apply] at rest
    have dead : ∀ k, (TournamentTimedTransfer.next (TM2.step source))^[k] none = none := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simpa [Function.iterate_succ_apply] using ih
    change (TournamentTimedTransfer.next (TM2.step source))^[j] none = some finish at rest
    rw [dead] at rest
    contradiction

/-- Install an arbitrary continuation at a terminal entry. Every old step
before the entry is simulated exactly, and all private caller stacks survive. -/
def terminal_run_lift (label : L → L') (extra : E → List G)
    (source : L → TM2.Stmt (fun _ : K => G) L S)
    (target : L' → TM2.Stmt (fun _ : K ⊕ E => G) L' S)
    (terminal : L) (halt : source terminal = .halt)
    (code : ∀ l, l ≠ terminal → target (label l) = liftStmt label (source l))
    (start finish : TM2.Cfg (fun _ : K => G) L S)
    (finish_label : finish.l = some terminal) {m : ℕ}
    (run : StateTransition.EvalsToInTime (TM2.step source) start (some finish) m) :
    StateTransition.EvalsToInTime (TM2.step target)
      (liftCfg label extra start) (some (liftCfg label extra finish)) m := by
  apply TournamentTimedTransfer.timed_transfer (TM2.step source) (TM2.step target)
    (liftCfg label extra) run
  intro i hi c hc
  apply step_lift
  intro l hl
  apply code l
  intro ht
  subst l
  exact terminal_not_earlier source terminal halt start finish run.steps finish_label
    run.evals_in_steps i hi c hc hl

end TournamentTM2Embedding

end

-- Source module: TournamentNumericHeaderContinuation
section

namespace TournamentNumericHeaderContinuation

open Computability Turing TournamentTM2Embedding
open TournamentTM2NumericHeader

variable {E Q : Type} [DecidableEq E] [Fintype E] [Fintype Q]

def label (entry : Q) : Label → Label ⊕ Q
  | .afterHeader => .inr entry
  | l => .inl l

def combinedProgram (entry : Q)
    (later : Q → TM2.Stmt (fun _ : Stack ⊕ E => Symbol) (Label ⊕ Q) Bool) :
    Label ⊕ Q → TM2.Stmt (fun _ : Stack ⊕ E => Symbol) (Label ⊕ Q) Bool
  | .inl l => liftStmt (label entry) (program l)
  | .inr q => later q

/-- A finite caller machine, with arbitrarily many additional private stacks
and continuation labels. Header decoding transfers directly to entry. -/
def combinedMachine (entry : Q)
    (later : Q → TM2.Stmt (fun _ : Stack ⊕ E => Symbol) (Label ⊕ Q) Bool) : FinTM2 where
  K := Stack ⊕ E
  k₀ := .inl inputStack
  k₁ := .inl none
  Γ _ := Symbol
  Λ := Label ⊕ Q
  main := .inl (.scan .numerator)
  σ := Bool
  initialState := false
  m := combinedProgram entry later

omit [DecidableEq E] [Fintype E] [Fintype Q] in
theorem combined_code (entry : Q)
    (later : Q → TM2.Stmt (fun _ : Stack ⊕ E => Symbol) (Label ⊕ Q) Bool)
    (l : Label) (h : l ≠ .afterHeader) :
    combinedProgram entry later (label entry l) = liftStmt (label entry) (program l) := by
  cases l <;> simp_all [label, combinedProgram]

theorem initial_lift (entry : Q)
    (later : Q → TM2.Stmt (fun _ : Stack ⊕ E => Symbol) (Label ⊕ Q) Bool)
    (xs : List Symbol) :
    initList (combinedMachine entry later) xs =
      liftCfg (label entry) (fun _ => []) (initList machine xs) := by
  unfold initList liftCfg
  congr 1
  funext k
  cases k with
  | inl k =>
    by_cases hk : k = inputStack
    · subst k; rfl
    · simp [combinedMachine, machine, frame, hk, Sum.elim]
  | inr k => rfl

/-- Reuse the completed parser inside the actual caller, preserving the exact
bound and all additional stacks. No execution claim about later is assumed. -/
noncomputable def header_in_caller (entry : Q)
    (later : Q → TM2.Stmt (fun _ : Stack ⊕ E => Symbol) (Label ⊕ Q) Bool)
    (a b : ℕ) {n : ℕ} (adj : Fin n → Fin n → Bool) :
    StateTransition.EvalsToInTime (combinedMachine entry later).step
      (initList (combinedMachine entry later) (TournamentInputLength.word a b adj))
      (some (liftCfg (label entry) (fun _ => [])
        (config .afterHeader (TournamentInputLength.matrixWord adj) [] n a b)))
      ((TournamentParserBudget.lengthBound a b).eval (TournamentInputLength.word a b adj).length) := by
  rw [initial_lift]
  exact terminal_run_lift (label entry) (fun _ => []) program (combinedProgram entry later)
    .afterHeader rfl (combined_code entry later) _ _ rfl
    (TournamentNumericHeaderPolynomial.parse_in_polynomial a b adj)

omit [DecidableEq E] [Fintype E] [Fintype Q] in
/-- The next program starts at the requested caller label, with all original
decoded data unchanged and its own stacks empty. -/
theorem endpoint_label (entry : Q) (a b n : ℕ) (xs : List Symbol) :
    (liftCfg (E := E) (label entry) (fun _ => []) (config .afterHeader xs [] n a b)).l =
      some (.inr entry) := rfl

end TournamentNumericHeaderContinuation

end

-- Source module: TournamentTM2Arithmetic
section

namespace TournamentTM2Arithmetic

open Computability Turing
open TournamentTM2UnaryDouble (Symbol Command jump unary token)
open TournamentTimedTransfer (next stackFrame)
open TournamentTM2BoolScan (moveStatement frame_input frame_acc frame_update_input frame_update_acc)

variable {K Λ : Type} [DecidableEq K]

structure AddPorts (K : Type) where
  src : K
  dst : K
  tmp : K
  sd : src ≠ dst
  ts : tmp ≠ src
  td : tmp ≠ dst

def cfg (pc : Λ) (bank : K → List Symbol) : TournamentTM2BoolScan.Config K Λ :=
  ⟨some pc, false, bank⟩

def AddPorts.frame (p : AddPorts K) (base : K → List Symbol) (s a t : List Symbol) :=
  stackFrame (Function.update base p.tmp t) p.src p.dst s a

private theorem frame_external_write (base : K → List Symbol) {s d k : K}
    (hs : k ≠ s) (hd : k ≠ d) (xs ys zs : List Symbol) :
    Function.update (stackFrame base s d xs ys) k zs =
      stackFrame (Function.update base k zs) s d xs ys := by
  funext i
  by_cases hi : i = k
  · subst i
    simp [stackFrame, hs, hd]
  · simp [stackFrame, Function.update, hi]

@[simp] private theorem get_src (p : AddPorts K) (base s a t) :
    p.frame base s a t p.src = s := frame_input .. 

@[simp] private theorem get_dst (p : AddPorts K) (base s a t) :
    p.frame base s a t p.dst = a := frame_acc _ p.sd _ _

@[simp] private theorem get_tmp (p : AddPorts K) (base s a t) :
    p.frame base s a t p.tmp = t := by simp [AddPorts.frame, stackFrame, p.ts, p.td]

@[simp] private theorem set_src (p : AddPorts K) (base s a t x) :
    Function.update (p.frame base s a t) p.src x = p.frame base x a t := frame_update_input ..

@[simp] private theorem set_dst (p : AddPorts K) (base s a t x) :
    Function.update (p.frame base s a t) p.dst x = p.frame base s x t := frame_update_acc _ p.sd .. 

@[simp] private theorem set_tmp (p : AddPorts K) (base s a t x) :
    Function.update (p.frame base s a t) p.tmp x = p.frame base s a x := by
  simp [AddPorts.frame, frame_external_write _ p.ts p.td, Function.update_idem]

theorem frame_outside (p : AddPorts K) (base s a t) {i : K} (hs : i ≠ p.src)
    (hd : i ≠ p.dst) (ht : i ≠ p.tmp) : p.frame base s a t i = base i := by
  simp [AddPorts.frame, stackFrame, hs, hd, Function.update_of_ne ht]

private theorem add_external_write (p : AddPorts K) (base s a t x) {i : K}
    (hs : i ≠ p.src) (hd : i ≠ p.dst) (ht : i ≠ p.tmp) :
    Function.update (p.frame base s a t) i x =
      p.frame (Function.update base i x) s a t := by
  rw [AddPorts.frame, frame_external_write _ hs hd]
  congr 1
  exact (Function.update_comm ht _ _ _).symm

/-- One copied token goes to the accumulator and one to scratch. -/
def addStatement (p : AddPorts K) (again restore : Λ) : Command K Λ :=
  .pop p.src (fun _ x => x.isSome) (.branch id
    (.push p.dst (fun _ => token) (.push p.tmp (fun _ => token) (jump again))) (jump restore))

/-- The second loop transfers all scratch tokens back to the source. -/
theorem add_exact (M : Λ → Command K Λ) (p : AddPorts K) (entry restore done : Λ)
    (he : M entry = addStatement p entry restore)
    (hr : M restore = moveStatement p.tmp p.src restore done)
    (base : K → List Symbol) (n a : ℕ) :
    (next (TM2.step M))^[2*n+2] (some (cfg entry (p.frame base (unary n) (unary a) []))) =
      some (cfg done (p.frame base (unary n) (unary (a+n)) [])) := by
  let q := fun (l : Λ) s d t => some (cfg l (p.frame base (unary s) (unary d) (unary t)))
  have copy_step (s d t : ℕ) : next (TM2.step M) (q entry (s+1) d t) = q entry s (d+1) (t+1) := by
    simp [q, next, cfg, TM2.step, he, addStatement, jump, TM2.stepAux, unary, List.replicate_succ]
  have switch (d t : ℕ) : next (TM2.step M) (q entry 0 d t) = q restore 0 d t := by
    simp [q, next, cfg, TM2.step, he, addStatement, jump, TM2.stepAux, unary]
  have copy_run (s d t : ℕ) : (next (TM2.step M))^[s+1] (q entry s d t) =
      q restore 0 (d+s) (t+s) := by
    induction s generalizing d t with
    | zero => simpa using switch d t
    | succ s ih =>
      rw [Function.iterate_succ_apply, copy_step, ih]
      congr 1 <;> omega
  have back_step (s d t : ℕ) : next (TM2.step M) (q restore s d (t+1)) = q restore (s+1) d t := by
    simp [q, next, cfg, TM2.step, hr, moveStatement, TournamentTM2UnaryDouble.restoreStmt,
      jump, TM2.stepAux, unary, List.replicate_succ]
  have finish (s d : ℕ) : next (TM2.step M) (q restore s d 0) = q done s d 0 := by
    simp [q, next, cfg, TM2.step, hr, moveStatement, TournamentTM2UnaryDouble.restoreStmt,
      jump, TM2.stepAux, unary]
  have back_run (s d t : ℕ) : (next (TM2.step M))^[t+1] (q restore s d t) = q done (s+t) d 0 := by
    induction t generalizing s with
    | zero => simpa using finish s d
    | succ t ih =>
      rw [Function.iterate_succ_apply, back_step, ih]
      congr 1
      omega
  change (next (TM2.step M))^[2*n+2] (q entry n a 0) = q done n (a+n) 0
  rw [show 2*n+2 = (n+1)+(n+1) by omega, Function.iterate_add_apply, copy_run, Nat.zero_add,
    back_run, Nat.zero_add]

theorem copy_exact (M : Λ → Command K Λ) (p : AddPorts K) (entry restore done : Λ)
    (he : M entry = addStatement p entry restore)
    (hr : M restore = moveStatement p.tmp p.src restore done)
    (base : K → List Symbol) (n : ℕ) :
    (next (TM2.step M))^[2*n+2] (some (cfg entry (p.frame base (unary n) [] []))) =
      some (cfg done (p.frame base (unary n) (unary n) [])) := by
  simpa only [Nat.zero_add, show unary 0 = [] from rfl] using add_exact M p entry restore done he hr base n 0

def add_in_time (M : Λ → Command K Λ) (p : AddPorts K) (entry restore done : Λ)
    (he : M entry = addStatement p entry restore) (hr : M restore = moveStatement p.tmp p.src restore done)
    (base : K → List Symbol) (x a : ℕ) :
    StateTransition.EvalsToInTime (TM2.step M) (cfg entry (p.frame base (unary x) (unary a) []))
      (some (cfg done (p.frame base (unary x) (unary (a+x)) []))) (2*x+2) :=
  ⟨⟨_, add_exact M p entry restore done he hr base x a⟩, le_rfl⟩

structure MulPorts (K : Type) extends AddPorts K where
  times : K
  saved : K
  separate : times ≠ saved
  timesOutside : times ≠ src ∧ times ≠ dst ∧ times ≠ tmp
  savedOutside : saved ≠ src ∧ saved ≠ dst ∧ saved ≠ tmp

def MulPorts.frame (p : MulPorts K) (base : K → List Symbol) (x acc tmp n saved : List Symbol) :=
  p.toAddPorts.frame (stackFrame base p.times p.saved n saved) x acc tmp

@[simp] private theorem get_times (p : MulPorts K) (base x a t n s) :
    p.frame base x a t n s p.times = n := by
  rw [MulPorts.frame, frame_outside _ _ _ _ _ p.timesOutside.1 p.timesOutside.2.1 p.timesOutside.2.2]
  exact frame_input ..

@[simp] private theorem get_saved (p : MulPorts K) (base x a t n s) :
    p.frame base x a t n s p.saved = s := by
  rw [MulPorts.frame, frame_outside _ _ _ _ _ p.savedOutside.1 p.savedOutside.2.1 p.savedOutside.2.2]
  exact frame_acc _ p.separate _ _

@[simp] private theorem set_times (p : MulPorts K) (base x a t n s v) :
    Function.update (p.frame base x a t n s) p.times v = p.frame base x a t v s := by
  simp only [MulPorts.frame, add_external_write _ _ _ _ _ _ p.timesOutside.1
    p.timesOutside.2.1 p.timesOutside.2.2, frame_update_input]

@[simp] private theorem set_saved (p : MulPorts K) (base x a t n s v) :
    Function.update (p.frame base x a t n s) p.saved v = p.frame base x a t n v := by
  simp only [MulPorts.frame, add_external_write _ _ _ _ _ _ p.savedOutside.1
    p.savedOutside.2.1 p.savedOutside.2.2, frame_update_acc _ p.separate]

theorem mul_frame_outside (p : MulPorts K) (base x a t n s) {i : K} (hx : i ≠ p.src)
    (ha : i ≠ p.dst) (ht : i ≠ p.tmp) (hn : i ≠ p.times) (hs : i ≠ p.saved) :
    p.frame base x a t n s i = base i := by
  rw [MulPorts.frame, frame_outside _ _ _ _ _ hx ha ht]
  simp [stackFrame, hn, hs]

/-- Each repetition records its token in saved, then calls the preserving addition.
After all additions, a move from saved back to times restores the multiplier. -/
def multiplyStatement (p : MulPorts K) (add restore : Λ) : Command K Λ :=
  .pop p.times (fun _ x => x.isSome) (.branch id
    (.push p.saved (fun _ => token) (jump add)) (jump restore))

theorem multiply_exact (M : Λ → Command K Λ) (p : MulPorts K)
    (loop add back restore done : Λ)
    (hl : M loop = multiplyStatement p add restore)
    (ha : M add = addStatement p.toAddPorts add back)
    (hb : M back = moveStatement p.tmp p.src back loop)
    (hr : M restore = moveStatement p.saved p.times restore done)
    (base : K → List Symbol) (x n a : ℕ) :
    (next (TM2.step M))^[n*(2*x+4)+2]
      (some (cfg loop (p.frame base (unary x) (unary a) [] (unary n) []))) =
      some (cfg done (p.frame base (unary x) (unary (a+n*x)) [] (unary n) [])) := by
  let q := fun (l : Λ) n s a => some (cfg l (p.frame base (unary x) (unary a) [] (unary n) (unary s)))
  have take_step (n s a : ℕ) : next (TM2.step M) (q loop (n+1) s a) = q add n (s+1) a := by
    simp [q, next, cfg, TM2.step, hl, multiplyStatement, jump, TM2.stepAux, unary, List.replicate_succ]
  have switch (s a : ℕ) : next (TM2.step M) (q loop 0 s a) = q restore 0 s a := by
    simp [q, next, cfg, TM2.step, hl, multiplyStatement, jump, TM2.stepAux, unary]
  have one_add (n s a : ℕ) : (next (TM2.step M))^[2*x+2] (q add n s a) = q loop n s (a+x) :=
    add_exact M p.toAddPorts add back loop ha hb
      (stackFrame base p.times p.saved (unary n) (unary s)) x a
  have loop_run (n s a : ℕ) : (next (TM2.step M))^[n*(2*x+3)+1] (q loop n s a) =
      q restore 0 (s+n) (a+n*x) := by
    induction n generalizing s a with
    | zero => simpa using switch s a
    | succ n ih =>
      have ht : (n+1)*(2*x+3)+1 = (n*(2*x+3)+1) + ((2*x+2)+1) := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [ht, Function.iterate_add_apply, Function.iterate_succ_apply (next (TM2.step M)) (2*x+2),
        take_step, one_add, ih, Nat.add_mul, Nat.one_mul]
      congr 1 <;> omega
  have back_step (n s a : ℕ) : next (TM2.step M) (q restore n (s+1) a) = q restore (n+1) s a := by
    simp [q, next, cfg, TM2.step, hr, moveStatement, TournamentTM2UnaryDouble.restoreStmt,
      jump, TM2.stepAux, unary, List.replicate_succ]
  have finish (n a : ℕ) : next (TM2.step M) (q restore n 0 a) = q done n 0 a := by
    simp [q, next, cfg, TM2.step, hr, moveStatement, TournamentTM2UnaryDouble.restoreStmt,
      jump, TM2.stepAux, unary]
  have back_run (n s a : ℕ) : (next (TM2.step M))^[s+1] (q restore n s a) = q done (n+s) 0 a := by
    induction s generalizing n with
    | zero => simpa using finish n a
    | succ s ih =>
      rw [Function.iterate_succ_apply, back_step, ih]
      congr 1
      omega
  have ht : n*(2*x+4)+2 = (n+1)+(n*(2*x+3)+1) := by ring
  change (next (TM2.step M))^[n*(2*x+4)+2] (q loop n 0 a) = q done n 0 (a+n*x)
  rw [ht, Function.iterate_add_apply, loop_run, Nat.zero_add, back_run, Nat.zero_add]

def multiply_in_time (M : Λ → Command K Λ) (p : MulPorts K)
    (loop add back restore done : Λ) (hl : M loop = multiplyStatement p add restore)
    (ha : M add = addStatement p.toAddPorts add back)
    (hb : M back = moveStatement p.tmp p.src back loop) (hr : M restore = moveStatement p.saved p.times restore done)
    (base : K → List Symbol) (x n a : ℕ) :
    StateTransition.EvalsToInTime (TM2.step M)
      (cfg loop (p.frame base (unary x) (unary a) [] (unary n) []))
      (some (cfg done (p.frame base (unary x) (unary (a+n*x)) [] (unary n) [])))
      (n*(2*x+4)+2) :=
  ⟨⟨_, multiply_exact M p loop add back restore done hl ha hb hr base x n a⟩, le_rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A finite six-stack instance of both routines. Stack 5 belongs to the caller. -/
inductive Label where
  | add | back | multiply | mulAdd | mulBack | restore | done
  deriving DecidableEq, Fintype

def ports : MulPorts (Fin 6) where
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

def program : Label → Command (Fin 6) Label
  | .add => addStatement ports.toAddPorts .add .back
  | .back => moveStatement ports.tmp ports.src .back .done
  | .multiply => multiplyStatement ports .mulAdd .restore
  | .mulAdd => addStatement ports.toAddPorts .mulAdd .mulBack
  | .mulBack => moveStatement ports.tmp ports.src .mulBack .multiply
  | .restore => moveStatement ports.saved ports.times .restore .done
  | .done => .halt

def machine : FinTM2 where
  K := Fin 6
  k₀ := ports.src
  k₁ := ports.dst
  Γ _ := Symbol
  Λ := Label
  main := .multiply
  σ := Bool
  initialState := false
  m := program

def machine_product (base : Fin 6 → List Symbol) (x n a : ℕ) :
    StateTransition.EvalsToInTime machine.step
      (cfg Label.multiply (ports.frame base (unary x) (unary a) [] (unary n) []))
      (some (cfg Label.done (ports.frame base (unary x) (unary (a+n*x)) [] (unary n) [])))
      (n*(2*x+4)+2) :=
  multiply_in_time program ports .multiply .mulAdd .mulBack .restore .done
    rfl rfl rfl rfl base x n a


end TournamentTM2Arithmetic

end

-- Source module: TournamentTM2ParsedSquare
section

namespace TournamentTM2ParsedSquare

open Computability Turing
open TournamentTM2UnaryDouble (unary Symbol Command)
open TournamentTM2Arithmetic (AddPorts MulPorts addStatement multiplyStatement cfg)
open TournamentTM2BoolScan (moveStatement)

abbrev OldStack := TournamentTM2NumericHeader.Stack
abbrev Stack := OldStack ⊕ Fin 2

set_option backward.isDefEq.respectTransparency false in
inductive Stage where
  | copy | copyBack | multiply | mulAdd | mulBack | mulRestore | done
  deriving DecidableEq, Fintype

abbrev Label := TournamentTM2NumericHeader.Label ⊕ Stage
abbrev pc : Stage → Label := Sum.inr

def copyPorts : AddPorts Stack where
  src := .inl none
  dst := .inr 0
  tmp := .inl (some none)
  sd := by decide
  ts := by decide
  td := by decide

def mulPorts : MulPorts Stack where
  src := .inr 0
  dst := .inr 1
  tmp := .inl (some none)
  times := .inl none
  saved := .inl TournamentTM2NumericHeader.digitsStack
  sd := by decide
  ts := by decide
  td := by decide
  separate := by decide
  timesOutside := by decide
  savedOutside := by decide

def later : Stage → Command Stack Label
  | .copy => addStatement copyPorts (pc .copy) (pc .copyBack)
  | .copyBack => moveStatement copyPorts.tmp copyPorts.src (pc .copyBack) (pc .multiply)
  | .multiply => multiplyStatement mulPorts (pc .mulAdd) (pc .mulRestore)
  | .mulAdd => addStatement mulPorts.toAddPorts (pc .mulAdd) (pc .mulBack)
  | .mulBack => moveStatement mulPorts.tmp mulPorts.src (pc .mulBack) (pc .multiply)
  | .mulRestore => moveStatement mulPorts.saved mulPorts.times (pc .mulRestore) (pc .done)
  | .done => .halt

abbrev machine : FinTM2 := TournamentNumericHeaderContinuation.combinedMachine Stage.copy later

def bank (tail : List Symbol) (n a b copied product : ℕ) : Stack → List Symbol :=
  Sum.elim (TournamentTM2NumericHeader.config .afterHeader tail [] n a b).stk
    (fun i => if i = 0 then unary copied else unary product)

def config (stage : Stage) (tail : List Symbol) (n a b copied product : ℕ) : machine.Cfg :=
  cfg (pc stage) (bank tail n a b copied product)

private theorem copy_frame (tail : List Symbol) (n a b c : ℕ) :
    copyPorts.frame (bank tail n a b 0 0) (unary n) (unary c) [] = bank tail n a b c 0 := by
  funext k
  rcases k with k | i
  · rcases k with _ | (_ | i)
    · rfl
    · rfl
    · fin_cases i <;> simp [copyPorts, AddPorts.frame, TournamentTimedTransfer.stackFrame,
        bank, TournamentTM2NumericHeader.config, TournamentTM2UnaryDouble.callerConfig,
        TournamentTM2UnaryDouble.stackData, TournamentTM2NumericHeader.bank]
  · fin_cases i <;> rfl

private theorem mul_frame (tail : List Symbol) (n a b c : ℕ) :
    mulPorts.frame (bank tail n a b 0 0) (unary n) (unary c) [] (unary n) [] =
      bank tail n a b n c := by
  funext k
  rcases k with k | i
  · rcases k with _ | (_ | i)
    · rfl
    · rfl
    · fin_cases i <;> simp [mulPorts, MulPorts.frame, AddPorts.frame,
        TournamentTimedTransfer.stackFrame, bank, TournamentTM2NumericHeader.config,
        TournamentTM2UnaryDouble.callerConfig, TournamentTM2UnaryDouble.stackData,
        TournamentTM2NumericHeader.bank]
  · fin_cases i <;> rfl

theorem copy_exact (tail : List Symbol) (n a b : ℕ) :
    (TournamentTimedTransfer.next machine.step)^[2*n+2]
      (some (config .copy tail n a b 0 0)) = some (config .multiply tail n a b n 0) := by
  have h := TournamentTM2Arithmetic.add_exact
    (TournamentNumericHeaderContinuation.combinedProgram Stage.copy later) copyPorts (pc .copy) (pc .copyBack)
    (pc .multiply) rfl rfl (bank tail n a b 0 0) n 0
  rw [Nat.zero_add, copy_frame, copy_frame] at h
  exact h

theorem square_exact (tail : List Symbol) (n a b : ℕ) :
    (TournamentTimedTransfer.next machine.step)^[n*(2*n+4)+2]
      (some (config .multiply tail n a b n 0)) = some (config .done tail n a b n (n*n)) := by
  have h := TournamentTM2Arithmetic.multiply_exact
    (TournamentNumericHeaderContinuation.combinedProgram Stage.copy later) mulPorts
    (pc .multiply) (pc .mulAdd) (pc .mulBack) (pc .mulRestore) (pc .done)
    rfl rfl rfl rfl (bank tail n a b 0 0) n n 0
  rw [Nat.zero_add, mul_frame, mul_frame] at h
  exact h

private theorem header_endpoint (tail : List Symbol) (n a b : ℕ) :
    TournamentTM2Embedding.liftCfg
      (TournamentNumericHeaderContinuation.label Stage.copy) (fun _ : Fin 2 => [])
      (TournamentTM2NumericHeader.config .afterHeader tail [] n a b) =
      config .copy tail n a b 0 0 := by
  unfold TournamentTM2Embedding.liftCfg config cfg
  congr 1
  funext k
  rcases k with k | i
  · rfl
  · fin_cases i <;> rfl

/-- One actual finite machine now parses the original header, preserves the
matrix, and computes a unary copy of n and n squared. -/
noncomputable def parsed_square_in_time (a b : ℕ) {n : ℕ} (adj : Fin n → Fin n → Bool) :
    StateTransition.EvalsToInTime machine.step
      (initList machine (TournamentInputLength.word a b adj))
      (some (config .done (TournamentInputLength.matrixWord adj) n a b n (n*n)))
      (16 * (TournamentInputLength.word a b adj).length + 4*(a+b)+4) := by
  let tail := TournamentInputLength.matrixWord adj
  let h₁ : StateTransition.EvalsToInTime machine.step
      (initList machine (TournamentInputLength.word a b adj))
      (some (config .copy tail n a b 0 0))
      ((TournamentParserBudget.lengthBound a b).eval (TournamentInputLength.word a b adj).length) :=
    Eq.mp (congrArg (fun endpoint : machine.Cfg => StateTransition.EvalsToInTime machine.step
      (initList machine (TournamentInputLength.word a b adj)) (some endpoint)
      ((TournamentParserBudget.lengthBound a b).eval (TournamentInputLength.word a b adj).length))
      (header_endpoint tail n a b))
      (TournamentNumericHeaderContinuation.header_in_caller Stage.copy later a b adj)
  let h₂ : StateTransition.EvalsToInTime machine.step (config .copy tail n a b 0 0)
      (some (config .multiply tail n a b n 0)) (2*n+2) :=
    ⟨⟨_, copy_exact tail n a b⟩, le_rfl⟩
  let h₃ : StateTransition.EvalsToInTime machine.step (config .multiply tail n a b n 0)
      (some (config .done tail n a b n (n*n))) (n*(2*n+4)+2) :=
    ⟨⟨_, square_exact tail n a b⟩, le_rfl⟩
  have h := StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _ h₁
    (StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _ h₂ h₃)
  refine { h with steps_le_m := h.steps_le_m.trans ?_ }
  simp only [TournamentParserBudget.lengthBound, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X]
  have hn := TournamentInputLength.vertex_count_le_word a b adj
  have hn2 := TournamentInputLength.matrix_size_le_word a b adj
  nlinarith

end TournamentTM2ParsedSquare

end

-- Source module: TournamentTM2MatrixRead
section

namespace TournamentTM2MatrixRead

open Computability Turing
open TournamentTM2UnaryDouble (Symbol Command jump unary token)
open TournamentTimedTransfer (next stackFrame)
open TournamentTM2BoolScan (frame_input frame_acc frame_update_input frame_update_acc)

variable {K Λ : Type} [DecidableEq K]

/-- Local indices 0, 1, 2, 3 designate the index, matrix, scratch and output stacks. -/
abbrev Ports (K : Type) := Fin 4 ↪ K

def frame (p : Ports K) (base : K → List Symbol) (idx mat tmp out : List Symbol) :=
  stackFrame (stackFrame base (p 2) (p 3) tmp out) (p 0) (p 1) idx mat

def cfg (pc : Λ) (st : K → List Symbol) : TournamentTM2BoolScan.Config K Λ := ⟨some pc, false, st⟩

omit [DecidableEq K] in
private theorem ports_ne (p : Ports K) (i j : Fin 4) (h : i ≠ j) : p i ≠ p j :=
  fun he => h (p.injective he)

private theorem write_other (base : K → List Symbol) {i j k : K} (hki : k ≠ i) (hkj : k ≠ j)
    (x y z : List Symbol) : Function.update (stackFrame base i j x y) k z =
      stackFrame (Function.update base k z) i j x y := by
  funext u
  by_cases h : u = k
  · subst u
    simp [stackFrame, hki, hkj]
  · simp [stackFrame, Function.update, h]

@[simp] private theorem get_index (p : Ports K) (base idx mat tmp out) :
    frame p base idx mat tmp out (p 0) = idx := frame_input ..
@[simp] private theorem get_matrix (p : Ports K) (base idx mat tmp out) :
    frame p base idx mat tmp out (p 1) = mat := frame_acc _ (ports_ne p 0 1 (by decide)) _ _
@[simp] private theorem get_tmp (p : Ports K) (base idx mat tmp out) :
    frame p base idx mat tmp out (p 2) = tmp := by simp [frame, stackFrame]
@[simp] private theorem get_output (p : Ports K) (base idx mat tmp out) :
    frame p base idx mat tmp out (p 3) = out := by simp [frame, stackFrame]

@[simp] private theorem set_index (p : Ports K) (base idx mat tmp out x) :
    Function.update (frame p base idx mat tmp out) (p 0) x = frame p base x mat tmp out :=
  frame_update_input ..
@[simp] private theorem set_mat (p : Ports K) (base idx mat tmp out x) :
    Function.update (frame p base idx mat tmp out) (p 1) x = frame p base idx x tmp out :=
  frame_update_acc _ (ports_ne p 0 1 (by decide)) ..
@[simp] private theorem set_tmp (p : Ports K) (base idx mat tmp out x) :
    Function.update (frame p base idx mat tmp out) (p 2) x = frame p base idx mat x out := by
  simp only [frame, write_other _ (ports_ne p 2 0 (by decide)) (ports_ne p 2 1 (by decide)),
    frame_update_input]
@[simp] private theorem set_out (p : Ports K) (base idx mat tmp out x) :
    Function.update (frame p base idx mat tmp out) (p 3) x = frame p base idx mat tmp x := by
  simp only [frame, write_other _ (ports_ne p 3 0 (by decide)) (ports_ne p 3 1 (by decide)),
    frame_update_acc _ (ports_ne p 2 3 (by decide))]

theorem frame_outside (p : Ports K) (base idx mat tmp out) {k : K} (h : ∀ i, k ≠ p i) :
    frame p base idx mat tmp out k = base k := by simp [frame, stackFrame, h]

private def bitValue : Option Symbol → Bool
  | some (.bit b) => b
  | _ => false

/-- For every popped index token, move one bit from the matrix to scratch.
At zero, peek at the target bit and push it on the output without removing it. -/
def forwardStmt (p : Ports K) (forward restore : Λ) : Command K Λ :=
  .pop (p 0) (fun _ x => x.isSome) (.branch id
    (.pop (p 1) (fun _ x => bitValue x) (.push (p 2) .bit (jump forward)))
    (.peek (p 1) (fun _ x => bitValue x) (.push (p 3) .bit (jump restore))))

def restoreStmt (p : Ports K) (restore done : Λ) : Command K Λ :=
  .peek (p 2) (fun _ x => x.isSome) (.branch id
    (.pop (p 2) (fun _ x => bitValue x)
      (.push (p 1) .bit (.push (p 0) (fun _ => token) (jump restore)))) (jump done))

variable (M : Λ → Command K Λ) (p : Ports K) (forward restore done : Λ)
  (hf : M forward = forwardStmt p forward restore) (hr : M restore = restoreStmt p restore done)
  (base : K → List Symbol)

include hf hr in
theorem read_prefix_exact (pre : List Bool) (b : Bool) (tail out : List Symbol) :
    (next (TM2.step M))^[2*pre.length+2]
      (some (cfg forward (frame p base (unary pre.length) (pre.map .bit ++ .bit b :: tail) [] out))) =
      some (cfg done (frame p base (unary pre.length) (pre.map .bit ++ .bit b :: tail) [] (.bit b :: out))) := by
  let q := fun (l : Λ) n mat tmp o => some (cfg l (frame p base (unary n) mat tmp o))
  have fw (xs : List Bool) (tmp : List Symbol) :
      (next (TM2.step M))^[xs.length+1] (q forward xs.length (xs.map .bit ++ .bit b :: tail) tmp out) =
      q restore 0 (.bit b :: tail) ((xs.map .bit).reverse ++ tmp) (.bit b :: out) := by
    induction xs generalizing tmp with
    | nil =>
      simp [q, next, cfg, TM2.step, hf, forwardStmt, jump, bitValue, TM2.stepAux, unary]
    | cons x xs ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      have h : next (TM2.step M) (q forward (xs.length+1) ((x::xs).map .bit ++ .bit b :: tail) tmp out) =
          q forward xs.length (xs.map .bit ++ .bit b :: tail) (.bit x :: tmp) out := by
        simp [q, next, cfg, TM2.step, hf, forwardStmt, jump, bitValue, TM2.stepAux, unary, List.replicate_succ]
      rw [h, ih]
      simp
  have bw (xs : List Bool) (n : ℕ) (mat o : List Symbol) :
      (next (TM2.step M))^[xs.length+1] (q restore n mat (xs.map .bit) o) =
      q done (n+xs.length) ((xs.map .bit).reverse ++ mat) [] o := by
    induction xs generalizing n mat with
    | nil => simp [q, next, cfg, TM2.step, hr, restoreStmt, jump, bitValue, TM2.stepAux]
    | cons x xs ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      have h : next (TM2.step M) (q restore n mat ((x::xs).map .bit) o) =
          q restore (n+1) (.bit x :: mat) (xs.map .bit) o := by
        simp [q, next, cfg, TM2.step, hr, restoreStmt, jump, bitValue, TM2.stepAux, unary, List.replicate_succ]
      rw [h, ih]
      simp [Nat.add_assoc, Nat.add_comm 1]
  change (next (TM2.step M))^[2*pre.length+2]
    (q forward pre.length (pre.map .bit ++ .bit b :: tail) [] out) = _
  rw [show 2*pre.length+2 = (pre.length+1)+(pre.length+1) by omega, Function.iterate_add_apply, fw,
    List.append_nil, ← List.map_reverse]
  have h := bw pre.reverse 0 (.bit b :: tail) (.bit b :: out)
  simpa [q, List.map_reverse] using h

include hf hr in
theorem read_index_exact (bits : List Bool) (i : ℕ) (hi : i < bits.length) (out : List Symbol) :
    (next (TM2.step M))^[2*i+2] (some (cfg forward (frame p base (unary i) (bits.map .bit) [] out))) =
      some (cfg done (frame p base (unary i) (bits.map .bit) [] (.bit bits[i] :: out))) := by
  have hs : bits.take i ++ bits[i] :: bits.drop (i+1) = bits := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hm := congrArg (List.map Γ'.bit) hs
  simp only [List.map_append, List.map_cons] at hm
  have h := read_prefix_exact M p forward restore done hf hr base (bits.take i) bits[i]
    ((bits.drop (i+1)).map .bit) out
  simpa only [List.length_take, Nat.min_eq_left hi.le, hm] using h

private def packedBit {n : ℕ} (adj : Fin n → Fin n → Bool) (z : Fin (n*n)) : Bool :=
  adj (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2

private theorem packed_word {n : ℕ} (adj : Fin n → Fin n → Bool) :
    (List.ofFn (packedBit adj)).map Γ'.bit = TournamentInputLength.matrixWord adj := by
  rw [List.map_ofFn, List.ofFn_mul]
  unfold TournamentInputLength.matrixWord
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h (z : Fin (n*n)) (hz : z.val = i.val*n+j.val) : packedBit adj z = adj i j := by
    have he : z = finProdFinEquiv (i,j) := by
      apply Fin.ext
      rw [hz]
      change i.val*n+j.val = j.val+n*i.val
      ac_rfl
    simp [he, packedBit]
  exact congrArg Γ'.bit (h _ rfl)

include hf hr in
/-- Read adj u v from the precise row-major matrix word of the input problem.
The index and entire matrix are restored on the same return transition. -/
theorem matrix_entry_exact {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n) (out : List Symbol) :
    (next (TM2.step M))^[2*(u.val*n+v.val)+2]
      (some (cfg forward (frame p base (unary (u.val*n+v.val)) (TournamentInputLength.matrixWord adj) [] out))) =
      some (cfg done (frame p base (unary (u.val*n+v.val)) (TournamentInputLength.matrixWord adj) []
        (.bit (adj u v) :: out))) := by
  let j := finProdFinEquiv (u,v)
  have hj : j.val = u.val*n+v.val := by change v.val+n*u.val = u.val*n+v.val; ac_rfl
  have hj' : j.val < (List.ofFn (packedBit adj)).length := by simp
  have h := read_index_exact M p forward restore done hf hr base (List.ofFn (packedBit adj)) j.val hj' out
  have hbit : (List.ofFn (packedBit adj))[j.val] = adj u v := by
    rw [List.getElem_ofFn]
    change packedBit adj (finProdFinEquiv (u,v)) = adj u v
    simp [packedBit]
  rw [hbit, packed_word, hj] at h
  exact h

include hf hr in
def matrix_entry_in_time {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n) (out : List Symbol) :
    StateTransition.EvalsToInTime (TM2.step M)
      (cfg forward (frame p base (unary (u.val*n+v.val)) (TournamentInputLength.matrixWord adj) [] out))
      (some (cfg done (frame p base (unary (u.val*n+v.val)) (TournamentInputLength.matrixWord adj) []
        (.bit (adj u v) :: out)))) (2*n^2) := by
  refine ⟨⟨_, matrix_entry_exact M p forward restore done hf hr base adj u v out⟩, ?_⟩
  have hle : u.val*n+v.val+1 ≤ n*n := calc
    u.val*n+v.val+1 ≤ u.val*n+n := by omega
    _ = (u.val+1)*n := (Nat.succ_mul _ _).symm
    _ ≤ n*n := Nat.mul_le_mul_right n u.isLt
  change 2*(u.val*n+v.val)+2 ≤ 2*n^2
  rw [pow_two]
  omega


end TournamentTM2MatrixRead

end

-- Source module: TournamentTM2MatrixAddress
section

namespace TournamentTM2MatrixAddress

open Computability Turing
open TournamentTM2UnaryDouble (unary Symbol Command jump)
open TournamentTM2Arithmetic (AddPorts MulPorts addStatement multiplyStatement cfg)
open TournamentTM2BoolScan (moveStatement)
open TournamentTimedTransfer (next)

set_option backward.isDefEq.respectTransparency false in
inductive Slot where
  | address | matrix | scratch | output | width | row | column | savedRow
  deriving DecidableEq, Fintype

abbrev Stack (m : ℕ) := Slot ⊕ Fin m

set_option backward.isDefEq.respectTransparency false in
inductive Label where
  | copy | copyBack | multiply | mulAdd | mulBack | mulRestore
  | forward | restore | indexed | done
  deriving DecidableEq, Fintype

def copyPorts (m : ℕ) : AddPorts (Stack m) where
  src := .inl .column
  dst := .inl .address
  tmp := .inl .scratch
  sd := by simp
  ts := by simp
  td := by simp

def mulPorts (m : ℕ) : MulPorts (Stack m) where
  src := .inl .width
  times := .inl .row
  dst := .inl .address
  tmp := .inl .scratch
  saved := .inl .savedRow
  sd := by simp
  ts := by simp
  td := by simp
  separate := by simp
  timesOutside := by simp
  savedOutside := by simp

private def readSlot : Fin 4 → Slot := ![.address, .matrix, .scratch, .output]

def readPorts (m : ℕ) : TournamentTM2MatrixRead.Ports (Stack m) where
  toFun i := .inl (readSlot i)
  inj' := fun i j h => by
    have hinj : Function.Injective readSlot := by decide
    exact hinj (Sum.inl.inj h)

def clearStatement {K Λ : Type} (idx : K) (again done : Λ) : Command K Λ :=
  .pop idx (fun _ s => s.isSome) (.branch id (jump again) (jump done))

def program (m : ℕ) : Label → Command (Stack m) Label
  | .copy => addStatement (copyPorts m) .copy .copyBack
  | .copyBack => moveStatement (copyPorts m).tmp (copyPorts m).src .copyBack .multiply
  | .multiply => multiplyStatement (mulPorts m) .mulAdd .mulRestore
  | .mulAdd => addStatement (mulPorts m).toAddPorts .mulAdd .mulBack
  | .mulBack => moveStatement (mulPorts m).tmp (mulPorts m).src .mulBack .multiply
  | .mulRestore => moveStatement (mulPorts m).saved (mulPorts m).times .mulRestore .forward
  | .forward => TournamentTM2MatrixRead.forwardStmt (readPorts m) .forward .restore
  | .restore => TournamentTM2MatrixRead.restoreStmt (readPorts m) .restore .indexed
  | .indexed => clearStatement (.inl .address) .indexed .done
  | .done => .halt

def machine (m : ℕ) : FinTM2 where
  K := Stack m
  k₀ := .inl .matrix
  k₁ := .inl .output
  Γ _ := Symbol
  Λ := Label
  main := .copy
  σ := Bool
  initialState := false
  m := program m

/-- Both temporary stacks are empty at call, at phase boundaries, and on return.
The m extra stacks retain the caller's arbitrary words. -/
def bank {m : ℕ} (n u v a : ℕ) (mat out : List Symbol) (extra : Fin m → List Symbol) :
    Stack m → List Symbol
  | .inl .address => unary a
  | .inl .matrix => mat
  | .inl .scratch | .inl .savedRow => []
  | .inl .output => out
  | .inl .width => unary n
  | .inl .row => unary u
  | .inl .column => unary v
  | .inr i => extra i

def config {m : ℕ} (l : Label) (n u v a : ℕ) (mat out : List Symbol) (extra : Fin m → List Symbol) :
    (machine m).Cfg := cfg l (bank n u v a mat out extra)

variable {m : ℕ}

private theorem copy_bank (n u v a : ℕ) (mat out : List Symbol) (extra : Fin m → List Symbol) :
    (copyPorts m).frame (bank n u v 0 mat out extra) (unary v) (unary a) [] =
      bank n u v a mat out extra := by
  funext k
  rcases k with s | i
  · cases s <;> rfl
  · rfl

private theorem mul_bank (n u v a : ℕ) (mat out : List Symbol) (extra : Fin m → List Symbol) :
    (mulPorts m).frame (bank n u v 0 mat out extra) (unary n) (unary a) [] (unary u) [] =
      bank n u v a mat out extra := by
  funext k
  rcases k with s | i
  · cases s <;> rfl
  · rfl

private theorem read_bank (n u v a : ℕ) (mat out : List Symbol) (extra : Fin m → List Symbol) :
    TournamentTM2MatrixRead.frame (readPorts m) (bank n u v 0 [] [] extra) (unary a) mat [] out =
      bank n u v a mat out extra := by
  funext k
  rcases k with s | i
  · cases s <;> rfl
  · rfl

private theorem copy_col (n u v : ℕ) (mat out : List Symbol) (extra : Fin m → List Symbol) :
    (next (machine m).step)^[2*v+2] (some (config .copy n u v 0 mat out extra)) =
      some (config .multiply n u v v mat out extra) := by
  have h := TournamentTM2Arithmetic.add_exact (program m) (copyPorts m) .copy .copyBack .multiply
    rfl rfl (bank n u v 0 mat out extra) v 0
  rw [Nat.zero_add, copy_bank, copy_bank] at h
  exact h

private theorem address (n u v : ℕ) (mat out : List Symbol) (extra : Fin m → List Symbol) :
    (next (machine m).step)^[u*(2*n+4)+2] (some (config .multiply n u v v mat out extra)) =
      some (config .forward n u v (u*n+v) mat out extra) := by
  have h := TournamentTM2Arithmetic.multiply_exact (program m) (mulPorts m) .multiply .mulAdd .mulBack
    .mulRestore .forward rfl rfl rfl rfl (bank n u v 0 mat out extra) n u v
  rw [mul_bank, mul_bank, Nat.add_comm v (u*n)] at h
  exact h

private theorem read_address {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n)
    (out : List Symbol) (extra : Fin m → List Symbol) :
    (next (machine m).step)^[2*(u.val*n+v.val)+2]
      (some (config .forward n u v (u.val*n+v.val) (TournamentInputLength.matrixWord adj) out extra)) =
      some (config .indexed n u v (u.val*n+v.val) (TournamentInputLength.matrixWord adj)
        (.bit (adj u v) :: out) extra) := by
  have h := TournamentTM2MatrixRead.matrix_entry_exact (program m) (readPorts m)
    .forward .restore .indexed rfl rfl (bank n u v 0 [] [] extra) adj u v out
  rw [read_bank, read_bank] at h
  exact h

/-- One finite machine constructs the offset from separate unary coordinates
and width, and reaches a live label with the addressed bit and the computed offset. -/
theorem indexed_exact {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n)
    (out : List Symbol) (extra : Fin m → List Symbol) :
    (next (machine m).step)^[4*(u.val*n+v.val)+4*u.val+6]
      (some (config .copy n u v 0 (TournamentInputLength.matrixWord adj) out extra)) =
      some (config .indexed n u v (u.val*n+v.val) (TournamentInputLength.matrixWord adj)
        (.bit (adj u v) :: out) extra) := by
  have ht : 4*(u.val*n+v.val)+4*u.val+6 =
      (2*(u.val*n+v.val)+2)+((u.val*(2*n+4)+2)+(2*v.val+2)) := by ring
  rw [ht, Function.iterate_add_apply, Function.iterate_add_apply _ (u.val*(2*n+4)+2) (2*v.val+2),
    copy_col, address, read_address]

private theorem clear_bank (n u v a w : ℕ) (mat out : List Symbol) (extra : Fin m → List Symbol) :
    Function.update (bank n u v a mat out extra) (.inl .address) (unary w) =
      bank n u v w mat out extra := by
  funext k
  rcases k with s | i
  · cases s <;> rfl
  · rfl

private theorem clear_exact (n u v a : ℕ) (mat out : List Symbol) (extra : Fin m → List Symbol) :
    (next (machine m).step)^[a+1] (some (config .indexed n u v a mat out extra)) =
      some (config .done n u v 0 mat out extra) := by
  have hs (a : ℕ) : (machine m).step (config .indexed n u v (a+1) mat out extra) =
      some (config .indexed n u v a mat out extra) := by
    change some (TM2.stepAux (clearStatement (.inl .address : Stack m) Label.indexed .done)
      false (bank n u v (a+1) mat out extra)) = _
    simp only [clearStatement, TM2.stepAux, jump]
    change some (⟨some Label.indexed, false, Function.update (bank n u v (a+1) mat out extra)
      (.inl .address) (unary a)⟩ : (machine m).Cfg) = _
    exact congrArg (fun s => some (cfg Label.indexed s)) (clear_bank n u v (a+1) a mat out extra)
  induction a with
  | zero =>
    change (machine m).step (config .indexed n u v 0 mat out extra) = _
    change some (⟨some Label.done, false, Function.update (bank n u v 0 mat out extra)
      (.inl .address) (unary 0)⟩ : (machine m).Cfg) = _
    exact congrArg (fun s => some (cfg Label.done s)) (clear_bank n u v 0 0 mat out extra)
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    change (next (machine m).step)^[a+1] ((machine m).step (config .indexed n u v (a+1) mat out extra)) = _
    rw [hs, ih]

/-- The subsequent live return clears the computed index for repeated calls.
The only visible change from entry is the one bit pushed onto the output. -/
theorem clean_exact {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n)
    (out : List Symbol) (extra : Fin m → List Symbol) :
    (next (machine m).step)^[5*(u.val*n+v.val)+4*u.val+7]
      (some (config .copy n u v 0 (TournamentInputLength.matrixWord adj) out extra)) =
      some (config .done n u v 0 (TournamentInputLength.matrixWord adj) (.bit (adj u v) :: out) extra) := by
  have ht : 5*(u.val*n+v.val)+4*u.val+7 =
      (u.val*n+v.val+1)+(4*(u.val*n+v.val)+4*u.val+6) := by omega
  rw [ht, Function.iterate_add_apply, indexed_exact, clear_exact]

def clean_in_time {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n)
    (out : List Symbol) (extra : Fin m → List Symbol) :
    StateTransition.EvalsToInTime (machine m).step
      (config .copy n u v 0 (TournamentInputLength.matrixWord adj) out extra)
      (some (config .done n u v 0 (TournamentInputLength.matrixWord adj) (.bit (adj u v) :: out) extra))
      (5*n^2+4*n) := by
  refine ⟨⟨_, clean_exact adj u v out extra⟩, ?_⟩
  change 5*(u.val*n+v.val)+4*u.val+7 ≤ 5*n^2+4*n
  have hidx : u.val*n+v.val+1 ≤ n*n := calc
    u.val*n+v.val+1 ≤ u.val*n+n := by omega
    _ = (u.val+1)*n := (Nat.succ_mul _ _).symm
    _ ≤ n*n := Nat.mul_le_mul_right n u.isLt
  rw [pow_two]
  omega


end TournamentTM2MatrixAddress

end

-- Source module: TournamentTM2EncodeNatural
section

namespace TournamentTM2EncodeNatural

open Turing Computability
open TournamentTM2UnaryDouble (Symbol Command token unary jump)

abbrev Stack (m : ℕ) := Option (Option (Option (Option (Fin m))))
abbrev count {m : ℕ} : Stack m := none
abbrev quotient {m : ℕ} : Stack m := some none
abbrev digits {m : ℕ} : Stack m := some (some none)
abbrev output {m : ℕ} : Stack m := some (some (some none))

set_option backward.isDefEq.respectTransparency false in
inductive Label where
  | boot | divide (seenPair : Bool) | move | emit | done
  deriving DecidableEq, Fintype

/-- One division transition removes up to two unary symbols and writes one
quotient token for a complete pair. The control label distinguishes an empty
initial value from the end of a positive even value. -/
def command {m : ℕ} {Λ : Type} (link : Label → Λ) : Label → Command (Stack m) Λ
  | .boot => .push output (fun _ => .comma) (jump (link (.divide false)))
  | .divide seen =>
      .pop count (fun _ s => s.isSome) (.branch id
        (.pop count (fun _ s => s.isSome) (.branch id
          (.push quotient (fun _ => token) (jump (link (.divide true))))
          (.push digits (fun _ => .bit true) (jump (link .move)))))
        (if seen then .push digits (fun _ => .bit false) (jump (link .move))
         else jump (link .emit)))
  | .move => TournamentTM2UnaryDouble.restoreStmt count quotient (link .move) (link (.divide false)) false
  | .emit => .peek digits (fun _ s => s.isSome) (.branch id
      (.pop digits (fun _ s => decide (s = some (.bit true))) (.push output .bit (jump (link .emit))))
      (jump (link .done)))
  | .done => .halt

/-- A finite machine with arbitrarily many additional finite-alphabet caller stacks. -/
def machine (m : ℕ) : FinTM2 where
  K := Stack m
  k₀ := count
  k₁ := output
  Γ _ := Symbol
  Λ := Label
  main := .boot
  σ := Bool
  initialState := false
  m := command id

private def cells {m : ℕ} (c q bits out : List Symbol) (save : Fin m → List Symbol) : Stack m → List Symbol
  | none => c
  | some none => q
  | some (some none) => bits
  | some (some (some none)) => out
  | some (some (some (some i))) => save i

section Cells
variable {m : ℕ} (c q bs out xs : List Symbol) (save : Fin m → List Symbol)

@[simp] private theorem getC : cells c q bs out save count = c := rfl
@[simp] private theorem getQ : cells c q bs out save quotient = q := rfl
@[simp] private theorem getB : cells c q bs out save digits = bs := rfl
@[simp] private theorem getO : cells c q bs out save output = out := rfl

@[simp] private theorem setC : Function.update (cells c q bs out save) count xs = cells xs q bs out save := by
  funext k; rcases k with _ | (_ | (_ | (_ | i))) <;> rfl
@[simp] private theorem setQ : Function.update (cells c q bs out save) quotient xs = cells c xs bs out save := by
  funext k; rcases k with _ | (_ | (_ | (_ | i))) <;> rfl
@[simp] private theorem setB : Function.update (cells c q bs out save) digits xs = cells c q xs out save := by
  funext k; rcases k with _ | (_ | (_ | (_ | i))) <;> rfl
@[simp] private theorem setO : Function.update (cells c q bs out save) output xs = cells c q bs xs save := by
  funext k; rcases k with _ | (_ | (_ | (_ | i))) <;> rfl
end Cells

abbrev Cfg (m : ℕ) (Λ : Type) := TM2.Cfg (fun _ : Stack m => Symbol) Λ Bool

def config {m : ℕ} {Λ : Type} (link : Label → Λ) (p : Label) (c q : ℕ) (bs : List Bool)
    (out : List Symbol) (save : Fin m → List Symbol) : Cfg m Λ :=
  ⟨some (link p), false, cells (unary c) (unary q) (bs.map .bit) out save⟩

abbrev next {m : ℕ} {Λ : Type} (M : Λ → Command (Stack m) Λ) (x : Option (Cfg m Λ)) := x.bind (TM2.step M)

/-- The caller can choose the return instruction at `link .done`. -/
def Implements {m : ℕ} {Λ : Type} (M : Λ → Command (Stack m) Λ) (link : Label → Λ) : Prop :=
  ∀ p, p ≠ .done → M (link p) = command link p

section Caller
variable {m : ℕ} {Λ : Type} (M : Λ → Command (Stack m) Λ) (link : Label → Λ)
  (ok : Implements M link) (save : Fin m → List Symbol)

include ok in
private theorem pairStep (seen : Bool) (c q : ℕ) (bs : List Bool) (out : List Symbol) :
    next M (some (config link (.divide seen) (c+2) q bs out save)) =
      some (config link (.divide true) c (q+1) bs out save) := by
  simp [next, TM2.step, config, ok _ (by simp : Label.divide seen ≠ .done), command,
    TM2.stepAux, jump, unary, List.replicate_succ]

include ok in
private theorem finishPair (bit seen : Bool) (h : bit = true ∨ seen = true) (q : ℕ)
    (bs : List Bool) (out : List Symbol) :
    next M (some (config link (.divide seen) bit.toNat q bs out save)) =
      some (config link .move 0 q (bit :: bs) out save) := by
  have code (x : Bool) := ok (.divide x) (by simp)
  cases bit <;> cases seen <;> simp_all [next, TM2.step, config, command, TM2.stepAux,
    jump, unary, List.replicate_succ]

include ok in
/-- Finish one positive division, including the empty or odd-tail transition.
`q+1` actual steps turn `2*q+bit` input tokens into `q` quotient tokens. -/
theorem halve_exact (q acc : ℕ) (bit seen : Bool) (h : q ≠ 0 ∨ bit = true ∨ seen = true)
    (bs : List Bool) (out : List Symbol) :
    (next M)^[q+1] (some (config link (.divide seen) (2*q+bit.toNat) acc bs out save)) =
      some (config link .move 0 (acc+q) (bit :: bs) out save) := by
  induction q generalizing acc seen with
  | zero => simpa using finishPair M link ok save bit seen (by simpa using h) acc bs out
  | succ q ih =>
    rw [Function.iterate_succ_apply, show 2*(q+1)+bit.toNat = (2*q+bit.toNat)+2 by omega,
      pairStep M link ok save, ih _ true (Or.inr (Or.inr rfl)), show acc+1+q = acc+(q+1) by omega]

include ok in
private theorem moveAll (q c : ℕ) (bs : List Bool) (out : List Symbol) :
    (next M)^[q+1] (some (config link .move c q bs out save)) =
      some (config link (.divide false) (c+q) 0 bs out save) := by
  have step (x y : ℕ) : next M (some (config link .move x (y+1) bs out save)) =
      some (config link .move (x+1) y bs out save) := by
    simp [next, TM2.step, config, ok _ (by decide : Label.move ≠ .done), command,
      TournamentTM2UnaryDouble.restoreStmt, TM2.stepAux, jump, unary, List.replicate_succ]
  induction q generalizing c with
  | zero =>
    simp [next, TM2.step, config, ok _ (by decide : Label.move ≠ .done), command,
      TournamentTM2UnaryDouble.restoreStmt, TM2.stepAux, jump, unary]
  | succ q ih => rw [Function.iterate_succ_apply, step, ih, show c+1+q = c+(q+1) by omega]

include ok in
private theorem digit_exact (q : ℕ) (b : Bool) (h : q ≠ 0 ∨ b = true)
    (bs : List Bool) (out : List Symbol) :
    (next M)^[2*q+2] (some (config link (.divide false) (2*q+b.toNat) 0 bs out save)) =
      some (config link (.divide false) q 0 (b :: bs) out save) := by
  rw [show 2*q+2 = (q+1)+(q+1) by omega, Function.iterate_add_apply,
    halve_exact M link ok save q 0 b false (h.imp_right Or.inl), Nat.zero_add,
    moveAll M link ok save, Nat.zero_add]

end Caller

/-- Number of division and quotient-transfer transitions before the final zero test. -/
def posTime : PosNum → ℕ
  | .one => 2
  | .bit0 p | .bit1 p => posTime p + (2*(p : ℕ)+2)

def numTime : Num → ℕ
  | .zero => 0
  | .pos p => posTime p

def field (n : ℕ) : List Γ' := (encodeNat n).map .bit ++ [.comma]

def exactTime (n : ℕ) := 1 + numTime (n : Num) + 1 + ((encodeNat n).length + 1)

private theorem chain {X : Type*} {f : X → X} {x y z : X} {i j : ℕ}
    (a : f^[i] x = y) (b : f^[j] y = z) : f^[i+j] x = z := by
  rw [Nat.add_comm, Function.iterate_add_apply, a, b]

section Caller
variable {m : ℕ} {Λ : Type} (M : Λ → Command (Stack m) Λ) (link : Label → Λ)
  (ok : Implements M link) (save : Fin m → List Symbol)

include ok in
private theorem collectPos (p : PosNum) (bs : List Bool) (out : List Symbol) :
    (next M)^[posTime p] (some (config link (.divide false) (p : ℕ) 0 bs out save)) =
      some (config link (.divide false) 0 0 ((encodePosNum p).reverse ++ bs) out save) := by
  induction p generalizing bs with
  | one => exact digit_exact M link ok save 0 true (Or.inr rfl) bs out
  | bit0 p ih =>
    have pos : (p : ℕ) ≠ 0 := (PosNum.to_nat_pos p).ne'
    rw [posTime, Function.iterate_add_apply, PosNum.cast_bit0,
      show (p : ℕ) + p = 2*(p : ℕ)+false.toNat by simp [two_mul],
      digit_exact M link ok save _ false (Or.inl pos), ih]
    simp [encodePosNum, List.append_assoc]
  | bit1 p ih =>
    rw [posTime, Function.iterate_add_apply, PosNum.cast_bit1,
      show ((p : ℕ) + p)+1 = 2*(p : ℕ)+true.toNat by simp [two_mul],
      digit_exact M link ok save _ true (Or.inr rfl), ih]
    simp [encodePosNum, List.append_assoc]

include ok in
private theorem collectNum (n : ℕ) (out : List Symbol) :
    (next M)^[numTime (n : Num)] (some (config link (.divide false) n 0 [] out save)) =
      some (config link (.divide false) 0 0 (encodeNat n).reverse out save) := by
  have collect (x : Num) : (next M)^[numTime x]
      (some (config link (.divide false) (x : ℕ) 0 [] out save)) =
      some (config link (.divide false) 0 0 (encodeNum x).reverse out save) := by
    cases x with
    | zero => rfl
    | pos p => simpa only [numTime, Num.cast_pos, encodeNum, List.append_nil] using collectPos M link ok save p [] out
  simpa only [encodeNat, Num.to_of_nat] using collect (n : Num)

include ok in
private theorem emitAll (bs : List Bool) (out : List Symbol) :
    (next M)^[bs.length+1] (some (config link .emit 0 0 bs out save)) =
      some (config link .done 0 0 [] (bs.reverse.map .bit ++ out) save) := by
  have step (b : Bool) (tail : List Bool) (xs : List Symbol) :
      next M (some (config link .emit 0 0 (b :: tail) xs save)) =
      some (config link .emit 0 0 tail (.bit b :: xs) save) := by
    cases b <;> simp [next, config, TM2.step, ok _ (by decide : Label.emit ≠ .done), command, TM2.stepAux, jump]
  induction bs generalizing out with
  | nil => simp [next, config, TM2.step, ok _ (by decide : Label.emit ≠ .done), command, TM2.stepAux, jump]
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, step, ih]
    simp [List.append_assoc]

include ok in
/-- Append this numeric field to the front of the existing output stack. At
return the input, quotient and digit stacks are empty, and every caller stack
has its original contents. The displayed iterate counts actual TM2 steps. -/
theorem caller_exact (n : ℕ) (suffix : List Symbol) :
    (next M)^[exactTime n] (some (config link .boot n 0 [] suffix save)) =
      some (config link .done 0 0 [] (field n ++ suffix) save) := by
  have start : (next M)^[1] (some (config link .boot n 0 [] suffix save)) =
      some (config link (.divide false) n 0 [] (.comma :: suffix) save) := by
    simp [next, config, TM2.step, ok _ (by decide : Label.boot ≠ .done), command, TM2.stepAux, jump]
  have stop : (next M)^[1] (some (config link (.divide false) 0 0 (encodeNat n).reverse (.comma :: suffix) save)) =
      some (config link .emit 0 0 (encodeNat n).reverse (.comma :: suffix) save) := by
    simp [next, config, TM2.step, ok _ (by decide : Label.divide false ≠ .done), command, TM2.stepAux, jump, unary]
  have a := chain (f := next M) (i := 1) start (collectNum M link ok save n (.comma :: suffix))
  have b := chain (j := 1) a stop
  have c := chain b (emitAll M link ok save (encodeNat n).reverse (.comma :: suffix))
  simpa only [exactTime, field, List.length_reverse, List.reverse_reverse, List.append_assoc,
    List.singleton_append] using c

end Caller

private theorem posTime_le (p : PosNum) : posTime p ≤ 2*(p : ℕ)+2*(encodePosNum p).length := by
  induction p with
  | one => decide
  | bit0 p ih => simp only [posTime, PosNum.cast_bit0, encodePosNum, List.length_cons]; omega
  | bit1 p ih => simp only [posTime, PosNum.cast_bit1, encodePosNum, List.length_cons]; omega

theorem exactTime_le (n : ℕ) : exactTime n ≤ 2*n+3*(encodeNat n).length+3 := by
  have bound (x : Num) : numTime x ≤ 2*(x : ℕ)+2*(encodeNum x).length := by
    cases x with
    | zero => decide
    | pos p => exact posTime_le p
  have h : numTime (n : Num) ≤ 2*n+2*(encodeNat n).length := by
    simpa only [encodeNat, Num.to_of_nat] using bound (n : Num)
  unfold exactTime
  omega

def caller_in_time {m : ℕ} {Λ : Type} (M : Λ → Command (Stack m) Λ) (link : Label → Λ)
    (ok : Implements M link) (n : ℕ) (suffix : List Symbol) (save : Fin m → List Symbol) :
    StateTransition.EvalsToInTime (TM2.step M) (config link .boot n 0 [] suffix save)
      (some (config link .done 0 0 [] (field n ++ suffix) save)) (2*n+3*(encodeNat n).length+3) where
  steps := exactTime n
  evals_in_steps := caller_exact M link ok save n suffix
  steps_le_m := exactTime_le n

def encode_in_time {m : ℕ} (n : ℕ) (suffix : List Symbol) (save : Fin m → List Symbol) :
    StateTransition.EvalsToInTime (machine m).step (config id .boot n 0 [] suffix save)
      (some (config id .done 0 0 [] (field n ++ suffix) save)) (2*n+3*(encodeNat n).length+3) :=
  caller_in_time (command id) id (fun _ _ => rfl) n suffix save

private theorem initial_config (n : ℕ) : initList (machine 0) (unary n) =
    config id .boot n 0 [] [] (fun _ => []) := by
  unfold initList config
  congr 1
  funext k
  rcases k with _ | (_ | (_ | (_ | i))) <;> rfl

private theorem halt_config (out : List Symbol) :
    (machine 0).step (config id .done 0 0 [] out (fun _ => [])) = some (haltList (machine 0) out) := by
  change some (⟨none, false, cells [] [] [] out (fun _ : Fin 0 => [])⟩ : (machine 0).Cfg) = _
  congr 1
  unfold haltList
  congr 1
  funext k
  rcases k with _ | (_ | (_ | (_ | i))) <;> rfl

/-- In standalone use, one final transition halts with the numeric field on
the designated output stack and all other stacks empty. -/
def encode_outputs_in_time (n : ℕ) :
    TM2OutputsInTime (machine 0) (unary n) (some (field n)) (2*n+3*(encodeNat n).length+4) where
  steps := exactTime n + 1
  evals_in_steps := by
    change (next (command (m := 0) id))^[exactTime n+1] (some (initList (machine 0) (unary n))) = _
    rw [Function.iterate_succ_apply', initial_config,
      caller_exact (command (m := 0) id) id (fun _ _ => rfl), List.append_nil]
    exact halt_config (field n)
  steps_le_m := Nat.succ_le_succ (exactTime_le n)

end TournamentTM2EncodeNatural

end

-- Source module: TournamentTM2Cleanup
section

namespace TournamentTM2Cleanup

open Turing Computability
open TournamentTM2UnaryDouble (Command Symbol jump)
open TournamentTimedTransfer (next)

variable {K L : Type} [DecidableEq K]

def config (pc : L) (bank : K → List Symbol) : TM2.Cfg (fun _ : K => Symbol) L Bool :=
  ⟨some pc, false, bank⟩

/-- Discard one symbol per step, then transfer to the continuation with a
cleared Boolean register. The alphabet and discarded values are arbitrary. -/
def clearStatement (k : K) (again after : L) : Command K L :=
  .pop k (fun _ s => s.isSome) (.branch id (jump again) (jump after))

theorem clear_exact (M : L → Command K L) (k : K) (again after : L)
    (code : M again = clearStatement k again after) (base : K → List Symbol) (xs : List Symbol) :
    (next (TM2.step M))^[xs.length+1] (some (config again (Function.update base k xs))) =
      some (config after (Function.update base k [])) := by
  induction xs with
  | nil => simp [next, config, TM2.step, code, clearStatement, TM2.stepAux, jump]
  | cons x xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simpa [next, config, TM2.step, code, clearStatement, TM2.stepAux, jump] using ih

theorem clear_bank_exact (M : L → Command K L) (k : K) (again after : L)
    (code : M again = clearStatement k again after) (base : K → List Symbol) :
    (next (TM2.step M))^[(base k).length+1] (some (config again base)) =
      some (config after (Function.update base k [])) := by
  simpa using clear_exact M k again after code base (base k)

def entry (doneLabel : L) : List (K × L) → L
  | [] => doneLabel
  | (_,l) :: _ => l

/-- This is a finite, static list of code labels, not an unbounded machine register. -/
def Plan (M : L → Command K L) (doneLabel : L) : List (K × L) → Prop
  | [] => True
  | (k,l) :: rest => M l = clearStatement k l (entry doneLabel rest) ∧ Plan M doneLabel rest

def cleaned : List (K × L) → (K → List Symbol) → K → List Symbol
  | [], base => base
  | (k,_) :: rest, base => cleaned rest (Function.update base k [])

def elapsed : List (K × L) → (K → List Symbol) → ℕ
  | [], _ => 0
  | (k,_) :: rest, base => (base k).length+1 + elapsed rest (Function.update base k [])

theorem cleaned_eq (todo : List (K × L)) (base : K → List Symbol) (k : K) :
    cleaned todo base k = if k ∈ todo.map Prod.fst then [] else base k := by
  induction todo generalizing base with
  | nil => simp [cleaned]
  | cons p rest ih =>
    rcases p with ⟨i,l⟩
    rw [cleaned, ih]
    by_cases h : k = i
    · subst k; simp
    · simp only [List.map_cons, List.mem_cons, h, false_or]
      simp [Function.update, h]

theorem plan_exact (M : L → Command K L) (doneLabel : L) (todo : List (K × L))
    (code : Plan M doneLabel todo) (base : K → List Symbol) :
    (next (TM2.step M))^[elapsed todo base] (some (config (entry doneLabel todo) base)) =
      some (config doneLabel (cleaned todo base)) := by
  induction todo generalizing base with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k,l⟩
    change _ ∧ _ at code
    rw [elapsed, Nat.add_comm, Function.iterate_add_apply]
    change (next (TM2.step M))^[elapsed rest (Function.update base k [])]
      ((next (TM2.step M))^[(base k).length+1] (some (config l base))) = _
    rw [clear_bank_exact M k l (entry doneLabel rest) code.1, ih code.2]
    rfl

def budget (todo : List (K × L)) (base : K → List Symbol) : ℕ :=
  (todo.map (fun p => (base p.1).length+1)).sum

theorem elapsed_le_budget (todo : List (K × L)) (base : K → List Symbol) :
    elapsed todo base ≤ budget todo base := by
  induction todo generalizing base with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k,l⟩
    have smaller : budget rest (Function.update base k []) ≤ budget rest base := by
      unfold budget
      clear ih
      induction rest with
      | nil => rfl
      | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons]
        apply Nat.add_le_add _ ih
        by_cases h : p.1 = k <;> simp [Function.update, h]
    simpa [elapsed, budget] using Nat.add_le_add_left ((ih _).trans smaller) ((base k).length+1)

/-- The enclosing code can halt once every work stack is empty. -/
def plan_then_halt (M : L → Command K L) (doneLabel : L) (todo : List (K × L))
    (code : Plan M doneLabel todo) (halt : M doneLabel = .halt) (base : K → List Symbol) :
    StateTransition.EvalsToInTime (TM2.step M) (config (entry doneLabel todo) base)
      (some ⟨none,false,cleaned todo base⟩) (budget todo base + 1) where
  steps := elapsed todo base + 1
  evals_in_steps := by
    change (next (TM2.step M))^[elapsed todo base + 1]
      (some (config (entry doneLabel todo) base)) = _
    rw [Function.iterate_succ_apply', plan_exact M doneLabel todo code]
    simp [next, config, TM2.step, halt, TM2.stepAux]
  steps_le_m := Nat.add_le_add_right (elapsed_le_budget todo base) 1

def outputBank (out : K) (word : List Symbol) (k : K) : List Symbol :=
  if k = out then word else []

theorem cleaned_output (todo : List (K × L)) (base : K → List Symbol) (out : K)
    (keep : out ∉ todo.map Prod.fst) (allWork : ∀ k, k ≠ out → k ∈ todo.map Prod.fst) :
    cleaned todo base = outputBank out (base out) := by
  funext k
  rw [cleaned_eq]
  by_cases h : k = out
  · subst k; simp [keep, outputBank]
  · simp [allWork k h, outputBank, h]

/-- Canonical halt configuration: output untouched, all other stacks empty,
the initial Boolean register restored and the program counter halted. -/
def plan_to_output (M : L → Command K L) (doneLabel : L) (todo : List (K × L))
    (code : Plan M doneLabel todo) (halt : M doneLabel = .halt) (base : K → List Symbol)
    (out : K) (keep : out ∉ todo.map Prod.fst)
    (allWork : ∀ k, k ≠ out → k ∈ todo.map Prod.fst) :
    StateTransition.EvalsToInTime (TM2.step M) (config (entry doneLabel todo) base)
      (some ⟨none,false,outputBank out (base out)⟩) (budget todo base + 1) := by
  have h := plan_then_halt M doneLabel todo code halt base
  rw [cleaned_output todo base out keep allWork] at h
  exact h

end TournamentTM2Cleanup

end
