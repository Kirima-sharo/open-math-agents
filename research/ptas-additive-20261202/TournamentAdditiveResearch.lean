/-
Copyright (c) 2026 Kirima-sharo. All rights reserved.
Released under the Apache 2.0 license as described in LICENSE.

Partial research for opg-ptas-for-feedback-arc-set-in-tournaments.
This establishes a deterministic additive approximation as a Lean function.
The complete uniform TM2 implementation and polynomial running-time proof
required by the original PTAS target are still unfinished.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Source module: TournamentBucketRounding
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

-- Source module: TournamentSamplingStep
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

#print axioms TournamentSamplingStep.noisy_argmin
#print axioms TournamentSamplingStep.finite_estimated_minimizer
#print axioms TournamentSamplingStep.pairCost_splice
#print axioms TournamentSamplingStep.internal_bounds
#print axioms TournamentSamplingStep.replace_block
#print axioms TournamentSamplingStep.sweep_bound
#print axioms TournamentSamplingStep.tournamentPair_unit
#print axioms TournamentSamplingStep.tournamentPair_comm
#print axioms TournamentSamplingStep.centered_second_moment
#print axioms TournamentSamplingStep.square_sample_abs_error
#print axioms TournamentSamplingStep.shared_sample
#print axioms TournamentSamplingStep.shared_population_estimate
#print axioms TournamentSamplingStep.sampled_block
#print axioms TournamentSamplingStep.good_branch

-- Source module: TournamentCandidateSearch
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

-- Source module: TournamentPairCostBridge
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

-- Source module: TournamentBranchEnumeration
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

#print axioms TournamentBranchEnumeration.greedy_min
#print axioms TournamentBranchEnumeration.mem_sampleOptions
#print axioms TournamentBranchEnumeration.mem_enumerate
#print axioms TournamentBranchEnumeration.branch_vertices
#print axioms TournamentBranchEnumeration.solve_spec
#print axioms TournamentBranchEnumeration.length_enumerate
#print axioms TournamentBranchEnumeration.count_bound

-- Source module: TournamentBlockBudget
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

#print axioms TournamentBlockBudget.balanced_pairs_bound
#print axioms TournamentBlockBudget.budget_bound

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

-- Source module: TournamentBalancedBlocks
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

-- Source module: TournamentOutputRanking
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

#print axioms TournamentOutputRanking.labelOf_mem
#print axioms TournamentOutputRanking.tagged_lookup
#print axioms TournamentOutputRanking.outputRanking
#print axioms TournamentOutputRanking.output_eq_map
#print axioms TournamentOutputRanking.output_cost_eq
#print axioms TournamentOutputRanking.output_cost_le_labels
#print axioms TournamentOutputRanking.output_cost_le_perm

-- Source module: TournamentAdditiveAlgorithm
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

-- Source module: TournamentTM2FieldScan
namespace TournamentTM2FieldScan

open Computability Turing

set_option backward.isDefEq.respectTransparency false in
inductive Label where
  | scan | afterField | malformed
  deriving DecidableEq, Fintype

abbrev Symbol := Computability.Γ'
abbrev Command := TM2.Stmt (fun _ : Bool => Symbol) Label (Option Symbol)

private def isBit : Option Symbol → Bool
  | some (.bit _) => true
  | _ => false

/-- `false` indexes the input stack and `true` the field accumulator. -/
def scanStatement : Command :=
  .pop false (fun _ symbol => symbol)
    (.branch isBit
      (.push true (fun s => s.getD .blank) (.load (fun _ => none) (.goto (fun _ => .scan))))
      (.branch (fun s => decide (s = some .comma))
        (.load (fun _ => none) (.goto (fun _ => .afterField)))
        (.load (fun _ => none) (.goto (fun _ => .malformed)))))

/-- All alphabets, labels, and register values are finite. The two exit
labels halt on their next step in this standalone machine. -/
def machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Symbol
  Λ := Label
  main := .scan
  σ := Option Symbol
  initialState := none
  m
    | .scan => scanStatement
    | .afterField | .malformed => .halt

def stackData (input acc : List Symbol) : Bool → List Symbol
  | false => input
  | true => acc

def config (label : Label) (input acc : List Symbol) : machine.Cfg :=
  ⟨some label, none, stackData input acc⟩

@[simp] private theorem input_top (xs ys : List Symbol) : stackData xs ys false = xs := rfl
@[simp] private theorem acc_top (xs ys : List Symbol) : stackData xs ys true = ys := rfl

@[simp] private theorem set_input (xs ys zs : List Symbol) :
    Function.update (stackData xs ys) false zs = stackData zs ys := by
  funext k
  cases k <;> rfl

@[simp] private theorem set_acc (xs ys zs : List Symbol) :
    Function.update (stackData xs ys) true zs = stackData xs zs := by
  funext k
  cases k <;> rfl

theorem step_bit (b : Bool) (xs acc : List Symbol) :
    machine.step (config .scan (.bit b :: xs) acc) =
      some (config .scan xs (.bit b :: acc)) := by
  change some (TM2.stepAux scanStatement none (stackData (.bit b :: xs) acc)) = _
  simp [scanStatement, TM2.stepAux, isBit, config]
  rfl

theorem step_comma (xs acc : List Symbol) :
    machine.step (config .scan (.comma :: xs) acc) =
      some (config .afterField xs acc) := by
  change some (TM2.stepAux scanStatement none (stackData (.comma :: xs) acc)) = _
  simp [scanStatement, TM2.stepAux, isBit, config]
  rfl

theorem step_malformed (xs acc : List Symbol)
    (hbit : ∀ b, xs.head? ≠ some (.bit b)) (hcomma : xs.head? ≠ some .comma) :
    machine.step (config .scan xs acc) = some (config .malformed xs.tail acc) := by
  have h : isBit xs.head? = false := by
    cases hh : xs.head? with
    | none => rfl
    | some x =>
      cases x with
      | bit b => exact False.elim (hbit b hh)
      | _ => rfl
  change some (TM2.stepAux scanStatement none (stackData xs acc)) = _
  simp [scanStatement, TM2.stepAux, h, hcomma, config]
  rfl

abbrev next (c : Option machine.Cfg) : Option machine.Cfg := c.bind machine.step

theorem scan_prefix_exact (bits : List Bool) (suffix acc : List Symbol) :
    next^[bits.length] (some (config .scan (bits.map .bit ++ suffix) acc)) =
      some (config .scan suffix ((bits.map .bit).reverse ++ acc)) := by
  induction bits generalizing acc with
  | nil => rfl
  | cons b bits ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change next^[bits.length]
      (machine.step (config .scan (.bit b :: (bits.map .bit ++ suffix)) acc)) = _
    rw [step_bit, ih]
    simp

/-- The separator consumes a step and leaves the suffix intact. This is an
exact iterate identity to an intermediate program label. -/
theorem scan_field_exact (bits : List Bool) (suffix acc : List Symbol) :
    next^[bits.length + 1] (some (config .scan (bits.map .bit ++ .comma :: suffix) acc)) =
      some (config .afterField suffix ((bits.map .bit).reverse ++ acc)) := by
  rw [Function.iterate_succ_apply', scan_prefix_exact]
  exact step_comma _ _

def scan_field_in_time (bits : List Bool) (suffix acc : List Symbol) :
    StateTransition.EvalsToInTime machine.step
      (config .scan (bits.map .bit ++ .comma :: suffix) acc)
      (some (config .afterField suffix ((bits.map .bit).reverse ++ acc))) (bits.length + 1) where
  steps := bits.length + 1
  evals_in_steps := scan_field_exact bits suffix acc
  steps_le_m := le_rfl

/-- A missing separator or an unexpected non-bit symbol enters the malformed
label, consuming that symbol if present. -/
theorem scan_malformed_exact (bits : List Bool) (suffix acc : List Symbol)
    (hbit : ∀ b, suffix.head? ≠ some (.bit b)) (hcomma : suffix.head? ≠ some .comma) :
    next^[bits.length + 1] (some (config .scan (bits.map .bit ++ suffix) acc)) =
      some (config .malformed suffix.tail ((bits.map .bit).reverse ++ acc)) := by
  rw [Function.iterate_succ_apply', scan_prefix_exact]
  exact step_malformed _ _ hbit hcomma

#print axioms machine
#print axioms scan_prefix_exact
#print axioms scan_field_exact
#print axioms scan_field_in_time
#print axioms scan_malformed_exact

end TournamentTM2FieldScan
