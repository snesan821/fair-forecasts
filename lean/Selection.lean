import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Finite cap estimates. All sums include goods of value zero. -/
namespace Forecast
open Finset
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def score (p : ι → ℝ) (s : Finset ι) (q z : ℝ) : ℝ :=
  ∑ i, (min (p i) z - if i ∈ s then 0 else min (q * p i) z)

lemma outside_score (p : ι → ℝ) (s : Finset ι) (q z : ℝ) :
    score p s q z = (∑ i, min (p i) z) - ∑ i ∈ sᶜ, min (q*p i) z := by
  unfold score
  rw [sum_sub_distrib]
  congr 1
  rw [← sum_add_sum_compl s]
  have left : (∑ i ∈ s, if i ∈ s then (0:ℝ) else min (q*p i) z) = 0 :=
    sum_eq_zero fun i hi => ite_eq_left hi
  rw [left, zero_add]
  exact sum_congr rfl fun i hi => ite_eq_right (mem_compl.mp hi)

-- Rank domination is phrased as a separate injection on outside goods.
-- e sends every ordered rank to its partner in the sorted true row.
theorem transfer (p t : ι → ℝ) (s a : Finset ι) (q z : ℝ)
    (hq : 0 ≤ q) (e : Equiv.Perm ι) (low : ∀ i, p i ≤ q*t (e i))
    (d : Equiv.Perm ι) (eq : (aᶜ).image d = sᶜ) (outside : ∀ i ∈ aᶜ, d i ∈ sᶜ ∧ t i ≤ p (d i)) :
    score p s q z ≤ q * ∑ i ∈ a, t i := by
  rw [outside_score, mul_sum]
  have whole : ∑ i, min (p i) z ≤ ∑ i, min (q*t i) z := by
    have r := Equiv.sum_comp e (fun i => min (q*t i) z)
    rw [← r]
    exact sum_le_sum fun i _ => min_le_min_right z (low i)
  have own : ∑ i ∈ a, min (q*t i) z ≤ ∑ i ∈ a, q*t i :=
    sum_le_sum fun _ _ => min_le_left _ _
  have out : ∑ i ∈ aᶜ, min (q*t i) z ≤ ∑ i ∈ sᶜ, min (q*p i) z := by
    rw [← eq, sum_image d.injective.injOn]
    exact sum_le_sum fun i hi => min_le_min_right z (mul_le_mul_of_nonneg_left (outside i hi).2 hq)
  rw [← sum_add_sum_compl a (fun i => min (q*t i) z)] at whole
  linarith

omit [Fintype ι] [DecidableEq ι] in
lemma capped (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (s : Finset ι)
    {z : ℝ} (hz : 0 ≤ z) (hs : z ≤ ∑ i ∈ s, p i) :
    z ≤ ∑ i ∈ s, min (p i) z := by
  by_cases h : ∃ i ∈ s, z ≤ p i
  · obtain ⟨i, hi, v⟩ := h
    have aux := single_le_sum (s := s) (f := fun j => min (p j) z)
      (fun j _ => le_min (hp j) hz) hi
    simpa [min_eq_right v] using aux
  · push Not at h
    exact hs.trans (sum_le_sum fun i hi => le_min le_rfl (h i hi).le)

-- When every sub-cap item occurs on at least one side, the two scores
-- retain at least half the combined capped inside mass.
theorem two_caps (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (a b d f : Finset ι) (hd : Disjoint d f) {z : ℝ} (hz : 0 ≤ z)
    (ha : z ≤ ∑ i ∈ a, p i) (hb : z ≤ ∑ i ∈ b, p i)
    (first : ∀ i, i ∉ a → i ∉ d → z ≤ p i)
    (second : ∀ i, i ∉ b → i ∉ f → z ≤ p i) :
    z ≤ score p a (3/2) z + score p b (3/2) z := by
  have aux (i : ι) :
      (if i ∈ a then min (p i) z else 0) + (if i ∈ b then min (p i) z else 0) ≤
      2*((min (p i) z - if i ∈ a then 0 else min (3/2*p i) z) +
         (min (p i) z - if i ∈ b then 0 else min (3/2*p i) z)) := by
    have nonneg := hp i
    have ge : 0 ≤ min (p i) z := le_min nonneg hz
    have cost : min (3/2*p i) z ≤ 3/2 * min (p i) z := by
      rcases le_total (p i) z with h|h
      · rw [min_eq_left h]
        exact min_le_left _ _
      · rw [min_eq_right h]
        linarith [min_le_right (3/2*p i) z]
    by_cases hi : i ∈ a <;> by_cases hj : i ∈ b <;> simp only [hi,hj, ite_true,ite_false]
    · linarith
    · linarith
    · linarith
    · have large : z ≤ p i := by
        by_cases mem : i ∈ d
        · exact second i hj (disjoint_left.mp hd mem)
        · exact first i hi mem
      rw [min_eq_right large]
      linarith [min_le_right (3/2*p i) z]
  have all := sum_le_sum (s := univ) fun i _ => aux i
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, ← mul_sum, sum_add_distrib] at all
  simp only [filter_mem_eq_inter, univ_inter] at all
  unfold score
  linarith [capped p hp a hz ha, capped p hp b hz hb]

-- One true item is protected by a strict gap. The lower bijection and
-- the instantiated upper bound need not use the same labels.
omit [Fintype ι] in
theorem protected_rank {p t : ι → ℝ} {q u v : ℝ} (s : Finset ι)
    (hq : 0 ≤ q) (ht : ∀ j, 0 ≤ t j) (hi : ∀ j, t j ≤ p j)
    (lower : ∃ j, u ≤ q * t j) (outside : ∀ j ∉ s, p j ≤ v)
    (sep : q*v < u) : u ≤ q * ∑ j ∈ s, t j := by
  obtain ⟨j,hj⟩ := lower
  have mem : j ∈ s := by
    by_contra h
    exact sep.not_ge (hj.trans (mul_le_mul_of_nonneg_left ((hi j).trans (outside j h)) hq))
  exact hj.trans (mul_le_mul_of_nonneg_left (single_le_sum (fun k _ => ht k) mem) hq)

theorem second_rank {q a u v s : ℝ}
    (hq : 1 ≤ q) (he : q ≤ 3/2) (ha : a ≤ 1) (hv : v ≤ 1)
    (pick : 1-a ≤ v-2*u/3)
    (cap : a - (u-v) - (q-1)*(3-a-v) ≤ s) :
    (3-2*q)^2/32 ≤ s := by
  have hf : 1 ≤ 3-a-v := by linarith
  have ht := mul_le_mul_of_nonneg_left hf (show 0 ≤ 3-2*q by linarith)
  nlinarith [mul_nonneg (show 0 ≤ 3-2*q by linarith) (show 0 ≤ 1-(3-2*q) by linarith)]

-- The selected trial cannot be changed after q becomes known.
-- s is q times true own utility, in units of one third of predicted total.
theorem uniform_choice {q a u v r s : ℝ}
    (hq : 1 ≤ q) (he : q < 3/2) (hu : 3*(1-a) ≤ u)
    (pick : v-2*u/3 < r) (doubleCap : r/2 ≤ s)
    (full : (3-2*q)-q*(1-a) ≤ s) (top : q*v < u → u ≤ s) :
    (3-2*q)^2/32 ≤ s := by
  let δ := 3-2*q
  have pos : 0 < δ := by unfold δ; linarith
  have small : δ^2 ≤ δ := by
    have : δ ≤ 1 := by unfold δ; linarith
    nlinarith
  change δ^2 / 32 ≤ s
  rcases le_or_gt u (δ/2) with h|h
  · have hh : 1-a ≤ δ/6 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ q by linarith)
    have aux := mul_le_mul_of_nonneg_right he.le pos.le
    change δ-q*(1-a) ≤ s at full
    linarith
  rcases le_or_gt (δ^2/16) r with hr|hr
  · linarith
  have gap : q*v < u := by
    have a1 := mul_lt_mul_of_pos_left pick (show 0 < q by linarith)
    have a2 := mul_lt_mul_of_pos_left hr (show 0 < q by linarith)
    have a3 := mul_le_mul_of_nonneg_right he.le (sq_nonneg δ)
    have a4 := mul_lt_mul_of_pos_left h pos
    have a5 : δ*u = 3*u-2*q*u := by unfold δ; rw [sub_mul]
    nlinarith only [a1,a2,a3,a4,a5,sq_nonneg δ]
  linarith [top gap]

#print axioms transfer
#print axioms two_caps
#print axioms protected_rank
#print axioms second_rank
#print axioms uniform_choice
end
end Forecast
