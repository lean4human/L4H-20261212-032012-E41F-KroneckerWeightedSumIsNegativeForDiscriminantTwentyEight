import SunFast
open scoped BigOperators
open ArithmeticFunction
namespace SunSum

theorem rangeTotal_add (f : ℕ → ℤ) (start width : ℕ) :
    rangeTotal f (start + width) =
      rangeTotal f start + rangeTotal (fun i => f (i + start)) width := by
  induction width with
  | zero => simp [rangeTotal]
  | succ w ih =>
    rw [Nat.add_succ, rangeTotal, ih, rangeTotal]
    have he : w + 1 + start = start + w + 1 := by omega
    rw [he, add_assoc]

def contribution (χ C : ℕ → ℤ) (P : ℕ) (F : ℕ → ℤ) (N i : ℕ) : ℤ :=
  χ i * χ i - (if i = 1 then 0 else χ i * F (N / i)) -
    (C ((N / i) % P) - C ((max N.sqrt (N / (i + 1))) % P)) * F i

theorem fastStep_as_sum (χ C : ℕ → ℤ) (P : ℕ) (F : ℕ → ℤ) (N : ℕ) :
    fastStep χ C P F N = rangeTotal (contribution χ C P F N) N.sqrt := by
  unfold fastStep
  simp only [rangeTotal_eq, intervalSum, contribution,
    Finset.sum_sub_distrib]

theorem twisted_step_minFac (χ : ℕ → ℤ) (hm : ∀ a b, χ (a*b) = χ a * χ b)
    {n : ℕ} (hn : 1 < n) :
    twist χ liouville n = -χ n.minFac * twist χ liouville (n / n.minFac) := by
  have hfactor : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hl : liouville n.minFac = -1 := by
    rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]
  conv_lhs => rw [← hfactor]
  change χ (n.minFac * (n / n.minFac)) * liouville (n.minFac * (n / n.minFac)) =
    -χ n.minFac * (χ (n / n.minFac) * liouville (n / n.minFac))
  rw [hm, liouville_apply_mul, hl]
  ring

def findTwist (χ : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => χ 1
  | n+2 => -χ (n+2).minFac * findTwist χ ((n+2) / (n+2).minFac)
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt

theorem findTwist_eq (χ : ℕ → ℤ) (hm : ∀ a b, χ (a*b) = χ a * χ b) (n : ℕ) :
    findTwist χ n = twist χ liouville n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [findTwist]
    | 1 => simp [findTwist, twist, liouville_apply_one]
    | a+2 =>
      rw [findTwist, twisted_step_minFac χ hm (by omega)]
      congr 1
      exact ih _ (Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega)).one_lt)

theorem prefix_findTwist (χ : ℕ → ℤ) (hm : ∀ a b, χ (a*b) = χ a * χ b) (n : ℕ) :
    prefixSum (twist χ liouville) n = rangeTotal (findTwist χ) n := by
  simp only [rangeTotal_eq, intervalSum, prefixSum, findTwist_eq χ hm]

end SunSum
