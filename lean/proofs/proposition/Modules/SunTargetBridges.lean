import SunIntervals
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open scoped BigOperators
open ArithmeticFunction

namespace SunSum

theorem cutoff28_disproves
    (h : prefixSum (twist chi28 liouville) 3120515 = 0) :
    ¬ (let kronecker28 (n : ℕ) : ℤ :=
        let r := n % 28
        if r ∈ ({1, 3, 9, 19, 25, 27} : Finset ℕ) then 1
        else if r ∈ ({5, 11, 13, 15, 17, 23} : Finset ℕ) then -1
        else 0
      ∀ x : ℝ, (629819 : ℝ) ≤ x →
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (-1 : ℤ) ^ (n - n.primeFactorsList.length) * kronecker28 n) < 0) := by
  intro htarget
  have hsign := htarget ((3120515 : ℕ) : ℝ) (by norm_num)
  rw [Nat.floor_natCast] at hsign
  change (∑ n ∈ Finset.Icc 1 3120515,
    (-1 : ℤ) ^ (n - n.primeFactorsList.length) * chi28 n) < 0 at hsign
  have hsum : (∑ n ∈ Finset.Icc 1 3120515,
      (-1 : ℤ) ^ (n - n.primeFactorsList.length) * chi28 n) =
      ∑ n ∈ Finset.Icc 1 3120515, (-1 : ℤ) ^ (n - cardFactors n) * chi28 n := by
    simp only [cardFactors_apply]
  rw [hsum] at hsign
  rw [signed_sum chi28 chi28_mul, h, show chi28 2 = 0 from by decide +kernel] at hsign
  simp at hsign

theorem cutoff11_disproves
    (h : 2 * prefixSum (twist chi11 liouville) (3349673 / 2) =
      prefixSum (twist chi11 liouville) 3349673) :
    ¬ (let chi : ℕ → ℤ := fun n =>
        let r := n % 11
        if r = 0 then 0
        else if r ∈ ({1, 3, 4, 5, 9} : Finset ℕ) then 1
        else -1
      ∀ x : ℝ, (771862 : ℝ) ≤ x →
        0 < Finset.sum (Finset.Icc (1 : ℕ) ⌊x⌋₊)
          (fun n => (-1 : ℤ) ^ (n + ArithmeticFunction.cardFactors n) * chi n)) := by
  intro htarget
  have hsign := htarget ((3349673 : ℕ) : ℝ) (by norm_num)
  rw [Nat.floor_natCast] at hsign
  change 0 < ∑ n ∈ Finset.Icc 1 3349673,
    (-1 : ℤ) ^ (n + cardFactors n) * chi11 n at hsign
  have heq : (∑ n ∈ Finset.Icc 1 3349673, (-1 : ℤ) ^ (n + cardFactors n) * chi11 n) =
      ∑ n ∈ Finset.Icc 1 3349673, (-1 : ℤ) ^ (n - cardFactors n) * chi11 n := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [pow_add, negative_sign n _ (cardFactors_le_arg hn0)]
  rw [heq, signed_sum chi11 chi11_mul, show chi11 2 = -1 from by decide +kernel] at hsign
  simp only [neg_neg, one_mul, h, sub_self, lt_self_iff_false] at hsign

end SunSum
