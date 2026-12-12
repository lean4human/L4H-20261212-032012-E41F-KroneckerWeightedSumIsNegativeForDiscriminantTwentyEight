import SunCharacter
import Mathlib.Tactic.Linarith

open scoped BigOperators
open ArithmeticFunction

namespace SunSum

def twist (χ : ℕ → ℤ) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ where
  toFun n := χ n * f n
  map_zero' := by simp

theorem twist_convolution (χ : ℕ → ℤ) (hm : ∀ a b, χ (a * b) = χ a * χ b)
    (f g : ArithmeticFunction ℤ) :
    twist χ (f * g) = twist χ f * twist χ g := by
  ext n
  change χ n * (f * g) n = (twist χ f * twist χ g) n
  simp only [mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have he := (Nat.mem_divisorsAntidiagonal.mp hq).1
  change χ n * (f q.1 * g q.2) = (χ q.1 * f q.1) * (χ q.2 * g q.2)
  rw [← he, hm]
  ring

def prefixSum (f : ArithmeticFunction ℤ) (N : ℕ) : ℤ :=
  ∑ n ∈ Finset.Ioc 0 N, f n

theorem twisted_square_sum (χ : ℕ → ℤ) (hm : ∀ a b, χ (a * b) = χ a * χ b)
    (N : ℕ) :
    prefixSum (twist χ squareFlag) N = ∑ j ∈ Finset.Ioc 0 N.sqrt, χ j * χ j := by
  classical
  unfold prefixSum
  calc
    _ = ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => IsSquare n), χ n := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hp := (Finset.mem_Ioc.mp hn).1
      change χ n * (if n ≠ 0 ∧ IsSquare n then 1 else 0) = _
      simp [hp.ne']
    _ = ∑ j ∈ Finset.Ioc 0 N.sqrt, χ (j*j) := by
      symm
      refine Finset.sum_bij (fun j _ => j*j) ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ioc.mp hj
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hj₁ hj₁, Nat.le_sqrt.mp hj₂⟩, ⟨j, rfl⟩⟩
      · intro a ha b hb h
        nlinarith
      · intro n hn
        obtain ⟨hn, ⟨j, rfl⟩⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ioc.mp hn
        exact ⟨j, Finset.mem_Ioc.mpr ⟨by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hn₁, Nat.le_sqrt.mpr hn₂⟩, rfl⟩
      · intros
        rfl
    _ = _ := Finset.sum_congr rfl fun j _ => hm j j

theorem char_recurrence (χ : ℕ → ℤ) (hone : χ 1 = 1)
    (hm : ∀ a b, χ (a * b) = χ a * χ b) (N : ℕ) :
    prefixSum (twist χ liouville) N =
      (∑ j ∈ Finset.Ioc 0 N.sqrt, χ j * χ j) -
        ∑ a ∈ Finset.Ioc 1 N, χ a * prefixSum (twist χ liouville) (N / a) := by
  by_cases hn : N = 0
  · subst N
    simp [prefixSum]
  have hz : twist χ (zeta : ArithmeticFunction ℤ) * twist χ liouville =
      twist χ squareFlag := by
    rw [← twist_convolution χ hm, mul_comm, liouville_zeta_eq_squareFlag]
  have hs := sum_Ioc_mul_eq_sum_sum (twist χ (zeta : ArithmeticFunction ℤ))
    (twist χ liouville) N
  rw [hz, ← show prefixSum (twist χ squareFlag) N =
    ∑ n ∈ Finset.Ioc 0 N, twist χ squareFlag n from rfl, twisted_square_sum χ hm] at hs
  have ht : (∑ n ∈ Finset.Ioc 0 N, twist χ (zeta : ArithmeticFunction ℤ) n *
      prefixSum (twist χ liouville) (N / n)) =
      ∑ n ∈ Finset.Ioc 0 N, χ n * prefixSum (twist χ liouville) (N / n) := by
    refine Finset.sum_congr rfl fun n h => ?_
    have hp := (Finset.mem_Ioc.mp h).1
    simp [twist, zeta_apply, hp.ne']
  change _ = (∑ n ∈ Finset.Ioc 0 N, twist χ (zeta : ArithmeticFunction ℤ) n *
      prefixSum (twist χ liouville) (N / n)) at hs
  rw [ht, show Finset.Ioc 0 N = insert 1 (Finset.Ioc 1 N) from by
    ext a
    simp
    omega, Finset.sum_insert (by simp), hone, Nat.div_one, one_mul] at hs
  omega

end SunSum
