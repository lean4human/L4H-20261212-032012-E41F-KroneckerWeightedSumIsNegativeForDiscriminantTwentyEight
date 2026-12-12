import SunSparse28Group1685
import SunTargetBridges

open ArithmeticFunction

namespace SunSum

theorem witness28_high (i : ℕ) (hi : i ∈ Finset.Ioc 0 (Nat.sqrt 3120515))
    (hs : chi28 i ≠ 0) :
    table28 (3120515 / i) = groupedStep chi28 28 table28 (3120515 / i) := by
  obtain ⟨hi0, hi1⟩ := Finset.mem_Ioc.mp hi
  have hroot : Nat.sqrt 3120515 = 1766 := by decide +kernel
  rw [hroot] at hi1
  exact prefixRows28Through1766 i hi0 hi1 hs

theorem witness28_prefix : prefixSum (twist chi28 liouville) 3120515 = 0 := by
  have hlo (n : ℕ) (hn : n ≤ Nat.sqrt 3120515) :
      prefixSum (twist chi28 liouville) n = table28 n := by
    have hroot : Nat.sqrt 3120515 = 1766 := by decide +kernel
    rw [hroot] at hn
    exact prefix_eq_table_of_steps chi28 chi28_mul table28 1766
      (by decide +kernel) checkLow28_all n hn
  have hs : supportedQuotient chi28 3120515 3120515 :=
    Or.inr ⟨1, by decide +kernel, (Nat.div_one _).symm⟩
  have h := supported_certificate chi28 (P := 28) (by decide) chi28_mod
    chi28_period_zero (by decide +kernel) chi28_mul table28 hlo witness28_high hs
  exact h.trans (by decide +kernel)

end SunSum
