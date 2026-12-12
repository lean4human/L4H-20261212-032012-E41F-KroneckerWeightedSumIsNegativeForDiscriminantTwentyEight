import SunConvolution

open scoped BigOperators
open ArithmeticFunction

namespace SunSum

def intervalSum (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ a ∈ Finset.Ioc 0 n, f a

theorem intervalSum_add_period (f : ℕ → ℤ) {P : ℕ}
    (hp : ∀ n, f (n + P) = f n) (hz : intervalSum f P = 0) (n : ℕ) :
    intervalSum f (n + P) = intervalSum f n := by
  induction n with
  | zero => simpa [intervalSum] using hz
  | succ n ih =>
    have he : n + 1 + P = n + P + 1 := by omega
    unfold intervalSum at *
    rw [he, Finset.sum_Ioc_succ_top (Nat.zero_le (n + P)), ih,
      Finset.sum_Ioc_succ_top (Nat.zero_le n)]
    rw [show n + P + 1 = n + 1 + P by omega, hp]

theorem intervalSum_mod (f : ℕ → ℤ) {P : ℕ} (hP : 0 < P)
    (hp : ∀ n, f (n + P) = f n) (hz : intervalSum f P = 0) (n : ℕ) :
    intervalSum f n = intervalSum f (n % P) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < P
    · rw [Nat.mod_eq_of_lt hn]
    · have he : n - P + P = n := Nat.sub_add_cancel (by omega)
      conv_lhs => rw [← he, intervalSum_add_period f hp hz]
      have hmod : (n - P) % P = n % P := by
        conv_rhs => rw [← he, Nat.add_mod_right]
      rw [ih (n - P) (by omega), hmod]

theorem block_bounds {N a : ℕ} (ha : 0 < a) (haN : a ≤ N) :
    a ≤ N / (N / a) ∧ N / (N / a) ≤ N := by
  have hq : 0 < N / a := Nat.div_pos haN ha
  exact ⟨(Nat.le_div_iff_mul_le hq).2 (by simpa [Nat.mul_comm] using Nat.div_mul_le_self N a),
    Nat.div_le_self _ _⟩

theorem quotient_constant {N a b : ℕ} (ha : 0 < a) (haN : a ≤ N)
    (hab : a ≤ b) (hb : b ≤ N / (N / a)) : N / b = N / a := by
  have hq : 0 < N / a := Nat.div_pos haN ha
  have hb0 : 0 < b := ha.trans_le hab
  exact le_antisymm (Nat.div_le_div_left hab ha)
    ((Nat.le_div_iff_mul_le hb0).2
      (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hq).1 hb))

theorem quotient_split (χ : ℕ → ℤ) (F : ℕ → ℤ) {N t : ℕ} (ht : t < N) :
    let b := N / (N / (t + 1))
    (∑ a ∈ Finset.Ioc t N, χ a * F (N / a)) =
      (intervalSum χ b - intervalSum χ t) * F (N / (t + 1)) +
        ∑ a ∈ Finset.Ioc b N, χ a * F (N / a) := by
  let b := N / (N / (t + 1))
  have hb := block_bounds (N := N) (a := t + 1) (by omega) (by omega)
  have htb : t ≤ b := (Nat.le_succ t).trans hb.1
  rw [← Finset.sum_Ioc_consecutive _ htb hb.2]
  congr 1
  have hsum := Finset.sum_Ioc_consecutive χ (Nat.zero_le t) htb
  have hχ : (∑ a ∈ Finset.Ioc t b, χ a) = intervalSum χ b - intervalSum χ t := by
    unfold intervalSum
    omega
  rw [← hχ, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨hta, hab⟩ := Finset.mem_Ioc.mp ha
  rw [quotient_constant (by omega : 0 < t + 1) (by omega : t + 1 ≤ N)
    (by omega : t + 1 ≤ a) hab]

theorem even_subsum (χ : ℕ → ℤ) (hm : ∀ a b, χ (a * b) = χ a * χ b) (N : ℕ) :
    (∑ n ∈ (Finset.Ioc 0 N).filter Even, twist χ liouville n) =
      (-χ 2) * prefixSum (twist χ liouville) (N / 2) := by
  unfold prefixSum
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun n _ => 2 * n) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn, hnN⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ⟨n, by omega⟩⟩
  · intro a ha b hb h
    omega
  · intro n hn
    obtain ⟨hn, ⟨j, rfl⟩⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn, hnN⟩ := Finset.mem_Ioc.mp hn
    exact ⟨j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n hn
    have h2 : liouville 2 = -1 := by
      rw [liouville_apply (by decide), cardFactors_apply_prime Nat.prime_two, pow_one]
    change (-χ 2) * (χ n * liouville n) = χ (2 * n) * liouville (2 * n)
    rw [hm, liouville_apply_mul, h2]
    ring

theorem signed_sum (χ : ℕ → ℤ) (hm : ∀ a b, χ (a * b) = χ a * χ b) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (-1 : ℤ) ^ (n - cardFactors n) * χ n) =
      2 * ((-χ 2) * prefixSum (twist χ liouville) (N / 2)) -
        prefixSum (twist χ liouville) N := by
  have eq : Finset.Icc 1 N = Finset.Ioc 0 N := by ext n; simp; omega
  rw [eq]
  let F := twist χ liouville
  have hf : ∀ n ∈ Finset.Ioc 0 N,
      (-1 : ℤ) ^ (n - cardFactors n) * χ n = if Even n then F n else -(F n) := by
    intro n hn
    have hn0 := (Finset.mem_Ioc.mp hn).1.ne'
    rw [negative_sign n _ (cardFactors_le_arg hn0)]
    change (-1 : ℤ) ^ n * (-1 : ℤ) ^ cardFactors n * χ n =
      if Even n then χ n * liouville n else -(χ n * liouville n)
    rw [liouville_apply hn0]
    rcases Nat.even_or_odd n with h | h
    · simp [h, h.neg_one_pow, mul_comm]
    · simp [Nat.not_even_iff_odd.mpr h, h.neg_one_pow, mul_comm]
  rw [Finset.sum_congr rfl hf, Finset.sum_ite, Finset.sum_neg_distrib]
  have hpartition := Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 N) Even F
  change _ + _ = prefixSum F N at hpartition
  dsimp only [F] at hpartition ⊢
  rw [even_subsum χ hm N] at hpartition ⊢
  omega

end SunSum
