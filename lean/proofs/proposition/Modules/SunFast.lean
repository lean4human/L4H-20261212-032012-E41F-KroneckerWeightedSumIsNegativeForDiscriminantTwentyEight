import SunCertificate

open scoped BigOperators
namespace SunSum

def rangeTotal (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => rangeTotal g n + g (n+1)

theorem rangeTotal_eq (g : ℕ → ℤ) (n : ℕ) :
    rangeTotal g n = intervalSum g n := by
  induction n with
  | zero => simp [rangeTotal, intervalSum]
  | succ n ih =>
    rw [rangeTotal, ih]
    exact (Finset.sum_Ioc_succ_top (Nat.zero_le _) _).symm

def fastStep (χ C : ℕ → ℤ) (P : ℕ) (F : ℕ → ℤ) (N : ℕ) : ℤ :=
  let s := N.sqrt
  rangeTotal (fun j => χ j * χ j) s -
    rangeTotal (fun a => if a = 1 then 0 else χ a * F (N / a)) s -
    rangeTotal
      (fun b => (C ((N / b) % P) - C ((max s (N / (b + 1))) % P)) * F b) s

theorem fastStep_eq (χ C : ℕ → ℤ) {P : ℕ} (F : ℕ → ℤ) (N : ℕ)
    (hP : 0 < P) (hc : ∀ i < P, C i = intervalSum χ i) :
    fastStep χ C P F N = groupedStep χ P F N := by
  dsimp only [fastStep, groupedStep]
  simp only [rangeTotal_eq, intervalSum]
  have h₁ : (∑ a ∈ Finset.Ioc 0 N.sqrt, if a = 1 then 0 else χ a * F (N / a)) =
      ∑ a ∈ Finset.Ioc 1 N.sqrt, χ a * F (N / a) := by
    simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    congr
    ext a
    simp
    omega
  rw [h₁]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  rw [hc _ (Nat.mod_lt _ hP), hc _ (Nat.mod_lt _ hP)]
  rfl
end SunSum
