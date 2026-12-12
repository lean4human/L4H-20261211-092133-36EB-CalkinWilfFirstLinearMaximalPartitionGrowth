-- trureturing-ref: 75e43a615dfcbbae1b36b92ad71768b4d81e6782
import Target
import D5.S1.Digit.DigitCapLeastCap

open D5.S1.Digit.DigitCapLeastCap
open D5.S1.Digit.CoonsAdjacentGrowthRefutation

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ radix : ℕ, 2 ≤ radix →
    exponent (radix ^ 2 - 2) radix < ((1 : ℝ) : EReal)
  intro radix hr
  have least := least_cap radix 2 hr (by decide)
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num] at least
  have hsq : 2 ≤ radix ^ 2 := by nlinarith
  by_contra! h
  have hmem : radix ^ 2 - 2 ∈ {k : ℕ | ((1 : ℝ) : EReal) ≤ exponent k radix} := h
  have hle := least.2 hmem
  omega
