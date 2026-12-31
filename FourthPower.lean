import LeanCert.Tactic

/-!
# SOA Exam P, sample question 62

An exponentially distributed lifetime has median four hours. What is the probability
of surviving at least five hours? See the [SOA sample questions](https://www.soa.org/globalassets/assets/Files/Edu/edu-exam-p-sample-quest.pdf#page=28)
and [solutions](https://www.soa.org/globalassets/assets/Files/Edu/edu-exam-p-sample-sol.pdf#page=19).

We work with the survival function `S t = P(T ≥ t)`. For this continuous law the
median condition is `S 4 = 1 / 2`. The unknown rate cancels when we compare log
survival at four and five hours.
-/

namespace Actlib.ExamP.Question062

variable {S : ℝ → ℝ} {rate : ℝ}

/-- Recover the five-hour survival probability from the median. -/
theorem exact_survival
    (hExp : ∀ t : ℝ, 0 ≤ t → S t = Real.exp (-rate * t))
    (hMedian : S 4 = 1 / 2) :
    S 5 = Real.exp (5 * Real.log (1 / 2) / 4) := by
  -- Take logs of the median equation to find the rate.
  rw [hExp 4 (by norm_num)] at hMedian
  have hRate := congrArg Real.log hMedian
  rw [Real.log_exp] at hRate
  -- Substitute in the survival function at five hours.
  rw [hExp 5 (by norm_num), ← hRate]
  congr 1
  ring

/-- Choice D. The probability rounds to 0.42 to the nearest hundredth. -/
theorem answer
    (hExp : ∀ t : ℝ, 0 ≤ t → S t = Real.exp (-rate * t))
    (hMedian : S 4 = 1 / 2) :
    0.415 < S 5 ∧ S 5 < 0.425 := by
  rw [exact_survival hExp hMedian]
  -- Raise the probability to the fourth power to remove the logarithm.
  have h : Real.exp (5 * Real.log (1 / 2) / 4) ^ 4 = 1 / 32 := by
    rw [← Real.exp_nat_mul]
    have he : (↑(4 : ℕ) : ℝ) * (5 * Real.log (1 / 2) / 4) =
        (↑(5 : ℕ) : ℝ) * Real.log (1 / 2) := by norm_num; ring
    rw [he, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  constructor
  · apply lt_of_pow_lt_pow_left₀ 4 (by positivity)
    rw [h]
    interval_decide (trust := kernel)
  · apply lt_of_pow_lt_pow_left₀ 4 (by norm_num)
    rw [h]
    interval_decide (trust := kernel)

end Actlib.ExamP.Question062
