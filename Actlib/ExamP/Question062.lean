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

set_option leancert.trust "kernel" in
/-- Choice D. The probability rounds to 0.42 to the nearest hundredth. -/
theorem answer
    (hExp : ∀ t : ℝ, 0 ≤ t → S t = Real.exp (-rate * t))
    (hMedian : S 4 = 1 / 2) :
    0.415 < S 5 ∧ S 5 < 0.425 := by
  rw [exact_survival hExp hMedian, one_div, Real.log_inv]
  -- The factor -5/4 reverses the bounds on log 2.
  have hLo : 69 / 100 < Real.log 2 := by interval_decide
  have hHi : Real.log 2 < 7 / 10 := by interval_decide
  constructor
  · calc
      0.415 < Real.exp (-7 / 8) := by interval_decide
      _ < Real.exp (5 * -Real.log 2 / 4) := Real.exp_lt_exp.mpr (by linarith)
  · calc
      Real.exp (5 * -Real.log 2 / 4) < Real.exp (-69 / 80) :=
        Real.exp_lt_exp.mpr (by linarith)
      _ < 0.425 := by interval_decide

end Actlib.ExamP.Question062
