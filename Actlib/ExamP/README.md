# Exam P in Lean

Start with [Question 62](Question062.lean). Compare the
[problem on page 28](https://www.soa.org/globalassets/assets/Files/Edu/edu-exam-p-sample-quest.pdf#page=28)
with the [SOA solution on page 19](https://www.soa.org/globalassets/assets/Files/Edu/edu-exam-p-sample-sol.pdf#page=19).

The trick is that log survival is linear in time. At four hours it is
$\log(1/2)$, so at five hours it is $\tfrac54\log(1/2)$.
The theorem `exact_survival` proves this calculation from the exponential survival
law and the median. The theorem `answer` uses LeanCert to put the result strictly
between 0.415 and 0.425. This proves rounding to 0.42 without treating the
rounded answer as an exact probability.

Why split the numerical proof? Even the coarse bounds
$0.69 < \log 2 < 0.70$ suffice. Multiplying by $-5/4$ reverses the inequalities.
Exponentiation preserves their new order, giving

$$
0.415 < e^{-7/8} < S(5) < e^{-69/80} < 0.425.
$$

LeanCert's `interval_decide` checks each numerical bound. Lean's `linarith`
handles the change of scale, and `Real.exp_lt_exp` handles monotonicity.

## Check the example

From the repository root with [Elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
lake build Actlib.ExamP.Question062
```

The first build also compiles LeanCert. For a quick recheck after editing, run
`lake env lean Actlib/ExamP/Question062.lean`.

## Add a solution

1. Pick a question from the [SOA sample set](https://www.soa.org/globalassets/assets/Files/Edu/edu-exam-p-sample-quest.pdf).
   Give its number, link to the page and summarize the problem in your own words.
2. Use a file such as `Actlib/ExamP/Question063.lean` and a matching namespace
   `Actlib.ExamP.Question063`. Add its import to `Actlib.lean`.
3. Write down the model and the supplied data as hypotheses. Check that your
   theorem actually asks for the unknown quantity. Prove the formula before
   evaluating it.
4. For a rounded answer, prove bounds that force the rounding. Try `norm_num`
   for rational arithmetic or LeanCert's `interval_decide (trust := kernel)` for
   transcendental bounds.
5. Build your module, check for unfinished proofs, and compare with the
   [SOA solutions](https://www.soa.org/globalassets/assets/Files/Edu/edu-exam-p-sample-sol.pdf).
   To inspect the proof's dependencies, temporarily add
   `#print axioms Actlib.ExamP.Question062.answer` with your own theorem name.

### A prompt to adapt for an AI agent

> Formalize SOA Exam P sample question [number] in actlib using Question062 as
> a model. Explain how each hypothesis corresponds to the question. Prove the
> exact result, then justify any rounding. Use the pinned dependencies, build
> the module, and show me the theorem statement and its axiom report so I can
> review the mathematics before submitting a PR.
