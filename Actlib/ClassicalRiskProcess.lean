import Mathlib

/-!
# The classical risk process (Cramér–Lundberg model)

Equation (1.1) on page 7 of Norkin, *Introduction to Actuarial Mathematics*:
the capital (surplus) `ξ t` of an insurance company at time `t ≥ 0` is

  `ξ t = u + c * t - S t`,   `S t = ∑ k ∈ Finset.range (N t), Y k`,

where `u` is the initial capital, `c` the intensity of premium inflow, `N` a
Poisson process with intensity `α` counting the claim arrivals, and the `Y k`
are i.i.d. claim sizes with common distribution `F` (here the measure `ν`) and
mean `μ`.

The company is ruined if its capital ever becomes negative.  The non-ruin
probability is `φ(u) = P {ξ t ≥ 0 ∀ t ≥ 0}`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace ClassicalRisk

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A Poisson process with intensity `α` on `(Ω, μ)`: `N t` is the number of
arrivals by time `t`.  Sample paths are nondecreasing and right-continuous,
increments over disjoint intervals are independent, and
`N t - N s ~ Po(α * (t - s))` for `s ≤ t`. -/
structure IsPoissonProcess (μ : Measure Ω) (α : ℝ≥0) (N : ℝ≥0 → Ω → ℕ) : Prop where
  measurable : ∀ t, Measurable (N t)
  zero : ∀ ω, N 0 ω = 0
  mono : ∀ ω s t, s ≤ t → N s ω ≤ N t ω
  rightContinuous : ∀ ω t, Tendsto (fun s => N s ω) (𝓝[>] t) (𝓝 (N t ω))
  indep_increments : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), StrictMono t →
    iIndepFun (fun i : Fin n => fun ω => N (t i.succ) ω - N (t i.castSucc) ω) μ
  poisson_increments : ∀ s t : ℝ≥0, s ≤ t →
    μ.map (fun ω => N t ω - N s ω) = poissonMeasure (α * (t - s))

/-- An i.i.d. sequence of claim sizes with common law `ν` (the distribution `F`). -/
structure IsIidSequence (μ : Measure Ω) (ν : Measure ℝ) (Y : ℕ → Ω → ℝ) : Prop where
  measurable : ∀ i, Measurable (Y i)
  law : μ.map (Y 0) = ν
  identDistrib : ∀ i, IdentDistrib (Y i) (Y 0) μ μ
  indep : iIndepFun Y μ

/-- The classical risk process of equation (1.1): a Poisson arrival process `N`
with intensity `α`, an i.i.d. claim sequence `Y` with law `ν`, independent of `N`,
initial capital `u` and premium intensity `c`. -/
structure RiskProcess (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] where
  α : ℝ≥0
  N : ℝ≥0 → Ω → ℕ
  hN : IsPoissonProcess μ α N
  Y : ℕ → Ω → ℝ
  ν : Measure ℝ
  hY : IsIidSequence μ ν Y
  indep_N_Y : ∀ t, IndepFun (N t) (fun ω i => Y i ω) μ
  u : ℝ
  c : ℝ

namespace RiskProcess

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (P : RiskProcess Ω μ)

/-- Aggregate payments by time `t`: `S t = ∑ k ∈ Finset.range (N t), Y k`. -/
def aggregateClaims (t : ℝ≥0) (ω : Ω) : ℝ := ∑ k ∈ Finset.range (P.N t ω), P.Y k ω

/-- The capital of the company at time `t`, equation (1.1): `ξ t = u + c * t - S t`. -/
def surplus (t : ℝ≥0) (ω : Ω) : ℝ := P.u + P.c * (t : ℝ) - P.aggregateClaims t ω

/-- Equation (1.1) itself. -/
lemma surplus_eq (t : ℝ≥0) (ω : Ω) :
    P.surplus t ω = P.u + P.c * (t : ℝ) - ∑ k ∈ Finset.range (P.N t ω), P.Y k ω := rfl

lemma measurable_aggregateClaims (t : ℝ≥0) : Measurable (P.aggregateClaims t) := by
  have h : Measurable (fun p : ℕ × (ℕ → ℝ) => ∑ i ∈ Finset.range p.1, p.2 i) :=
    measurable_from_prod_countable_right (fun n => by
      simp only
      exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  exact h.comp ((P.hN.measurable t).prodMk (measurable_pi_lambda _ fun i => P.hY.measurable i))

lemma measurable_surplus (t : ℝ≥0) : Measurable (P.surplus t) :=
  (measurable_const : Measurable fun _ : Ω => P.u + P.c * (t : ℝ)).sub
    (P.measurable_aggregateClaims t)

lemma aggregateClaims_zero (ω : Ω) : P.aggregateClaims 0 ω = 0 := by
  simp only [aggregateClaims, P.hN.zero ω, Finset.range_zero, Finset.sum_empty]

lemma surplus_zero (ω : Ω) : P.surplus 0 ω = P.u := by
  show P.u + P.c * ((0 : ℝ≥0) : ℝ) - P.aggregateClaims 0 ω = P.u
  rw [P.aggregateClaims_zero ω]
  show P.u + P.c * (0 : ℝ) - 0 = P.u
  ring

/-- Increment of the surplus between two times. -/
lemma surplus_sub (s t : ℝ≥0) (ω : Ω) :
    P.surplus t ω - P.surplus s ω =
      P.c * ((t : ℝ) - (s : ℝ)) - (P.aggregateClaims t ω - P.aggregateClaims s ω) := by
  simp only [surplus]
  ring

/-- If no claim arrives between `s` and `t`, the surplus grows linearly. -/
lemma surplus_sub_of_no_claims {s t : ℝ≥0} {ω : Ω} (h : P.N s ω = P.N t ω) :
    P.surplus t ω - P.surplus s ω = P.c * ((t : ℝ) - (s : ℝ)) := by
  rw [P.surplus_sub s t ω]
  have hagg : P.aggregateClaims s ω = P.aggregateClaims t ω := by
    simp only [aggregateClaims, h]
  rw [hagg, sub_self, sub_zero]

lemma eventually_N_eq_right (ω : Ω) (t : ℝ≥0) :
    ∀ᶠ s in 𝓝[>] t, P.N s ω = P.N t ω := by
  have h := P.hN.rightContinuous ω t
  have hsing : ({P.N t ω} : Set ℕ) ∈ 𝓝 (P.N t ω) := (isOpen_discrete _).mem_nhds (by simp)
  filter_upwards [h hsing] with s hs
  simpa using hs

/-- Sample paths of the surplus are right-continuous. -/
lemma tendsto_surplus_right (ω : Ω) (t : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 => P.surplus s ω) (𝓝[>] t) (𝓝 (P.surplus t ω)) := by
  have heq : (fun s : ℝ≥0 => P.surplus s ω) =ᶠ[𝓝[>] t]
      fun s => P.u + P.c * (s : ℝ) - P.aggregateClaims t ω := by
    filter_upwards [P.eventually_N_eq_right ω t] with s hs
    simp only [surplus, aggregateClaims, hs]
  have hg : Tendsto (fun s : ℝ≥0 => P.u + P.c * (s : ℝ) - P.aggregateClaims t ω)
      (𝓝[>] t) (𝓝 (P.u + P.c * (t : ℝ) - P.aggregateClaims t ω)) :=
    (((continuous_const.add (continuous_const.mul NNReal.continuous_coe)).sub
      continuous_const).tendsto t).mono_left nhdsWithin_le_nhds
  exact hg.congr' heq.symm

/-- The ruin event: the capital ever becomes negative. -/
def ruinEvent : Set Ω := {ω | ∃ t : ℝ≥0, P.surplus t ω < 0}

/-- The non-ruin event: the capital stays nonnegative forever. -/
def nonRuinEvent : Set Ω := {ω | ∀ t : ℝ≥0, 0 ≤ P.surplus t ω}

lemma ruinEvent_eq_iUnion :
    P.ruinEvent = ⋃ q : {q : ℚ // 0 ≤ q}, {ω | P.surplus (Real.toNNReal q.1) ω < 0} := by
  ext ω
  simp only [ruinEvent, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨t, ht⟩
    have hA : ∀ᶠ s in 𝓝[>] t, P.surplus s ω < 0 :=
      (P.tendsto_surplus_right ω t).eventually (isOpen_Iio.mem_nhds ht)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hA
    obtain ⟨ε, hε, hA⟩ := hA
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + ε / 2 by linarith)
    have hq0 : (0 : ℝ) ≤ q := by linarith [t.2]
    have hcoe : (Real.toNNReal q : ℝ) = q := Real.coe_toNNReal q hq0
    have hdist : dist (Real.toNNReal q) t < ε := by
      rw [NNReal.dist_eq, hcoe, abs_of_pos (by linarith : (0 : ℝ) < q - t)]
      linarith
    have hio : Real.toNNReal q ∈ Set.Ioi t := by
      rw [Set.mem_Ioi, ← NNReal.coe_lt_coe, hcoe]
      exact hq1
    have hlt : P.surplus (Real.toNNReal q) ω < 0 := hA hdist hio
    exact ⟨⟨q, by exact_mod_cast hq0⟩, hlt⟩
  · rintro ⟨q, h⟩
    exact ⟨Real.toNNReal q.1, h⟩

lemma measurableSet_ruinEvent : MeasurableSet P.ruinEvent := by
  rw [P.ruinEvent_eq_iUnion]
  exact MeasurableSet.iUnion fun q =>
    measurableSet_lt (P.measurable_surplus (Real.toNNReal q.1)) measurable_const

lemma nonRuinEvent_eq_compl : P.nonRuinEvent = P.ruinEventᶜ := by
  ext ω
  simp [nonRuinEvent, ruinEvent]

/-- The ruin probability `ψ(u) = P {∃ t, ξ t < 0}`. -/
noncomputable def ruinProbability : ℝ≥0∞ := μ P.ruinEvent

/-- The non-ruin probability `φ(u) = P {ξ t ≥ 0 ∀ t ≥ 0}` of page 7. -/
noncomputable def nonRuinProbability : ℝ≥0∞ := μ P.nonRuinEvent

lemma nonRuinProbability_eq_one_sub_ruinProbability :
    P.nonRuinProbability = 1 - P.ruinProbability := by
  rw [nonRuinProbability, ruinProbability, P.nonRuinEvent_eq_compl,
    measure_compl (P.measurableSet_ruinEvent) (measure_ne_top μ _), measure_univ]

lemma ruinProbability_add_nonRuinProbability :
    P.ruinProbability + P.nonRuinProbability = 1 := by
  have hx1 : P.ruinProbability ≤ 1 := by
    rw [ruinProbability]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  rw [P.nonRuinProbability_eq_one_sub_ruinProbability, add_comm]
  exact tsub_add_cancel_of_le hx1

/-- The mean `μ` of the claim-size distribution `F` (the measure `ν`). -/
noncomputable def claimMean : ℝ := ∫ y, y ∂P.ν

lemma integral_Y_eq_claimMean (i : ℕ) : ∫ ω, P.Y i ω ∂μ = P.claimMean := by
  have hmap : μ.map (P.Y i) = P.ν := (P.hY.identDistrib i).map_eq.trans P.hY.law
  rw [claimMean, ← hmap]
  exact (integral_map (P.hY.measurable i).aemeasurable
    measurable_id.aestronglyMeasurable).symm

/-- The quantity `q = α μ / c` appearing in equation (1.2) on page 8. -/
noncomputable def loadFactor : ℝ := (P.α : ℝ) * P.claimMean / P.c

/-- The net profit condition `α μ ≤ c`, i.e. `q ≤ 1`. -/
def NetProfitCondition : Prop := (P.α : ℝ) * P.claimMean ≤ P.c

end RiskProcess

/-- The Poisson weights times `n` sum to `r`. -/
lemma hasSum_poisson_weight_mul_id (r : ℝ≥0) :
    HasSum (fun n : ℕ => (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) * (n : ℝ))
      (r : ℝ) := by
  have h1 := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  rw [mul_one] at h1
  have hshift : HasSum (fun m : ℕ =>
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) * ((m + 1 : ℕ) : ℝ))
      (r : ℝ) := by
    have hfun : (fun m : ℕ =>
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) * ((m + 1 : ℕ) : ℝ))
        = fun m => (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (Nat.factorial m : ℝ)) := by
      funext m
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [hfun]
    exact h1
  have hsum : Summable (fun n : ℕ =>
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) * (n : ℝ)) :=
    (summable_nat_add_iff 1).1 hshift.summable
  have h0 : (Real.exp (-(r : ℝ)) * (r : ℝ) ^ 0 / (Nat.factorial 0 : ℝ)) * ((0 : ℕ) : ℝ) = 0 := by
    simp
  have h := hsum.tsum_eq_zero_add
  rw [h0, zero_add] at h
  have htsum : (∑' n : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) * (n : ℝ))
      = (r : ℝ) := by
    rw [h]
    exact hshift.tsum_eq
  have hfinal := hsum.hasSum
  rw [htsum] at hfinal
  exact hfinal

/-- The mean of the Poisson distribution `Po(r)` is `r`. -/
lemma integral_id_poissonMeasure (r : ℝ≥0) : ∫ n : ℕ, (n : ℝ) ∂poissonMeasure r = (r : ℝ) := by
  rw [integral_poissonMeasure r (fun n : ℕ => (n : ℝ))]
  simp only [smul_eq_mul]
  exact (hasSum_poisson_weight_mul_id r).tsum_eq

end ClassicalRisk
