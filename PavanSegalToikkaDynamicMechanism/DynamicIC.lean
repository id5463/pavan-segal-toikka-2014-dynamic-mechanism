import PavanSegalToikkaDynamicMechanism.ImpulseResponse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Dynamic Incentive Compatibility: Theorems 2 and 3

This module formalizes Theorems 2 and 3 and the Markov one-shot deviation principle from:

  Alessandro Pavan, Ilya Segal, and Juuso Toikka (2014),
  "Dynamic Mechanism Design: A Myersonian Approach", Econometrica 82(2): 601–653.

## Main Results
- `continuation_ic_necessity_integral_monotonicity`,
  `dynamic_ic_necessity_integral_monotonicity`: Theorem 2 (Necessity of Integral Monotonicity).
- `dynamic_ic_average_monotonicity`: Theorem 2 specialization to Average Monotonicity for
  separable linear payoffs `u_t(θ_t, x_t) = θ_t * x_t`.
- `markov_one_shot_deviation_ic`: Markov one-shot deviation sufficiency lemma over finite
  horizon `T` with product shock measures.
- `mimic_ic_of_envelope_and_average_monotonicity`,
  `dynamic_ic_sufficiency_average_monotonicity`: Theorem 3 (Sufficiency of Envelope Formula +
  Average Monotonicity for Dynamic IC).
- `canonicalPeriodTransfer`, `canonicalTransfer`,
  `dynamic_ic_sufficiency_monotone_allocation`: Theorem 3 (Sufficiency of pointwise monotone
  allocations with nonnegative IRFs for global Dynamic IC via explicit recursive transfers).
-/

namespace PavanSegalToikkaDynamicMechanism

open MeasureTheory Set Filter Finset Function
open scoped NNReal Topology

section Theorem2Necessity

variable {T : ℕ} {X E : Type*} [MeasurableSpace E]

/-- **Theorem 2 (Continuation Integral Monotonicity)** (Pavan, Segal & Toikka 2014):
Under continuation mimicking IC and `ContEnvelopeReg`, for any `z, r ∈ [a, b]`,
the integral of the cross-marginal surplus difference between truthful reporting and
constant type-`r` mimicking is nonnegative. -/
theorem continuation_ic_necessity_integral_monotonicity
    {env : DynamicEnv T X E} {mech : DynamicMechanism T X}
    {k : Fin T} {p_cont : (Fin T → ℝ) → ℝ} {μ_k : Measure (Fin T → E)}
    {θ_base : Fin T → ℝ} {a b : ℝ}
    (reg : ContEnvelopeReg env mech k p_cont μ_k θ_base a b)
    (hic : ContMimicIC env mech k p_cont μ_k θ_base a b)
    {z r : ℝ} (hz : z ∈ Icc a b) (hr : r ∈ Icc a b) :
    0 ≤ ∫ s in r..z,
      (contEnvelopeIntegrand env mech k μ_k θ_base s -
        contEnvelopeCrossIntegrand env mech k μ_k θ_base s r) := by
  have h_env_z := continuation_envelope_formula reg hic hz
  have h_env_r := continuation_envelope_formula reg hic hr
  have hint_rz : IntervalIntegrable (contEnvelopeIntegrand env mech k μ_k θ_base) volume r z :=
    h_env_r.1.symm.trans h_env_z.1
  have hV_diff :
      contValue env mech k p_cont μ_k θ_base z - contValue env mech k p_cont μ_k θ_base r =
        ∫ s in r..z, contEnvelopeIntegrand env mech k μ_k θ_base s := by
    rw [h_env_z.2, h_env_r.2]
    have hsub := intervalIntegral.integral_interval_sub_left h_env_z.1 h_env_r.1
    linarith
  have h_cross := reg.contExpectedPayoff_sub_eq_integral hr hr hz
  have h_ic_ineq :
      contExpectedPayoff env mech k p_cont μ_k θ_base z r ≤
        contValue env mech k p_cont μ_k θ_base z := hic z hz r hr
  have h_val_r :
      contExpectedPayoff env mech k p_cont μ_k θ_base r r =
        contValue env mech k p_cont μ_k θ_base r := rfl
  have h_int_sub :
      (∫ s in r..z, contEnvelopeIntegrand env mech k μ_k θ_base s) -
        (∫ s in r..z, contEnvelopeCrossIntegrand env mech k μ_k θ_base s r) =
      ∫ s in r..z,
        (contEnvelopeIntegrand env mech k μ_k θ_base s -
          contEnvelopeCrossIntegrand env mech k μ_k θ_base s r) :=
    (intervalIntegral.integral_sub hint_rz h_cross.1).symm
  rw [← h_int_sub, ← hV_diff, ← h_cross.2, h_val_r]
  linarith

/-- **Theorem 2 (Dynamic IC Necessity: Integral Monotonicity)** at period 0:
any mimicking-IC (and in particular globally dynamically IC) mechanism satisfies Integral
Monotonicity on `[a, b]`. -/
theorem dynamic_ic_necessity_integral_monotonicity
    {env : DynamicEnv T X E} {mech : DynamicMechanism T X}
    {μ : Measure (Fin T → E)} {hT : 0 < T} {a b : ℝ}
    (reg : ContEnvelopeReg env mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b)
    (hic : MimicIC env mech μ hT a b)
    {θ₀ r₀ : ℝ} (hθ₀ : θ₀ ∈ Icc a b) (hr₀ : r₀ ∈ Icc a b) :
    0 ≤ ∫ s in r₀..θ₀,
      (dynamicEnvelopeIntegrand env mech μ hT s -
        contEnvelopeCrossIntegrand env mech ⟨0, hT⟩ μ (fun _ => 0) s r₀) := by
  have hcont_ic : ContMimicIC env mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b := by
    intro z hz r hr
    simpa only [contExpectedPayoff, contValue, mimicExpectedPayoff, mechanismValue,
      typePath, contPayoff_zero_eq_pathPayoff] using hic z hz r hr
  have hres := continuation_ic_necessity_integral_monotonicity reg hcont_ic hθ₀ hr₀
  have hcongr :
      (∫ s in r₀..θ₀,
        (contEnvelopeIntegrand env mech ⟨0, hT⟩ μ (fun _ => 0) s -
          contEnvelopeCrossIntegrand env mech ⟨0, hT⟩ μ (fun _ => 0) s r₀)) =
      ∫ s in r₀..θ₀,
        (dynamicEnvelopeIntegrand env mech μ hT s -
          contEnvelopeCrossIntegrand env mech ⟨0, hT⟩ μ (fun _ => 0) s r₀) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [contEnvelopeIntegrand_zero_eq]
  rwa [← hcongr]

/-- Period-0 Integral Monotonicity directly from `DynamicIC` and `ShockRecoverable`. -/
theorem dynamic_ic_necessity_integral_monotonicity_of_dynamicIC
    {env : DynamicEnv T X E} {mech : DynamicMechanism T X}
    {μ : Measure (Fin T → E)} {hT : 0 < T} {a b : ℝ}
    (reg : ContEnvelopeReg env mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b)
    (hrec : ShockRecoverable env.φ hT a b)
    (hic : DynamicIC env mech μ hT a b)
    {θ₀ r₀ : ℝ} (hθ₀ : θ₀ ∈ Icc a b) (hr₀ : r₀ ∈ Icc a b) :
    0 ≤ ∫ s in r₀..θ₀,
      (dynamicEnvelopeIntegrand env mech μ hT s -
        contEnvelopeCrossIntegrand env mech ⟨0, hT⟩ μ (fun _ => 0) s r₀) := by
  have hint_pair : ∀ θ₁ ∈ Icc a b, ∀ r₁ ∈ Icc a b,
      Integrable (fun ε => pathPayoff env mech (typePath env.φ hT θ₁ ε)
        (typePath env.φ hT r₁ ε)) μ := by
    intro θ₁ hθ₁ r₁ hr₁
    simpa only [typePath, contPayoff_zero_eq_pathPayoff] using reg.hF_int r₁ hr₁ θ₁ hθ₁
  exact dynamic_ic_necessity_integral_monotonicity reg
    (dynamicIC_implies_mimicIC env mech μ hT a b hrec hint_pair hic) hθ₀ hr₀

/-- Separable linear payoff environment `u_t(θ_t, x_t) = θ_t * x_t` (with `∂_{θ_t} u_t = x_t`). -/
def linearEnv (T : ℕ) {E : Type*} (δ : ℝ)
    (φ : Fin T → (Fin T → ℝ) → E → ℝ) : DynamicEnv T ℝ E where
  δ := δ
  φ := φ
  u := fun _ θt xt => θt * xt
  uθ := fun _ _ xt => xt

/-- **Theorem 2 (Average Monotonicity)** (Pavan, Segal & Toikka 2014):
Specialization of Integral Monotonicity to separable linear payoffs `u_t(θ_t, x_t) = θ_t * x_t`
at any period `k`. -/
theorem dynamic_ic_average_monotonicity
    {δ : ℝ} {φ : Fin T → (Fin T → ℝ) → E → ℝ} {mech : DynamicMechanism T ℝ}
    {k : Fin T} {p_cont : (Fin T → ℝ) → ℝ} {μ_k : Measure (Fin T → E)}
    {θ_base : Fin T → ℝ} {a b : ℝ}
    (reg : ContEnvelopeReg (linearEnv T δ φ) mech k p_cont μ_k θ_base a b)
    (hic : ContMimicIC (linearEnv T δ φ) mech k p_cont μ_k θ_base a b)
    (hint_cross : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b,
      Integrable (fun ε => ∑ t ∈ Finset.Ici k,
        δ ^ (t.val - k.val) *
          mech.alloc t (contTypePath φ k θ_base r ε) *
          pathIRF φ (contTypePath φ k θ_base s ε) ε k t) μ_k)
    {z r : ℝ} (hz : z ∈ Icc a b) (hr : r ∈ Icc a b) :
    0 ≤ ∫ s in r..z, ∫ ε,
      ∑ t ∈ Finset.Ici k,
        δ ^ (t.val - k.val) *
          (mech.alloc t (contTypePath φ k θ_base s ε) -
            mech.alloc t (contTypePath φ k θ_base r ε)) *
          pathIRF φ (contTypePath φ k θ_base s ε) ε k t ∂μ_k := by
  have hnec := continuation_ic_necessity_integral_monotonicity reg hic hz hr
  have hcongr :
      (∫ s in r..z,
        (contEnvelopeIntegrand (linearEnv T δ φ) mech k μ_k θ_base s -
          contEnvelopeCrossIntegrand (linearEnv T δ φ) mech k μ_k θ_base s r)) =
      ∫ s in r..z, ∫ ε,
        ∑ t ∈ Finset.Ici k,
          δ ^ (t.val - k.val) *
            (mech.alloc t (contTypePath φ k θ_base s ε) -
              mech.alloc t (contTypePath φ k θ_base r ε)) *
            pathIRF φ (contTypePath φ k θ_base s ε) ε k t ∂μ_k := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs_icc : s ∈ Icc a b := uIcc_subset_Icc hr hz hs
    simp only [contEnvelopeIntegrand, contEnvelopeCrossIntegrand, linearEnv]
    rw [← integral_sub (hint_cross s hs_icc s hs_icc) (hint_cross s hs_icc r hr)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ε => ?_)
    dsimp only
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  rwa [← hcongr]

end Theorem2Necessity

section MarkovOneShotDeviation

variable {T : ℕ} {X E : Type*} [MeasurableSpace E]

/-- Splice past shocks `(ε_past j)` for `j ≤ k` with future shocks `(ε_fut j)` for `j > k`. -/
def spliceShock (k : Fin T) (ε_past ε_fut : Fin T → E) : Fin T → E :=
  fun j => if j ≤ k then ε_past j else ε_fut j

lemma measurable_spliceShock (k : Fin T) :
    Measurable (fun p : (Fin T → E) × (Fin T → E) => spliceShock k p.1 p.2) := by
  refine measurable_pi_iff.mpr fun j => ?_
  by_cases hjk : j ≤ k
  · simp only [spliceShock, hjk, ↓reduceIte]
    exact (measurable_pi_apply j).comp measurable_fst
  · simp only [spliceShock, hjk, ↓reduceIte]
    exact (measurable_pi_apply j).comp measurable_snd

/-- Splicing two independent copies of `Measure.pi ν` at time `k` preserves `Measure.pi ν`. -/
lemma measurePreserving_spliceShock (ν : Fin T → Measure E)
    [∀ t, IsProbabilityMeasure (ν t)] (k : Fin T) :
    MeasurePreserving (fun p : (Fin T → E) × (Fin T → E) => spliceShock k p.1 p.2)
      ((Measure.pi ν).prod (Measure.pi ν)) (Measure.pi ν) := by
  refine ⟨measurable_spliceShock k, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (measurable_spliceShock k) (MeasurableSet.univ_pi hs)]
  have hpre :
      (fun p : (Fin T → E) × (Fin T → E) => spliceShock k p.1 p.2) ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi fun j => if j ≤ k then s j else Set.univ) ×ˢ
          (Set.univ.pi fun j => if j ≤ k then Set.univ else s j) := by
    ext ⟨ε₁, ε₂⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, spliceShock]
    constructor
    · intro h
      refine ⟨fun j => ?_, fun j => ?_⟩
      · by_cases hj : j ≤ k
        · simpa [hj] using h j
        · simp [hj]
      · by_cases hj : j ≤ k
        · simp [hj]
        · simpa [hj] using h j
    · rintro ⟨h₁, h₂⟩ j
      by_cases hj : j ≤ k
      · simpa [hj] using h₁ j
      · simpa [hj] using h₂ j
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hjk : j ≤ k
  · simp [hjk, measure_univ]
  · simp [hjk, measure_univ]

lemma integrable_spliceShock {ν : Fin T → Measure E} [∀ t, IsProbabilityMeasure (ν t)]
    (k : Fin T) {f : (Fin T → E) → ℝ} (hf : Integrable f (Measure.pi ν)) :
    Integrable (fun p : (Fin T → E) × (Fin T → E) => f (spliceShock k p.1 p.2))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  have hmp := measurePreserving_spliceShock ν k
  have hf' : Integrable f (Measure.map (fun p : (Fin T → E) × (Fin T → E) => spliceShock k p.1 p.2)
      ((Measure.pi ν).prod (Measure.pi ν))) := by
    rwa [hmp.map_eq]
  exact hf'.comp_measurable hmp.measurable

lemma integral_spliceShock {ν : Fin T → Measure E} [∀ t, IsProbabilityMeasure (ν t)]
    (k : Fin T) {f : (Fin T → E) → ℝ} (hf : Integrable f (Measure.pi ν)) :
    ∫ ε, f ε ∂(Measure.pi ν) =
      ∫ ε_past, ∫ ε_fut, f (spliceShock k ε_past ε_fut) ∂(Measure.pi ν) ∂(Measure.pi ν) := by
  have hmp := measurePreserving_spliceShock ν k
  have hf' : Integrable f (Measure.map (fun p : (Fin T → E) × (Fin T → E) => spliceShock k p.1 p.2)
      ((Measure.pi ν).prod (Measure.pi ν))) := by
    rwa [hmp.map_eq]
  have hm : ∫ ε, f ε ∂(Measure.pi ν) =
      ∫ p, f (spliceShock k p.1 p.2) ∂((Measure.pi ν).prod (Measure.pi ν)) := by
    calc ∫ ε, f ε ∂(Measure.pi ν)
        = ∫ ε, f ε ∂(Measure.map (fun p : (Fin T → E) × (Fin T → E) => spliceShock k p.1 p.2)
            ((Measure.pi ν).prod (Measure.pi ν))) := by rw [hmp.map_eq]
      _ = ∫ p, f (spliceShock k p.1 p.2) ∂((Measure.pi ν).prod (Measure.pi ν)) :=
            integral_map hmp.measurable.aemeasurable hf'.aestronglyMeasurable
  rw [hm, integral_prod _ (integrable_spliceShock k hf)]

/-- Replace strategy `σ` by truthful reporting from step `n` onward (`t.val ≥ n`). -/
def spliceTruthful (σ : Fin T → (Fin T → ℝ) → ℝ) (n : ℕ) : Fin T → (Fin T → ℝ) → ℝ :=
  fun t θ => if t.val < n then σ t θ else θ t

lemma causalStrategy_spliceTruthful {σ : Fin T → (Fin T → ℝ) → ℝ}
    (hσ : CausalStrategy σ) (n : ℕ) :
    CausalStrategy (spliceTruthful σ n) := by
  intro t θ θ' hagree
  dsimp only [spliceTruthful]
  split_ifs
  · exact hσ t θ θ' hagree
  · exact hagree t le_rfl

/-- One-shot report path from period `k`: past reports `r_base` (`< k`), period-`k` report `r_k`,
and truthful future types `θ_true` (`> k`). -/
def oneShotReport (k : Fin T) (r_base : Fin T → ℝ) (r_k : ℝ) (θ_true : Fin T → ℝ) :
    Fin T → ℝ :=
  fun t => if t < k then r_base t else if t = k then r_k else θ_true t

lemma oneShotReport_of_lt (k : Fin T) (r_base : Fin T → ℝ) (r_k : ℝ) (θ_true : Fin T → ℝ)
    {t : Fin T} (ht : t < k) :
    oneShotReport k r_base r_k θ_true t = r_base t := by
  simp [oneShotReport, ht]

lemma oneShotReport_self (k : Fin T) (r_base : Fin T → ℝ) (r_k : ℝ) (θ_true : Fin T → ℝ) :
    oneShotReport k r_base r_k θ_true k = r_k := by
  simp [oneShotReport]

lemma oneShotReport_of_gt (k : Fin T) (r_base : Fin T → ℝ) (r_k : ℝ) (θ_true : Fin T → ℝ)
    {t : Fin T} (ht : k < t) :
    oneShotReport k r_base r_k θ_true t = θ_true t := by
  simp [oneShotReport, not_lt_of_gt ht, ht.ne']

/-- One-shot continuation payoff from period `k` onward (discounted from `k`), given period
transfers `p_period`. -/
def oneShotContPayoff (env : DynamicEnv T X E) (alloc : Fin T → (Fin T → ℝ) → X)
    (p_period : Fin T → (Fin T → ℝ) → ℝ)
    (k : Fin T) (r_base : Fin T → ℝ) (θ_k r_k : ℝ) (ε_fut : Fin T → E) : ℝ :=
  let θ_true := contTypePath env.φ k (fun _ => 0) θ_k ε_fut
  let r_path := oneShotReport k r_base r_k θ_true
  ∑ t ∈ Finset.Ici k,
    env.δ ^ (t.val - k.val) * (env.u t (θ_true t) (alloc t r_path) - p_period t r_path)

/-- **One-Shot Deviation IC** property at every period `k`, past report history `r_base`,
and period-`k` type `θ_k`. -/
def OneShotDeviationIC (env : DynamicEnv T X E) (alloc : Fin T → (Fin T → ℝ) → X)
    (p_period : Fin T → (Fin T → ℝ) → ℝ) (ν : Fin T → Measure E) : Prop :=
  ∀ (k : Fin T) (r_base : Fin T → ℝ) (θ_k r_k : ℝ),
    ∫ ε_fut, oneShotContPayoff env alloc p_period k r_base θ_k r_k ε_fut ∂(Measure.pi ν) ≤
      ∫ ε_fut, oneShotContPayoff env alloc p_period k r_base θ_k θ_k ε_fut ∂(Measure.pi ν)

omit [MeasurableSpace E] in
lemma typePath_spliceShock_prefix {φ : Fin T → (Fin T → ℝ) → E → ℝ} (hφ : Causal φ)
    (hT : 0 < T) (θ₀ : ℝ) (k : Fin T) (ε_past ε_fut : Fin T → E) :
    ∀ t : Fin T, t ≤ k →
      typePath φ hT θ₀ (spliceShock k ε_past ε_fut) t = typePath φ hT θ₀ ε_past t := by
  intro t
  induction htv : t.val using Nat.strong_induction_on generalizing t with
  | h n ih =>
    subst htv
    intro htk
    rcases Nat.eq_zero_or_pos t.val with hzero | hpos
    · have h0 : t = ⟨0, hT⟩ := Fin.ext hzero
      rw [h0, typePath_zero, typePath_zero]
    · have ht_pos : 0 < t.val := hpos
      rw [typePath_of_pos hφ hT θ₀ _ ht_pos, typePath_of_pos hφ hT θ₀ _ ht_pos]
      have hε : spliceShock k ε_past ε_fut t = ε_past t := by
        simp [spliceShock, htk]
      rw [hε]
      exact hφ t _ _ (ε_past t) fun j hj => ih j.val hj j rfl (le_trans hj.le htk)

omit [MeasurableSpace E] in
lemma typePath_spliceShock_suffix_markov {φ : Fin T → (Fin T → ℝ) → E → ℝ}
    (hM : MarkovTransition φ) (hT : 0 < T) (θ₀ : ℝ) (k : Fin T) (ε_past ε_fut : Fin T → E) :
    let θ_k := typePath φ hT θ₀ ε_past k
    ∀ t : Fin T, k ≤ t →
      typePath φ hT θ₀ (spliceShock k ε_past ε_fut) t =
        contTypePath φ k (fun _ => 0) θ_k ε_fut t := by
  intro θ_k t
  induction htv : t.val using Nat.strong_induction_on generalizing t with
  | h n ih =>
    subst htv
    intro hkt
    rcases eq_or_lt_of_le hkt with rfl | hlt
    · rw [contTypePath_self]
      exact typePath_spliceShock_prefix hM.causal hT θ₀ k ε_past ε_fut k le_rfl
    · have ht_pos : 0 < t.val := Nat.zero_lt_of_lt hlt
      rw [typePath_of_pos hM.causal hT θ₀ _ ht_pos,
          contTypePath_of_gt hM.causal k (fun _ => 0) θ_k ε_fut hlt]
      have hε : spliceShock k ε_past ε_fut t = ε_fut t := by
        simp [spliceShock, not_le_of_gt hlt]
      rw [hε]
      refine hM t _ _ (ε_fut t) fun _ => ?_
      let prev : Fin T := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
      have hlt_prev : prev < t := Nat.sub_lt ht_pos Nat.one_pos
      have hk_prev : k ≤ prev := Nat.le_sub_one_of_lt hlt
      exact ih prev.val hlt_prev prev rfl hk_prev

/-- **Markov One-Shot Deviation Sufficiency Lemma**:
In a Markov dynamic environment with independent period shocks `Measure.pi ν`, causal
allocations and period transfers, and `0 ≤ δ`, if no one-shot deviation improves expected
continuation payoff at any history `(k, r_base, θ_k)`, then no multi-period causal reporting
strategy `σ` improves upon truthful reporting (`DynamicIC`). -/
theorem markov_one_shot_deviation_ic
    {env : DynamicEnv T X E} {mech : DynamicMechanism T X}
    {p_period : Fin T → (Fin T → ℝ) → ℝ} {ν : Fin T → Measure E}
    [∀ t, IsProbabilityMeasure (ν t)]
    (hT : 0 < T) (hM : MarkovTransition env.φ) (hδ : 0 ≤ env.δ)
    (halloc_causal : CausalAlloc mech.alloc) (hp_causal : CausalAlloc p_period)
    (hp_sum : ∀ r : Fin T → ℝ, mech.transfer r = ∑ t : Fin T, env.δ ^ (t : ℕ) * p_period t r)
    (a b : ℝ)
    (hos : OneShotDeviationIC env mech.alloc p_period ν)
    (hint_splice : ∀ θ₀ ∈ Icc a b, ∀ σ : Fin T → (Fin T → ℝ) → ℝ, CausalStrategy σ →
      Integrable (fun ε => pathPayoff env mech (typePath env.φ hT θ₀ ε)
        (fun t => σ t (typePath env.φ hT θ₀ ε))) (Measure.pi ν) →
      ∀ n ≤ T, Integrable (fun ε => pathPayoff env mech (typePath env.φ hT θ₀ ε)
        (fun t => spliceTruthful σ n t (typePath env.φ hT θ₀ ε))) (Measure.pi ν))
    (hint_oneShot : ∀ (k : Fin T) (r_base : Fin T → ℝ) (θ_k r_k : ℝ),
      Integrable (fun ε_fut => oneShotContPayoff env mech.alloc p_period k r_base θ_k r_k ε_fut)
        (Measure.pi ν)) :
    DynamicIC env mech (Measure.pi ν) hT a b := by
  intro θ₀ hθ₀ σ hσ_causal hσ_int
  let μ := Measure.pi ν
  let R : ℕ → (Fin T → E) → ℝ := fun n ε =>
    pathPayoff env mech (typePath env.φ hT θ₀ ε)
      (fun t => spliceTruthful σ n t (typePath env.φ hT θ₀ ε))
  have hR_int : ∀ n ≤ T, Integrable (R n) μ := hint_splice θ₀ hθ₀ σ hσ_causal hσ_int
  have hstep : ∀ n : ℕ, ∀ hn : n < T, ∫ ε, R (n + 1) ε ∂μ ≤ ∫ ε, R n ε ∂μ := by
    intro n hn
    let k : Fin T := ⟨n, hn⟩
    have hint1 : Integrable (fun p : (Fin T → E) × (Fin T → E) =>
        R (n + 1) (spliceShock k p.1 p.2)) (μ.prod μ) :=
      integrable_spliceShock k (hR_int (n + 1) hn)
    have hint0 : Integrable (fun p : (Fin T → E) × (Fin T → E) =>
        R n (spliceShock k p.1 p.2)) (μ.prod μ) :=
      integrable_spliceShock k (hR_int n hn.le)
    have h_eq1 : ∫ ε, R (n + 1) ε ∂μ =
        ∫ ε_past, (∫ ε_fut, R (n + 1) (spliceShock k ε_past ε_fut) ∂μ) ∂μ :=
      integral_spliceShock k (hR_int (n + 1) hn)
    have h_eq0 : ∫ ε, R n ε ∂μ =
        ∫ ε_past, (∫ ε_fut, R n (spliceShock k ε_past ε_fut) ∂μ) ∂μ :=
      integral_spliceShock k (hR_int n hn.le)
    rw [h_eq1, h_eq0]
    have h_ae_le : ∀ᵐ ε_past ∂μ,
        ∫ ε_fut, R (n + 1) (spliceShock k ε_past ε_fut) ∂μ ≤
          ∫ ε_fut, R n (spliceShock k ε_past ε_fut) ∂μ := by
      filter_upwards [hint0.prod_right_ae, hint1.prod_right_ae] with ε_past h_int0 h_int1
      let θ_past := typePath env.φ hT θ₀ ε_past
      let r_base : Fin T → ℝ := fun t => σ t θ_past
      let θ_k := θ_past k
      let r_k := σ k θ_past
      have h_diff_eq : ∀ ε_fut : Fin T → E,
          R n (spliceShock k ε_past ε_fut) - R (n + 1) (spliceShock k ε_past ε_fut) =
            env.δ ^ (k : ℕ) *
              (oneShotContPayoff env mech.alloc p_period k r_base θ_k θ_k ε_fut -
               oneShotContPayoff env mech.alloc p_period k r_base θ_k r_k ε_fut) := by
        intro ε_fut
        let ε' := spliceShock k ε_past ε_fut
        let θ' := typePath env.φ hT θ₀ ε'
        let θ_true := contTypePath env.φ k (fun _ => 0) θ_k ε_fut
        let r_n := fun t => spliceTruthful σ n t θ'
        let r_n1 := fun t => spliceTruthful σ (n + 1) t θ'
        have hθ_agree_le : ∀ j ≤ k, θ' j = θ_past j :=
          fun j hj => typePath_spliceShock_prefix hM.causal hT θ₀ k ε_past ε_fut j hj
        have hθ_agree_ge : ∀ j : Fin T, k ≤ j → θ' j = θ_true j :=
          fun j hj => typePath_spliceShock_suffix_markov hM hT θ₀ k ε_past ε_fut j hj
        have h_rn_eq : ∀ t : Fin T,
            r_n t = oneShotReport k r_base θ_k θ_true t := by
          intro t
          dsimp [r_n, spliceTruthful, oneShotReport]
          rcases lt_trichotomy t k with htk | htk_eq | hkt
          · have htn : t.val < n := htk
            simp only [htn, ↓reduceIte, htk]
            exact hσ_causal t θ' θ_past fun j hj => hθ_agree_le j (le_trans hj htk.le)
          · rw [htk_eq]
            have htn : ¬ k.val < n := Nat.not_lt_of_le le_rfl
            simp only [htn, ↓reduceIte, lt_irrefl]
            exact hθ_agree_le k le_rfl
          · have htn : ¬ t.val < n := Nat.not_lt_of_le (le_of_lt hkt)
            simp only [htn, ↓reduceIte, not_lt_of_gt hkt, hkt.ne']
            exact hθ_agree_ge t (le_of_lt hkt)
        have h_rn1_eq : ∀ t : Fin T,
            r_n1 t = oneShotReport k r_base r_k θ_true t := by
          intro t
          dsimp [r_n1, spliceTruthful, oneShotReport]
          rcases lt_trichotomy t k with htk | htk_eq | hkt
          · have htn : t.val < n + 1 := Nat.lt_succ_of_lt htk
            simp only [htn, ↓reduceIte, htk]
            exact hσ_causal t θ' θ_past fun j hj => hθ_agree_le j (le_trans hj htk.le)
          · rw [htk_eq]
            have htn : k.val < n + 1 := Nat.lt_succ_self _
            simp only [htn, ↓reduceIte, lt_irrefl]
            exact hσ_causal k θ' θ_past fun j hj => hθ_agree_le j hj
          · have htn : ¬ t.val < n + 1 := Nat.not_lt_of_le (Nat.succ_le_of_lt hkt)
            simp only [htn, ↓reduceIte, not_lt_of_gt hkt, hkt.ne']
            exact hθ_agree_ge t (le_of_lt hkt)
        have hR_rewrite : ∀ r : Fin T → ℝ,
            pathPayoff env mech θ' r =
              ∑ t : Fin T, env.δ ^ (t : ℕ) * (env.u t (θ' t) (mech.alloc t r) - p_period t r) := by
          intro r
          simp only [pathPayoff, hp_sum r, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
        dsimp only [R]
        rw [hR_rewrite r_n, hR_rewrite r_n1, ← Finset.sum_sub_distrib]
        have hsplit : (Finset.univ : Finset (Fin T)) = Finset.Iio k ∪ Finset.Ici k := by
          ext t; simp [Finset.mem_Iio, Finset.mem_Ici, lt_or_ge]
        have hdisj : Disjoint (Finset.Iio k) (Finset.Ici k) := by
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          simp only [Finset.mem_Iio, Finset.mem_Ici] at ht1 ht2
          exact (not_le_of_gt ht1) ht2
        rw [hsplit, Finset.sum_union hdisj]
        have hlt_zero : ∑ t ∈ Finset.Iio k,
            (env.δ ^ (t : ℕ) * (env.u t (θ' t) (mech.alloc t r_n) - p_period t r_n) -
             env.δ ^ (t : ℕ) * (env.u t (θ' t) (mech.alloc t r_n1) - p_period t r_n1)) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          rw [Finset.mem_Iio] at ht
          have hagree_t : ∀ j ≤ t, r_n j = r_n1 j := by
            intro j hj
            rw [h_rn_eq j, h_rn1_eq j]
            have hjk : j < k := lt_of_le_of_lt hj ht
            simp [oneShotReport, hjk]
          rw [halloc_causal t r_n r_n1 hagree_t, hp_causal t r_n r_n1 hagree_t, sub_self]
        rw [hlt_zero, zero_add]
        simp only [oneShotContPayoff]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mem_Ici] at ht
        have hθt : θ' t = θ_true t := hθ_agree_ge t ht
        have hrn_eq' : r_n = oneShotReport k r_base θ_k θ_true := funext h_rn_eq
        have hrn1_eq' : r_n1 = oneShotReport k r_base r_k θ_true := funext h_rn1_eq
        have hpow : env.δ ^ (t : ℕ) = env.δ ^ (k : ℕ) * env.δ ^ (t.val - k.val) := by
          rw [← pow_add, Nat.add_sub_of_le ht]
        rw [hθt, hrn_eq', hrn1_eq', hpow]
        ring
      have h_sub_eq :
          (∫ ε_fut, R n (spliceShock k ε_past ε_fut) ∂μ) -
            (∫ ε_fut, R (n + 1) (spliceShock k ε_past ε_fut) ∂μ) =
          env.δ ^ (k : ℕ) *
            ((∫ ε_fut, oneShotContPayoff env mech.alloc p_period k r_base θ_k θ_k ε_fut ∂μ) -
             (∫ ε_fut, oneShotContPayoff env mech.alloc p_period k r_base θ_k r_k ε_fut ∂μ)) := by
        rw [← integral_sub h_int0 h_int1]
        rw [← integral_sub (hint_oneShot k r_base θ_k θ_k) (hint_oneShot k r_base θ_k r_k)]
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall h_diff_eq)
      have hos_kr := hos k r_base θ_k r_k
      have hδ_pow : 0 ≤ env.δ ^ (k : ℕ) := pow_nonneg hδ _
      have hprod_nonneg : 0 ≤
          env.δ ^ (k : ℕ) *
            ((∫ ε_fut, oneShotContPayoff env mech.alloc p_period k r_base θ_k θ_k ε_fut ∂μ) -
             (∫ ε_fut, oneShotContPayoff env mech.alloc p_period k r_base θ_k r_k ε_fut ∂μ)) :=
        mul_nonneg hδ_pow (sub_nonneg.mpr hos_kr)
      linarith
    exact integral_mono_ae hint1.integral_prod_left hint0.integral_prod_left h_ae_le
  have hchain : ∀ n : ℕ, n ≤ T → ∫ ε, R n ε ∂μ ≤ ∫ ε, R 0 ε ∂μ := by
    intro n hn
    induction n with
    | zero => exact le_rfl
    | succ m ih =>
      exact le_trans (hstep m (Nat.lt_of_succ_le hn)) (ih (Nat.le_of_succ_le hn))
  have hT_le := hchain T le_rfl
  have hR_T : (fun ε => R T ε) =
      fun ε => pathPayoff env mech (typePath env.φ hT θ₀ ε)
        (fun t => σ t (typePath env.φ hT θ₀ ε)) := by
    ext ε
    dsimp [R, spliceTruthful]
    have htrue : ∀ t : Fin T, t.val < T := fun t => t.isLt
    simp [htrue]
  have hR_0 : (fun ε => R 0 ε) =
      fun ε => pathPayoff env mech (typePath env.φ hT θ₀ ε) (typePath env.φ hT θ₀ ε) := by
    ext ε
    dsimp [R, spliceTruthful]
  change ∫ ε, R T ε ∂μ ≤ ∫ ε, R 0 ε ∂μ at hT_le
  simpa only [hR_T, hR_0] using hT_le

end MarkovOneShotDeviation

section Theorem3Sufficiency

variable {T : ℕ} {E : Type*} [MeasurableSpace E]

/-- **Theorem 3 (Mimicking Sufficiency of Envelope + Average Monotonicity)**:
In a separable linear payoff environment `u_t(θ_t, x_t) = θ_t * x_t`, if a mechanism
satisfies the envelope formula and Average Monotonicity on `[a, b]`, then `MimicIC` holds. -/
theorem mimic_ic_of_envelope_and_average_monotonicity
    {δ : ℝ} {φ : Fin T → (Fin T → ℝ) → E → ℝ} {mech : DynamicMechanism T ℝ}
    {μ : Measure (Fin T → E)} {hT : 0 < T} {a b : ℝ}
    (reg : ContEnvelopeReg (linearEnv T δ φ) mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b)
    (henv : ∀ θ₀ ∈ Icc a b,
      IntervalIntegrable (dynamicEnvelopeIntegrand (linearEnv T δ φ) mech μ hT) volume a θ₀ ∧
      mechanismValue (linearEnv T δ φ) mech μ hT θ₀ =
        mechanismValue (linearEnv T δ φ) mech μ hT a +
          ∫ s in a..θ₀, dynamicEnvelopeIntegrand (linearEnv T δ φ) mech μ hT s)
    (havg : ∀ θ₀ ∈ Icc a b, ∀ r₀ ∈ Icc a b,
      0 ≤ ∫ s in r₀..θ₀,
        (dynamicEnvelopeIntegrand (linearEnv T δ φ) mech μ hT s -
          contEnvelopeCrossIntegrand (linearEnv T δ φ) mech ⟨0, hT⟩ μ (fun _ => 0) s r₀)) :
    MimicIC (linearEnv T δ φ) mech μ hT a b := by
  intro θ₀ hθ₀ r₀ hr₀
  have hV_θ := henv θ₀ hθ₀
  have hV_r := henv r₀ hr₀
  have hint_rz : IntervalIntegrable (dynamicEnvelopeIntegrand (linearEnv T δ φ) mech μ hT)
      volume r₀ θ₀ := hV_r.1.symm.trans hV_θ.1
  have hV_diff :
      mechanismValue (linearEnv T δ φ) mech μ hT θ₀ -
        mechanismValue (linearEnv T δ φ) mech μ hT r₀ =
        ∫ s in r₀..θ₀, dynamicEnvelopeIntegrand (linearEnv T δ φ) mech μ hT s := by
    rw [hV_θ.2, hV_r.2]
    have hsub := intervalIntegral.integral_interval_sub_left hV_θ.1 hV_r.1
    linarith
  have hcross := reg.contExpectedPayoff_sub_eq_integral hr₀ hr₀ hθ₀
  have heq_r : contExpectedPayoff (linearEnv T δ φ) mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) r₀ r₀ =
      mechanismValue (linearEnv T δ φ) mech μ hT r₀ := by
    rw [← contValue_zero_eq]; rfl
  have heq_θ : contExpectedPayoff (linearEnv T δ φ) mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) θ₀ r₀ =
      mimicExpectedPayoff (linearEnv T δ φ) mech μ hT θ₀ r₀ := by
    simp only [contExpectedPayoff, mimicExpectedPayoff, typePath]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ε => ?_)
    exact contPayoff_zero_eq_pathPayoff _ _ hT _ _
  have hsub_int :
      (∫ s in r₀..θ₀, dynamicEnvelopeIntegrand (linearEnv T δ φ) mech μ hT s) -
        (∫ s in r₀..θ₀,
          contEnvelopeCrossIntegrand (linearEnv T δ φ) mech ⟨0, hT⟩ μ (fun _ => 0) s r₀) =
      ∫ s in r₀..θ₀,
        (dynamicEnvelopeIntegrand (linearEnv T δ φ) mech μ hT s -
          contEnvelopeCrossIntegrand (linearEnv T δ φ) mech ⟨0, hT⟩ μ (fun _ => 0) s r₀) :=
    (intervalIntegral.integral_sub hint_rz hcross.1).symm
  have havg_θr := havg θ₀ hθ₀ r₀ hr₀
  rw [← hsub_int, ← hV_diff, ← hcross.2, heq_r, heq_θ] at havg_θr
  linarith

/-- Expected one-shot continuation IRF-weighted allocation slope `E[ ∑_{t ≥ k} δ^{t-k} x_t * I_k^t ]`
evaluated at true type `s` and period-`k` report `r_k` following past reports `r_base`. -/
noncomputable def oneShotSlope (δ : ℝ) (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (ν : Fin T → Measure E) (alloc : Fin T → (Fin T → ℝ) → ℝ)
    (k : Fin T) (r_base : Fin T → ℝ) (s r_k : ℝ) : ℝ :=
  ∫ ε_fut, ∑ t ∈ Finset.Ici k,
    δ ^ (t.val - k.val) *
      alloc t (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) s ε_fut)) *
      pathIRF φ (contTypePath φ k (fun _ => 0) s ε_fut) ε_fut k t ∂(Measure.pi ν)

/-- **Theorem 3 (Sufficiency of Envelope Formula + Average Monotonicity)** for global
Dynamic IC in Markov linear environments. -/
theorem dynamic_ic_sufficiency_average_monotonicity
    {δ : ℝ} {φ : Fin T → (Fin T → ℝ) → E → ℝ} {mech : DynamicMechanism T ℝ}
    {p_period : Fin T → (Fin T → ℝ) → ℝ} {ν : Fin T → Measure E}
    [∀ t, IsProbabilityMeasure (ν t)]
    (hT : 0 < T) (hM : MarkovTransition φ) (hδ : 0 ≤ δ)
    (halloc_causal : CausalAlloc mech.alloc) (hp_causal : CausalAlloc p_period)
    (hp_sum : ∀ r : Fin T → ℝ, mech.transfer r = ∑ t : Fin T, δ ^ (t : ℕ) * p_period t r)
    (a b : ℝ)
    (henv_oneShot : ∀ (k : Fin T) (r_base : Fin T → ℝ) (θ_k r_k : ℝ),
      IntervalIntegrable (fun s => oneShotSlope δ φ ν mech.alloc k r_base s s) volume r_k θ_k ∧
      IntervalIntegrable (fun s => oneShotSlope δ φ ν mech.alloc k r_base s r_k) volume r_k θ_k ∧
      (∫ ε_fut, oneShotContPayoff (linearEnv T δ φ) mech.alloc p_period k r_base θ_k θ_k ε_fut
          ∂(Measure.pi ν) -
        ∫ ε_fut, oneShotContPayoff (linearEnv T δ φ) mech.alloc p_period k r_base r_k r_k ε_fut
          ∂(Measure.pi ν) =
        ∫ s in r_k..θ_k, oneShotSlope δ φ ν mech.alloc k r_base s s) ∧
      (∫ ε_fut, oneShotContPayoff (linearEnv T δ φ) mech.alloc p_period k r_base θ_k r_k ε_fut
          ∂(Measure.pi ν) -
        ∫ ε_fut, oneShotContPayoff (linearEnv T δ φ) mech.alloc p_period k r_base r_k r_k ε_fut
          ∂(Measure.pi ν) =
        ∫ s in r_k..θ_k, oneShotSlope δ φ ν mech.alloc k r_base s r_k))
    (havg_oneShot : ∀ (k : Fin T) (r_base : Fin T → ℝ) (θ_k r_k : ℝ),
      0 ≤ ∫ s in r_k..θ_k,
        (oneShotSlope δ φ ν mech.alloc k r_base s s -
          oneShotSlope δ φ ν mech.alloc k r_base s r_k))
    (hint_splice : ∀ θ₀ ∈ Icc a b, ∀ σ : Fin T → (Fin T → ℝ) → ℝ, CausalStrategy σ →
      Integrable (fun ε => pathPayoff (linearEnv T δ φ) mech (typePath φ hT θ₀ ε)
        (fun t => σ t (typePath φ hT θ₀ ε))) (Measure.pi ν) →
      ∀ n ≤ T, Integrable (fun ε => pathPayoff (linearEnv T δ φ) mech (typePath φ hT θ₀ ε)
        (fun t => spliceTruthful σ n t (typePath φ hT θ₀ ε))) (Measure.pi ν))
    (hint_oneShot : ∀ (k : Fin T) (r_base : Fin T → ℝ) (θ_k r_k : ℝ),
      Integrable (fun ε_fut =>
        oneShotContPayoff (linearEnv T δ φ) mech.alloc p_period k r_base θ_k r_k ε_fut)
        (Measure.pi ν)) :
    DynamicIC (linearEnv T δ φ) mech (Measure.pi ν) hT a b := by
  refine markov_one_shot_deviation_ic hT hM hδ halloc_causal hp_causal hp_sum a b ?_
    hint_splice hint_oneShot
  intro k r_base θ_k r_k
  obtain ⟨h1, h2, heq1, heq2⟩ := henv_oneShot k r_base θ_k r_k
  have havg := havg_oneShot k r_base θ_k r_k
  rw [intervalIntegral.integral_sub h1 h2, ← heq1, ← heq2] at havg
  linarith

/-- Canonical continuation value function `V_canon(k, r_base, z)` defined via the integral
envelope formula anchored at `c_anchor k` with initial lowest-type utility `V_anchor`. -/
noncomputable def canonValue (δ : ℝ) (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (ν : Fin T → Measure E) (alloc : Fin T → (Fin T → ℝ) → ℝ)
    (c_anchor : Fin T → ℝ) (V_anchor : ℝ)
    (k : Fin T) (r_base : Fin T → ℝ) (z : ℝ) : ℝ :=
  (if k.val = 0 then V_anchor else 0) +
    ∫ s in c_anchor k..z, oneShotSlope δ φ ν alloc k r_base s s

/-- Canonical one-step gross Bellman continuation value `G_canon(k, r_base, θ_k, r_k)`. -/
noncomputable def canonGross (δ : ℝ) (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (ν : Fin T → Measure E) (alloc : Fin T → (Fin T → ℝ) → ℝ)
    (c_anchor : Fin T → ℝ) (V_anchor : ℝ)
    (k : Fin T) (r_base : Fin T → ℝ) (θ_k r_k : ℝ) : ℝ :=
  if hk : k.val + 1 < T then
    let k_next : Fin T := ⟨k.val + 1, hk⟩
    θ_k * alloc k (oneShotReport k r_base r_k (fun _ => 0)) +
      δ * ∫ ε, canonValue δ φ ν alloc c_anchor V_anchor k_next
        (Function.update r_base k r_k)
        (φ k_next (Function.update (fun _ => 0) k θ_k) (ε k_next)) ∂(Measure.pi ν)
  else
    θ_k * alloc k (oneShotReport k r_base r_k (fun _ => 0))

/-- Canonical period-`k` Myersonian dynamic transfer rule `p_k(r)`. -/
noncomputable def canonicalPeriodTransfer (δ : ℝ) (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (ν : Fin T → Measure E) (alloc : Fin T → (Fin T → ℝ) → ℝ)
    (c_anchor : Fin T → ℝ) (V_anchor : ℝ)
    (k : Fin T) (r : Fin T → ℝ) : ℝ :=
  canonGross δ φ ν alloc c_anchor V_anchor k r (r k) (r k) -
    canonValue δ φ ν alloc c_anchor V_anchor k r (r k)

/-- Total discounted canonical transfer rule `p(r) = ∑_t δ^t p_t(r)`. -/
noncomputable def canonicalTransfer (δ : ℝ) (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (ν : Fin T → Measure E) (alloc : Fin T → (Fin T → ℝ) → ℝ)
    (c_anchor : Fin T → ℝ) (V_anchor : ℝ) (r : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, δ ^ (t : ℕ) * canonicalPeriodTransfer δ φ ν alloc c_anchor V_anchor t r

lemma oneShotReport_congr_lt (k : Fin T) {r_base r_base' : Fin T → ℝ}
    (hagree : ∀ j < k, r_base j = r_base' j) (r_k : ℝ) (θ_true : Fin T → ℝ) :
    oneShotReport k r_base r_k θ_true = oneShotReport k r_base' r_k θ_true := by
  ext t
  dsimp [oneShotReport]
  split_ifs with ht
  · exact hagree t ht
  · rfl
  · rfl

lemma oneShotSlope_congr_lt (δ : ℝ) (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (ν : Fin T → Measure E) (alloc : Fin T → (Fin T → ℝ) → ℝ)
    (k : Fin T) {r_base r_base' : Fin T → ℝ}
    (hagree : ∀ j < k, r_base j = r_base' j) (s r_k : ℝ) :
    oneShotSlope δ φ ν alloc k r_base s r_k = oneShotSlope δ φ ν alloc k r_base' s r_k := by
  simp only [oneShotSlope, oneShotReport_congr_lt k hagree]

lemma canonValue_congr_lt (δ : ℝ) (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (ν : Fin T → Measure E) (alloc : Fin T → (Fin T → ℝ) → ℝ)
    (c_anchor : Fin T → ℝ) (V_anchor : ℝ)
    (k : Fin T) {r_base r_base' : Fin T → ℝ}
    (hagree : ∀ j < k, r_base j = r_base' j) (z : ℝ) :
    canonValue δ φ ν alloc c_anchor V_anchor k r_base z =
      canonValue δ φ ν alloc c_anchor V_anchor k r_base' z := by
  simp only [canonValue]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  exact oneShotSlope_congr_lt δ φ ν alloc k hagree s s

lemma canonGross_congr_lt (δ : ℝ) (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (ν : Fin T → Measure E) (alloc : Fin T → (Fin T → ℝ) → ℝ)
    (_halloc_causal : CausalAlloc alloc)
    (c_anchor : Fin T → ℝ) (V_anchor : ℝ)
    (k : Fin T) {r_base r_base' : Fin T → ℝ}
    (hagree : ∀ j < k, r_base j = r_base' j) (θ_k r_k : ℝ) :
    canonGross δ φ ν alloc c_anchor V_anchor k r_base θ_k r_k =
      canonGross δ φ ν alloc c_anchor V_anchor k r_base' θ_k r_k := by
  dsimp only [canonGross]
  split_ifs with hk
  · have h1 : alloc k (oneShotReport k r_base r_k (fun _ => 0)) =
        alloc k (oneShotReport k r_base' r_k (fun _ => 0)) := by
      rw [oneShotReport_congr_lt k hagree]
    have h2 : ∀ ε : Fin T → E,
        canonValue δ φ ν alloc c_anchor V_anchor ⟨k.val + 1, hk⟩
          (Function.update r_base k r_k)
          (φ ⟨k.val + 1, hk⟩ (Function.update (fun _ => 0) k θ_k) (ε ⟨k.val + 1, hk⟩)) =
        canonValue δ φ ν alloc c_anchor V_anchor ⟨k.val + 1, hk⟩
          (Function.update r_base' k r_k)
          (φ ⟨k.val + 1, hk⟩ (Function.update (fun _ => 0) k θ_k) (ε ⟨k.val + 1, hk⟩)) := by
      intro ε
      refine canonValue_congr_lt δ φ ν alloc c_anchor V_anchor ⟨k.val + 1, hk⟩ ?_ _
      intro j hj
      change j.val < k.val + 1 at hj
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | hjk_eq
      · have hne : j ≠ k := by intro h; apply Nat.ne_of_lt hjk; exact congrArg Fin.val h
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
        exact hagree j hjk
      · have heqk : j = k := Fin.ext hjk_eq
        rw [heqk, Function.update_self, Function.update_self]
    rw [h1]
    congr 2
    exact integral_congr_ae (Filter.Eventually.of_forall h2)
  · rw [oneShotReport_congr_lt k hagree]

lemma causalAlloc_canonicalPeriodTransfer (δ : ℝ) (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (ν : Fin T → Measure E) (alloc : Fin T → (Fin T → ℝ) → ℝ)
    (halloc_causal : CausalAlloc alloc)
    (c_anchor : Fin T → ℝ) (V_anchor : ℝ) :
    CausalAlloc (canonicalPeriodTransfer δ φ ν alloc c_anchor V_anchor) := by
  intro k r r' hagree
  have hagree_lt : ∀ j < k, r j = r' j := fun j hj => hagree j hj.le
  have hrk : r k = r' k := hagree k le_rfl
  dsimp only [canonicalPeriodTransfer]
  rw [hrk, canonGross_congr_lt δ φ ν alloc halloc_causal c_anchor V_anchor k hagree_lt,
    canonValue_congr_lt δ φ ν alloc c_anchor V_anchor k hagree_lt]

/-- Regularity and integrability conditions for the canonical backward-recursive Myersonian
transfer rule `canonicalTransfer`. -/
structure CanonicalMarkovReg (T : ℕ) {E : Type*} [MeasurableSpace E]
    (δ : ℝ) (φ : Fin T → (Fin T → ℝ) → E → ℝ) (ν : Fin T → Measure E)
    (alloc : Fin T → (Fin T → ℝ) → ℝ) (c_anchor : Fin T → ℝ) (V_anchor : ℝ)
    (a b : ℝ) where
  hφ_deriv : ∀ (k : Fin T) (hk : k.val + 1 < T) (s : ℝ) (e : E),
    HasDerivAt (fun z => φ ⟨k.val + 1, hk⟩ (Function.update (fun _ => 0) k z) e)
      (partialDerivTransition φ ⟨k.val + 1, hk⟩ k (Function.update (fun _ => 0) k s) e) s
  h_oneShot_term_int : ∀ (k : Fin T) (r_base : Fin T → ℝ) (θ_k r_k : ℝ)
    (t : Fin T) (_ : t ∈ Finset.Ici k),
    Integrable (fun ε_fut =>
      let θ_true := contTypePath φ k (fun _ => 0) θ_k ε_fut
      let r_path := oneShotReport k r_base r_k θ_true
      δ ^ (t.val - k.val) * (θ_true t * alloc t r_path -
        canonicalPeriodTransfer δ φ ν alloc c_anchor V_anchor t r_path)) (Measure.pi ν)
  h_canonV_int : ∀ (k : Fin T) (hk : k.val + 1 < T) (r_base : Fin T → ℝ) (θ_k r_k : ℝ),
    Integrable (fun ε => canonValue δ φ ν alloc c_anchor V_anchor ⟨k.val + 1, hk⟩
      (Function.update r_base k r_k)
      (φ ⟨k.val + 1, hk⟩ (Function.update (fun _ => 0) k θ_k) (ε ⟨k.val + 1, hk⟩)))
      (Measure.pi ν)
  h_cont_int : ∀ (k : Fin T) (hk : k.val + 1 < T) (r_base : Fin T → ℝ) (θ_k r_k : ℝ),
    Integrable (fun p : (Fin T → E) × (Fin T → E) =>
      let k_next : Fin T := ⟨k.val + 1, hk⟩
      let θ_next := φ k_next (Function.update (fun _ => 0) k θ_k) (p.1 k_next)
      let θ_tail := contTypePath φ k_next (fun _ => 0) θ_next p.2
      let r_path := oneShotReport k_next (Function.update r_base k r_k) θ_next θ_tail
      ∑ t ∈ Finset.Ici k_next,
        δ ^ (t.val - k_next.val) * (θ_tail t * alloc t r_path -
          canonicalPeriodTransfer δ φ ν alloc c_anchor V_anchor t r_path))
      ((Measure.pi ν).prod (Measure.pi ν))
  h_slope_term_int : ∀ (k : Fin T) (r_base : Fin T → ℝ) (s r_k : ℝ),
    Integrable (fun ε_fut => ∑ t ∈ Finset.Ici k,
      δ ^ (t.val - k.val) *
        alloc t (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) s ε_fut)) *
        pathIRF φ (contTypePath φ k (fun _ => 0) s ε_fut) ε_fut k t) (Measure.pi ν)
  h_slope_diag_int : ∀ (k : Fin T) (r_base : Fin T → ℝ) (z₁ z₂ : ℝ),
    IntervalIntegrable (fun s => oneShotSlope δ φ ν alloc k r_base s s) volume z₁ z₂
  h_slope_cross_int : ∀ (k : Fin T) (r_base : Fin T → ℝ) (z₁ z₂ r_k : ℝ),
    IntervalIntegrable (fun s => oneShotSlope δ φ ν alloc k r_base s r_k) volume z₁ z₂
  h_sub_int : ∀ (k : Fin T) (hk : k.val + 1 < T) (r_base : Fin T → ℝ) (θ_k r_k : ℝ) (ε_k : E),
    IntervalIntegrable (fun u => oneShotSlope δ φ ν alloc ⟨k.val + 1, hk⟩
      (Function.update r_base k r_k) u u) volume
      (φ ⟨k.val + 1, hk⟩ (Function.update (fun _ => 0) k r_k) ε_k)
      (φ ⟨k.val + 1, hk⟩ (Function.update (fun _ => 0) k θ_k) ε_k)
  h_swap_int : ∀ (k : Fin T) (hk : k.val + 1 < T) (r_base : Fin T → ℝ) (θ_k r_k : ℝ),
    Integrable (uncurry fun s (ε : Fin T → E) =>
      oneShotSlope δ φ ν alloc ⟨k.val + 1, hk⟩ (Function.update r_base k r_k)
        (φ ⟨k.val + 1, hk⟩ (Function.update (fun _ => 0) k s) (ε ⟨k.val + 1, hk⟩))
        (φ ⟨k.val + 1, hk⟩ (Function.update (fun _ => 0) k s) (ε ⟨k.val + 1, hk⟩)) *
      partialDerivTransition φ ⟨k.val + 1, hk⟩ k (Function.update (fun _ => 0) k s)
        (ε ⟨k.val + 1, hk⟩))
      ((volume.restrict (uIoc r_k θ_k)).prod (Measure.pi ν))
  h_slope_prod_int : ∀ (k : Fin T) (hk : k.val + 1 < T) (r_base : Fin T → ℝ) (s r_k : ℝ),
    Integrable (fun p : (Fin T → E) × (Fin T → E) =>
      let k_next : Fin T := ⟨k.val + 1, hk⟩
      let θ_next := φ k_next (Function.update (fun _ => 0) k s) (p.1 k_next)
      let θ_tail := contTypePath φ k_next (fun _ => 0) θ_next p.2
      (∑ t ∈ Finset.Ici k_next,
        δ ^ (t.val - k_next.val) *
          alloc t (oneShotReport k_next (Function.update r_base k r_k) θ_next θ_tail) *
          pathIRF φ θ_tail p.2 k_next t) *
        partialDerivTransition φ k_next k (Function.update (fun _ => 0) k s) (p.1 k_next))
      ((Measure.pi ν).prod (Measure.pi ν))
  hint_splice : ∀ hT : 0 < T, ∀ θ₀ ∈ Icc a b, ∀ σ : Fin T → (Fin T → ℝ) → ℝ, CausalStrategy σ →
    Integrable (fun ε => pathPayoff (linearEnv T δ φ)
      ⟨alloc, canonicalTransfer δ φ ν alloc c_anchor V_anchor⟩
      (typePath φ hT θ₀ ε) (fun t => σ t (typePath φ hT θ₀ ε))) (Measure.pi ν) →
    ∀ n ≤ T, Integrable (fun ε => pathPayoff (linearEnv T δ φ)
      ⟨alloc, canonicalTransfer δ φ ν alloc c_anchor V_anchor⟩
      (typePath φ hT θ₀ ε) (fun t => spliceTruthful σ n t (typePath φ hT θ₀ ε))) (Measure.pi ν)

omit [MeasurableSpace E] in
lemma contTypePath_splice_markov_step {φ : Fin T → (Fin T → ℝ) → E → ℝ}
    (hM : MarkovTransition φ) (k : Fin T) (hk : k.val + 1 < T) (s : ℝ)
    (ε_step ε_tail : Fin T → E) :
    let k_next : Fin T := ⟨k.val + 1, hk⟩
    let ε := spliceShock k_next ε_step ε_tail
    let θ_next := φ k_next (Function.update (fun _ => 0) k s) (ε_step k_next)
    ∀ t : Fin T, k_next ≤ t →
      contTypePath φ k (fun _ => 0) s ε t =
        contTypePath φ k_next (fun _ => 0) θ_next ε_tail t := by
  intro k_next ε θ_next t
  induction htv : t.val using Nat.strong_induction_on generalizing t with
  | h n ih =>
    subst htv
    intro hkt
    rcases eq_or_lt_of_le hkt with rfl | hlt
    · rw [contTypePath_self]
      have hk_lt : k < k_next := Nat.lt_succ_self k.val
      rw [contTypePath_of_gt hM.causal k (fun _ => 0) s ε hk_lt]
      have hε_eq : ε k_next = ε_step k_next := by simp [ε, spliceShock]
      rw [hε_eq]
      refine hM k_next _ _ (ε_step k_next) fun _ => ?_
      have hprev : (⟨k_next.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k_next.isLt⟩ : Fin T) = k := by
        apply Fin.ext; change k.val + 1 - 1 = k.val; omega
      rw [hprev, contTypePath_self, Function.update_self]
    · have hk_lt_t : k < t := lt_of_lt_of_le (Nat.lt_succ_self k.val) hkt
      rw [contTypePath_of_gt hM.causal k (fun _ => 0) s ε hk_lt_t,
          contTypePath_of_gt hM.causal k_next (fun _ => 0) θ_next ε_tail hlt]
      have hε_eq : ε t = ε_tail t := by simp [ε, spliceShock, not_le_of_gt hlt]
      rw [hε_eq]
      refine hM t _ _ (ε_tail t) fun ht_pos => ?_
      let prev : Fin T := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
      have hlt_prev : prev < t := Nat.sub_lt ht_pos Nat.one_pos
      have hk_prev : k_next ≤ prev := Nat.le_sub_one_of_lt hlt
      exact ih prev.val hlt_prev prev rfl hk_prev

omit [MeasurableSpace E] in
lemma pathIRF_splice_markov_step {φ : Fin T → (Fin T → ℝ) → E → ℝ}
    (hM : MarkovTransition φ) (k : Fin T) (hk : k.val + 1 < T) (s : ℝ)
    (ε_step ε_tail : Fin T → E) :
    let k_next : Fin T := ⟨k.val + 1, hk⟩
    let ε := spliceShock k_next ε_step ε_tail
    let θ := contTypePath φ k (fun _ => 0) s ε
    let θ_next := φ k_next (Function.update (fun _ => 0) k s) (ε_step k_next)
    let θ_tail := contTypePath φ k_next (fun _ => 0) θ_next ε_tail
    ∀ t : Fin T, k_next ≤ t →
      pathIRF φ θ ε k t =
        pathIRF φ θ_tail ε_tail k_next t *
          partialDerivTransition φ k_next k (Function.update (fun _ => 0) k s) (ε_step k_next) := by
  intro k_next ε θ θ_next θ_tail t hkt
  have hk_lt : k < t := lt_of_lt_of_le (Nat.lt_succ_self k.val) hkt
  have hM_θ := partialDerivTransition_markov hM θ ε
  have hsplit := irfMat_markov_split_bot hM_θ hk_lt
  change pathIRF φ θ ε k t =
    pathIRF φ θ ε k_next t *
      markovStep (fun t' s' => partialDerivTransition φ t' s' θ (ε t')) k at hsplit
  have hstep_k :
      markovStep (fun t' s' => partialDerivTransition φ t' s' θ (ε t')) k =
        partialDerivTransition φ k_next k (Function.update (fun _ => 0) k s) (ε_step k_next) := by
    simp only [markovStep, hk, ↓reduceDIte]
    have hfin : (⟨k.val + 1, hk⟩ : Fin T) = k_next := rfl
    rw [hfin]
    have hε_eq : ε k_next = ε_step k_next := by simp [ε, spliceShock]
    rw [hε_eq]
    dsimp [partialDerivTransition]
    have hθk : θ k = s := contTypePath_self φ k (fun _ => 0) s ε
    rw [hθk, Function.update_self]
    congr 1
    ext r
    refine hM k_next _ _ (ε_step k_next) fun _ => ?_
    have hprev : (⟨k_next.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k_next.isLt⟩ : Fin T) = k := by
      apply Fin.ext; change k.val + 1 - 1 = k.val; omega
    simp [hprev]
  have hirf_tail : pathIRF φ θ ε k_next t = pathIRF φ θ_tail ε_tail k_next t := by
    rw [pathIRF, pathIRF, irfMat_markov hM_θ hkt, irfMat_markov (partialDerivTransition_markov hM θ_tail ε_tail) hkt]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hj1_lt : j.val + 1 < T := lt_of_le_of_lt (Nat.succ_le_of_lt hj.2) t.isLt
    simp only [markovStep, hj1_lt, ↓reduceDIte]
    let j1 : Fin T := ⟨j.val + 1, hj1_lt⟩
    have hj1_gt : k_next < j1 := Nat.lt_succ_of_le hj.1
    have hε_j1 : ε j1 = ε_tail j1 := by simp [ε, spliceShock, not_le_of_gt hj1_gt]
    have hθj : θ j = θ_tail j := contTypePath_splice_markov_step hM k hk s ε_step ε_tail j hj.1
    dsimp [partialDerivTransition]
    rw [hε_j1, hθj]
    congr 1
    ext r
    refine hM j1 _ _ (ε_tail j1) fun _ => ?_
    have hprev : (⟨j1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j1.isLt⟩ : Fin T) = j := by
      apply Fin.ext; change j.val + 1 - 1 = j.val; omega
    rw [hprev, Function.update_self, Function.update_self]
  rw [hsplit, hstep_k, hirf_tail]

omit [MeasurableSpace E] in
/-- Monotonicity of `contTypePath` in the period-`k` type `z` when `φ` is monotone. -/
lemma contTypePath_mono {φ : Fin T → (Fin T → ℝ) → E → ℝ} (hφ : Causal φ)
    (hφ_mono : ∀ t (θ θ' : Fin T → ℝ) e, (∀ j < t, θ j ≤ θ' j) → φ t θ e ≤ φ t θ' e)
    (k : Fin T) (θ_base : Fin T → ℝ) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) (ε : Fin T → E) :
    ∀ t : Fin T, contTypePath φ k θ_base z₁ ε t ≤ contTypePath φ k θ_base z₂ ε t := by
  intro t
  induction htv : t.val using Nat.strong_induction_on generalizing t with
  | h n ih =>
    subst htv
    rcases lt_trichotomy t k with htk | rfl | hkt
    · rw [contTypePath_of_lt _ _ _ _ _ htk, contTypePath_of_lt _ _ _ _ _ htk]
    · rw [contTypePath_self, contTypePath_self]; exact hz
    · rw [contTypePath_of_gt hφ _ _ _ _ hkt, contTypePath_of_gt hφ _ _ _ _ hkt]
      exact hφ_mono t _ _ (ε t) fun j hj => ih j.val hj j rfl

/-- **Theorem 3 (Sufficiency of Pointwise Monotonicity + Nonnegative IRFs)**
(Pavan, Segal & Toikka 2014):
For any monotone causal allocation rule `alloc` in a Markov monotone transition environment
(`0 ≤ ∂_{θ_s} φ_t`, hence `0 ≤ I_k^t`), equipping `alloc` with the explicit recursive
Myersonian transfer rule `canonicalTransfer` yields a globally dynamically incentive-compatible
mechanism (`DynamicIC`) whose lowest-type expected utility is `V_anchor`. -/
theorem dynamic_ic_sufficiency_monotone_allocation
    {δ : ℝ} {φ : Fin T → (Fin T → ℝ) → E → ℝ} {ν : Fin T → Measure E}
    [∀ t, IsProbabilityMeasure (ν t)]
    {alloc : Fin T → (Fin T → ℝ) → ℝ} (c_anchor : Fin T → ℝ) (V_anchor : ℝ)
    {a b : ℝ} (hT : 0 < T) (hM : MarkovTransition φ) (hδ : 0 ≤ δ)
    (halloc_causal : CausalAlloc alloc)
    (halloc_mono : ∀ t (θ θ' : Fin T → ℝ), (∀ j ≤ t, θ j ≤ θ' j) → alloc t θ ≤ alloc t θ')
    (hφ_mono : ∀ t (θ θ' : Fin T → ℝ) e, (∀ j < t, θ j ≤ θ' j) → φ t θ e ≤ φ t θ' e)
    (hφ_deriv_nonneg : ∀ t s θ e, 0 ≤ partialDerivTransition φ t s θ e)
    (hc0 : c_anchor ⟨0, hT⟩ = a)
    (reg : CanonicalMarkovReg T δ φ ν alloc c_anchor V_anchor a b) :
    let mech : DynamicMechanism T ℝ :=
      ⟨alloc, canonicalTransfer δ φ ν alloc c_anchor V_anchor⟩
    DynamicIC (linearEnv T δ φ) mech (Measure.pi ν) hT a b ∧
      mechanismValue (linearEnv T δ φ) mech (Measure.pi ν) hT a = V_anchor := by
  intro mech
  let _ := hφ_mono
  let μ := Measure.pi ν
  let p_period := canonicalPeriodTransfer δ φ ν alloc c_anchor V_anchor
  have hp_causal : CausalAlloc p_period :=
    causalAlloc_canonicalPeriodTransfer δ φ ν alloc halloc_causal c_anchor V_anchor
  have h_bellman : ∀ (k : Fin T) (r_base : Fin T → ℝ) (θ_k r_k : ℝ),
      (∫ ε_fut, oneShotContPayoff (linearEnv T δ φ) alloc p_period k r_base θ_k r_k ε_fut ∂μ =
        canonGross δ φ ν alloc c_anchor V_anchor k r_base θ_k r_k -
          canonGross δ φ ν alloc c_anchor V_anchor k r_base r_k r_k +
          canonValue δ φ ν alloc c_anchor V_anchor k r_base r_k) ∧
      (canonGross δ φ ν alloc c_anchor V_anchor k r_base θ_k r_k -
          canonGross δ φ ν alloc c_anchor V_anchor k r_base r_k r_k =
        ∫ s in r_k..θ_k, oneShotSlope δ φ ν alloc k r_base s r_k) := by
    suffices hdown : ∀ d : ℕ, ∀ (k : Fin T), T - 1 - k.val = d →
        ∀ (r_base : Fin T → ℝ) (θ_k r_k : ℝ),
        (∫ ε_fut, oneShotContPayoff (linearEnv T δ φ) alloc p_period k r_base θ_k r_k ε_fut ∂μ =
          canonGross δ φ ν alloc c_anchor V_anchor k r_base θ_k r_k -
            canonGross δ φ ν alloc c_anchor V_anchor k r_base r_k r_k +
            canonValue δ φ ν alloc c_anchor V_anchor k r_base r_k) ∧
        (canonGross δ φ ν alloc c_anchor V_anchor k r_base θ_k r_k -
            canonGross δ φ ν alloc c_anchor V_anchor k r_base r_k r_k =
          ∫ s in r_k..θ_k, oneShotSlope δ φ ν alloc k r_base s r_k) by
      intro k r_base θ_k r_k
      exact hdown (T - 1 - k.val) k rfl r_base θ_k r_k
    intro d
    induction d with
    | zero =>
      intro k hk_eq r_base θ_k r_k
      have hk_last : ¬ k.val + 1 < T := by omega
      have hIci_k : Finset.Ici k = {k} := by
        ext t
        simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.ext_iff]
        change k.val ≤ t.val ↔ t.val = k.val
        have := t.isLt
        omega
      have h_os_eq : ∀ ε_fut : Fin T → E,
          oneShotContPayoff (linearEnv T δ φ) alloc p_period k r_base θ_k r_k ε_fut =
            θ_k * alloc k (oneShotReport k r_base r_k (fun _ => 0)) -
              (canonGross δ φ ν alloc c_anchor V_anchor k r_base r_k r_k -
                canonValue δ φ ν alloc c_anchor V_anchor k r_base r_k) := by
        intro ε_fut
        simp only [oneShotContPayoff, hIci_k, Finset.sum_singleton, Nat.sub_self, pow_zero,
          one_mul, linearEnv, contTypePath_self]
        have ha_alloc :
            alloc k (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) θ_k ε_fut)) =
              alloc k (oneShotReport k r_base r_k (fun _ => 0)) := by
          refine halloc_causal k _ _ fun j hj => ?_
          dsimp [oneShotReport]
          rcases lt_or_eq_of_le hj with hjk | rfl
          · simp [hjk]
          · simp
        have ha_p :
            p_period k (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) θ_k ε_fut)) =
              canonGross δ φ ν alloc c_anchor V_anchor k r_base r_k r_k -
                canonValue δ φ ν alloc c_anchor V_anchor k r_base r_k := by
          let r_path := oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) θ_k ε_fut)
          have hrk : r_path k = r_k := oneShotReport_self k r_base r_k _
          have hagree : ∀ j < k, r_path j = r_base j :=
            fun j hj => oneShotReport_of_lt k r_base r_k _ hj
          change canonicalPeriodTransfer δ φ ν alloc c_anchor V_anchor k r_path = _
          dsimp only [canonicalPeriodTransfer]
          rw [hrk, canonGross_congr_lt δ φ ν alloc halloc_causal c_anchor V_anchor k hagree,
            canonValue_congr_lt δ φ ν alloc c_anchor V_anchor k hagree]
        rw [ha_alloc, ha_p]
      have h1 : ∫ ε_fut, oneShotContPayoff (linearEnv T δ φ) alloc p_period k r_base θ_k r_k ε_fut ∂μ =
          canonGross δ φ ν alloc c_anchor V_anchor k r_base θ_k r_k -
            canonGross δ φ ν alloc c_anchor V_anchor k r_base r_k r_k +
            canonValue δ φ ν alloc c_anchor V_anchor k r_base r_k := by
        simp_rw [h_os_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]
        simp only [canonGross, hk_last, ↓reduceDIte]
        ring
      have h2 : canonGross δ φ ν alloc c_anchor V_anchor k r_base θ_k r_k -
            canonGross δ φ ν alloc c_anchor V_anchor k r_base r_k r_k =
          ∫ s in r_k..θ_k, oneShotSlope δ φ ν alloc k r_base s r_k := by
        have hslope_const : ∀ s : ℝ,
            oneShotSlope δ φ ν alloc k r_base s r_k =
              alloc k (oneShotReport k r_base r_k (fun _ => 0)) := by
          intro s
          simp only [oneShotSlope, hIci_k, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul,
            pathIRF, irfMat_self, mul_one]
          have ha_s : ∀ ε_fut : Fin T → E,
              alloc k (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) s ε_fut)) =
                alloc k (oneShotReport k r_base r_k (fun _ => 0)) := by
            intro ε_fut
            refine halloc_causal k _ _ fun j hj => ?_
            dsimp [oneShotReport]
            rcases lt_or_eq_of_le hj with hjk | rfl <;> simp [*]
          simp_rw [ha_s, integral_const, probReal_univ, smul_eq_mul, one_mul]
        simp_rw [hslope_const]
        rw [intervalIntegral.integral_const, smul_eq_mul]
        simp only [canonGross, hk_last, ↓reduceDIte]
        ring
      exact ⟨h1, h2⟩
    | succ d ih =>
      intro k hk_eq r_base θ_k r_k
      have hk : k.val + 1 < T := by omega
      let k_next : Fin T := ⟨k.val + 1, hk⟩
      have hk_next_eq : T - 1 - k_next.val = d := by
        change T - 1 - (k.val + 1) = d; omega
      have hk_lt_next : k < k_next := Nat.lt_succ_self k.val
      have hIci_split : Finset.Ici k = insert k (Finset.Ici k_next) := by
        ext t
        simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
        change k.val ≤ t.val ↔ (t.val = k.val ∨ k.val + 1 ≤ t.val)
        omega
      have hk_not_Ici : k ∉ Finset.Ici k_next := by
        rw [Finset.mem_Ici, Fin.le_def]
        change ¬(k.val + 1 ≤ k.val)
        omega
      have h_os_split : ∀ ε_fut : Fin T → E,
          oneShotContPayoff (linearEnv T δ φ) alloc p_period k r_base θ_k r_k ε_fut =
            (θ_k * alloc k (oneShotReport k r_base r_k (fun _ => 0)) -
              (canonGross δ φ ν alloc c_anchor V_anchor k r_base r_k r_k -
                canonValue δ φ ν alloc c_anchor V_anchor k r_base r_k)) +
            δ * ∑ t ∈ Finset.Ici k_next,
              δ ^ (t.val - k_next.val) *
                (contTypePath φ k (fun _ => 0) θ_k ε_fut t *
                  alloc t (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) θ_k ε_fut)) -
                  p_period t (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) θ_k ε_fut))) := by
        intro ε_fut
        dsimp only [oneShotContPayoff]
        rw [hIci_split, Finset.sum_insert hk_not_Ici, Nat.sub_self, pow_zero, one_mul,
          contTypePath_self]
        have ha_alloc :
            alloc k (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) θ_k ε_fut)) =
              alloc k (oneShotReport k r_base r_k (fun _ => 0)) := by
          refine halloc_causal k _ _ fun j hj => ?_
          dsimp [oneShotReport]
          rcases lt_or_eq_of_le hj with hjk | rfl <;> simp [*]
        have ha_p :
            p_period k (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) θ_k ε_fut)) =
              canonGross δ φ ν alloc c_anchor V_anchor k r_base r_k r_k -
                canonValue δ φ ν alloc c_anchor V_anchor k r_base r_k := by
          let r_path := oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) θ_k ε_fut)
          have hrk : r_path k = r_k := oneShotReport_self k r_base r_k _
          have hagree : ∀ j < k, r_path j = r_base j :=
            fun j hj => oneShotReport_of_lt k r_base r_k _ hj
          change canonicalPeriodTransfer δ φ ν alloc c_anchor V_anchor k r_path = _
          dsimp only [canonicalPeriodTransfer]
          rw [hrk, canonGross_congr_lt δ φ ν alloc halloc_causal c_anchor V_anchor k hagree,
            canonValue_congr_lt δ φ ν alloc c_anchor V_anchor k hagree]
        simp only [linearEnv] at *
        rw [ha_alloc, ha_p, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mem_Ici] at ht
        have hpow : δ ^ (t.val - k.val) = δ * δ ^ (t.val - k_next.val) := by
          have h1 : t.val - k.val = 1 + (t.val - k_next.val) := by
            change t.val - k.val = 1 + (t.val - (k.val + 1))
            have : k.val + 1 ≤ t.val := ht
            omega
          rw [h1, pow_add, pow_one]
        rw [hpow]
        ring
      have h1 : ∫ ε_fut, oneShotContPayoff (linearEnv T δ φ) alloc p_period k r_base θ_k r_k ε_fut ∂μ =
          canonGross δ φ ν alloc c_anchor V_anchor k r_base θ_k r_k -
            canonGross δ φ ν alloc c_anchor V_anchor k r_base r_k r_k +
            canonValue δ φ ν alloc c_anchor V_anchor k r_base r_k := by
        by_cases hδ0 : δ = 0
        · simp_rw [h_os_split, hδ0, zero_mul, add_zero, integral_const, probReal_univ,
            smul_eq_mul, one_mul]
          simp only [canonGross, hk, ↓reduceDIte, zero_mul, add_zero]
          ring
        · let tailFun : (Fin T → E) → ℝ := fun ε_fut =>
            ∑ t ∈ Finset.Ici k_next,
              δ ^ (t.val - k_next.val) *
                (contTypePath φ k (fun _ => 0) θ_k ε_fut t *
                  alloc t (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) θ_k ε_fut)) -
                  p_period t (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) θ_k ε_fut)))
          have h_tail_int : Integrable tailFun μ := by
            refine integrable_finsetSum (Finset.Ici k_next) fun t ht => ?_
            rw [Finset.mem_Ici] at ht
            have ht_k : t ∈ Finset.Ici k := Finset.mem_Ici.mpr (le_trans hk_lt_next.le ht)
            have hterm := reg.h_oneShot_term_int k r_base θ_k r_k t ht_k
            have hpow : δ ^ (t.val - k.val) = δ * δ ^ (t.val - k_next.val) := by
              have h1' : t.val - k.val = 1 + (t.val - k_next.val) := by
                change t.val - k.val = 1 + (t.val - (k.val + 1))
                omega
              rw [h1', pow_add, pow_one]
            have hterm' : Integrable (fun ε_fut =>
                δ * (δ ^ (t.val - k_next.val) *
                  (contTypePath φ k (fun _ => 0) θ_k ε_fut t *
                    alloc t (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) θ_k ε_fut)) -
                    p_period t (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) θ_k ε_fut))))) μ := by
              simpa only [← mul_assoc, ← hpow] using hterm
            exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hδ0) _).mp hterm'
          have h_tail_prod_eq : ∀ p : (Fin T → E) × (Fin T → E),
              tailFun (spliceShock k_next p.1 p.2) =
                oneShotContPayoff (linearEnv T δ φ) alloc p_period k_next
                  (Function.update r_base k r_k)
                  (φ k_next (Function.update (fun _ => 0) k θ_k) (p.1 k_next))
                  (φ k_next (Function.update (fun _ => 0) k θ_k) (p.1 k_next))
                  p.2 := by
            intro ⟨ε_step, ε_tail⟩
            dsimp only [tailFun, oneShotContPayoff, linearEnv]
            refine Finset.sum_congr rfl fun t ht => ?_
            rw [Finset.mem_Ici] at ht
            have hθ_eq := contTypePath_splice_markov_step hM k hk θ_k ε_step ε_tail t ht
            have hr_eq :
                oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) θ_k (spliceShock k_next ε_step ε_tail)) =
                  oneShotReport k_next (Function.update r_base k r_k)
                    (φ k_next (Function.update (fun _ => 0) k θ_k) (ε_step k_next))
                    (contTypePath φ k_next (fun _ => 0)
                      (φ k_next (Function.update (fun _ => 0) k θ_k) (ε_step k_next)) ε_tail) := by
              ext j
              dsimp only [oneShotReport]
              rcases lt_trichotomy j k with hjk | rfl | hkj
              · have hjn : j < k_next := lt_trans hjk hk_lt_next
                have hjne : j ≠ k := hjk.ne
                simp [hjk, hjn, hjne]
              · simp [hk_lt_next]
              · have hjn_le : k_next ≤ j := hkj
                have hθ_j := contTypePath_splice_markov_step hM k hk θ_k ε_step ε_tail j hjn_le
                rcases eq_or_lt_of_le hjn_le with rfl | hjn_lt
                · simp only [not_lt_of_gt hk_lt_next, hk_lt_next.ne', lt_irrefl, ↓reduceIte]
                  exact hθ_j.trans (contTypePath_self φ k_next (fun _ => 0) _ ε_tail)
                · simp only [not_lt_of_gt hkj, hkj.ne', not_lt_of_gt hjn_lt, hjn_lt.ne', ↓reduceIte]
                  exact hθ_j
            rw [hθ_eq, hr_eq]
          have h_tail_int_eq :
              ∫ ε_fut, tailFun ε_fut ∂μ =
                ∫ ε_step, canonValue δ φ ν alloc c_anchor V_anchor k_next
                  (Function.update r_base k r_k)
                  (φ k_next (Function.update (fun _ => 0) k θ_k) (ε_step k_next)) ∂μ := by
            change ∫ ε_fut, tailFun ε_fut ∂(Measure.pi ν) = _
            rw [integral_spliceShock k_next h_tail_int]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ε_step => ?_)
            simp_rw [fun ε_tail => h_tail_prod_eq ⟨ε_step, ε_tail⟩]
            have ih_next := (ih k_next hk_next_eq (Function.update r_base k r_k)
              (φ k_next (Function.update (fun _ => 0) k θ_k) (ε_step k_next))
              (φ k_next (Function.update (fun _ => 0) k θ_k) (ε_step k_next))).1
            rw [ih_next]
            ring
          simp_rw [h_os_split]
          rw [integral_add (integrable_const _) (h_tail_int.const_mul δ),
            integral_const, probReal_univ, smul_eq_mul, one_mul,
            integral_const_mul, h_tail_int_eq]
          simp only [canonGross, hk, ↓reduceDIte]
          ring
      have h2 : canonGross δ φ ν alloc c_anchor V_anchor k r_base θ_k r_k -
            canonGross δ φ ν alloc c_anchor V_anchor k r_base r_k r_k =
          ∫ s in r_k..θ_k, oneShotSlope δ φ ν alloc k r_base s r_k := by
        let r'_base := Function.update r_base k r_k
        have hV_sub : ∀ ε : Fin T → E,
            canonValue δ φ ν alloc c_anchor V_anchor k_next r'_base
              (φ k_next (Function.update (fun _ => 0) k θ_k) (ε k_next)) -
            canonValue δ φ ν alloc c_anchor V_anchor k_next r'_base
              (φ k_next (Function.update (fun _ => 0) k r_k) (ε k_next)) =
            ∫ s in r_k..θ_k,
              oneShotSlope δ φ ν alloc k_next r'_base
                (φ k_next (Function.update (fun _ => 0) k s) (ε k_next))
                (φ k_next (Function.update (fun _ => 0) k s) (ε k_next)) *
              partialDerivTransition φ k_next k (Function.update (fun _ => 0) k s) (ε k_next) := by
          intro ε
          dsimp only [canonValue]
          have hint_1 := reg.h_slope_diag_int k_next r'_base (c_anchor k_next)
            (φ k_next (Function.update (fun _ => 0) k θ_k) (ε k_next))
          have hint_2 := reg.h_slope_diag_int k_next r'_base (c_anchor k_next)
            (φ k_next (Function.update (fun _ => 0) k r_k) (ε k_next))
          have hsub_int := intervalIntegral.integral_interval_sub_left hint_1 hint_2
          have hf_deriv : ∀ x ∈ Ioo (min r_k θ_k) (max r_k θ_k),
              HasDerivAt (fun s => φ k_next (Function.update (fun _ => 0) k s) (ε k_next))
                (partialDerivTransition φ k_next k (Function.update (fun _ => 0) k x) (ε k_next)) x :=
            fun x _ => reg.hφ_deriv k hk x (ε k_next)
          have hf_cont : ContinuousOn
              (fun s => φ k_next (Function.update (fun _ => 0) k s) (ε k_next)) (uIcc r_k θ_k) :=
            continuousOn_of_forall_continuousAt fun s _ =>
              (reg.hφ_deriv k hk s (ε k_next)).continuousAt
          have hf_nonneg : ∀ x ∈ Ioo (min r_k θ_k) (max r_k θ_k),
              0 ≤ partialDerivTransition φ k_next k (Function.update (fun _ => 0) k x) (ε k_next) :=
            fun x _ => hφ_deriv_nonneg k_next k (Function.update (fun _ => 0) k x) (ε k_next)
          have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
            (g := fun u => oneShotSlope δ φ ν alloc k_next r'_base u u)
            hf_cont hf_deriv hf_nonneg
          have hdiff_cancel :
              ((if k_next.val = 0 then V_anchor else 0) +
                ∫ s in c_anchor k_next..φ k_next (Function.update (fun _ => 0) k θ_k) (ε k_next),
                  oneShotSlope δ φ ν alloc k_next r'_base s s) -
              ((if k_next.val = 0 then V_anchor else 0) +
                ∫ s in c_anchor k_next..φ k_next (Function.update (fun _ => 0) k r_k) (ε k_next),
                  oneShotSlope δ φ ν alloc k_next r'_base s s) =
              ∫ s in φ k_next (Function.update (fun _ => 0) k r_k) (ε k_next)..
                  φ k_next (Function.update (fun _ => 0) k θ_k) (ε k_next),
                oneShotSlope δ φ ν alloc k_next r'_base s s := by
            linarith
          rw [hdiff_cancel, ← hcov]
          rfl
        have h_int_V_sub :
            (∫ ε, canonValue δ φ ν alloc c_anchor V_anchor k_next r'_base
                (φ k_next (Function.update (fun _ => 0) k θ_k) (ε k_next)) ∂μ) -
              (∫ ε, canonValue δ φ ν alloc c_anchor V_anchor k_next r'_base
                (φ k_next (Function.update (fun _ => 0) k r_k) (ε k_next)) ∂μ) =
            ∫ s in r_k..θ_k, ∫ ε_step,
              oneShotSlope δ φ ν alloc k_next r'_base
                (φ k_next (Function.update (fun _ => 0) k s) (ε_step k_next))
                (φ k_next (Function.update (fun _ => 0) k s) (ε_step k_next)) *
              partialDerivTransition φ k_next k (Function.update (fun _ => 0) k s)
                (ε_step k_next) ∂μ := by
          rw [← integral_sub (reg.h_canonV_int k hk r_base θ_k r_k)
            (reg.h_canonV_int k hk r_base r_k r_k)]
          have h_sub_eq : (fun ε : Fin T → E =>
              canonValue δ φ ν alloc c_anchor V_anchor k_next r'_base
                (φ k_next (Function.update (fun _ => 0) k θ_k) (ε k_next)) -
              canonValue δ φ ν alloc c_anchor V_anchor k_next r'_base
                (φ k_next (Function.update (fun _ => 0) k r_k) (ε k_next))) =
            (fun ε : Fin T → E => ∫ s in r_k..θ_k,
              oneShotSlope δ φ ν alloc k_next r'_base
                (φ k_next (Function.update (fun _ => 0) k s) (ε k_next))
                (φ k_next (Function.update (fun _ => 0) k s) (ε k_next)) *
              partialDerivTransition φ k_next k (Function.update (fun _ => 0) k s) (ε k_next)) := by
            ext ε; exact hV_sub ε
          change (∫ ε,
              (canonValue δ φ ν alloc c_anchor V_anchor k_next r'_base
                (φ k_next (Function.update (fun _ => 0) k θ_k) (ε k_next)) -
              canonValue δ φ ν alloc c_anchor V_anchor k_next r'_base
                (φ k_next (Function.update (fun _ => 0) k r_k) (ε k_next))) ∂μ) = _
          rw [h_sub_eq]
          exact (intervalIntegral_integral_swap (reg.h_swap_int k hk r_base θ_k r_k)).symm
        have h_slope_split : ∀ s : ℝ,
            oneShotSlope δ φ ν alloc k r_base s r_k =
              alloc k (oneShotReport k r_base r_k (fun _ => 0)) +
              δ * ∫ ε_step,
                oneShotSlope δ φ ν alloc k_next r'_base
                  (φ k_next (Function.update (fun _ => 0) k s) (ε_step k_next))
                  (φ k_next (Function.update (fun _ => 0) k s) (ε_step k_next)) *
                partialDerivTransition φ k_next k (Function.update (fun _ => 0) k s)
                  (ε_step k_next) ∂μ := by
          intro s
          have h_term0 : ∀ ε_fut : Fin T → E,
              (∑ t ∈ Finset.Ici k,
                δ ^ (t.val - k.val) *
                  alloc t (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) s ε_fut)) *
                  pathIRF φ (contTypePath φ k (fun _ => 0) s ε_fut) ε_fut k t) =
              alloc k (oneShotReport k r_base r_k (fun _ => 0)) +
              δ * ∑ t ∈ Finset.Ici k_next,
                δ ^ (t.val - k_next.val) *
                  alloc t (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) s ε_fut)) *
                  pathIRF φ (contTypePath φ k (fun _ => 0) s ε_fut) ε_fut k t := by
            intro ε_fut
            rw [hIci_split, Finset.sum_insert hk_not_Ici, Nat.sub_self, pow_zero, one_mul,
              pathIRF, irfMat_self, mul_one]
            have ha_k :
                alloc k (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) s ε_fut)) =
                  alloc k (oneShotReport k r_base r_k (fun _ => 0)) := by
              refine halloc_causal k _ _ fun j hj => ?_
              dsimp [oneShotReport]
              rcases lt_or_eq_of_le hj with hjk | rfl <;> simp [*]
            rw [ha_k, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun t ht => ?_
            rw [Finset.mem_Ici] at ht
            have hpow : δ ^ (t.val - k.val) = δ * δ ^ (t.val - k_next.val) := by
              have h1 : t.val - k.val = 1 + (t.val - k_next.val) := by
                change t.val - k.val = 1 + (t.val - (k.val + 1))
                omega
              rw [h1, pow_add, pow_one]
            rw [hpow]
            ring
          by_cases hδ0 : δ = 0
          · have h_eq0 : ∀ ε_fut : Fin T → E,
                (∑ t ∈ Finset.Ici k,
                  δ ^ (t.val - k.val) *
                    alloc t (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) s ε_fut)) *
                    pathIRF φ (contTypePath φ k (fun _ => 0) s ε_fut) ε_fut k t) =
                alloc k (oneShotReport k r_base r_k (fun _ => 0)) := by
              intro ε_fut
              simpa [hδ0] using h_term0 ε_fut
            dsimp only [oneShotSlope]
            simp_rw [h_eq0, integral_const, probReal_univ, smul_eq_mul, one_mul]
            simp [hδ0]
          · let innerTail : (Fin T → E) → ℝ := fun ε_fut =>
              ∑ t ∈ Finset.Ici k_next,
                δ ^ (t.val - k_next.val) *
                  alloc t (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) s ε_fut)) *
                  pathIRF φ (contTypePath φ k (fun _ => 0) s ε_fut) ε_fut k t
            have h_inner_int : Integrable innerTail μ := by
              have htot := reg.h_slope_term_int k r_base s r_k
              have htot_eq : ∀ ε_fut,
                  (∑ t ∈ Finset.Ici k,
                    δ ^ (t.val - k.val) *
                      alloc t (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) s ε_fut)) *
                      pathIRF φ (contTypePath φ k (fun _ => 0) s ε_fut) ε_fut k t) =
                  alloc k (oneShotReport k r_base r_k (fun _ => 0)) + δ * innerTail ε_fut := h_term0
              simp_rw [htot_eq] at htot
              have hsub := htot.sub (integrable_const (alloc k (oneShotReport k r_base r_k (fun _ => 0))))
              have hsub_eq :
                  ((fun ε_fut => alloc k (oneShotReport k r_base r_k (fun _ => 0)) + δ * innerTail ε_fut) -
                    fun _ => alloc k (oneShotReport k r_base r_k (fun _ => 0))) =
                  (fun ε_fut => δ * innerTail ε_fut) := by
                ext ε; dsimp only [Pi.sub_apply]; ring
              have hmul : Integrable (fun ε_fut => δ * innerTail ε_fut) μ := by
                rw [hsub_eq] at hsub
                exact hsub
              exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hδ0) _).mp hmul
            have h_inner_prod_eq : ∀ p : (Fin T → E) × (Fin T → E),
                innerTail (spliceShock k_next p.1 p.2) =
                  (∑ t ∈ Finset.Ici k_next,
                    δ ^ (t.val - k_next.val) *
                      alloc t (oneShotReport k_next r'_base
                        (φ k_next (Function.update (fun _ => 0) k s) (p.1 k_next))
                        (contTypePath φ k_next (fun _ => 0)
                          (φ k_next (Function.update (fun _ => 0) k s) (p.1 k_next)) p.2)) *
                      pathIRF φ (contTypePath φ k_next (fun _ => 0)
                        (φ k_next (Function.update (fun _ => 0) k s) (p.1 k_next)) p.2) p.2 k_next t) *
                  partialDerivTransition φ k_next k (Function.update (fun _ => 0) k s) (p.1 k_next) := by
              intro ⟨ε_step, ε_tail⟩
              dsimp only [innerTail]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun t ht => ?_
              rw [Finset.mem_Ici] at ht
              have hr_eq :
                  oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) s (spliceShock k_next ε_step ε_tail)) =
                    oneShotReport k_next r'_base
                      (φ k_next (Function.update (fun _ => 0) k s) (ε_step k_next))
                      (contTypePath φ k_next (fun _ => 0)
                        (φ k_next (Function.update (fun _ => 0) k s) (ε_step k_next)) ε_tail) := by
                ext j
                dsimp only [oneShotReport, r'_base]
                rcases lt_trichotomy j k with hjk | rfl | hkj
                · have hjn : j < k_next := lt_trans hjk hk_lt_next
                  have hjne : j ≠ k := hjk.ne
                  simp [hjk, hjn, hjne]
                · simp [hk_lt_next]
                · have hjn_le : k_next ≤ j := hkj
                  have hθ_j := contTypePath_splice_markov_step hM k hk s ε_step ε_tail j hjn_le
                  rcases eq_or_lt_of_le hjn_le with rfl | hjn_lt
                  · simp only [not_lt_of_gt hk_lt_next, hk_lt_next.ne', lt_irrefl, ↓reduceIte]
                    exact hθ_j.trans (contTypePath_self φ k_next (fun _ => 0) _ ε_tail)
                  · simp only [not_lt_of_gt hkj, hkj.ne', not_lt_of_gt hjn_lt, hjn_lt.ne', ↓reduceIte]
                    exact hθ_j
              have hirf_eq := pathIRF_splice_markov_step hM k hk s ε_step ε_tail t ht
              rw [hr_eq, hirf_eq]
              ring
            have h_inner_int_eq :
                ∫ ε_fut, innerTail ε_fut ∂μ =
                  ∫ ε_step,
                    oneShotSlope δ φ ν alloc k_next r'_base
                      (φ k_next (Function.update (fun _ => 0) k s) (ε_step k_next))
                      (φ k_next (Function.update (fun _ => 0) k s) (ε_step k_next)) *
                    partialDerivTransition φ k_next k (Function.update (fun _ => 0) k s)
                      (ε_step k_next) ∂μ := by
              change ∫ ε_fut, innerTail ε_fut ∂(Measure.pi ν) = _
              rw [integral_spliceShock k_next h_inner_int]
              refine integral_congr_ae (Filter.Eventually.of_forall fun ε_step => ?_)
              simp_rw [fun ε_tail => h_inner_prod_eq ⟨ε_step, ε_tail⟩, integral_mul_const]
              rfl
            have h_slope_eq : oneShotSlope δ φ ν alloc k r_base s r_k =
                alloc k (oneShotReport k r_base r_k (fun _ => 0)) + δ * ∫ ε_fut, innerTail ε_fut ∂μ := by
              dsimp only [oneShotSlope]
              simp_rw [h_term0]
              rw [integral_add (integrable_const _) (h_inner_int.const_mul δ),
                integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
            rw [h_slope_eq, h_inner_int_eq]
        simp only [canonGross, hk, ↓reduceDIte]
        have h_const_diff :
            θ_k * alloc k (oneShotReport k r_base r_k (fun _ => 0)) -
              r_k * alloc k (oneShotReport k r_base r_k (fun _ => 0)) =
            ∫ _s in r_k..θ_k, alloc k (oneShotReport k r_base r_k (fun _ => 0)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
        have h_rem_int : IntervalIntegrable (fun s =>
            δ * ∫ ε_step,
              oneShotSlope δ φ ν alloc k_next r'_base
                (φ k_next (Function.update (fun _ => 0) k s) (ε_step k_next))
                (φ k_next (Function.update (fun _ => 0) k s) (ε_step k_next)) *
              partialDerivTransition φ k_next k (Function.update (fun _ => 0) k s)
                (ε_step k_next) ∂μ) volume r_k θ_k := by
          have h_fun_eq : (fun s => δ * ∫ ε_step,
              oneShotSlope δ φ ν alloc k_next r'_base
                (φ k_next (Function.update (fun _ => 0) k s) (ε_step k_next))
                (φ k_next (Function.update (fun _ => 0) k s) (ε_step k_next)) *
              partialDerivTransition φ k_next k (Function.update (fun _ => 0) k s)
                (ε_step k_next) ∂μ) =
            (fun s => oneShotSlope δ φ ν alloc k r_base s r_k -
              alloc k (oneShotReport k r_base r_k (fun _ => 0))) := by
            ext s; rw [h_slope_split s]; ring
          rw [h_fun_eq]
          exact (reg.h_slope_cross_int k r_base r_k θ_k r_k).sub intervalIntegrable_const
        have h_rem_eq :
            δ * (∫ ε, canonValue δ φ ν alloc c_anchor V_anchor k_next r'_base
                (φ k_next (Function.update (fun _ => 0) k θ_k) (ε k_next)) ∂μ -
              ∫ ε, canonValue δ φ ν alloc c_anchor V_anchor k_next r'_base
                (φ k_next (Function.update (fun _ => 0) k r_k) (ε k_next)) ∂μ) =
            ∫ s in r_k..θ_k, δ * ∫ ε_step,
              oneShotSlope δ φ ν alloc k_next r'_base
                (φ k_next (Function.update (fun _ => 0) k s) (ε_step k_next))
                (φ k_next (Function.update (fun _ => 0) k s) (ε_step k_next)) *
              partialDerivTransition φ k_next k (Function.update (fun _ => 0) k s)
                (ε_step k_next) ∂μ := by
          rw [h_int_V_sub, ← intervalIntegral.integral_const_mul]
        have h_add := intervalIntegral.integral_add (intervalIntegrable_const (μ := volume)
          (a := r_k) (b := θ_k) (c := alloc k (oneShotReport k r_base r_k (fun _ => 0)))) h_rem_int
        have h_split_sum : (fun s =>
            alloc k (oneShotReport k r_base r_k (fun _ => 0)) +
            δ * ∫ ε_step,
              oneShotSlope δ φ ν alloc k_next r'_base
                (φ k_next (Function.update (fun _ => 0) k s) (ε_step k_next))
                (φ k_next (Function.update (fun _ => 0) k s) (ε_step k_next)) *
              partialDerivTransition φ k_next k (Function.update (fun _ => 0) k s)
                (ε_step k_next) ∂μ) =
            (fun s => oneShotSlope δ φ ν alloc k r_base s r_k) := by
          ext s; exact (h_slope_split s).symm
        rw [h_split_sum] at h_add
        linarith [h_const_diff, h_rem_eq, h_add]
      exact ⟨h1, h2⟩
  have h_slope_mono : ∀ (k : Fin T) (r_base : Fin T → ℝ) (s r₁ r₂ : ℝ), r₁ ≤ r₂ →
      oneShotSlope δ φ ν alloc k r_base s r₁ ≤ oneShotSlope δ φ ν alloc k r_base s r₂ := by
    intro k r_base s r₁ r₂ hr12
    refine integral_mono (reg.h_slope_term_int k r_base s r₁) (reg.h_slope_term_int k r_base s r₂)
      fun ε_fut => Finset.sum_le_sum fun t _ => ?_
    have hirf_nn : 0 ≤ pathIRF φ (contTypePath φ k (fun _ => 0) s ε_fut) ε_fut k t :=
      irfMat_nonneg _ k (fun _ _ _ _ => hφ_deriv_nonneg _ _ _ _) t
    have hδ_nn : 0 ≤ δ ^ (t.val - k.val) := pow_nonneg hδ _
    have ha_le :
        alloc t (oneShotReport k r_base r₁ (contTypePath φ k (fun _ => 0) s ε_fut)) ≤
          alloc t (oneShotReport k r_base r₂ (contTypePath φ k (fun _ => 0) s ε_fut)) := by
      refine halloc_mono t _ _ fun j _ => ?_
      dsimp only [oneShotReport]
      split_ifs with hjk hjeq
      · exact le_rfl
      · exact hr12
      · exact le_rfl
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le hδ_nn) hirf_nn
  have hic : DynamicIC (linearEnv T δ φ) mech (Measure.pi ν) hT a b := by
    refine dynamic_ic_sufficiency_average_monotonicity hT hM hδ halloc_causal
      (causalAlloc_canonicalPeriodTransfer δ φ ν alloc halloc_causal c_anchor V_anchor)
      (fun _ => rfl) a b ?_ ?_ (reg.hint_splice hT) ?_
    · intro k r_base θ_k r_k
      refine ⟨reg.h_slope_diag_int k r_base r_k θ_k,
        reg.h_slope_cross_int k r_base r_k θ_k r_k, ?_, ?_⟩
      · have hθ := (h_bellman k r_base θ_k θ_k).1
        have hr := (h_bellman k r_base r_k r_k).1
        have hV_sub : canonValue δ φ ν alloc c_anchor V_anchor k r_base θ_k -
            canonValue δ φ ν alloc c_anchor V_anchor k r_base r_k =
            ∫ s in r_k..θ_k, oneShotSlope δ φ ν alloc k r_base s s := by
          dsimp only [canonValue]
          have hsub := intervalIntegral.integral_interval_sub_left
            (reg.h_slope_diag_int k r_base (c_anchor k) θ_k)
            (reg.h_slope_diag_int k r_base (c_anchor k) r_k)
          linarith
        change (∫ ε_fut, oneShotContPayoff (linearEnv T δ φ) alloc p_period k r_base θ_k θ_k ε_fut ∂μ) -
            (∫ ε_fut, oneShotContPayoff (linearEnv T δ φ) alloc p_period k r_base r_k r_k ε_fut ∂μ) =
            ∫ s in r_k..θ_k, oneShotSlope δ φ ν alloc k r_base s s
        linarith
      · have hθ := (h_bellman k r_base θ_k r_k).1
        have hr := (h_bellman k r_base r_k r_k).1
        have h2 := (h_bellman k r_base θ_k r_k).2
        change (∫ ε_fut, oneShotContPayoff (linearEnv T δ φ) alloc p_period k r_base θ_k r_k ε_fut ∂μ) -
            (∫ ε_fut, oneShotContPayoff (linearEnv T δ φ) alloc p_period k r_base r_k r_k ε_fut ∂μ) =
            ∫ s in r_k..θ_k, oneShotSlope δ φ ν alloc k r_base s r_k
        linarith
    · intro k r_base θ_k r_k
      rcases le_or_gt r_k θ_k with hle | hlt
      · refine intervalIntegral.integral_nonneg hle fun s hs => ?_
        exact sub_nonneg.mpr (h_slope_mono k r_base s r_k s hs.1)
      · rw [intervalIntegral.integral_symm θ_k r_k]
        have hneg : 0 ≤ ∫ s in θ_k..r_k, -(oneShotSlope δ φ ν alloc k r_base s s -
            oneShotSlope δ φ ν alloc k r_base s r_k) := by
          refine intervalIntegral.integral_nonneg hlt.le fun s hs => ?_
          have hm := h_slope_mono k r_base s s r_k hs.2
          linarith
        rwa [intervalIntegral.integral_neg] at hneg
    · intro k r_base θ_k r_k
      have hsum_int : Integrable (fun ε_fut => ∑ t ∈ Finset.Ici k,
          δ ^ (t.val - k.val) *
            (contTypePath φ k (fun _ => 0) θ_k ε_fut t *
              alloc t (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) θ_k ε_fut)) -
              p_period t (oneShotReport k r_base r_k (contTypePath φ k (fun _ => 0) θ_k ε_fut)))) μ :=
        integrable_finsetSum (Finset.Ici k) (reg.h_oneShot_term_int k r_base θ_k r_k)
      simpa only [oneShotContPayoff, linearEnv, mech] using hsum_int
  have hval : mechanismValue (linearEnv T δ φ) mech μ hT a = V_anchor := by
    have h0_bell := (h_bellman ⟨0, hT⟩ (fun _ => 0) a a).1
    have hos_eq : ∀ ε_fut : Fin T → E,
        oneShotContPayoff (linearEnv T δ φ) alloc p_period ⟨0, hT⟩ (fun _ => 0) a a ε_fut =
          pathPayoff (linearEnv T δ φ) mech (typePath φ hT a ε_fut) (typePath φ hT a ε_fut) := by
      intro ε_fut
      have hIci0 : Finset.Ici (⟨0, hT⟩ : Fin T) = Finset.univ := by
        ext t; simp [Fin.le_def]
      have hrep : oneShotReport ⟨0, hT⟩ (fun _ => 0) a (typePath φ hT a ε_fut) =
          typePath φ hT a ε_fut := by
        ext t
        dsimp only [oneShotReport]
        split_ifs with hlt heq
        · exact absurd hlt (Nat.not_lt_zero t.val)
        · subst heq; exact (typePath_zero φ hT a ε_fut).symm
        · rfl
      have hsub0 : ∀ t : Fin T, (t.val - (⟨0, hT⟩ : Fin T).val) = t.val := fun t => Nat.sub_zero t.val
      dsimp only [oneShotContPayoff, pathPayoff, linearEnv, mech, p_period, canonicalTransfer]
      change (∑ t ∈ Finset.Ici ⟨0, hT⟩, δ ^ (t.val - 0) *
          (typePath φ hT a ε_fut t * alloc t (oneShotReport ⟨0, hT⟩ (fun _ => 0) a (typePath φ hT a ε_fut)) -
            p_period t (oneShotReport ⟨0, hT⟩ (fun _ => 0) a (typePath φ hT a ε_fut)))) = _
      rw [hIci0, hrep]
      simp_rw [hsub0, mul_sub, Finset.sum_sub_distrib]
      rfl
    have hmech_eq : mechanismValue (linearEnv T δ φ) mech μ hT a =
        ∫ ε_fut, oneShotContPayoff (linearEnv T δ φ) alloc p_period ⟨0, hT⟩ (fun _ => 0) a a ε_fut ∂μ := by
      dsimp only [mechanismValue, mimicExpectedPayoff]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ε => (hos_eq ε).symm)
    rw [hmech_eq, h0_bell]
    simp only [canonValue, hc0, intervalIntegral.integral_same, add_zero, ↓reduceIte]
    ring
  exact ⟨hic, hval⟩

end Theorem3Sufficiency

end PavanSegalToikkaDynamicMechanism

