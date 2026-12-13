import PavanSegalToikkaDynamicMechanism.DynamicIC
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Optimal Dynamic Mechanism: Theorem 4 (Virtual Surplus, Dynamic Ironing & AR(1) Witnesses)

This module formalizes Theorem 4 of:

  Alessandro Pavan, Ilya Segal, and Juuso Toikka (2014),
  "Dynamic Mechanism Design: A Myersonian Approach", Econometrica 82(2): 601–653.

## Main Results
- `initCDF`, `initSurvival`, `invHazardRate`, `initQuantile`: initial-type distribution primitives
  `F`, `1 - F`, inverse hazard rate `(1 - F) / f`, quantile inversion, and CDF pushforward.
- `periodDynamicVirtualSurplus`, `totalDynamicVirtualSurplus`, `dynamicVirtualValue`:
  dynamic virtual surplus and dynamic virtual value built from the Impulse Response Functions
  (`pathIRF`) of `ImpulseResponse.lean`.
- `profit_eq_virtual_surplus_integral`, `profit_eq_totalDynamicVirtualSurplus`,
  `revenue_eq_totalDynamicVirtualSurplus_of_dynamicIC`: dynamic virtual surplus representation
  of expected principal revenue and profit via Fubini interchange (`integral_mul_primitive`)
  and Theorem 1 (`dynamic_envelope_theorem`).
- `optimal_dynamic_mechanism_regular`, `optimal_dynamic_mechanism_regular_of_dynamicIC`,
  `optimal_linear_dynamic_mechanism_canonical`: Theorem 4 (regular case), combining
  Theorem 3 (`dynamic_ic_sufficiency_monotone_allocation` from `DynamicIC.lean`) with
  pointwise maximization of dynamic virtual surplus and binding lowest-type IR.
- `convexMinorant01`, `ironedDeriv01`, `ironedFn`, `ironed_integral_le`,
  `ironed_integral_eq_of_flat_on_pooled`, `monotoneOn_dynamicEnvelopeIntegrand_of_indepIRF`,
  `ironed_profit_bound_of_dynamicIC`, `optimal_dynamic_mechanism_ironed`,
  `optimal_dynamic_mechanism_ironed_of_dynamicIC`: Theorem 4 (irregular case — Dynamic Ironing)
  via greatest convex minorant in quantile space, the Myersonian ironing inequality/equality,
  envelope monotonicity from Average Monotonicity (Theorem 2), and optimality of allocations
  flat on pooled intervals.
- `RegularAR1Witness` & `IrregularAR1Witness`: concrete non-vacuous two-period Boolean-shock
  AR(1) mechanisms verifying all hypotheses of Theorems 1–4 in both regular and dynamic-ironing
  regimes.
-/

namespace PavanSegalToikkaDynamicMechanism

open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology

section Fubini

lemma integral_mul_primitive {a b : ℝ} (hab : a ≤ b) {f D : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hD : IntervalIntegrable D volume a b) :
    ∫ θ in a..b, f θ * ∫ s in a..θ, D s =
      ∫ s in a..b, D s * ∫ θ in s..b, f θ := by
  have hf' : IntegrableOn f (Ioc a b) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf
  have hD' : IntegrableOn D (Ioc a b) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hD
  set S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  let g : ℝ × ℝ → ℝ := fun p => f p.1 * D p.2
  have hg : Integrable g ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
    Integrable.mul_prod hf' hD'
  have hgS : Integrable (S.indicator g)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := hg.indicator hSm
  have h1 := integral_integral_swap (f := fun x y => S.indicator g (x, y)) hgS
  have lhs : ∫ θ in a..b, f θ * ∫ s in a..θ, D s =
      ∫ θ in Ioc a b, ∫ s in Ioc a b, S.indicator g (θ, s) := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
    rw [intervalIntegral.integral_of_le hθ.1.le, ← integral_const_mul]
    have hfun : (fun s => S.indicator g (θ, s)) =
        (Iic θ).indicator (fun s => f θ * D s) := by
      ext s
      by_cases h : s ≤ θ <;> simp [S, g, h, Set.indicator]
    rw [hfun, setIntegral_indicator measurableSet_Iic]
    have : Ioc a b ∩ Iic θ = Ioc a θ := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans hθ.2⟩, h3⟩
    rw [this]
  have rhs : ∫ s in a..b, D s * ∫ θ in s..b, f θ =
      ∫ s in Ioc a b, ∫ θ in Ioc a b, S.indicator g (θ, s) := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [intervalIntegral.integral_of_le hs.2, mul_comm, ← integral_mul_const]
    have hfun : (fun θ => S.indicator g (θ, s)) =
        (Ici s).indicator (fun θ => f θ * D s) := by
      ext θ
      by_cases h : s ≤ θ <;> simp [S, g, h, Set.indicator]
    rw [hfun, setIntegral_indicator measurableSet_Ici]
    have : Ioc a b ∩ Ici s = Icc s b := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h3, h2⟩; exact ⟨⟨hs.1.trans_le h3, h2⟩, h3⟩
    rw [this, integral_Icc_eq_integral_Ioc]
  rw [lhs, rhs]
  exact h1

lemma intervalIntegral_swap_of_le {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {φ : ℝ → ℝ → ℝ}
    (hφ : Integrable (uncurry φ) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))) :
    ∫ x in a..b, ∫ y in c..d, φ x y = ∫ y in c..d, ∫ x in a..b, φ x y := by
  have hswap := intervalIntegral_integral_swap (a := a) (b := b) (μ := volume.restrict (Ioc c d))
    (f := φ) (by rwa [uIoc_of_le hab])
  simpa only [intervalIntegral.integral_of_le hcd] using hswap

end Fubini

section InitialTypeDistribution

/-- Initial-type cumulative distribution function `F(θ₁) = ∫ s in a..θ₁, f s`. -/
noncomputable def initCDF (f : ℝ → ℝ) (a θ₁ : ℝ) : ℝ :=
  ∫ s in a..θ₁, f s

/-- Initial-type survival function `1 - F(θ₁)`. -/
noncomputable def initSurvival (f : ℝ → ℝ) (a θ₁ : ℝ) : ℝ :=
  1 - initCDF f a θ₁

/-- Inverse hazard rate `(1 - F(θ₁)) / f(θ₁)`. -/
noncomputable def invHazardRate (f : ℝ → ℝ) (a θ₁ : ℝ) : ℝ :=
  initSurvival f a θ₁ / f θ₁

@[simp]
lemma initCDF_self (f : ℝ → ℝ) (a : ℝ) : initCDF f a a = 0 := by
  simp [initCDF]

lemma initCDF_right (f : ℝ → ℝ) (a b : ℝ) (hf_prob : ∫ s in a..b, f s = 1) :
    initCDF f a b = 1 := hf_prob

@[simp]
lemma initSurvival_self (f : ℝ → ℝ) (a : ℝ) : initSurvival f a a = 1 := by
  simp [initSurvival]

lemma initSurvival_right (f : ℝ → ℝ) (a b : ℝ) (hf_prob : ∫ s in a..b, f s = 1) :
    initSurvival f a b = 0 := by
  simp [initSurvival, initCDF_right f a b hf_prob]

lemma initSurvival_eq_integral {f : ℝ → ℝ} {a b : ℝ}
    (hf_int : IntervalIntegrable f volume a b) (hf_prob : ∫ s in a..b, f s = 1)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc a b) :
    initSurvival f a θ₁ = ∫ s in θ₁..b, f s := by
  have hab : a ≤ b := hθ₁.1.trans hθ₁.2
  have h_sub : uIcc a θ₁ ⊆ uIcc a b := by
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc (left_mem_Icc.mpr hab) hθ₁
  have hf_aθ : IntervalIntegrable f volume a θ₁ := hf_int.mono_set h_sub
  rw [initSurvival, initCDF, ← hf_prob]
  exact intervalIntegral.integral_interval_sub_left hf_int hf_aθ

lemma continuousOn_initCDF {f : ℝ → ℝ} {a b : ℝ}
    (hf_int : IntervalIntegrable f volume a b) :
    ContinuousOn (initCDF f a) (uIcc a b) :=
  intervalIntegral.continuousOn_primitive_interval' hf_int left_mem_uIcc

lemma continuousOn_initSurvival {f : ℝ → ℝ} {a b : ℝ}
    (hf_int : IntervalIntegrable f volume a b) :
    ContinuousOn (initSurvival f a) (uIcc a b) :=
  continuousOn_const.sub (continuousOn_initCDF hf_int)

lemma strictMonoOn_initCDF {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ) :
    StrictMonoOn (initCDF f a) (Icc a b) := by
  intro x hx y hy hxy
  have hsub : uIcc x y ⊆ uIcc a b := by
    rw [uIcc_of_le hab]; exact uIcc_subset_Icc hx hy
  have hf_xy : IntervalIntegrable f volume x y := hf_int.mono_set hsub
  have hf_ax : IntervalIntegrable f volume a x :=
    hf_int.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab) hx)
  have hf_ay : IntervalIntegrable f volume a y :=
    hf_int.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab) hy)
  have hdiff : initCDF f a y - initCDF f a x = ∫ s in x..y, f s := by
    simpa [initCDF] using intervalIntegral.integral_interval_sub_left hf_ay hf_ax
  have hpos : 0 < ∫ s in x..y, f s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hf_xy
      (fun s hs => hf_pos s ⟨lt_of_le_of_lt hx.1 hs.1, lt_of_lt_of_le hs.2 hy.2⟩) hxy
  linarith

lemma monotoneOn_initCDF {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_int : IntervalIntegrable f volume a b) (hf_nonneg : ∀ θ ∈ Ioo a b, 0 ≤ f θ) :
    MonotoneOn (initCDF f a) (Icc a b) := by
  intro x hx y hy hxy
  have hf_ax : IntervalIntegrable f volume a x :=
    hf_int.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab) hx)
  have hf_ay : IntervalIntegrable f volume a y :=
    hf_int.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab) hy)
  have hdiff : initCDF f a y - initCDF f a x = ∫ s in x..y, f s := by
    simpa [initCDF] using intervalIntegral.integral_interval_sub_left hf_ay hf_ax
  have hnn : 0 ≤ ∫ s in x..y, f s := by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · rw [intervalIntegral.integral_of_le hxy]
      refine setIntegral_nonneg_of_ae_restrict ?_
      have h_ae : ∀ᵐ s ∂volume.restrict (Ioc x y), s ∈ Ioo x y := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hneb : ∀ᵐ s : ℝ, s ≠ y := by simp [ae_iff, measure_singleton]
        filter_upwards [hneb] with s hne hs
        exact ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
      filter_upwards [h_ae] with s hs
      exact hf_nonneg s ⟨lt_of_le_of_lt hx.1 hs.1, lt_of_lt_of_le hs.2 hy.2⟩
  linarith

lemma initCDF_mem_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_int : IntervalIntegrable f volume a b) (hf_nonneg : ∀ θ ∈ Ioo a b, 0 ≤ f θ)
    (hf_prob : ∫ s in a..b, f s = 1) {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc a b) :
    initCDF f a θ₁ ∈ Icc 0 1 := by
  have hmono := monotoneOn_initCDF hab hf_int hf_nonneg
  refine ⟨?_, ?_⟩
  · simpa [initCDF_self] using hmono (left_mem_Icc.mpr hab) hθ₁ hθ₁.1
  · simpa [initCDF_right f a b hf_prob] using hmono hθ₁ (right_mem_Icc.mpr hab) hθ₁.2

/-- Clamped initial CDF extended monotonically to `ℝ`. -/
noncomputable def initCDFClamped (f : ℝ → ℝ) (a b θ₁ : ℝ) : ℝ :=
  if θ₁ ≤ a then 0 else if b ≤ θ₁ then 1 else initCDF f a θ₁

lemma initCDFClamped_eq_of_mem {f : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hf_prob : ∫ s in a..b, f s = 1) {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc a b) :
    initCDFClamped f a b θ₁ = initCDF f a θ₁ := by
  dsimp only [initCDFClamped]
  split_ifs with ha hb
  · have : θ₁ = a := le_antisymm ha hθ₁.1
    rw [this, initCDF_self]
  · have : θ₁ = b := le_antisymm hθ₁.2 hb
    rw [this, initCDF_right f a b hf_prob]
  · rfl

lemma initCDFClamped_le_left {f : ℝ → ℝ} (a b : ℝ) {x : ℝ} (hx : x ≤ a) :
    initCDFClamped f a b x = 0 := by
  simp [initCDFClamped, hx]

lemma initCDFClamped_mem_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_int : IntervalIntegrable f volume a b) (hf_nonneg : ∀ θ ∈ Ioo a b, 0 ≤ f θ)
    (hf_prob : ∫ s in a..b, f s = 1) (x : ℝ) :
    initCDFClamped f a b x ∈ Icc 0 1 := by
  rcases le_or_gt x a with hxa | hax
  · simp [initCDFClamped, hxa]
  · rcases le_or_gt b x with hbx | hxb
    · have hna : ¬ x ≤ a := not_le_of_gt hax
      simp [initCDFClamped, hna, hbx]
    · rw [initCDFClamped_eq_of_mem hab hf_prob ⟨hax.le, hxb.le⟩]
      exact initCDF_mem_Icc hab hf_int hf_nonneg hf_prob ⟨hax.le, hxb.le⟩

lemma monotone_initCDFClamped {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_int : IntervalIntegrable f volume a b) (hf_nonneg : ∀ θ ∈ Ioo a b, 0 ≤ f θ)
    (hf_prob : ∫ s in a..b, f s = 1) :
    Monotone (initCDFClamped f a b) := by
  intro x y hxy
  have hx_mem := initCDFClamped_mem_Icc hab hf_int hf_nonneg hf_prob x
  have hy_mem := initCDFClamped_mem_Icc hab hf_int hf_nonneg hf_prob y
  rcases le_or_gt x a with hxa | hax
  · rw [initCDFClamped_le_left a b hxa]; exact hy_mem.1
  · rcases le_or_gt b y with hby | hyb
    · have hy1 : initCDFClamped f a b y = 1 := by
        have hnay : ¬ y ≤ a := not_le_of_gt (lt_of_lt_of_le hax hxy)
        simp [initCDFClamped, hnay, hby]
      rw [hy1]; exact hx_mem.2
    · have hx_icc : x ∈ Icc a b := ⟨hax.le, hxy.trans hyb.le⟩
      have hy_icc : y ∈ Icc a b := ⟨(hax.trans_le hxy).le, hyb.le⟩
      rw [initCDFClamped_eq_of_mem hab hf_prob hx_icc,
          initCDFClamped_eq_of_mem hab hf_prob hy_icc]
      exact monotoneOn_initCDF hab hf_int hf_nonneg hx_icc hy_icc hxy

lemma measurable_initCDFClamped {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_int : IntervalIntegrable f volume a b) (hf_nonneg : ∀ θ ∈ Ioo a b, 0 ≤ f θ)
    (hf_prob : ∫ s in a..b, f s = 1) :
    Measurable (initCDFClamped f a b) :=
  (monotone_initCDFClamped hab hf_int hf_nonneg hf_prob).measurable

/-- Initial-type quantile function `Q : [0, 1] → [a, b]` inverting `initCDF f a`. -/
noncomputable def initQuantile (f : ℝ → ℝ) (a b q : ℝ) : ℝ :=
  if q ≤ 0 then a else if 1 ≤ q then b else sInf { θ ∈ Icc a b | q ≤ initCDF f a θ }

@[simp]
lemma initQuantile_zero (f : ℝ → ℝ) (a b : ℝ) : initQuantile f a b 0 = a := by
  simp [initQuantile]

@[simp]
lemma initQuantile_one (f : ℝ → ℝ) (a b : ℝ) : initQuantile f a b 1 = b := by
  simp [initQuantile]

lemma initQuantile_mem_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1) {q : ℝ} (hq : q ∈ Icc 0 1) :
    initQuantile f a b q ∈ Icc a b ∧ initCDF f a (initQuantile f a b q) = q := by
  dsimp only [initQuantile]
  split_ifs with hq0 hq1
  · have : q = 0 := le_antisymm hq0 hq.1
    subst this
    exact ⟨left_mem_Icc.mpr hab.le, initCDF_self f a⟩
  · have : q = 1 := le_antisymm hq.2 hq1
    subst this
    exact ⟨right_mem_Icc.mpr hab.le, initCDF_right f a b hf_prob⟩
  · have hq_oo : q ∈ Ioo 0 1 := ⟨lt_of_not_ge hq0, lt_of_not_ge hq1⟩
    have hF_cont : ContinuousOn (initCDF f a) (Icc a b) := by
      simpa [uIcc_of_le hab.le] using continuousOn_initCDF hf_int
    have hq_mem_val : q ∈ Icc (initCDF f a a) (initCDF f a b) := by
      rw [initCDF_self, initCDF_right f a b hf_prob]
      exact Ioo_subset_Icc_self hq_oo
    obtain ⟨θ₀, hθ₀_icc, hθ₀_eq⟩ := intermediate_value_Icc hab.le hF_cont hq_mem_val
    have hS_ne : ({ θ ∈ Icc a b | q ≤ initCDF f a θ } : Set ℝ).Nonempty :=
      ⟨θ₀, hθ₀_icc, hθ₀_eq.ge⟩
    have hS_lb : ∀ θ ∈ ({ θ ∈ Icc a b | q ≤ initCDF f a θ } : Set ℝ), θ₀ ≤ θ := by
      intro θ hθ
      by_contra hlt
      have hlt' : θ < θ₀ := lt_of_not_ge hlt
      have hstrict := strictMonoOn_initCDF hab.le hf_int hf_pos hθ.1 hθ₀_icc hlt'
      linarith [hθ.2, hθ₀_eq]
    have h_le : sInf { θ ∈ Icc a b | q ≤ initCDF f a θ } ≤ θ₀ :=
      csInf_le ⟨a, fun _ h => h.1.1⟩ ⟨hθ₀_icc, hθ₀_eq.ge⟩
    have h_ge : θ₀ ≤ sInf { θ ∈ Icc a b | q ≤ initCDF f a θ } :=
      le_csInf hS_ne hS_lb
    have hs_eq : sInf { θ ∈ Icc a b | q ≤ initCDF f a θ } = θ₀ := le_antisymm h_le h_ge
    rw [hs_eq]
    exact ⟨hθ₀_icc, hθ₀_eq⟩

lemma initCDF_initQuantile {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1) {q : ℝ} (hq : q ∈ Icc 0 1) :
    initCDF f a (initQuantile f a b q) = q :=
  (initQuantile_mem_Icc hab hf_int hf_pos hf_prob hq).2

lemma initQuantile_initCDF {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1) {θ : ℝ} (hθ : θ ∈ Icc a b) :
    initQuantile f a b (initCDF f a θ) = θ := by
  have hF_mem := initCDF_mem_Icc hab.le hf_int (fun x hx => (hf_pos x hx).le) hf_prob hθ
  obtain ⟨hQ_mem, hFQ⟩ := initQuantile_mem_Icc hab hf_int hf_pos hf_prob hF_mem
  exact (strictMonoOn_initCDF hab.le hf_int hf_pos).injOn hQ_mem hθ hFQ

lemma strictMonoOn_initQuantile {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1) :
    StrictMonoOn (initQuantile f a b) (Icc 0 1) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  obtain ⟨hQ₁, hFQ₁⟩ := initQuantile_mem_Icc hab hf_int hf_pos hf_prob hq₁
  obtain ⟨hQ₂, hFQ₂⟩ := initQuantile_mem_Icc hab hf_int hf_pos hf_prob hq₂
  by_contra hge
  have hle : initQuantile f a b q₂ ≤ initQuantile f a b q₁ := le_of_not_gt hge
  have hF_le := monotoneOn_initCDF hab.le hf_int (fun x hx => (hf_pos x hx).le) hQ₂ hQ₁ hle
  linarith

lemma monotoneOn_initQuantile {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1) :
    MonotoneOn (initQuantile f a b) (Icc 0 1) :=
  (strictMonoOn_initQuantile hab hf_int hf_pos hf_prob).monotoneOn

lemma measure_map_initCDFClamped {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1) :
    Measure.map (initCDFClamped f a b)
      ((volume.restrict (Ioc a b)).withDensity (fun θ => ENNReal.ofReal (f θ))) =
      volume.restrict (Ioc 0 1) := by
  let F := initCDFClamped f a b
  let μ₀ := volume.restrict (Ioc a b)
  let μ_f := μ₀.withDensity (fun θ => ENNReal.ofReal (f θ))
  have hf_nn : ∀ θ ∈ Ioo a b, 0 ≤ f θ := fun θ hθ => (hf_pos θ hθ).le
  have hF_meas : Measurable F := measurable_initCDFClamped hab.le hf_int hf_nn hf_prob
  have hf_ioc : Integrable f μ₀ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hf_int
  have h_ae_oo : ∀ᵐ θ ∂μ₀, θ ∈ Ioo a b := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hneb : ∀ᵐ θ : ℝ, θ ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hneb] with θ hne hθ
    exact ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
  have hf_nn_ae : 0 ≤ᵐ[μ₀] f := h_ae_oo.mono fun θ hθ => hf_nn θ hθ
  have h_lintegral_ab : ∫⁻ θ in Ioc a b, ENNReal.ofReal (f θ) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_ioc hf_nn_ae]
    change ENNReal.ofReal (∫ θ in Ioc a b, f θ) = 1
    rw [← intervalIntegral.integral_of_le hab.le, hf_prob, ENNReal.ofReal_one]
  have h_μf_univ : μ_f univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact h_lintegral_ab
  have : IsFiniteMeasure μ_f := ⟨by rw [h_μf_univ]; exact ENNReal.one_lt_top⟩
  refine Measure.ext_of_Iic _ _ fun q => ?_
  rw [Measure.map_apply hF_meas measurableSet_Iic,
    withDensity_apply _ (hF_meas measurableSet_Iic)]
  rcases le_or_gt q 0 with hq0 | hq_pos
  · have h_empty : F ⁻¹' Iic q ∩ Ioc a b = ∅ := by
      ext θ
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false,
        not_and]
      intro hFq hθ1 hθ2
      have hθ_icc : θ ∈ Icc a b := ⟨hθ1.le, hθ2⟩
      have hF_eq : F θ = initCDF f a θ := initCDFClamped_eq_of_mem hab.le hf_prob hθ_icc
      have hlt : 0 < initCDF f a θ := by
        simpa [initCDF_self] using
          strictMonoOn_initCDF hab.le hf_int hf_pos (left_mem_Icc.mpr hab.le) hθ_icc hθ1
      linarith
    have h_lhs : ∫⁻ θ in F ⁻¹' Iic q, ENNReal.ofReal (f θ) ∂μ₀ = 0 := by
      rw [Measure.restrict_restrict (hF_meas measurableSet_Iic), h_empty, Measure.restrict_empty,
        lintegral_zero_measure]
    have h_rhs_empty : Iic q ∩ Ioc 0 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
      intro hx _; linarith
    rw [h_lhs, Measure.restrict_apply measurableSet_Iic, h_rhs_empty, measure_empty]
  · rcases le_or_gt 1 q with hq1 | hq_lt1
    · have h_eq : F ⁻¹' Iic q ∩ Ioc a b = Ioc a b := by
        ext θ
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        have hθ_icc : θ ∈ Icc a b := ⟨h.1.le, h.2⟩
        dsimp only [F]
        rw [initCDFClamped_eq_of_mem hab.le hf_prob hθ_icc]
        exact (initCDF_mem_Icc hab.le hf_int hf_nn hf_prob hθ_icc).2.trans hq1
      have h_lhs : ∫⁻ θ in F ⁻¹' Iic q, ENNReal.ofReal (f θ) ∂μ₀ = 1 := by
        rw [Measure.restrict_restrict (hF_meas measurableSet_Iic), h_eq]
        exact h_lintegral_ab
      have h_rhs_eq : Iic q ∩ Ioc 0 1 = Ioc 0 1 := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        exact ⟨fun h => h.2, fun h => ⟨h.2.trans hq1, h⟩⟩
      rw [h_lhs, Measure.restrict_apply measurableSet_Iic, h_rhs_eq, Real.volume_Ioc, sub_zero,
        ENNReal.ofReal_one]
    · obtain ⟨hθq_icc, hθq_eq⟩ :=
        initQuantile_mem_Icc hab hf_int hf_pos hf_prob ⟨hq_pos.le, hq_lt1.le⟩
      set θq := initQuantile f a b q
      have h_eq : F ⁻¹' Iic q ∩ Ioc a b = Ioc a θq := by
        ext θ
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
        constructor
        · rintro ⟨hFq, hθ1, hθ2⟩
          refine ⟨hθ1, ?_⟩
          have hθ_icc : θ ∈ Icc a b := ⟨hθ1.le, hθ2⟩
          change initCDFClamped f a b θ ≤ q at hFq
          rw [initCDFClamped_eq_of_mem hab.le hf_prob hθ_icc] at hFq
          by_contra hgt
          have hlt : θq < θ := lt_of_not_ge hgt
          have hF_lt := strictMonoOn_initCDF hab.le hf_int hf_pos hθq_icc hθ_icc hlt
          linarith
        · rintro ⟨hθ1, hθ2⟩
          have hθ_icc : θ ∈ Icc a b := ⟨hθ1.le, hθ2.trans hθq_icc.2⟩
          refine ⟨?_, hθ1, hθ_icc.2⟩
          dsimp only [F]
          rw [initCDFClamped_eq_of_mem hab.le hf_prob hθ_icc, ← hθq_eq]
          exact monotoneOn_initCDF hab.le hf_int hf_nn hθ_icc hθq_icc hθ2
      have hf_ioc' : IntegrableOn f (Ioc a b) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hf_int
      have hf_aθq : IntegrableOn f (Ioc a θq) volume :=
        hf_ioc'.mono_set (Ioc_subset_Ioc_right hθq_icc.2)
      have h_ae_oo' : ∀ᵐ θ ∂(volume.restrict (Ioc a θq)), θ ∈ Ioo a b := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hneb : ∀ᵐ θ : ℝ, θ ≠ b := by simp [ae_iff, measure_singleton]
        filter_upwards [hneb] with θ hne hθ
        exact ⟨hθ.1, lt_of_le_of_ne (hθ.2.trans hθq_icc.2) hne⟩
      have hf_nn_ae' : 0 ≤ᵐ[volume.restrict (Ioc a θq)] f := h_ae_oo'.mono fun θ hθ => hf_nn θ hθ
      have h_lhs : ∫⁻ θ in F ⁻¹' Iic q, ENNReal.ofReal (f θ) ∂μ₀ = ENNReal.ofReal q := by
        rw [Measure.restrict_restrict (hF_meas measurableSet_Iic), h_eq,
          ← ofReal_integral_eq_lintegral_ofReal hf_aθq hf_nn_ae',
          ← intervalIntegral.integral_of_le hθq_icc.1]
        change ENNReal.ofReal (initCDF f a θq) = ENNReal.ofReal q
        rw [hθq_eq]
      have h_rhs_eq : Iic q ∩ Ioc 0 1 = Ioc 0 q := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hq_lt1.le⟩⟩
      rw [h_lhs, Measure.restrict_apply measurableSet_Iic, h_rhs_eq, Real.volume_Ioc, sub_zero]

lemma integral_mul_comp_initCDF {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc 0 1))) :
    ∫ q in (0 : ℝ)..1, g q = ∫ θ in a..b, f θ * g (initCDF f a θ) := by
  let F := initCDFClamped f a b
  let μ₀ := volume.restrict (Ioc a b)
  let μ_f := μ₀.withDensity (fun θ => ENNReal.ofReal (f θ))
  have hf_nn : ∀ θ ∈ Ioo a b, 0 ≤ f θ := fun θ hθ => (hf_pos θ hθ).le
  have hF_meas : Measurable F := measurable_initCDFClamped hab.le hf_int hf_nn hf_prob
  have hmap := measure_map_initCDFClamped hab hf_int hf_pos hf_prob
  have hg_meas' : AEStronglyMeasurable g (Measure.map F μ_f) := by rwa [hmap]
  have h1 : ∫ q in (0 : ℝ)..1, g q = ∫ θ, g (F θ) ∂μ_f := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← hmap]
    exact integral_map hF_meas.aemeasurable hg_meas'
  have hf_aem : AEMeasurable (fun θ => ENNReal.ofReal (f θ)) μ₀ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      hf_int).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have h2 : ∫ θ, g (F θ) ∂μ_f = ∫ θ, (ENNReal.ofReal (f θ)).toReal * g (F θ) ∂μ₀ :=
    integral_withDensity_eq_integral_toReal_smul₀ hf_aem (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
  have h_ae_oo : ∀ᵐ θ ∂μ₀, θ ∈ Ioo a b := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hneb : ∀ᵐ θ : ℝ, θ ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hneb] with θ hne hθ
    exact ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
  have h_ae_eq : (fun θ => (ENNReal.ofReal (f θ)).toReal * g (F θ)) =ᵐ[μ₀]
      (fun θ => f θ * g (initCDF f a θ)) := by
    have h_ioc : ∀ᵐ θ ∂μ₀, θ ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc
    filter_upwards [h_ae_oo, h_ioc] with θ hθ_oo hθ_ioc
    dsimp only [F]
    rw [ENNReal.toReal_ofReal (hf_nn θ hθ_oo),
      initCDFClamped_eq_of_mem hab.le hf_prob ⟨hθ_ioc.1.le, hθ_ioc.2⟩]
  rw [h1, h2, integral_congr_ae h_ae_eq, ← intervalIntegral.integral_of_le hab.le]

lemma intervalIntegrable_mul_comp_initCDF {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1) {g : ℝ → ℝ}
    (hg_int : IntervalIntegrable g volume 0 1) :
    IntervalIntegrable (fun θ => f θ * g (initCDF f a θ)) volume a b := by
  let F := initCDFClamped f a b
  let μ₀ := volume.restrict (Ioc a b)
  let μ_f := μ₀.withDensity (fun θ => ENNReal.ofReal (f θ))
  have hf_nn : ∀ θ ∈ Ioo a b, 0 ≤ f θ := fun θ hθ => (hf_pos θ hθ).le
  have hF_meas : Measurable F := measurable_initCDFClamped hab.le hf_int hf_nn hf_prob
  have hmap := measure_map_initCDFClamped hab hf_int hf_pos hf_prob
  have hg_ioc : Integrable g (Measure.map F μ_f) := by
    rw [hmap]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg_int
  have h_comp_int : Integrable (fun θ => g (F θ)) μ_f :=
    (integrable_map_measure hg_ioc.aestronglyMeasurable hF_meas.aemeasurable).mp hg_ioc
  have hf_aem : AEMeasurable (fun θ => ENNReal.ofReal (f θ)) μ₀ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      hf_int).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have h_wd : Integrable (fun θ => (ENNReal.ofReal (f θ)).toReal * g (F θ)) μ₀ := by
    simpa only [smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul₀' hf_aem
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp h_comp_int
  have h_ae_oo : ∀ᵐ θ ∂μ₀, θ ∈ Ioo a b := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hneb : ∀ᵐ θ : ℝ, θ ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hneb] with θ hne hθ
    exact ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
  have h_ioc : ∀ᵐ θ ∂μ₀, θ ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc
  have h_ae_eq : (fun θ => (ENNReal.ofReal (f θ)).toReal * g (F θ)) =ᵐ[μ₀]
      (fun θ => f θ * g (initCDF f a θ)) := by
    filter_upwards [h_ae_oo, h_ioc] with θ hθ_oo hθ_ioc
    dsimp only [F]
    rw [ENNReal.toReal_ofReal (hf_nn θ hθ_oo),
      initCDFClamped_eq_of_mem hab.le hf_prob ⟨hθ_ioc.1.le, hθ_ioc.2⟩]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr (h_wd.congr h_ae_eq)

lemma integral_mul_comp_initCDF_prefix {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc 0 1)))
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc a b) :
    ∫ q in (0 : ℝ)..(initCDF f a θ₁), g q = ∫ θ in a..θ₁, f θ * g (initCDF f a θ) := by
  have hf_nn : ∀ θ ∈ Ioo a b, 0 ≤ f θ := fun θ hθ => (hf_pos θ hθ).le
  have hF_mem := initCDF_mem_Icc hab.le hf_int hf_nn hf_prob hθ₁
  let q₁ := initCDF f a θ₁
  let g' : ℝ → ℝ := (Iic q₁).indicator g
  have hg'_meas : AEStronglyMeasurable g' (volume.restrict (Ioc 0 1)) :=
    hg_meas.indicator measurableSet_Iic
  have h_all := integral_mul_comp_initCDF hab hf_int hf_pos hf_prob hg'_meas
  have h_lhs : ∫ q in (0 : ℝ)..1, g' q = ∫ q in (0 : ℝ)..q₁, g q := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le hF_mem.1]
    dsimp only [g']
    rw [setIntegral_indicator measurableSet_Iic,
      show Ioc 0 1 ∩ Iic q₁ = Ioc 0 q₁ by
        ext q
        simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3.trans hF_mem.2⟩, h3⟩⟩]
  have h_rhs : ∫ θ in a..b, f θ * g' (initCDF f a θ) = ∫ θ in a..θ₁, f θ * g (initCDF f a θ) := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hθ₁.1]
    have h_ae_eq : ∀ᵐ θ ∂(volume.restrict (Ioc a b)),
        f θ * g' (initCDF f a θ) = (Iic θ₁).indicator (fun θ => f θ * g (initCDF f a θ)) θ := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun θ hθ => ?_
      have hθ_icc : θ ∈ Icc a b := ⟨hθ.1.le, hθ.2⟩
      by_cases hle : θ ≤ θ₁
      · have hFle : initCDF f a θ ≤ q₁ := monotoneOn_initCDF hab.le hf_int hf_nn hθ_icc hθ₁ hle
        simp [g', Set.indicator, hle, hFle]
      · have hlt : θ₁ < θ := lt_of_not_ge hle
        have hFgt : q₁ < initCDF f a θ := strictMonoOn_initCDF hab.le hf_int hf_pos hθ₁ hθ_icc hlt
        simp [g', Set.indicator, hle, not_le_of_gt hFgt]
    rw [setIntegral_congr_ae measurableSet_Ioc (by
      rw [ae_restrict_iff' measurableSet_Ioc] at h_ae_eq; exact h_ae_eq),
      setIntegral_indicator measurableSet_Iic,
      show Ioc a b ∩ Iic θ₁ = Ioc a θ₁ by
        ext θ
        simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3.trans hθ₁.2⟩, h3⟩⟩]
  rw [← h_lhs, ← h_rhs, h_all]

end InitialTypeDistribution

section DynamicVirtualSurplus

variable {T : ℕ} {X E : Type*} [MeasurableSpace E]

/-- Expected gross agent surplus conditional on initial type `θ₁`:
`E[ ∑_t δ^t u_t(θ_t, x_t(θ)) | θ₀ = θ₁ ]`. -/
noncomputable def expectedAgentSurplus (env : DynamicEnv T X E)
    (alloc : Fin T → (Fin T → ℝ) → X) (μ : Measure (Fin T → E)) (hT : 0 < T) (θ₁ : ℝ) : ℝ :=
  ∫ ε, ∑ t : Fin T,
    env.δ ^ (t : ℕ) * env.u t (typePath env.φ hT θ₁ ε t) (alloc t (typePath env.φ hT θ₁ ε)) ∂μ

/-- Expected principal flow payoff/cost conditional on initial type `θ₁`:
`E[ ∑_t δ^t v_P t (θ_t, x_t(θ)) | θ₀ = θ₁ ]`. -/
noncomputable def expectedPrincipalFlow (env : DynamicEnv T X E)
    (vP : Fin T → ℝ → X → ℝ) (alloc : Fin T → (Fin T → ℝ) → X)
    (μ : Measure (Fin T → E)) (hT : 0 < T) (θ₁ : ℝ) : ℝ :=
  ∫ ε, ∑ t : Fin T,
    env.δ ^ (t : ℕ) * vP t (typePath env.φ hT θ₁ ε t) (alloc t (typePath env.φ hT θ₁ ε)) ∂μ

/-- Expected transfer conditional on initial type `θ₁`: `E[ p(θ) | θ₀ = θ₁ ]`. -/
noncomputable def expectedTransfer (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (μ : Measure (Fin T → E)) (hT : 0 < T) (θ₁ : ℝ) : ℝ :=
  ∫ ε, mech.transfer (typePath env.φ hT θ₁ ε) ∂μ

/-- Ex-ante expected principal revenue `∫ θ₁ in a..b, f θ₁ * E[ p(θ) | θ₀ = θ₁ ]`. -/
noncomputable def expectedRevenue (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (μ : Measure (Fin T → E)) (hT : 0 < T) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ θ₁ in a..b, f θ₁ * expectedTransfer env mech μ hT θ₁

/-- Ex-ante expected principal profit `∫ θ₁ in a..b, f θ₁ * E[ p(θ) + ∑_t δ^t v_P t | θ₀ = θ₁ ]`. -/
noncomputable def expectedProfit (env : DynamicEnv T X E) (vP : Fin T → ℝ → X → ℝ)
    (mech : DynamicMechanism T X) (μ : Measure (Fin T → E)) (hT : 0 < T)
    (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ θ₁ in a..b, f θ₁ *
    (expectedTransfer env mech μ hT θ₁ + expectedPrincipalFlow env vP mech.alloc μ hT θ₁)

lemma expectedProfit_zero_eq_expectedRevenue (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (μ : Measure (Fin T → E)) (hT : 0 < T) (f : ℝ → ℝ) (a b : ℝ) :
    expectedProfit env (fun _ _ _ => 0) mech μ hT f a b = expectedRevenue env mech μ hT f a b := by
  simp [expectedProfit, expectedPrincipalFlow, expectedRevenue]

/-- Period-`t` pathwise dynamic virtual surplus along `(θ₁, ε)` for action `x_t`:
`u_t(θ_t, x_t) + v_P_t(θ_t, x_t) - ((1 - F(θ₁)) / f(θ₁)) * ∂_{θ_t} u_t(θ_t, x_t) * I_0^t`. -/
noncomputable def periodDynamicVirtualSurplus (env : DynamicEnv T X E)
    (vP : Fin T → ℝ → X → ℝ) (f : ℝ → ℝ) (a : ℝ) (hT : 0 < T)
    (θ₁ : ℝ) (ε : Fin T → E) (t : Fin T) (x_t : X) : ℝ :=
  let θ := typePath env.φ hT θ₁ ε
  env.u t (θ t) x_t + vP t (θ t) x_t -
    invHazardRate f a θ₁ * env.uθ t (θ t) x_t * pathIRF env.φ θ ε ⟨0, hT⟩ t

/-- Total discounted pathwise dynamic virtual surplus along `(θ₁, ε)` for `alloc`. -/
noncomputable def pathDynamicVirtualSurplus (env : DynamicEnv T X E)
    (vP : Fin T → ℝ → X → ℝ) (f : ℝ → ℝ) (a : ℝ) (hT : 0 < T)
    (alloc : Fin T → (Fin T → ℝ) → X) (θ₁ : ℝ) (ε : Fin T → E) : ℝ :=
  let θ := typePath env.φ hT θ₁ ε
  ∑ t : Fin T, env.δ ^ (t : ℕ) * periodDynamicVirtualSurplus env vP f a hT θ₁ ε t (alloc t θ)

/-- Expected dynamic virtual surplus conditional on initial type `θ₁`. -/
noncomputable def expectedDynamicVirtualSurplus (env : DynamicEnv T X E)
    (vP : Fin T → ℝ → X → ℝ) (f : ℝ → ℝ) (a : ℝ) (μ : Measure (Fin T → E)) (hT : 0 < T)
    (alloc : Fin T → (Fin T → ℝ) → X) (θ₁ : ℝ) : ℝ :=
  ∫ ε, pathDynamicVirtualSurplus env vP f a hT alloc θ₁ ε ∂μ

/-- Ex-ante expected dynamic virtual surplus `∫ θ₁ in a..b, f θ₁ * E[ VS | θ₀ = θ₁ ]`. -/
noncomputable def totalDynamicVirtualSurplus (env : DynamicEnv T X E)
    (vP : Fin T → ℝ → X → ℝ) (f : ℝ → ℝ) (a b : ℝ) (μ : Measure (Fin T → E)) (hT : 0 < T)
    (alloc : Fin T → (Fin T → ℝ) → X) : ℝ :=
  ∫ θ₁ in a..b, f θ₁ * expectedDynamicVirtualSurplus env vP f a μ hT alloc θ₁

/-- Initial-type static Myerson virtual value `θ₁ - (1 - F(θ₁)) / f(θ₁)`. -/
noncomputable def myersonVirtualValue (f : ℝ → ℝ) (a θ₁ : ℝ) : ℝ :=
  θ₁ - invHazardRate f a θ₁

/-- Dynamic virtual value in the separable linear payoff environment (`u_t(θ_t, x_t) = θ_t * x_t`):
`J_t(θ₁, ε) = θ_t(θ₁, ε) - ((1 - F(θ₁)) / f(θ₁)) * I_0^t(θ₁, ε)`. -/
noncomputable def dynamicVirtualValue (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (f : ℝ → ℝ) (a : ℝ) (hT : 0 < T) (θ₁ : ℝ) (ε : Fin T → E) (t : Fin T) : ℝ :=
  let θ := typePath φ hT θ₁ ε
  θ t - invHazardRate f a θ₁ * pathIRF φ θ ε ⟨0, hT⟩ t

omit [MeasurableSpace E] in
lemma periodDynamicVirtualSurplus_linearEnv (δ : ℝ)
    (φ : Fin T → (Fin T → ℝ) → E → ℝ) (vP : Fin T → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ) (a : ℝ) (hT : 0 < T) (θ₁ : ℝ) (ε : Fin T → E) (t : Fin T) (x_t : ℝ) :
    periodDynamicVirtualSurplus (linearEnv T δ φ) vP f a hT θ₁ ε t x_t =
      dynamicVirtualValue φ f a hT θ₁ ε t * x_t + vP t (typePath φ hT θ₁ ε t) x_t := by
  simp only [periodDynamicVirtualSurplus, dynamicVirtualValue, linearEnv]
  ring

end DynamicVirtualSurplus

section VirtualSurplusRepresentation

variable {T : ℕ} {X E : Type*} [MeasurableSpace E]

lemma mechanismValue_eq_surplus_sub_transfer (env : DynamicEnv T X E)
    (mech : DynamicMechanism T X) (μ : Measure (Fin T → E)) (hT : 0 < T) (θ₁ : ℝ)
    (hsurp_int : Integrable (fun ε =>
      pathSurplus env mech (typePath env.φ hT θ₁ ε) (typePath env.φ hT θ₁ ε)) μ)
    (hpay_int : Integrable (fun ε => mech.transfer (typePath env.φ hT θ₁ ε)) μ) :
    mechanismValue env mech μ hT θ₁ =
      expectedAgentSurplus env mech.alloc μ hT θ₁ - expectedTransfer env mech μ hT θ₁ := by
  simp only [mechanismValue, mimicExpectedPayoff, pathPayoff, expectedAgentSurplus,
    expectedTransfer]
  exact integral_sub hsurp_int hpay_int

/-- Division-free dynamic virtual surplus representation of expected profit via Fubini
interchange (`integral_mul_primitive`) and Theorem 1 (`dynamic_envelope_theorem`). -/
theorem profit_eq_virtual_surplus_integral
    {env : DynamicEnv T X E} {vP : Fin T → ℝ → X → ℝ} {mech : DynamicMechanism T X}
    {μ : Measure (Fin T → E)} {hT : 0 < T} {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_int : IntervalIntegrable f volume a b) (hf_prob : ∫ s in a..b, f s = 1)
    (reg : ContEnvelopeReg env mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b)
    (hic : MimicIC env mech μ hT a b)
    (hsurp_int : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => pathSurplus env mech (typePath env.φ hT θ₁ ε)
        (typePath env.φ hT θ₁ ε)) μ)
    (hpay_int : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => mech.transfer (typePath env.φ hT θ₁ ε)) μ)
    (hf_surp_int : IntervalIntegrable
      (fun θ₁ => f θ₁ * expectedAgentSurplus env mech.alloc μ hT θ₁) volume a b)
    (hf_vP_int : IntervalIntegrable
      (fun θ₁ => f θ₁ * expectedPrincipalFlow env vP mech.alloc μ hT θ₁) volume a b) :
    expectedProfit env vP mech μ hT f a b =
      (∫ θ₁ in a..b,
        (f θ₁ * (expectedAgentSurplus env mech.alloc μ hT θ₁ +
            expectedPrincipalFlow env vP mech.alloc μ hT θ₁) -
          initSurvival f a θ₁ * dynamicEnvelopeIntegrand env mech μ hT θ₁)) -
      mechanismValue env mech μ hT a := by
  let D := dynamicEnvelopeIntegrand env mech μ hT
  have h_env_b := dynamic_envelope_theorem reg hic (right_mem_Icc.mpr hab)
  have hD_int : IntervalIntegrable D volume a b := h_env_b.1
  have h_env : ∀ θ₁ ∈ Icc a b,
      mechanismValue env mech μ hT θ₁ =
        mechanismValue env mech μ hT a + ∫ s in a..θ₁, D s :=
    fun θ₁ hθ₁ => (dynamic_envelope_theorem reg hic hθ₁).2
  have h_prim_cont : ContinuousOn (fun θ₁ => ∫ s in a..θ₁, D s) (Icc a b) := by
    simpa [uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hD_int left_mem_uIcc
  have h_V_cont : ContinuousOn (fun θ₁ => mechanismValue env mech μ hT a + ∫ s in a..θ₁, D s)
      (Icc a b) :=
    continuousOn_const.add h_prim_cont
  have hf_prim_int : IntervalIntegrable (fun θ₁ => f θ₁ * ∫ s in a..θ₁, D s) volume a b := by
    rw [← uIcc_of_le hab] at h_prim_cont
    exact hf_int.mul_continuousOn h_prim_cont
  have hf_V_int : IntervalIntegrable (fun θ₁ => f θ₁ * mechanismValue env mech μ hT θ₁)
      volume a b := by
    have hcongr : EqOn (fun θ₁ => f θ₁ * (mechanismValue env mech μ hT a + ∫ s in a..θ₁, D s))
        (fun θ₁ => f θ₁ * mechanismValue env mech μ hT θ₁) (Ioc a b) := by
      intro θ₁ hθ₁
      dsimp only
      rw [h_env θ₁ ⟨hθ₁.1.le, hθ₁.2⟩]
    have hf_V_aux : IntervalIntegrable
        (fun θ₁ => f θ₁ * (mechanismValue env mech μ hT a + ∫ s in a..θ₁, D s)) volume a b := by
      rw [← uIcc_of_le hab] at h_V_cont
      exact hf_int.mul_continuousOn h_V_cont
    refine hf_V_aux.congr ?_
    rwa [uIoc_of_le hab]
  have h_surv_D_int : IntervalIntegrable (fun θ₁ => initSurvival f a θ₁ * D θ₁) volume a b := by
    have hG_cont : ContinuousOn (initSurvival f a) (uIcc a b) := continuousOn_initSurvival hf_int
    exact hD_int.continuousOn_mul hG_cont
  have h_integrand_eq : ∀ θ₁ ∈ Icc a b,
      f θ₁ * (expectedTransfer env mech μ hT θ₁ + expectedPrincipalFlow env vP mech.alloc μ hT θ₁) =
      f θ₁ * (expectedAgentSurplus env mech.alloc μ hT θ₁ +
        expectedPrincipalFlow env vP mech.alloc μ hT θ₁) -
      f θ₁ * mechanismValue env mech μ hT θ₁ := by
    intro θ₁ hθ₁
    have hV := mechanismValue_eq_surplus_sub_transfer env mech μ hT θ₁
      (hsurp_int θ₁ hθ₁) (hpay_int θ₁ hθ₁)
    rw [hV]
    ring
  have hf_tot_int : IntervalIntegrable
      (fun θ₁ => f θ₁ * (expectedAgentSurplus env mech.alloc μ hT θ₁ +
        expectedPrincipalFlow env vP mech.alloc μ hT θ₁)) volume a b := by
    have heq : (fun θ₁ => f θ₁ * (expectedAgentSurplus env mech.alloc μ hT θ₁ +
        expectedPrincipalFlow env vP mech.alloc μ hT θ₁)) =
        (fun θ₁ => f θ₁ * expectedAgentSurplus env mech.alloc μ hT θ₁ +
          f θ₁ * expectedPrincipalFlow env vP mech.alloc μ hT θ₁) := by
      ext θ₁; ring
    rw [heq]
    exact hf_surp_int.add hf_vP_int
  have h_profit_split :
      expectedProfit env vP mech μ hT f a b =
        (∫ θ₁ in a..b, f θ₁ * (expectedAgentSurplus env mech.alloc μ hT θ₁ +
          expectedPrincipalFlow env vP mech.alloc μ hT θ₁)) -
        ∫ θ₁ in a..b, f θ₁ * mechanismValue env mech μ hT θ₁ := by
    dsimp only [expectedProfit]
    have h_eq_uicc : EqOn
        (fun θ₁ => f θ₁ * (expectedTransfer env mech μ hT θ₁ +
          expectedPrincipalFlow env vP mech.alloc μ hT θ₁))
        (fun θ₁ => f θ₁ * (expectedAgentSurplus env mech.alloc μ hT θ₁ +
          expectedPrincipalFlow env vP mech.alloc μ hT θ₁) -
          f θ₁ * mechanismValue env mech μ hT θ₁) (uIcc a b) := by
      intro θ₁ hθ₁
      rw [uIcc_of_le hab] at hθ₁
      exact h_integrand_eq θ₁ hθ₁
    rw [intervalIntegral.integral_congr h_eq_uicc, intervalIntegral.integral_sub hf_tot_int hf_V_int]
  have h_fV_calc :
      ∫ θ₁ in a..b, f θ₁ * mechanismValue env mech μ hT θ₁ =
        mechanismValue env mech μ hT a + ∫ θ₁ in a..b, initSurvival f a θ₁ * D θ₁ := by
    have h_eq_uicc : EqOn (fun θ₁ => f θ₁ * mechanismValue env mech μ hT θ₁)
        (fun θ₁ => f θ₁ * mechanismValue env mech μ hT a + f θ₁ * ∫ s in a..θ₁, D s) (uIcc a b) := by
      intro θ₁ hθ₁
      rw [uIcc_of_le hab] at hθ₁
      dsimp only
      rw [h_env θ₁ hθ₁]
      ring
    rw [intervalIntegral.integral_congr h_eq_uicc,
      intervalIntegral.integral_add (hf_int.mul_const _) hf_prim_int,
      intervalIntegral.integral_mul_const, hf_prob, one_mul,
      integral_mul_primitive hab hf_int hD_int]
    congr 1
    refine intervalIntegral.integral_congr fun θ₁ hθ₁ => ?_
    rw [uIcc_of_le hab] at hθ₁
    rw [← initSurvival_eq_integral hf_int hf_prob hθ₁, mul_comm]
  have hsub := intervalIntegral.integral_sub hf_tot_int h_surv_D_int
  linarith

/-- Division-free dynamic virtual surplus representation of expected principal revenue. -/
theorem revenue_eq_virtual_surplus_integral
    {env : DynamicEnv T X E} {mech : DynamicMechanism T X}
    {μ : Measure (Fin T → E)} {hT : 0 < T} {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_int : IntervalIntegrable f volume a b) (hf_prob : ∫ s in a..b, f s = 1)
    (reg : ContEnvelopeReg env mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b)
    (hic : MimicIC env mech μ hT a b)
    (hsurp_int : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => pathSurplus env mech (typePath env.φ hT θ₁ ε)
        (typePath env.φ hT θ₁ ε)) μ)
    (hpay_int : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => mech.transfer (typePath env.φ hT θ₁ ε)) μ)
    (hf_surp_int : IntervalIntegrable
      (fun θ₁ => f θ₁ * expectedAgentSurplus env mech.alloc μ hT θ₁) volume a b) :
    expectedRevenue env mech μ hT f a b =
      (∫ θ₁ in a..b,
        (f θ₁ * expectedAgentSurplus env mech.alloc μ hT θ₁ -
          initSurvival f a θ₁ * dynamicEnvelopeIntegrand env mech μ hT θ₁)) -
      mechanismValue env mech μ hT a := by
  have h := profit_eq_virtual_surplus_integral (vP := fun _ _ _ => 0) hab hf_int hf_prob reg hic
    hsurp_int hpay_int hf_surp_int (by simp [expectedPrincipalFlow])
  simpa only [expectedProfit_zero_eq_expectedRevenue, expectedPrincipalFlow, mul_zero,
    Finset.sum_const_zero, integral_zero, add_zero] using h

/-- Hazard-rate dynamic virtual surplus representation of expected principal profit:
`E[profit] = E[ ∑_t δ^t (u_t + v_P_t - ((1 - F)/f) ∂_{θ_t} u_t I_0^t) ] - V(a)`. -/
theorem profit_eq_totalDynamicVirtualSurplus
    {env : DynamicEnv T X E} {vP : Fin T → ℝ → X → ℝ} {mech : DynamicMechanism T X}
    {μ : Measure (Fin T → E)} {hT : 0 < T} {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_int : IntervalIntegrable f volume a b) (hf_prob : ∫ s in a..b, f s = 1)
    (hf_nz : ∀ᵐ θ₁, θ₁ ∈ Ioc a b → f θ₁ ≠ 0)
    (reg : ContEnvelopeReg env mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b)
    (hic : MimicIC env mech μ hT a b)
    (hsurp_int : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => pathSurplus env mech (typePath env.φ hT θ₁ ε)
        (typePath env.φ hT θ₁ ε)) μ)
    (hvP_int : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => ∑ t : Fin T, env.δ ^ (t : ℕ) *
        vP t (typePath env.φ hT θ₁ ε t) (mech.alloc t (typePath env.φ hT θ₁ ε))) μ)
    (hD_eps_int : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => ∑ t : Fin T, env.δ ^ (t : ℕ) *
        env.uθ t (typePath env.φ hT θ₁ ε t) (mech.alloc t (typePath env.φ hT θ₁ ε)) *
        pathIRF env.φ (typePath env.φ hT θ₁ ε) ε ⟨0, hT⟩ t) μ)
    (hpay_int : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => mech.transfer (typePath env.φ hT θ₁ ε)) μ)
    (hf_surp_int : IntervalIntegrable
      (fun θ₁ => f θ₁ * expectedAgentSurplus env mech.alloc μ hT θ₁) volume a b)
    (hf_vP_int : IntervalIntegrable
      (fun θ₁ => f θ₁ * expectedPrincipalFlow env vP mech.alloc μ hT θ₁) volume a b) :
    expectedProfit env vP mech μ hT f a b =
      totalDynamicVirtualSurplus env vP f a b μ hT mech.alloc -
        mechanismValue env mech μ hT a := by
  rw [profit_eq_virtual_surplus_integral hab hf_int hf_prob reg hic hsurp_int hpay_int
    hf_surp_int hf_vP_int]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hab]
  filter_upwards [hf_nz] with θ₁ hnz hθ₁_ioc
  have hθ₁ : θ₁ ∈ Icc a b := ⟨hθ₁_ioc.1.le, hθ₁_ioc.2⟩
  have hf_ne : f θ₁ ≠ 0 := hnz hθ₁_ioc
  have h_vs_eq :
      expectedDynamicVirtualSurplus env vP f a μ hT mech.alloc θ₁ =
        expectedAgentSurplus env mech.alloc μ hT θ₁ +
        expectedPrincipalFlow env vP mech.alloc μ hT θ₁ -
        invHazardRate f a θ₁ * dynamicEnvelopeIntegrand env mech μ hT θ₁ := by
    dsimp only [expectedDynamicVirtualSurplus, expectedAgentSurplus, expectedPrincipalFlow,
      dynamicEnvelopeIntegrand]
    have hsurp' : Integrable (fun ε => ∑ t : Fin T,
        env.δ ^ (t : ℕ) * env.u t (typePath env.φ hT θ₁ ε t)
          (mech.alloc t (typePath env.φ hT θ₁ ε))) μ := by
      simpa only [pathSurplus] using hsurp_int θ₁ hθ₁
    have h12 : Integrable (fun ε =>
        (∑ t : Fin T, env.δ ^ (t : ℕ) * env.u t (typePath env.φ hT θ₁ ε t)
          (mech.alloc t (typePath env.φ hT θ₁ ε))) +
        (∑ t : Fin T, env.δ ^ (t : ℕ) * vP t (typePath env.φ hT θ₁ ε t)
          (mech.alloc t (typePath env.φ hT θ₁ ε)))) μ :=
      hsurp'.add (hvP_int θ₁ hθ₁)
    have h3 : Integrable (fun ε => invHazardRate f a θ₁ * ∑ t : Fin T,
        env.δ ^ (t : ℕ) * env.uθ t (typePath env.φ hT θ₁ ε t)
          (mech.alloc t (typePath env.φ hT θ₁ ε)) *
        pathIRF env.φ (typePath env.φ hT θ₁ ε) ε ⟨0, hT⟩ t) μ :=
      (hD_eps_int θ₁ hθ₁).const_mul _
    rw [← integral_add hsurp' (hvP_int θ₁ hθ₁),
      ← integral_const_mul (invHazardRate f a θ₁),
      ← integral_sub h12 h3]
    refine integral_congr_ae (Eventually.of_forall fun ε => ?_)
    dsimp only [pathDynamicVirtualSurplus, periodDynamicVirtualSurplus]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [h_vs_eq, mul_sub]
  have h_inv_cancel :
      f θ₁ * (invHazardRate f a θ₁ * dynamicEnvelopeIntegrand env mech μ hT θ₁) =
        initSurvival f a θ₁ * dynamicEnvelopeIntegrand env mech μ hT θ₁ := by
    rw [invHazardRate, ← mul_assoc, mul_div_cancel₀ _ hf_ne]
  rw [h_inv_cancel]

/-- Hazard-rate dynamic virtual surplus representation of expected principal revenue. -/
theorem revenue_eq_totalDynamicVirtualSurplus
    {env : DynamicEnv T X E} {mech : DynamicMechanism T X}
    {μ : Measure (Fin T → E)} {hT : 0 < T} {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_int : IntervalIntegrable f volume a b) (hf_prob : ∫ s in a..b, f s = 1)
    (hf_nz : ∀ᵐ θ₁, θ₁ ∈ Ioc a b → f θ₁ ≠ 0)
    (reg : ContEnvelopeReg env mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b)
    (hic : MimicIC env mech μ hT a b)
    (hsurp_int : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => pathSurplus env mech (typePath env.φ hT θ₁ ε)
        (typePath env.φ hT θ₁ ε)) μ)
    (hD_eps_int : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => ∑ t : Fin T, env.δ ^ (t : ℕ) *
        env.uθ t (typePath env.φ hT θ₁ ε t) (mech.alloc t (typePath env.φ hT θ₁ ε)) *
        pathIRF env.φ (typePath env.φ hT θ₁ ε) ε ⟨0, hT⟩ t) μ)
    (hpay_int : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => mech.transfer (typePath env.φ hT θ₁ ε)) μ)
    (hf_surp_int : IntervalIntegrable
      (fun θ₁ => f θ₁ * expectedAgentSurplus env mech.alloc μ hT θ₁) volume a b) :
    expectedRevenue env mech μ hT f a b =
      totalDynamicVirtualSurplus env (fun _ _ _ => 0) f a b μ hT mech.alloc -
        mechanismValue env mech μ hT a := by
  have h := profit_eq_totalDynamicVirtualSurplus (vP := fun _ _ _ => 0) hab hf_int hf_prob hf_nz
    reg hic hsurp_int (fun _ _ => by simp) hD_eps_int hpay_int hf_surp_int
    (by simp [expectedPrincipalFlow])
  simpa only [expectedProfit_zero_eq_expectedRevenue] using h

/-- `DynamicIC` + `ShockRecoverable` version of `revenue_eq_totalDynamicVirtualSurplus`. -/
theorem revenue_eq_totalDynamicVirtualSurplus_of_dynamicIC
    {env : DynamicEnv T X E} {mech : DynamicMechanism T X}
    {μ : Measure (Fin T → E)} {hT : 0 < T} {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_int : IntervalIntegrable f volume a b) (hf_prob : ∫ s in a..b, f s = 1)
    (hf_nz : ∀ᵐ θ₁, θ₁ ∈ Ioc a b → f θ₁ ≠ 0)
    (reg : ContEnvelopeReg env mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b)
    (hrec : ShockRecoverable env.φ hT a b)
    (hic : DynamicIC env mech μ hT a b)
    (hsurp_int : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => pathSurplus env mech (typePath env.φ hT θ₁ ε)
        (typePath env.φ hT θ₁ ε)) μ)
    (hD_eps_int : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => ∑ t : Fin T, env.δ ^ (t : ℕ) *
        env.uθ t (typePath env.φ hT θ₁ ε t) (mech.alloc t (typePath env.φ hT θ₁ ε)) *
        pathIRF env.φ (typePath env.φ hT θ₁ ε) ε ⟨0, hT⟩ t) μ)
    (hpay_int : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => mech.transfer (typePath env.φ hT θ₁ ε)) μ)
    (hf_surp_int : IntervalIntegrable
      (fun θ₁ => f θ₁ * expectedAgentSurplus env mech.alloc μ hT θ₁) volume a b) :
    expectedRevenue env mech μ hT f a b =
      totalDynamicVirtualSurplus env (fun _ _ _ => 0) f a b μ hT mech.alloc -
        mechanismValue env mech μ hT a := by
  have hint_pair : ∀ θ₀ ∈ Icc a b, ∀ r₀ ∈ Icc a b,
      Integrable (fun ε => pathPayoff env mech (typePath env.φ hT θ₀ ε)
        (typePath env.φ hT r₀ ε)) μ := by
    intro θ₀ hθ₀ r₀ hr₀
    simpa only [typePath, contPayoff_zero_eq_pathPayoff] using reg.hF_int r₀ hr₀ θ₀ hθ₀
  exact revenue_eq_totalDynamicVirtualSurplus hab hf_int hf_prob hf_nz reg
    (dynamicIC_implies_mimicIC env mech μ hT a b hrec hint_pair hic)
    hsurp_int hD_eps_int hpay_int hf_surp_int

end VirtualSurplusRepresentation

section Theorem4Regular

variable {T : ℕ} {X E : Type*} [MeasurableSpace E]

/-- Regularity / integrability package for evaluating expected virtual surplus and profit of a
mechanism `mech` over `[a, b]`. -/
structure OptimalMechIntegrability (env : DynamicEnv T X E) (vP : Fin T → ℝ → X → ℝ)
    (mech : DynamicMechanism T X) (μ : Measure (Fin T → E)) (hT : 0 < T)
    (f : ℝ → ℝ) (a b : ℝ) : Prop where
  hsurp_int : ∀ θ₁ ∈ Icc a b,
    Integrable (fun ε => pathSurplus env mech (typePath env.φ hT θ₁ ε)
      (typePath env.φ hT θ₁ ε)) μ
  hvP_int : ∀ θ₁ ∈ Icc a b,
    Integrable (fun ε => ∑ t : Fin T, env.δ ^ (t : ℕ) *
      vP t (typePath env.φ hT θ₁ ε t) (mech.alloc t (typePath env.φ hT θ₁ ε))) μ
  hD_eps_int : ∀ θ₁ ∈ Icc a b,
    Integrable (fun ε => ∑ t : Fin T, env.δ ^ (t : ℕ) *
      env.uθ t (typePath env.φ hT θ₁ ε t) (mech.alloc t (typePath env.φ hT θ₁ ε)) *
      pathIRF env.φ (typePath env.φ hT θ₁ ε) ε ⟨0, hT⟩ t) μ
  hpay_int : ∀ θ₁ ∈ Icc a b,
    Integrable (fun ε => mech.transfer (typePath env.φ hT θ₁ ε)) μ
  hf_surp_int : IntervalIntegrable
    (fun θ₁ => f θ₁ * expectedAgentSurplus env mech.alloc μ hT θ₁) volume a b
  hf_vP_int : IntervalIntegrable
    (fun θ₁ => f θ₁ * expectedPrincipalFlow env vP mech.alloc μ hT θ₁) volume a b
  hf_vs_int : IntervalIntegrable
    (fun θ₁ => f θ₁ * expectedDynamicVirtualSurplus env vP f a μ hT mech.alloc θ₁) volume a b

lemma integrable_pathDynamicVirtualSurplus
    {env : DynamicEnv T X E} {vP : Fin T → ℝ → X → ℝ}
    {mech : DynamicMechanism T X} {μ : Measure (Fin T → E)} {hT : 0 < T}
    {f : ℝ → ℝ} {a θ₁ : ℝ}
    (hsurp : Integrable (fun ε => pathSurplus env mech (typePath env.φ hT θ₁ ε)
      (typePath env.φ hT θ₁ ε)) μ)
    (hvP : Integrable (fun ε => ∑ t : Fin T, env.δ ^ (t : ℕ) *
      vP t (typePath env.φ hT θ₁ ε t) (mech.alloc t (typePath env.φ hT θ₁ ε))) μ)
    (hD : Integrable (fun ε => ∑ t : Fin T, env.δ ^ (t : ℕ) *
      env.uθ t (typePath env.φ hT θ₁ ε t) (mech.alloc t (typePath env.φ hT θ₁ ε)) *
      pathIRF env.φ (typePath env.φ hT θ₁ ε) ε ⟨0, hT⟩ t) μ) :
    Integrable (fun ε => pathDynamicVirtualSurplus env vP f a hT mech.alloc θ₁ ε) μ := by
  dsimp only [pathDynamicVirtualSurplus, periodDynamicVirtualSurplus]
  have h_eq : (fun ε => ∑ t : Fin T, env.δ ^ (t : ℕ) *
      (env.u t (typePath env.φ hT θ₁ ε t) (mech.alloc t (typePath env.φ hT θ₁ ε)) +
        vP t (typePath env.φ hT θ₁ ε t) (mech.alloc t (typePath env.φ hT θ₁ ε)) -
        invHazardRate f a θ₁ *
          env.uθ t (typePath env.φ hT θ₁ ε t) (mech.alloc t (typePath env.φ hT θ₁ ε)) *
          pathIRF env.φ (typePath env.φ hT θ₁ ε) ε ⟨0, hT⟩ t)) =
      (fun ε => pathSurplus env mech (typePath env.φ hT θ₁ ε) (typePath env.φ hT θ₁ ε) +
        (∑ t : Fin T, env.δ ^ (t : ℕ) *
          vP t (typePath env.φ hT θ₁ ε t) (mech.alloc t (typePath env.φ hT θ₁ ε))) -
        invHazardRate f a θ₁ * (∑ t : Fin T, env.δ ^ (t : ℕ) *
          env.uθ t (typePath env.φ hT θ₁ ε t) (mech.alloc t (typePath env.φ hT θ₁ ε)) *
          pathIRF env.φ (typePath env.φ hT θ₁ ε) ε ⟨0, hT⟩ t)) := by
    ext ε
    dsimp only [pathSurplus]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [h_eq]
  exact (hsurp.add hvP).sub (hD.const_mul _)

/-- **Theorem 4 (Regular Case — Pointwise Optimality of Dynamic Virtual Surplus Maximizer)**
(Pavan, Segal & Toikka 2014):
Among all feasible mechanisms satisfying mimicking IC, envelope regularity, and lowest-type IR
(`0 ≤ V(a)`), any mechanism `mechStar` that is mimicking-IC, binds lowest-type IR (`V*(a) = 0`),
and pointwise maximizes `periodDynamicVirtualSurplus` maximizes ex-ante expected principal profit
(and expected revenue when `vP = 0`). -/
theorem optimal_dynamic_mechanism_regular
    {env : DynamicEnv T X E} {vP : Fin T → ℝ → X → ℝ}
    {mechStar mech : DynamicMechanism T X} {X_set : Fin T → Set X}
    {μ : Measure (Fin T → E)} {hT : 0 < T} {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hδ : 0 ≤ env.δ)
    (hf_int : IntervalIntegrable f volume a b)
    (hf_nonneg : ∀ θ₁ ∈ Ioc a b, 0 ≤ f θ₁)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hf_nz : ∀ᵐ θ₁, θ₁ ∈ Ioc a b → f θ₁ ≠ 0)
    (regStar : ContEnvelopeReg env mechStar ⟨0, hT⟩ mechStar.transfer μ (fun _ => 0) a b)
    (hicStar : MimicIC env mechStar μ hT a b)
    (hirStar : mechanismValue env mechStar μ hT a = 0)
    (hintStar : OptimalMechIntegrability env vP mechStar μ hT f a b)
    (hopt : ∀ θ₁ ∈ Icc a b, ∀ ε : Fin T → E, ∀ t : Fin T, ∀ x ∈ X_set t,
      periodDynamicVirtualSurplus env vP f a hT θ₁ ε t x ≤
        periodDynamicVirtualSurplus env vP f a hT θ₁ ε t
          (mechStar.alloc t (typePath env.φ hT θ₁ ε)))
    (hfeas : ∀ t : Fin T, ∀ θ : Fin T → ℝ, mech.alloc t θ ∈ X_set t)
    (reg : ContEnvelopeReg env mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b)
    (hic : MimicIC env mech μ hT a b)
    (hir : 0 ≤ mechanismValue env mech μ hT a)
    (hint : OptimalMechIntegrability env vP mech μ hT f a b) :
    expectedProfit env vP mech μ hT f a b ≤
      expectedProfit env vP mechStar μ hT f a b := by
  have hrep := profit_eq_totalDynamicVirtualSurplus hab hf_int hf_prob hf_nz reg hic
    hint.hsurp_int hint.hvP_int hint.hD_eps_int hint.hpay_int hint.hf_surp_int hint.hf_vP_int
  have hrepStar := profit_eq_totalDynamicVirtualSurplus hab hf_int hf_prob hf_nz regStar hicStar
    hintStar.hsurp_int hintStar.hvP_int hintStar.hD_eps_int hintStar.hpay_int
    hintStar.hf_surp_int hintStar.hf_vP_int
  have hvs_le :
      totalDynamicVirtualSurplus env vP f a b μ hT mech.alloc ≤
        totalDynamicVirtualSurplus env vP f a b μ hT mechStar.alloc := by
    dsimp only [totalDynamicVirtualSurplus]
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint.hf_vs_int)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hintStar.hf_vs_int)
      measurableSet_Ioc fun θ₁ hθ₁ => ?_
    have hθ₁_icc : θ₁ ∈ Icc a b := ⟨hθ₁.1.le, hθ₁.2⟩
    have hpath_le : ∀ ε : Fin T → E,
        pathDynamicVirtualSurplus env vP f a hT mech.alloc θ₁ ε ≤
          pathDynamicVirtualSurplus env vP f a hT mechStar.alloc θ₁ ε := by
      intro ε
      refine Finset.sum_le_sum fun t _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hδ _)
      exact hopt θ₁ hθ₁_icc ε t (mech.alloc t (typePath env.φ hT θ₁ ε)) (hfeas t _)
    have h_vs_int := integrable_pathDynamicVirtualSurplus (f := f) (a := a)
      (hint.hsurp_int θ₁ hθ₁_icc) (hint.hvP_int θ₁ hθ₁_icc) (hint.hD_eps_int θ₁ hθ₁_icc)
    have h_vsStar_int := integrable_pathDynamicVirtualSurplus (f := f) (a := a)
      (hintStar.hsurp_int θ₁ hθ₁_icc) (hintStar.hvP_int θ₁ hθ₁_icc) (hintStar.hD_eps_int θ₁ hθ₁_icc)
    exact mul_le_mul_of_nonneg_left (integral_mono h_vs_int h_vsStar_int hpath_le) (hf_nonneg θ₁ hθ₁)
  linarith

/-- **Theorem 4 (Regular Case — `DynamicIC` Version)** (Pavan, Segal & Toikka 2014):
Among all feasible `DynamicIC` mechanisms satisfying envelope regularity and lowest-type IR,
any `DynamicIC` mechanism `mechStar` with `V*(a) = 0` that pointwise maximizes dynamic virtual
surplus maximizes ex-ante expected principal profit. -/
theorem optimal_dynamic_mechanism_regular_of_dynamicIC
    {env : DynamicEnv T X E} {vP : Fin T → ℝ → X → ℝ}
    {mechStar mech : DynamicMechanism T X} {X_set : Fin T → Set X}
    {μ : Measure (Fin T → E)} {hT : 0 < T} {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hδ : 0 ≤ env.δ) (hrec : ShockRecoverable env.φ hT a b)
    (hf_int : IntervalIntegrable f volume a b)
    (hf_nonneg : ∀ θ₁ ∈ Ioc a b, 0 ≤ f θ₁)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hf_nz : ∀ᵐ θ₁, θ₁ ∈ Ioc a b → f θ₁ ≠ 0)
    (regStar : ContEnvelopeReg env mechStar ⟨0, hT⟩ mechStar.transfer μ (fun _ => 0) a b)
    (hicStar : DynamicIC env mechStar μ hT a b)
    (hirStar : mechanismValue env mechStar μ hT a = 0)
    (hintStar : OptimalMechIntegrability env vP mechStar μ hT f a b)
    (hopt : ∀ θ₁ ∈ Icc a b, ∀ ε : Fin T → E, ∀ t : Fin T, ∀ x ∈ X_set t,
      periodDynamicVirtualSurplus env vP f a hT θ₁ ε t x ≤
        periodDynamicVirtualSurplus env vP f a hT θ₁ ε t
          (mechStar.alloc t (typePath env.φ hT θ₁ ε)))
    (hfeas : ∀ t : Fin T, ∀ θ : Fin T → ℝ, mech.alloc t θ ∈ X_set t)
    (reg : ContEnvelopeReg env mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b)
    (hic : DynamicIC env mech μ hT a b)
    (hir : 0 ≤ mechanismValue env mech μ hT a)
    (hint : OptimalMechIntegrability env vP mech μ hT f a b) :
    expectedProfit env vP mech μ hT f a b ≤
      expectedProfit env vP mechStar μ hT f a b := by
  have hint_pairStar : ∀ θ₀ ∈ Icc a b, ∀ r₀ ∈ Icc a b,
      Integrable (fun ε => pathPayoff env mechStar (typePath env.φ hT θ₀ ε)
        (typePath env.φ hT r₀ ε)) μ := fun θ₀ hθ₀ r₀ hr₀ => by
    simpa only [typePath, contPayoff_zero_eq_pathPayoff] using regStar.hF_int r₀ hr₀ θ₀ hθ₀
  have hint_pair : ∀ θ₀ ∈ Icc a b, ∀ r₀ ∈ Icc a b,
      Integrable (fun ε => pathPayoff env mech (typePath env.φ hT θ₀ ε)
        (typePath env.φ hT r₀ ε)) μ := fun θ₀ hθ₀ r₀ hr₀ => by
    simpa only [typePath, contPayoff_zero_eq_pathPayoff] using reg.hF_int r₀ hr₀ θ₀ hθ₀
  exact optimal_dynamic_mechanism_regular hab hδ hf_int hf_nonneg hf_prob hf_nz
    regStar (dynamicIC_implies_mimicIC env mechStar μ hT a b hrec hint_pairStar hicStar)
    hirStar hintStar hopt hfeas reg
    (dynamicIC_implies_mimicIC env mech μ hT a b hrec hint_pair hic) hir hint

/-- **Theorem 4 (Regular Case — Linear Payoffs with Canonical Transfers from Theorem 3)**:
In a Markov linear-payoff environment (`linearEnv T δ φ`) with nonnegative transition
derivatives, any causal monotone allocation `allocStar` equipped with `canonicalTransfer ... 0`
is globally `DynamicIC` with `V*(a) = 0` (by `dynamic_ic_sufficiency_monotone_allocation`),
and if it pointwise maximizes `dynamicVirtualValue * x + vP` over `X_set`, it maximizes
expected principal profit among all feasible `DynamicIC` and IR mechanisms. -/
theorem optimal_linear_dynamic_mechanism_canonical
    {δ : ℝ} {φ : Fin T → (Fin T → ℝ) → E → ℝ} {ν : Fin T → Measure E}
    [∀ t, IsProbabilityMeasure (ν t)]
    {vP : Fin T → ℝ → ℝ → ℝ} {allocStar : Fin T → (Fin T → ℝ) → ℝ}
    (c_anchor : Fin T → ℝ) {X_set : Fin T → Set ℝ}
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hT : 0 < T)
    (hM : MarkovTransition φ) (hδ : 0 ≤ δ)
    (hrec : ShockRecoverable φ hT a b)
    (hf_int : IntervalIntegrable f volume a b)
    (hf_nonneg : ∀ θ₁ ∈ Ioc a b, 0 ≤ f θ₁)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hf_nz : ∀ᵐ θ₁, θ₁ ∈ Ioc a b → f θ₁ ≠ 0)
    (halloc_causal : CausalAlloc allocStar)
    (halloc_mono : ∀ t (θ θ' : Fin T → ℝ), (∀ j ≤ t, θ j ≤ θ' j) → allocStar t θ ≤ allocStar t θ')
    (hφ_mono : ∀ t (θ θ' : Fin T → ℝ) e, (∀ j < t, θ j ≤ θ' j) → φ t θ e ≤ φ t θ' e)
    (hφ_deriv_nonneg : ∀ t s θ e, 0 ≤ partialDerivTransition φ t s θ e)
    (hc0 : c_anchor ⟨0, hT⟩ = a)
    (regCanon : CanonicalMarkovReg T δ φ ν allocStar c_anchor 0 a b)
    (regStar : ContEnvelopeReg (linearEnv T δ φ)
      ⟨allocStar, canonicalTransfer δ φ ν allocStar c_anchor 0⟩
      ⟨0, hT⟩ (canonicalTransfer δ φ ν allocStar c_anchor 0) (Measure.pi ν) (fun _ => 0) a b)
    (hintStar : OptimalMechIntegrability (linearEnv T δ φ) vP
      ⟨allocStar, canonicalTransfer δ φ ν allocStar c_anchor 0⟩ (Measure.pi ν) hT f a b)
    (hopt : ∀ θ₁ ∈ Icc a b, ∀ ε : Fin T → E, ∀ t : Fin T, ∀ x ∈ X_set t,
      dynamicVirtualValue φ f a hT θ₁ ε t * x + vP t (typePath φ hT θ₁ ε t) x ≤
        dynamicVirtualValue φ f a hT θ₁ ε t * allocStar t (typePath φ hT θ₁ ε) +
          vP t (typePath φ hT θ₁ ε t) (allocStar t (typePath φ hT θ₁ ε))) :
    let mechStar : DynamicMechanism T ℝ :=
      ⟨allocStar, canonicalTransfer δ φ ν allocStar c_anchor 0⟩
    DynamicIC (linearEnv T δ φ) mechStar (Measure.pi ν) hT a b ∧
    mechanismValue (linearEnv T δ φ) mechStar (Measure.pi ν) hT a = 0 ∧
    (∀ mech : DynamicMechanism T ℝ,
      (∀ t : Fin T, ∀ θ : Fin T → ℝ, mech.alloc t θ ∈ X_set t) →
      ContEnvelopeReg (linearEnv T δ φ) mech ⟨0, hT⟩ mech.transfer (Measure.pi ν) (fun _ => 0) a b →
      DynamicIC (linearEnv T δ φ) mech (Measure.pi ν) hT a b →
      0 ≤ mechanismValue (linearEnv T δ φ) mech (Measure.pi ν) hT a →
      OptimalMechIntegrability (linearEnv T δ φ) vP mech (Measure.pi ν) hT f a b →
      expectedProfit (linearEnv T δ φ) vP mech (Measure.pi ν) hT f a b ≤
        expectedProfit (linearEnv T δ φ) vP mechStar (Measure.pi ν) hT f a b) := by
  intro mechStar
  obtain ⟨hicStar, hirStar⟩ := dynamic_ic_sufficiency_monotone_allocation c_anchor 0 hT hM hδ
    halloc_causal halloc_mono hφ_mono hφ_deriv_nonneg hc0 regCanon
  refine ⟨hicStar, hirStar, fun mech hfeas reg hic hir hint => ?_⟩
  refine optimal_dynamic_mechanism_regular_of_dynamicIC hab hδ hrec hf_int hf_nonneg hf_prob hf_nz
    regStar hicStar hirStar hintStar ?_ hfeas reg hic hir hint
  intro θ₁ hθ₁ ε t x hx
  simp only [periodDynamicVirtualSurplus_linearEnv]
  exact hopt θ₁ hθ₁ ε t x hx

end Theorem4Regular

section DynamicIroning

/-!
### Dynamic Ironing (`convexMinorant01`, `ironedDeriv01`, and `ironedFn`)

Following Myerson (1981) and Pavan, Segal & Toikka (2014, Theorem 4), when the initial-type
Myerson virtual value `h(θ₁) = θ₁ - (1 - F(θ₁)) / f(θ₁)` is not monotone, we replace the
cumulative quantile-weighted function `H(q) = ∫_{a}^{Q(q)} f(θ) h(θ) dθ` by its greatest convex
minorant `G = convexMinorant01 H` on `[0, 1]`. Its right-derivative `ironedDeriv01 H M` is
monotone, locally constant on every strict pooling interval `{q ∈ (0, 1) | G(q) < H(q)}`, and
satisfies `∫ θ in a..b, f θ * (h θ - ironedFn f h a b M θ) * α θ ≤ 0` for any monotone `α`,
with equality whenever `α` is constant on pooled intervals (`FlatOnPooled`).
-/

/-- Family of convex functions on `[0, 1]` lying pointwise below `H` on `[0, 1]`. -/
def MinorantFamily (H : ℝ → ℝ) : Set (ℝ → ℝ) :=
  { g | ConvexOn ℝ (Icc 0 1) g ∧ ∀ u ∈ Icc 0 1, g u ≤ H u }

/-- Greatest convex minorant (convex hull) of `H` on `[0, 1]`. -/
noncomputable def convexMinorant01 (H : ℝ → ℝ) (q : ℝ) : ℝ :=
  sSup ((fun g : ℝ → ℝ => g q) '' MinorantFamily H)

lemma convexOn_affine_Icc (c d : ℝ) : ConvexOn ℝ (Icc 0 1) (fun u => c * u + d) :=
  ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => by
    simp only [smul_eq_mul]
    exact le_of_eq (calc
      c * (a * x + b * y) + d = c * (a * x + b * y) + (a + b) * d := by rw [hab, one_mul]
      _ = a * (c * x + d) + b * (c * y + d) := by ring)⟩

lemma affine_lower_zero_mem {H : ℝ → ℝ} {M : ℝ≥0} (hLip : LipschitzOnWith M H (Icc 0 1)) :
    (fun u => H 0 - (M : ℝ) * u) ∈ MinorantFamily H := by
  refine ⟨?_, fun u hu => ?_⟩
  · simpa only [sub_eq_add_neg, neg_mul, add_comm] using convexOn_affine_Icc (-(M : ℝ)) (H 0)
  · have hdist := lipschitzOnWith_iff_dist_le_mul.mp hLip 0 (left_mem_Icc.mpr zero_le_one) u hu
    rw [Real.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hu.1] at hdist
    have hle : H 0 - H u ≤ (M : ℝ) * u := (le_abs_self _).trans hdist
    linarith

lemma affine_lower_one_mem {H : ℝ → ℝ} {M : ℝ≥0} (hLip : LipschitzOnWith M H (Icc 0 1)) :
    (fun u => H 1 - (M : ℝ) * (1 - u)) ∈ MinorantFamily H := by
  refine ⟨?_, fun u hu => ?_⟩
  · have heq : (fun u : ℝ => H 1 - (M : ℝ) * (1 - u)) =
        (fun u : ℝ => (M : ℝ) * u + (H 1 - (M : ℝ))) := by
      ext u; ring
    rw [heq]
    exact convexOn_affine_Icc (M : ℝ) (H 1 - (M : ℝ))
  · have hdist := lipschitzOnWith_iff_dist_le_mul.mp hLip 1 (right_mem_Icc.mpr zero_le_one) u hu
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.2)] at hdist
    have hle : H 1 - H u ≤ (M : ℝ) * (1 - u) := (le_abs_self _).trans hdist
    linarith

lemma minorantFamily_nonempty {H : ℝ → ℝ} {M : ℝ≥0} (hLip : LipschitzOnWith M H (Icc 0 1)) :
    (MinorantFamily H).Nonempty :=
  ⟨_, affine_lower_zero_mem hLip⟩

lemma bddAbove_minorantFamily_eval {H : ℝ → ℝ} {q : ℝ} (hq : q ∈ Icc 0 1) :
    BddAbove ((fun g : ℝ → ℝ => g q) '' MinorantFamily H) :=
  ⟨H q, by rintro _ ⟨g, hg, rfl⟩; exact hg.2 q hq⟩

lemma convexMinorant01_le {H : ℝ → ℝ} {M : ℝ≥0} (hLip : LipschitzOnWith M H (Icc 0 1))
    {q : ℝ} (hq : q ∈ Icc 0 1) :
    convexMinorant01 H q ≤ H q := by
  refine csSup_le ?_ ?_
  · exact (minorantFamily_nonempty hLip).image _
  · rintro _ ⟨g, hg, rfl⟩; exact hg.2 q hq

lemma le_convexMinorant01 {H : ℝ → ℝ} {g : ℝ → ℝ} (hg : g ∈ MinorantFamily H)
    {q : ℝ} (hq : q ∈ Icc 0 1) :
    g q ≤ convexMinorant01 H q :=
  le_csSup (bddAbove_minorantFamily_eval hq) ⟨g, hg, rfl⟩

lemma convexMinorant01_zero {H : ℝ → ℝ} {M : ℝ≥0} (hLip : LipschitzOnWith M H (Icc 0 1)) :
    convexMinorant01 H 0 = H 0 := by
  apply le_antisymm (convexMinorant01_le hLip (left_mem_Icc.mpr zero_le_one))
  have h0 := le_convexMinorant01 (affine_lower_zero_mem hLip) (left_mem_Icc.mpr zero_le_one)
  simpa using h0

lemma convexMinorant01_one {H : ℝ → ℝ} {M : ℝ≥0} (hLip : LipschitzOnWith M H (Icc 0 1)) :
    convexMinorant01 H 1 = H 1 := by
  apply le_antisymm (convexMinorant01_le hLip (right_mem_Icc.mpr zero_le_one))
  have h1 := le_convexMinorant01 (affine_lower_one_mem hLip) (right_mem_Icc.mpr zero_le_one)
  simpa using h1

lemma convexOn_convexMinorant01 {H : ℝ → ℝ} {M : ℝ≥0} (hLip : LipschitzOnWith M H (Icc 0 1)) :
    ConvexOn ℝ (Icc 0 1) (convexMinorant01 H) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : a • x + b • y ∈ Icc 0 1 := convex_Icc 0 1 hx hy ha hb hab
  refine csSup_le ((minorantFamily_nonempty hLip).image _) ?_
  rintro _ ⟨g, hg, rfl⟩
  calc
    g (a • x + b • y) ≤ a • g x + b • g y := hg.1.2 hx hy ha hb hab
    _ ≤ a • convexMinorant01 H x + b • convexMinorant01 H y := by
      simp only [smul_eq_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_convexMinorant01 hg hx) ha)
        (mul_le_mul_of_nonneg_left (le_convexMinorant01 hg hy) hb)

lemma convexMinorant01_slope_bound {H : ℝ → ℝ} {M : ℝ≥0} (hLip : LipschitzOnWith M H (Icc 0 1))
    {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hxy : x < y) :
    -(M : ℝ) ≤ (convexMinorant01 H y - convexMinorant01 H x) / (y - x) ∧
      (convexMinorant01 H y - convexMinorant01 H x) / (y - x) ≤ (M : ℝ) := by
  let G := convexMinorant01 H
  have hG_conv : ConvexOn ℝ (Icc 0 1) G := convexOn_convexMinorant01 hLip
  have hG0 : G 0 = H 0 := convexMinorant01_zero hLip
  have hG1 : G 1 = H 1 := convexMinorant01_one hLip
  have h0 : ∀ u ∈ Icc 0 1, 0 < u → -(M : ℝ) ≤ (G u - G 0) / (u - 0) := by
    intro u hu hu_pos
    have hlow := le_convexMinorant01 (affine_lower_zero_mem hLip) hu
    change H 0 - (M : ℝ) * u ≤ G u at hlow
    rw [sub_zero, le_div_iff₀ hu_pos]
    linarith [hG0]
  have h1 : ∀ u ∈ Icc 0 1, u < 1 → (G 1 - G u) / (1 - u) ≤ (M : ℝ) := by
    intro u hu hu_lt
    have hlow := le_convexMinorant01 (affine_lower_one_mem hLip) hu
    change H 1 - (M : ℝ) * (1 - u) ≤ G u at hlow
    rw [div_le_iff₀ (sub_pos.mpr hu_lt)]
    linarith [hG1]
  have h_lower : -(M : ℝ) ≤ (G y - G x) / (y - x) := by
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact h0 y hy hxy
    · exact (h0 x hx hx_pos).trans
        (hG_conv.slope_mono_adjacent (left_mem_Icc.mpr zero_le_one) hy hx_pos hxy)
  have h_upper : (G y - G x) / (y - x) ≤ (M : ℝ) := by
    rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
    · exact h1 x hx hxy
    · exact (hG_conv.slope_mono_adjacent hx (right_mem_Icc.mpr zero_le_one) hxy hy_lt).trans
        (h1 y hy hy_lt)
  exact ⟨h_lower, h_upper⟩

lemma lipschitzOnWith_convexMinorant01 {H : ℝ → ℝ} {M : ℝ≥0}
    (hLip : LipschitzOnWith M H (Icc 0 1)) :
    LipschitzOnWith M (convexMinorant01 H) (Icc 0 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨hlo, hhi⟩ := convexMinorant01_slope_bound hLip hx hy hxy
    have hpos : 0 < y - x := sub_pos.mpr hxy
    rw [le_div_iff₀ hpos] at hlo
    rw [div_le_iff₀ hpos] at hhi
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x y, abs_of_pos hpos,
      abs_sub_comm (convexMinorant01 H x) (convexMinorant01 H y), abs_le]
    exact ⟨by linarith, hhi⟩
  · simp
  · obtain ⟨hlo, hhi⟩ := convexMinorant01_slope_bound hLip hy hx hyx
    have hpos : 0 < x - y := sub_pos.mpr hyx
    rw [le_div_iff₀ hpos] at hlo
    rw [div_le_iff₀ hpos] at hhi
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos hpos, abs_le]
    exact ⟨by linarith, hhi⟩

lemma convexMinorant01_eq_of_convex {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Icc 0 1) H)
    {q : ℝ} (hq : q ∈ Icc 0 1) :
    convexMinorant01 H q = H q := by
  have hmem : H ∈ MinorantFamily H := ⟨hconv, fun _ _ => le_rfl⟩
  apply le_antisymm
  · refine csSup_le ⟨H q, H, hmem, rfl⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    exact hg.2 q hq
  · exact le_convexMinorant01 hmem hq

lemma convexMinorant01_affine_near_pooled {H : ℝ → ℝ} {M : ℝ≥0}
    (hLip : LipschitzOnWith M H (Icc 0 1))
    {q₀ : ℝ} (hq₀ : q₀ ∈ Ioo 0 1) (hstrict : convexMinorant01 H q₀ < H q₀) :
    ∃ δ > 0, ∃ c d : ℝ, Icc (q₀ - δ) (q₀ + δ) ⊆ Ioo 0 1 ∧
      ∀ q ∈ Icc (q₀ - δ) (q₀ + δ), convexMinorant01 H q = c * q + d := by
  let G := convexMinorant01 H
  have hG_conv : ConvexOn ℝ (Icc 0 1) G := convexOn_convexMinorant01 hLip
  have hG_lip : LipschitzOnWith M G (Icc 0 1) := lipschitzOnWith_convexMinorant01 hLip
  have hG_cont : ContinuousAt G q₀ :=
    hG_lip.continuousOn.continuousAt (Icc_mem_nhds hq₀.1 hq₀.2)
  have hH_cont : ContinuousAt H q₀ :=
    hLip.continuousOn.continuousAt (Icc_mem_nhds hq₀.1 hq₀.2)
  let η : ℝ := H q₀ - G q₀
  have hη : 0 < η := sub_pos.mpr hstrict
  have hev_G : ∀ᶠ q in 𝓝 q₀, |G q - G q₀| < η / 3 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hG_cont.tendsto) (η / 3) (by positivity)
  have hev_H : ∀ᶠ q in 𝓝 q₀, |H q - H q₀| < η / 3 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hH_cont.tendsto) (η / 3) (by positivity)
  have hev_oo : ∀ᶠ q in 𝓝 q₀, q ∈ Ioo 0 1 := Ioo_mem_nhds hq₀.1 hq₀.2
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hev_G.and (hev_H.and hev_oo))
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := by positivity
  let qL : ℝ := q₀ - δ
  let qR : ℝ := q₀ + δ
  have h_sub_oo : Icc qL qR ⊆ Ioo 0 1 := by
    intro q hq
    have hball : q ∈ Metric.ball q₀ r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp only [qL, qR, δ] at hq
      constructor <;> linarith [hq.1, hq.2]
    exact (hr_sub hball).2.2
  have hqL_oo : qL ∈ Ioo 0 1 := h_sub_oo ⟨le_rfl, by dsimp only [qL, qR]; linarith⟩
  have hqR_oo : qR ∈ Ioo 0 1 := h_sub_oo ⟨by dsimp only [qL, qR]; linarith, le_rfl⟩
  have hqL_icc : qL ∈ Icc 0 1 := Ioo_subset_Icc_self hqL_oo
  have hqR_icc : qR ∈ Icc 0 1 := Ioo_subset_Icc_self hqR_oo
  have hG_qL : G qL < G q₀ + η / 3 := by
    have hb : qL ∈ Metric.ball q₀ r := by
      rw [Metric.mem_ball, Real.dist_eq]
      simp [qL, δ, abs_of_pos hδ_pos, half_lt_self hr_pos]
    have := (abs_lt.mp (hr_sub hb).1).2; linarith
  have hG_qR : G qR < G q₀ + η / 3 := by
    have hb : qR ∈ Metric.ball q₀ r := by
      rw [Metric.mem_ball, Real.dist_eq]
      simp [qR, δ, abs_of_pos hδ_pos, half_lt_self hr_pos]
    have := (abs_lt.mp (hr_sub hb).1).2; linarith
  let m : ℝ := (G qR - G qL) / (qR - qL)
  let d : ℝ := G qL - m * qL
  let L : ℝ → ℝ := fun q => m * q + d
  have hqLR_pos : 0 < qR - qL := by simp [qL, qR]; linarith
  have hL_qL : L qL = G qL := by simp [L, d]
  have hL_qR : L qR = G qR := by
    have : qR - qL ≠ 0 := hqLR_pos.ne'
    simp only [L, d, m]
    field_simp
    ring
  have hL_combo : ∀ q : ℝ, L q = ((qR - q) / (qR - qL)) * G qL + ((q - qL) / (qR - qL)) * G qR := by
    intro q
    have : qR - qL ≠ 0 := hqLR_pos.ne'
    simp only [L, d, m]
    field_simp
    ring
  have hG_le_L : ∀ q ∈ Icc qL qR, G q ≤ L q := by
    intro q hq
    have ha : 0 ≤ (qR - q) / (qR - qL) := div_nonneg (sub_nonneg.mpr hq.2) hqLR_pos.le
    have hb : 0 ≤ (q - qL) / (qR - qL) := div_nonneg (sub_nonneg.mpr hq.1) hqLR_pos.le
    have hab : (qR - q) / (qR - qL) + (q - qL) / (qR - qL) = 1 := by
      field_simp [hqLR_pos.ne']
      ring
    have hq_eq : ((qR - q) / (qR - qL)) • qL + ((q - qL) / (qR - qL)) • qR = q := by
      simp only [smul_eq_mul]
      field_simp [hqLR_pos.ne']
      ring
    have hconv := hG_conv.2 hqL_icc hqR_icc ha hb hab
    rw [hq_eq, smul_eq_mul, smul_eq_mul, ← hL_combo q] at hconv
    exact hconv
  have hL_le_H : ∀ q ∈ Icc 0 1, L q ≤ H q := by
    intro q hq
    rcases lt_or_ge q qL with hltL | hgeL
    · have hsl := hG_conv.slope_mono_adjacent hq hqR_icc hltL (sub_pos.mp hqLR_pos)
      change (G qL - G q) / (qL - q) ≤ m at hsl
      rw [div_le_iff₀ (sub_pos.mpr hltL)] at hsl
      have hLq : L q = G qL - m * (qL - q) := by simp [L, d]; ring
      have hG_le : L q ≤ G q := by linarith
      exact hG_le.trans (convexMinorant01_le hLip hq)
    · rcases lt_or_ge qR q with hgtR | hleR
      · have hsl := hG_conv.slope_mono_adjacent hqL_icc hq (sub_pos.mp hqLR_pos) hgtR
        change m ≤ (G q - G qR) / (q - qR) at hsl
        rw [le_div_iff₀ (sub_pos.mpr hgtR)] at hsl
        have hLq : L q = G qR + m * (q - qR) := by
          rw [← hL_qR]; simp [L]; ring
        have hG_le : L q ≤ G q := by linarith
        exact hG_le.trans (convexMinorant01_le hLip hq)
      · have hq_mem : q ∈ Icc qL qR := ⟨hgeL, hleR⟩
        have hb : q ∈ Metric.ball q₀ r := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          dsimp only [qL, qR, δ] at hq_mem
          constructor <;> linarith [hq_mem.1, hq_mem.2]
        have hH_gt : H q₀ - η / 3 < H q := by
          have := (abs_lt.mp (hr_sub hb).2.1).1; linarith
        have ha : 0 ≤ (qR - q) / (qR - qL) := div_nonneg (sub_nonneg.mpr hq_mem.2) hqLR_pos.le
        have hbn : 0 ≤ (q - qL) / (qR - qL) := div_nonneg (sub_nonneg.mpr hq_mem.1) hqLR_pos.le
        have hab : (qR - q) / (qR - qL) + (q - qL) / (qR - qL) = 1 := by
          field_simp [hqLR_pos.ne']
          ring
        have hL_max : L q ≤ max (G qL) (G qR) := by
          rw [hL_combo q]
          calc
            ((qR - q) / (qR - qL)) * G qL + ((q - qL) / (qR - qL)) * G qR
                ≤ ((qR - q) / (qR - qL)) * max (G qL) (G qR) +
                    ((q - qL) / (qR - qL)) * max (G qL) (G qR) := by
                  gcongr; exact le_max_left _ _; exact le_max_right _ _
            _ = (((qR - q) / (qR - qL)) + ((q - qL) / (qR - qL))) * max (G qL) (G qR) := by ring
            _ = max (G qL) (G qR) := by rw [hab, one_mul]
        have h_strict_max : max (G qL) (G qR) < G q₀ + η / 3 := max_lt hG_qL hG_qR
        linarith
  have hmax_mem : (fun q => max (G q) (L q)) ∈ MinorantFamily H := by
    refine ⟨hG_conv.sup (convexOn_affine_Icc m d), fun u hu => ?_⟩
    exact max_le (convexMinorant01_le hLip hu) (hL_le_H u hu)
  refine ⟨δ, hδ_pos, m, d, h_sub_oo, fun q hq => ?_⟩
  have hq_icc : q ∈ Icc 0 1 := Ioo_subset_Icc_self (h_sub_oo hq)
  have hL_le_G : L q ≤ G q := (le_max_right (G q) (L q)).trans (le_convexMinorant01 hmax_mem hq_icc)
  exact le_antisymm (hG_le_L q hq) hL_le_G

/-- Ironed derivative on `ℝ`: right-derivative of `convexMinorant01 H` on `(0, 1)`, clamped
outside `(0, 1)` to `[-M, M]`. -/
noncomputable def ironedDeriv01 (H : ℝ → ℝ) (M : ℝ≥0) (q : ℝ) : ℝ :=
  if q ≤ 0 then -(M : ℝ) else if 1 ≤ q then (M : ℝ) else derivWithin (convexMinorant01 H) (Ioi q) q

lemma ironedDeriv01_interior_bounds {H : ℝ → ℝ} {M : ℝ≥0} (hLip : LipschitzOnWith M H (Icc 0 1))
    {q : ℝ} (hq : q ∈ Ioo 0 1) :
    -(M : ℝ) ≤ derivWithin (convexMinorant01 H) (Ioi q) q ∧
      derivWithin (convexMinorant01 H) (Ioi q) q ≤ (M : ℝ) := by
  let G := convexMinorant01 H
  have hG_conv : ConvexOn ℝ (Icc 0 1) G := convexOn_convexMinorant01 hLip
  have hq_int : q ∈ interior (Icc 0 1) := by rwa [interior_Icc]
  have h_right_slope := hG_conv.rightDeriv_le_slope_of_mem_interior hq_int
    (right_mem_Icc.mpr zero_le_one) hq.2
  have h_left_slope := hG_conv.slope_le_leftDeriv_of_mem_interior
    (left_mem_Icc.mpr zero_le_one) hq_int hq.1
  have h_lr := hG_conv.leftDeriv_le_rightDeriv_of_mem_interior hq_int
  have hb0 := (convexMinorant01_slope_bound hLip (left_mem_Icc.mpr zero_le_one)
    (Ioo_subset_Icc_self hq) hq.1).1
  have hb1 := (convexMinorant01_slope_bound hLip (Ioo_subset_Icc_self hq)
    (right_mem_Icc.mpr zero_le_one) hq.2).2
  rw [slope_def_field] at h_right_slope h_left_slope
  exact ⟨hb0.trans (h_left_slope.trans h_lr), h_right_slope.trans hb1⟩

lemma ironedDeriv01_abs_le {H : ℝ → ℝ} {M : ℝ≥0} (hLip : LipschitzOnWith M H (Icc 0 1)) (q : ℝ) :
    |ironedDeriv01 H M q| ≤ (M : ℝ) := by
  dsimp only [ironedDeriv01]
  split_ifs with hq0 hq1
  · simp [abs_of_nonneg M.coe_nonneg]
  · simp [abs_of_nonneg M.coe_nonneg]
  · have hq_oo : q ∈ Ioo 0 1 := ⟨lt_of_not_ge hq0, lt_of_not_ge hq1⟩
    obtain ⟨hlo, hhi⟩ := ironedDeriv01_interior_bounds hLip hq_oo
    exact abs_le.mpr ⟨hlo, hhi⟩

lemma monotone_ironedDeriv01 {H : ℝ → ℝ} {M : ℝ≥0} (hLip : LipschitzOnWith M H (Icc 0 1)) :
    Monotone (ironedDeriv01 H M) := by
  intro x y hxy
  have hx_bd := ironedDeriv01_abs_le hLip x
  have hy_bd := ironedDeriv01_abs_le hLip y
  rw [abs_le] at hx_bd hy_bd
  rcases le_or_gt x 0 with hx0 | hx0
  · have hx_eq : ironedDeriv01 H M x = -(M : ℝ) := by simp [ironedDeriv01, hx0]
    rw [hx_eq]; exact hy_bd.1
  · rcases le_or_gt 1 y with hy1 | hy1
    · have hy_eq : ironedDeriv01 H M y = (M : ℝ) := by
        have hny0 : ¬ y ≤ 0 := not_le_of_gt (hx0.trans_le hxy)
        simp [ironedDeriv01, hny0, hy1]
      rw [hy_eq]; exact hx_bd.2
    · have hx_oo : x ∈ Ioo 0 1 := ⟨hx0, hxy.trans_lt hy1⟩
      have hy_oo : y ∈ Ioo 0 1 := ⟨hx0.trans_le hxy, hy1⟩
      have hx_int : x ∈ interior (Icc 0 1) := by rwa [interior_Icc]
      have hy_int : y ∈ interior (Icc 0 1) := by rwa [interior_Icc]
      have hx_eq : ironedDeriv01 H M x = derivWithin (convexMinorant01 H) (Ioi x) x := by
        simp [ironedDeriv01, not_le_of_gt hx_oo.1, not_le_of_gt hx_oo.2]
      have hy_eq : ironedDeriv01 H M y = derivWithin (convexMinorant01 H) (Ioi y) y := by
        simp [ironedDeriv01, not_le_of_gt hy_oo.1, not_le_of_gt hy_oo.2]
      rw [hx_eq, hy_eq]
      exact (convexOn_convexMinorant01 hLip).monotoneOn_rightDeriv hx_int hy_int hxy

lemma measurable_ironedDeriv01 {H : ℝ → ℝ} {M : ℝ≥0} (hLip : LipschitzOnWith M H (Icc 0 1)) :
    Measurable (ironedDeriv01 H M) :=
  (monotone_ironedDeriv01 hLip).measurable

lemma integral_ironedDeriv01 {H : ℝ → ℝ} {M : ℝ≥0} (hLip : LipschitzOnWith M H (Icc 0 1))
    {q : ℝ} (hq : q ∈ Icc 0 1) :
    ∫ u in (0 : ℝ)..q, ironedDeriv01 H M u = convexMinorant01 H q - H 0 := by
  let G := convexMinorant01 H
  have hG_lip : LipschitzOnWith M G (Icc 0 1) := lipschitzOnWith_convexMinorant01 hLip
  rw [← uIcc_of_le zero_le_one] at hG_lip
  have hac : AbsolutelyContinuousOnInterval G 0 1 := hG_lip.absolutelyContinuousOnInterval
  have hsub : uIcc 0 q ⊆ uIcc 0 1 := by
    rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) hq
  have hac_q : AbsolutelyContinuousOnInterval G 0 q := hac.mono hsub
  have h0 : ∀ᵐ u : ℝ, u ≠ 0 := by simp [ae_iff, measure_singleton]
  have h1 : ∀ᵐ u : ℝ, u ≠ 1 := by simp [ae_iff, measure_singleton]
  have hae_eq : ∀ᵐ u, u ∈ uIoc 0 q → ironedDeriv01 H M u = deriv G u := by
    filter_upwards [hac.ae_differentiableAt, h0, h1] with u hdiff hne0 hne1 hu
    have hu_icc : u ∈ Icc 0 1 := by
      rw [← uIcc_of_le zero_le_one]
      exact hsub (uIoc_subset_uIcc hu)
    have hu_oo : u ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hu_icc.1 hne0.symm, lt_of_le_of_ne hu_icc.2 hne1⟩
    have hdiff_u : DifferentiableAt ℝ G u := hdiff (by rwa [uIcc_of_le zero_le_one])
    have hderiv_within : derivWithin G (Ioi u) u = deriv G u :=
      hdiff_u.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u)
    simp only [ironedDeriv01, not_le_of_gt hu_oo.1, not_le_of_gt hu_oo.2, ↓reduceIte]
    exact hderiv_within
  dsimp only [G] at hae_eq hac_q
  rw [intervalIntegral.integral_congr_ae hae_eq, hac_q.integral_deriv_eq_sub,
    convexMinorant01_zero hLip]

lemma ironedDeriv01_const_near_pooled {H : ℝ → ℝ} {M : ℝ≥0} (hLip : LipschitzOnWith M H (Icc 0 1))
    {q₀ : ℝ} (hq₀ : q₀ ∈ Ioo 0 1) (hstrict : convexMinorant01 H q₀ < H q₀) :
    ∃ δ > 0, ∃ K : ℝ, Ioo (q₀ - δ) (q₀ + δ) ⊆ Ioo 0 1 ∧
      ∀ q ∈ Ioo (q₀ - δ) (q₀ + δ), ironedDeriv01 H M q = K := by
  obtain ⟨δ, hδ_pos, c, d, hsub, haff⟩ := convexMinorant01_affine_near_pooled hLip hq₀ hstrict
  refine ⟨δ, hδ_pos, c, (Ioo_subset_Icc_self.trans hsub), fun q hq => ?_⟩
  have hq_oo : q ∈ Ioo 0 1 := hsub (Ioo_subset_Icc_self hq)
  have hG_eq : convexMinorant01 H =ᶠ[𝓝 q] fun u => c * u + d := by
    refine Filter.Eventually.mono (Ioo_mem_nhds hq.1 hq.2) fun u hu => ?_
    exact haff u (Ioo_subset_Icc_self hu)
  have hderiv : HasDerivAt (convexMinorant01 H) c q := by
    have hlin : HasDerivAt (fun u : ℝ => c * u + d) c q := by
      simpa using ((hasDerivAt_id q).const_mul c).add_const d
    exact hlin.congr_of_eventuallyEq hG_eq
  have hderiv_within : derivWithin (convexMinorant01 H) (Ioi q) q = c :=
    hderiv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi q)
  simp only [ironedDeriv01, not_le_of_gt hq_oo.1, not_le_of_gt hq_oo.2, ↓reduceIte]
  exact hderiv_within

/-- Cumulative quantile-weighted integral `H(q) = ∫ θ in a..Q(q), f θ * h θ`. -/
noncomputable def cumWeighted (f h : ℝ → ℝ) (a b q : ℝ) : ℝ :=
  ∫ θ in a..(initQuantile f a b q), f θ * h θ

@[simp]
lemma cumWeighted_zero (f h : ℝ → ℝ) (a b : ℝ) : cumWeighted f h a b 0 = 0 := by
  simp [cumWeighted]

lemma cumWeighted_initCDF {f h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1) {θ : ℝ} (hθ : θ ∈ Icc a b) :
    cumWeighted f h a b (initCDF f a θ) = ∫ s in a..θ, f s * h s := by
  simp only [cumWeighted, initQuantile_initCDF hab hf_int hf_pos hf_prob hθ]

lemma lipschitzOnWith_cumWeighted {f h : ℝ → ℝ} {a b : ℝ} {M : ℝ≥0} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hfh_int : IntervalIntegrable (fun θ => f θ * h θ) volume a b)
    (h_bound : ∀ θ ∈ Icc a b, |h θ| ≤ (M : ℝ)) :
    LipschitzOnWith M (cumWeighted f h a b) (Icc 0 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro q₁ hq₁ q₂ hq₂
  wlog hq12 : q₁ ≤ q₂
  · rw [dist_comm, dist_comm q₁ q₂]
    exact this hab hf_int hf_pos hf_prob hfh_int h_bound q₂ hq₂ q₁ hq₁ (le_of_not_ge hq12)
  have hf_nn : ∀ θ ∈ Ioo a b, 0 ≤ f θ := fun θ hθ => (hf_pos θ hθ).le
  obtain ⟨hQ₁, hFQ₁⟩ := initQuantile_mem_Icc hab hf_int hf_pos hf_prob hq₁
  obtain ⟨hQ₂, hFQ₂⟩ := initQuantile_mem_Icc hab hf_int hf_pos hf_prob hq₂
  have hQ12 : initQuantile f a b q₁ ≤ initQuantile f a b q₂ :=
    monotoneOn_initQuantile hab hf_int hf_pos hf_prob hq₁ hq₂ hq12
  have hsub₁ : uIcc a (initQuantile f a b q₁) ⊆ uIcc a b := by
    rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hQ₁
  have hsub₂ : uIcc a (initQuantile f a b q₂) ⊆ uIcc a b := by
    rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hQ₂
  have hsub₁₂ : uIcc (initQuantile f a b q₁) (initQuantile f a b q₂) ⊆ uIcc a b := by
    rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc hQ₁ hQ₂
  have hdiff : cumWeighted f h a b q₂ - cumWeighted f h a b q₁ =
      ∫ θ in (initQuantile f a b q₁)..(initQuantile f a b q₂), f θ * h θ :=
    intervalIntegral.integral_interval_sub_left (hfh_int.mono_set hsub₂) (hfh_int.mono_set hsub₁)
  have h_abs_le :
      |∫ θ in (initQuantile f a b q₁)..(initQuantile f a b q₂), f θ * h θ| ≤
        ∫ θ in (initQuantile f a b q₁)..(initQuantile f a b q₂), |f θ * h θ| :=
    intervalIntegral.abs_integral_le_integral_abs hQ12
  have h_mono_bd :
      (∫ θ in (initQuantile f a b q₁)..(initQuantile f a b q₂), |f θ * h θ|) ≤
        ∫ θ in (initQuantile f a b q₁)..(initQuantile f a b q₂), (M : ℝ) * f θ := by
    refine intervalIntegral.integral_mono_ae_restrict hQ12
      (hfh_int.mono_set hsub₁₂).abs ((hf_int.mono_set hsub₁₂).const_mul (M : ℝ)) ?_
    have ha : ∀ᵐ θ : ℝ, θ ≠ a := by simp [ae_iff, measure_singleton]
    have hb : ∀ᵐ θ : ℝ, θ ≠ b := by simp [ae_iff, measure_singleton]
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ha, hb] with θ hnea hneb hθ
    have hθ_icc : θ ∈ Icc a b := ⟨hQ₁.1.trans hθ.1, hθ.2.trans hQ₂.2⟩
    have hθ_oo : θ ∈ Ioo a b := ⟨lt_of_le_of_ne hθ_icc.1 hnea.symm, lt_of_le_of_ne hθ_icc.2 hneb⟩
    rw [abs_mul, abs_of_nonneg (hf_nn θ hθ_oo), mul_comm]
    exact mul_le_mul_of_nonneg_right (h_bound θ hθ_icc) (hf_nn θ hθ_oo)
  have hF_diff : ∫ θ in (initQuantile f a b q₁)..(initQuantile f a b q₂), (M : ℝ) * f θ =
      (M : ℝ) * (q₂ - q₁) := by
    rw [intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_interval_sub_left (hf_int.mono_set hsub₂) (hf_int.mono_set hsub₁)]
    change (M : ℝ) * (initCDF f a (initQuantile f a b q₂) - initCDF f a (initQuantile f a b q₁)) = _
    rw [hFQ₁, hFQ₂]
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (cumWeighted f h a b q₁) _,
    abs_sub_comm q₁ q₂, abs_of_nonneg (sub_nonneg.mpr hq12), hdiff]
  linarith

/-- Ironed version of `h : ℝ → ℝ` with respect to initial-type density `f` on `[a, b]`. -/
noncomputable def ironedFn (f h : ℝ → ℝ) (a b : ℝ) (M : ℝ≥0) (θ : ℝ) : ℝ :=
  ironedDeriv01 (cumWeighted f h a b) M (initCDF f a θ)

/-- Cumulative ironing gap `Φ(θ) = H(F(θ)) - G(F(θ)) = ∫ s in a..θ, f s * (h s - h_bar s)`. -/
noncomputable def ironedGap (f h : ℝ → ℝ) (a b : ℝ) (θ : ℝ) : ℝ :=
  cumWeighted f h a b (initCDF f a θ) - convexMinorant01 (cumWeighted f h a b) (initCDF f a θ)

lemma ironedGap_nonneg {f h : ℝ → ℝ} {a b : ℝ} {M : ℝ≥0} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hfh_int : IntervalIntegrable (fun θ => f θ * h θ) volume a b)
    (h_bound : ∀ θ ∈ Icc a b, |h θ| ≤ (M : ℝ))
    {θ : ℝ} (hθ : θ ∈ Icc a b) :
    0 ≤ ironedGap f h a b θ := by
  have hf_nn : ∀ x ∈ Ioo a b, 0 ≤ f x := fun x hx => (hf_pos x hx).le
  have hF_mem := initCDF_mem_Icc hab.le hf_int hf_nn hf_prob hθ
  have hLip := lipschitzOnWith_cumWeighted hab hf_int hf_pos hf_prob hfh_int h_bound
  exact sub_nonneg.mpr (convexMinorant01_le hLip hF_mem)

lemma ironedGap_left {f h : ℝ → ℝ} {a b : ℝ} {M : ℝ≥0} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hfh_int : IntervalIntegrable (fun θ => f θ * h θ) volume a b)
    (h_bound : ∀ θ ∈ Icc a b, |h θ| ≤ (M : ℝ)) :
    ironedGap f h a b a = 0 := by
  have hLip := lipschitzOnWith_cumWeighted hab hf_int hf_pos hf_prob hfh_int h_bound
  simp [ironedGap, convexMinorant01_zero hLip]

lemma ironedGap_right {f h : ℝ → ℝ} {a b : ℝ} {M : ℝ≥0} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hfh_int : IntervalIntegrable (fun θ => f θ * h θ) volume a b)
    (h_bound : ∀ θ ∈ Icc a b, |h θ| ≤ (M : ℝ)) :
    ironedGap f h a b b = 0 := by
  have hLip := lipschitzOnWith_cumWeighted hab hf_int hf_pos hf_prob hfh_int h_bound
  simp [ironedGap, initCDF_right f a b hf_prob, convexMinorant01_one hLip]

lemma intervalIntegrable_mul_ironedFn {f h : ℝ → ℝ} {a b : ℝ} {M : ℝ≥0} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hfh_int : IntervalIntegrable (fun θ => f θ * h θ) volume a b)
    (h_bound : ∀ θ ∈ Icc a b, |h θ| ≤ (M : ℝ)) :
    IntervalIntegrable (fun θ => f θ * ironedFn f h a b M θ) volume a b := by
  have hLip := lipschitzOnWith_cumWeighted hab hf_int hf_pos hf_prob hfh_int h_bound
  exact intervalIntegrable_mul_comp_initCDF hab hf_int hf_pos hf_prob
    (monotone_ironedDeriv01 hLip).intervalIntegrable

lemma integral_mul_sub_ironedFn_eq_ironedGap {f h : ℝ → ℝ} {a b : ℝ} {M : ℝ≥0} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hfh_int : IntervalIntegrable (fun θ => f θ * h θ) volume a b)
    (h_bound : ∀ θ ∈ Icc a b, |h θ| ≤ (M : ℝ))
    {θ : ℝ} (hθ : θ ∈ Icc a b) :
    ∫ s in a..θ, f s * (h s - ironedFn f h a b M s) = ironedGap f h a b θ := by
  have hf_nn : ∀ x ∈ Ioo a b, 0 ≤ f x := fun x hx => (hf_pos x hx).le
  have hF_mem := initCDF_mem_Icc hab.le hf_int hf_nn hf_prob hθ
  have hLip := lipschitzOnWith_cumWeighted hab hf_int hf_pos hf_prob hfh_int h_bound
  have hsub : uIcc a θ ⊆ uIcc a b := by
    rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hθ
  have h1 : IntervalIntegrable (fun s => f s * h s) volume a θ := hfh_int.mono_set hsub
  have h2 : IntervalIntegrable (fun s => f s * ironedFn f h a b M s) volume a θ :=
    (intervalIntegrable_mul_ironedFn hab hf_int hf_pos hf_prob hfh_int h_bound).mono_set hsub
  have heq : (fun s => f s * (h s - ironedFn f h a b M s)) =
      (fun s => f s * h s - f s * ironedFn f h a b M s) := by
    ext s; ring
  have hg_meas : AEStronglyMeasurable (ironedDeriv01 (cumWeighted f h a b) M)
      (volume.restrict (Ioc 0 1)) :=
    (measurable_ironedDeriv01 hLip).aestronglyMeasurable
  have hcomp := integral_mul_comp_initCDF_prefix hab hf_int hf_pos hf_prob hg_meas hθ
  rw [heq, intervalIntegral.integral_sub h1 h2]
  dsimp only [ironedFn]
  rw [← cumWeighted_initCDF hab hf_int hf_pos hf_prob hθ, ← hcomp,
    integral_ironedDeriv01 hLip hF_mem, cumWeighted_zero, sub_zero]
  rfl

lemma integral_mul_sub_ironedFn_ab {f h : ℝ → ℝ} {a b : ℝ} {M : ℝ≥0} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hfh_int : IntervalIntegrable (fun θ => f θ * h θ) volume a b)
    (h_bound : ∀ θ ∈ Icc a b, |h θ| ≤ (M : ℝ)) :
    ∫ s in a..b, f s * (h s - ironedFn f h a b M s) = 0 := by
  rw [integral_mul_sub_ironedFn_eq_ironedGap hab hf_int hf_pos hf_prob hfh_int h_bound
    (right_mem_Icc.mpr hab.le)]
  exact ironedGap_right hab hf_int hf_pos hf_prob hfh_int h_bound

/-- `α` is flat (locally constant) on every strict pooling point where `G(F(θ₀)) < H(F(θ₀))`. -/
def FlatOnPooled (f h : ℝ → ℝ) (a b : ℝ) (α : ℝ → ℝ) : Prop :=
  ∀ θ₀ ∈ Ioo a b,
    convexMinorant01 (cumWeighted f h a b) (initCDF f a θ₀) <
      cumWeighted f h a b (initCDF f a θ₀) →
    ∃ δ > 0, ∃ c : ℝ, ∀ θ ∈ Ioo (θ₀ - δ) (θ₀ + δ) ∩ Icc a b, α θ = c

lemma ironedFn_flatOnPooled {f h : ℝ → ℝ} {a b : ℝ} {M : ℝ≥0} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hfh_int : IntervalIntegrable (fun θ => f θ * h θ) volume a b)
    (h_bound : ∀ θ ∈ Icc a b, |h θ| ≤ (M : ℝ)) :
    FlatOnPooled f h a b (ironedFn f h a b M) := by
  intro θ₀ hθ₀ hstrict
  have hf_nn : ∀ θ ∈ Ioo a b, 0 ≤ f θ := fun θ hθ => (hf_pos θ hθ).le
  have hLip := lipschitzOnWith_cumWeighted hab hf_int hf_pos hf_prob hfh_int h_bound
  have hF_oo : initCDF f a θ₀ ∈ Ioo 0 1 := by
    refine ⟨?_, ?_⟩
    · simpa [initCDF_self] using strictMonoOn_initCDF hab.le hf_int hf_pos
        (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hθ₀) hθ₀.1
    · simpa [initCDF_right f a b hf_prob] using strictMonoOn_initCDF hab.le hf_int hf_pos
        (Ioo_subset_Icc_self hθ₀) (right_mem_Icc.mpr hab.le) hθ₀.2
  obtain ⟨δq, hδq_pos, K, _, hK⟩ := ironedDeriv01_const_near_pooled hLip hF_oo hstrict
  have hF_cont : ContinuousAt (initCDF f a) θ₀ :=
    (uIcc_of_le hab.le ▸ continuousOn_initCDF hf_int).continuousAt (Icc_mem_nhds hθ₀.1 hθ₀.2)
  have hev : ∀ᶠ θ in 𝓝 θ₀, initCDF f a θ ∈ Ioo (initCDF f a θ₀ - δq) (initCDF f a θ₀ + δq) :=
    hF_cont.tendsto.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨r, hr_pos, K, fun θ hθ => ?_⟩
  have hball : θ ∈ Metric.ball θ₀ r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hθ.1.1], by linarith [hθ.1.2]⟩
  exact hK (initCDF f a θ) (hr_sub hball)

lemma convexOn_cumWeighted_of_monotone {f h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hfh_int : IntervalIntegrable (fun θ => f θ * h θ) volume a b)
    (hh_mono : MonotoneOn h (Icc a b)) :
    ConvexOn ℝ (Icc 0 1) (cumWeighted f h a b) := by
  have hf_nn : ∀ θ ∈ Ioo a b, 0 ≤ f θ := fun θ hθ => (hf_pos θ hθ).le
  refine convexOn_of_slope_mono_adjacent (convex_Icc 0 1) ?_
  intro x y z hx hz hxy hyz
  have hy : y ∈ Icc 0 1 := Ioo_subset_Icc_self ⟨hx.1.trans_lt hxy, hyz.trans_le hz.2⟩
  obtain ⟨hQx, hFQx⟩ := initQuantile_mem_Icc hab hf_int hf_pos hf_prob hx
  obtain ⟨hQy, hFQy⟩ := initQuantile_mem_Icc hab hf_int hf_pos hf_prob hy
  obtain ⟨hQz, hFQz⟩ := initQuantile_mem_Icc hab hf_int hf_pos hf_prob hz
  have hQxy : initQuantile f a b x ≤ initQuantile f a b y :=
    monotoneOn_initQuantile hab hf_int hf_pos hf_prob hx hy hxy.le
  have hQyz : initQuantile f a b y ≤ initQuantile f a b z :=
    monotoneOn_initQuantile hab hf_int hf_pos hf_prob hy hz hyz.le
  have hsub_x : uIcc a (initQuantile f a b x) ⊆ uIcc a b := by
    rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hQx
  have hsub_y : uIcc a (initQuantile f a b y) ⊆ uIcc a b := by
    rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hQy
  have hsub_z : uIcc a (initQuantile f a b z) ⊆ uIcc a b := by
    rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hQz
  have hsub_xy : uIcc (initQuantile f a b x) (initQuantile f a b y) ⊆ uIcc a b := by
    rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc hQx hQy
  have hsub_yz : uIcc (initQuantile f a b y) (initQuantile f a b z) ⊆ uIcc a b := by
    rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc hQy hQz
  have hdiff1 : cumWeighted f h a b y - cumWeighted f h a b x =
      ∫ θ in (initQuantile f a b x)..(initQuantile f a b y), f θ * h θ :=
    intervalIntegral.integral_interval_sub_left (hfh_int.mono_set hsub_y) (hfh_int.mono_set hsub_x)
  have hdiff2 : cumWeighted f h a b z - cumWeighted f h a b y =
      ∫ θ in (initQuantile f a b y)..(initQuantile f a b z), f θ * h θ :=
    intervalIntegral.integral_interval_sub_left (hfh_int.mono_set hsub_z) (hfh_int.mono_set hsub_y)
  have hF1 : ∫ θ in (initQuantile f a b x)..(initQuantile f a b y), f θ = y - x := by
    rw [← intervalIntegral.integral_interval_sub_left (hf_int.mono_set hsub_y) (hf_int.mono_set hsub_x)]
    change initCDF f a (initQuantile f a b y) - initCDF f a (initQuantile f a b x) = y - x
    rw [hFQx, hFQy]
  have hF2 : ∫ θ in (initQuantile f a b y)..(initQuantile f a b z), f θ = z - y := by
    rw [← intervalIntegral.integral_interval_sub_left (hf_int.mono_set hsub_z) (hf_int.mono_set hsub_y)]
    change initCDF f a (initQuantile f a b z) - initCDF f a (initQuantile f a b y) = z - y
    rw [hFQy, hFQz]
  have h1 : cumWeighted f h a b y - cumWeighted f h a b x ≤
      (y - x) * h (initQuantile f a b y) := by
    rw [hdiff1, ← hF1, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_ae_restrict hQxy
      (hfh_int.mono_set hsub_xy) ((hf_int.mono_set hsub_xy).mul_const _) ?_
    have ha : ∀ᵐ θ : ℝ, θ ≠ a := by simp [ae_iff, measure_singleton]
    have hb : ∀ᵐ θ : ℝ, θ ≠ b := by simp [ae_iff, measure_singleton]
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ha, hb] with θ hnea hneb hθ
    have hθ_icc : θ ∈ Icc a b := ⟨hQx.1.trans hθ.1, hθ.2.trans hQy.2⟩
    have hθ_oo : θ ∈ Ioo a b := ⟨lt_of_le_of_ne hθ_icc.1 hnea.symm, lt_of_le_of_ne hθ_icc.2 hneb⟩
    exact mul_le_mul_of_nonneg_left (hh_mono hθ_icc hQy hθ.2) (hf_nn θ hθ_oo)
  have h2 : (z - y) * h (initQuantile f a b y) ≤
      cumWeighted f h a b z - cumWeighted f h a b y := by
    rw [hdiff2, ← hF2, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_ae_restrict hQyz
      ((hf_int.mono_set hsub_yz).mul_const _) (hfh_int.mono_set hsub_yz) ?_
    have ha : ∀ᵐ θ : ℝ, θ ≠ a := by simp [ae_iff, measure_singleton]
    have hb : ∀ᵐ θ : ℝ, θ ≠ b := by simp [ae_iff, measure_singleton]
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ha, hb] with θ hnea hneb hθ
    have hθ_icc : θ ∈ Icc a b := ⟨hQy.1.trans hθ.1, hθ.2.trans hQz.2⟩
    have hθ_oo : θ ∈ Ioo a b := ⟨lt_of_le_of_ne hθ_icc.1 hnea.symm, lt_of_le_of_ne hθ_icc.2 hneb⟩
    exact mul_le_mul_of_nonneg_left (hh_mono hQy hθ_icc hθ.1) (hf_nn θ hθ_oo)
  rw [div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)]
  nlinarith

lemma flatOnPooled_of_monotone {f h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hfh_int : IntervalIntegrable (fun θ => f θ * h θ) volume a b)
    (hh_mono : MonotoneOn h (Icc a b)) (α : ℝ → ℝ) :
    FlatOnPooled f h a b α := by
  intro θ₀ hθ₀ hstrict
  exfalso
  have hf_nn : ∀ θ ∈ Ioo a b, 0 ≤ f θ := fun θ hθ => (hf_pos θ hθ).le
  have hF_mem := initCDF_mem_Icc hab.le hf_int hf_nn hf_prob (Ioo_subset_Icc_self hθ₀)
  have hconv := convexOn_cumWeighted_of_monotone hab hf_int hf_pos hf_prob hfh_int hh_mono
  rw [convexMinorant01_eq_of_convex hconv hF_mem] at hstrict
  exact lt_irrefl _ hstrict

private lemma ironed_layerCake_aux {f h α : ℝ → ℝ} {a b : ℝ} {M : ℝ≥0} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hfh_int : IntervalIntegrable (fun θ => f θ * h θ) volume a b)
    (h_bound : ∀ θ ∈ Icc a b, |h θ| ≤ (M : ℝ))
    (hα_mono : MonotoneOn α (Icc a b)) :
    let w : ℝ → ℝ := fun θ => f θ * (h θ - ironedFn f h a b M θ)
    let c : ℝ := α a
    let d : ℝ := α b
    c ≤ d ∧
    IntervalIntegrable (fun θ => w θ * α θ) volume a b ∧
    (∀ y ∈ Ioo c d, ∃ θ_y ∈ Icc a b,
      (∀ θ ∈ Icc a b, θ < θ_y → α θ ≤ y) ∧
      (∀ θ ∈ Icc a b, θ_y < θ → y < α θ) ∧
      (∫ θ in a..b, w θ * (if y < α θ then (1 : ℝ) else 0)) = -ironedGap f h a b θ_y) ∧
    (∫ θ in a..b, w θ * α θ) =
      ∫ y in c..d, ∫ θ in a..b, w θ * (if y < α θ then (1 : ℝ) else 0) := by
  intro w c d
  have hcd : c ≤ d := hα_mono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  let α' : ℝ → ℝ := fun θ => if θ ≤ a then c else if b ≤ θ then d else α θ
  have hα'_eq : ∀ θ ∈ Icc a b, α' θ = α θ := by
    intro θ hθ
    dsimp only [α']
    split_ifs with ha hb
    · rw [le_antisymm ha hθ.1]
    · rw [le_antisymm hθ.2 hb]
    · rfl
  have hα'_mono : Monotone α' := by
    intro x y hxy
    have hmem : ∀ z, α' z ∈ Icc c d := by
      intro z
      dsimp only [α']
      split_ifs with hz1 hz2
      · exact left_mem_Icc.mpr hcd
      · exact right_mem_Icc.mpr hcd
      · have hz_icc : z ∈ Icc a b := ⟨le_of_not_ge hz1, le_of_not_ge hz2⟩
        exact ⟨hα_mono (left_mem_Icc.mpr hab.le) hz_icc hz_icc.1,
          hα_mono hz_icc (right_mem_Icc.mpr hab.le) hz_icc.2⟩
    rcases le_or_gt x a with hxa | hax
    · have : α' x = c := by simp [α', hxa]
      rw [this]; exact (hmem y).1
    · rcases le_or_gt b y with hby | hyb
      · have hnay : ¬ y ≤ a := not_le_of_gt (hax.trans_le hxy)
        have : α' y = d := by simp [α', hnay, hby]
        rw [this]; exact (hmem x).2
      · have hx_icc : x ∈ Icc a b := ⟨hax.le, hxy.trans hyb.le⟩
        have hy_icc : y ∈ Icc a b := ⟨(hax.trans_le hxy).le, hyb.le⟩
        rw [hα'_eq x hx_icc, hα'_eq y hy_icc]
        exact hα_mono hx_icc hy_icc hxy
  have hw_eq : w = fun θ => f θ * h θ - f θ * ironedFn f h a b M θ := by
    ext θ; dsimp only [w]; ring
  have hw_int : IntervalIntegrable w volume a b := by
    rw [hw_eq]
    exact hfh_int.sub (intervalIntegrable_mul_ironedFn hab hf_int hf_pos hf_prob hfh_int h_bound)
  have hw_ioc : IntegrableOn w (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hw_int
  have hwα_int : IntervalIntegrable (fun θ => w θ * α θ) volume a b := by
    let B : ℝ := max |c| |d|
    have hwα'_meas : AEStronglyMeasurable (fun θ => w θ * α' θ) (volume.restrict (Ioc a b)) :=
      hw_ioc.aestronglyMeasurable.mul hα'_mono.measurable.aestronglyMeasurable
    have hwα'_int : IntegrableOn (fun θ => w θ * α' θ) (Ioc a b) volume := by
      refine (hw_ioc.abs.const_mul B).mono' hwα'_meas ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun θ hθ => ?_
      have hθ_icc : θ ∈ Icc a b := ⟨hθ.1.le, hθ.2⟩
      rw [hα'_eq θ hθ_icc, Real.norm_eq_abs, abs_mul, mul_comm |w θ| _]
      have hc_le : c ≤ α θ := hα_mono (left_mem_Icc.mpr hab.le) hθ_icc hθ_icc.1
      have hd_le : α θ ≤ d := hα_mono hθ_icc (right_mem_Icc.mpr hab.le) hθ_icc.2
      have hα_bd : |α θ| ≤ B := abs_le.mpr
        ⟨by linarith [neg_abs_le c, le_max_left |c| |d|],
         by linarith [le_abs_self d, le_max_right |c| |d|]⟩
      exact mul_le_mul_of_nonneg_right hα_bd (abs_nonneg _)
    have hcongr : EqOn (fun θ => w θ * α' θ) (fun θ => w θ * α θ) (Ioc a b) := by
      intro θ hθ
      dsimp only
      rw [hα'_eq θ ⟨hθ.1.le, hθ.2⟩]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (hwα'_int.congr_fun hcongr measurableSet_Ioc)
  have h_y_slice : ∀ y ∈ Ioo c d, ∃ θ_y ∈ Icc a b,
      (∀ θ ∈ Icc a b, θ < θ_y → α θ ≤ y) ∧
      (∀ θ ∈ Icc a b, θ_y < θ → y < α θ) ∧
      (∫ θ in a..b, w θ * (if y < α θ then (1 : ℝ) else 0)) = -ironedGap f h a b θ_y := by
    intro y hy
    let S : Set ℝ := { θ ∈ Icc a b | y < α θ }
    have hS_ne : S.Nonempty := ⟨b, right_mem_Icc.mpr hab.le, hy.2⟩
    have hS_bdd : BddBelow S := ⟨a, fun _ h => h.1.1⟩
    let θ_y : ℝ := sInf S
    have hθy_mem : θ_y ∈ Icc a b :=
      ⟨le_csInf hS_ne fun _ h => h.1.1, csInf_le hS_bdd ⟨right_mem_Icc.mpr hab.le, hy.2⟩⟩
    have h_lt : ∀ θ ∈ Icc a b, θ < θ_y → α θ ≤ y := by
      intro θ hθ hlt
      by_contra hgt
      exact absurd (csInf_le hS_bdd ⟨hθ, lt_of_not_ge hgt⟩) (not_le_of_gt hlt)
    have h_gt : ∀ θ ∈ Icc a b, θ_y < θ → y < α θ := by
      intro θ hθ hlt
      obtain ⟨θ', hθ'_mem, hθ'_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hlt
      exact hθ'_mem.2.trans_le (hα_mono hθ'_mem.1 hθ hθ'_lt.le)
    refine ⟨θ_y, hθy_mem, h_lt, h_gt, ?_⟩
    have hne : ∀ᵐ θ : ℝ, θ ≠ θ_y := by simp [ae_iff, measure_singleton]
    have hae_eq : ∀ᵐ θ, θ ∈ uIoc a b →
        w θ * (if y < α θ then (1 : ℝ) else 0) =
          w θ - {x | x ≤ θ_y}.indicator w θ := by
      filter_upwards [hne] with θ hneq hθ
      rw [uIoc_of_le hab.le] at hθ
      have hθ_icc : θ ∈ Icc a b := ⟨hθ.1.le, hθ.2⟩
      rcases lt_or_gt_of_ne hneq with hlt | hgt
      · have hle_y := h_lt θ hθ_icc hlt
        simp [not_lt_of_ge hle_y, hlt.le, Set.indicator]
      · have hgt_y := h_gt θ hθ_icc hgt
        simp [hgt_y, not_le_of_gt hgt, Set.indicator]
    have h_ind_int : IntervalIntegrable ({x | x ≤ θ_y}.indicator w) volume a b := by
      rw [intervalIntegrable_iff, uIoc_of_le hab.le]
      exact hw_ioc.indicator measurableSet_Iic
    have h_sub_eq :
        ∫ θ in a..b, w θ * (if y < α θ then (1 : ℝ) else 0) =
          (∫ θ in a..b, w θ) - ∫ θ in a..b, {x | x ≤ θ_y}.indicator w θ := by
      rw [intervalIntegral.integral_congr_ae hae_eq, intervalIntegral.integral_sub hw_int h_ind_int]
    rw [h_sub_eq, intervalIntegral.integral_indicator hθy_mem,
      show ∫ θ in a..b, w θ = 0 from
        integral_mul_sub_ironedFn_ab hab hf_int hf_pos hf_prob hfh_int h_bound,
      zero_sub,
      show ∫ θ in a..θ_y, w θ = ironedGap f h a b θ_y from
        integral_mul_sub_ironedFn_eq_ironedGap hab hf_int hf_pos hf_prob hfh_int h_bound hθy_mem]
  have h_swap_eq : ∫ θ in a..b, w θ * α θ =
      ∫ y in c..d, ∫ θ in a..b, w θ * (if y < α θ then (1 : ℝ) else 0) := by
    let K' : ℝ → ℝ → ℝ := fun θ y => w θ * (if y < α' θ then (1 : ℝ) else 0)
    have hK'_int : Integrable (uncurry K')
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
      let S_lt : Set (ℝ × ℝ) := { p | p.2 < α' p.1 }
      have hSm : MeasurableSet S_lt :=
        measurableSet_lt measurable_snd (hα'_mono.measurable.comp measurable_fst)
      have hone : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc c d)) := integrable_const 1
      have hg : Integrable (fun p : ℝ × ℝ => w p.1 * (1 : ℝ))
          ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) :=
        hw_ioc.mul_prod hone
      have h_eq : uncurry K' = S_lt.indicator (fun p : ℝ × ℝ => w p.1 * (1 : ℝ)) := by
        ext ⟨θ, y⟩
        dsimp only [uncurry, K', Set.indicator]
        by_cases h : y < α' θ <;> simp [S_lt, h]
      rw [h_eq]
      exact hg.indicator hSm
    have hswap := intervalIntegral_swap_of_le hab.le hcd hK'_int
    have hlhs : ∫ θ in a..b, w θ * α θ = ∫ θ in a..b, ∫ y in c..d, K' θ y := by
      have hcongr : EqOn (fun θ => ∫ y in c..d, K' θ y) (fun θ => w θ * α θ - w θ * c) (uIcc a b) := by
        intro θ hθ
        rw [uIcc_of_le hab.le] at hθ
        have hα_mem : α θ ∈ Icc c d :=
          ⟨hα_mono (left_mem_Icc.mpr hab.le) hθ hθ.1, hα_mono hθ (right_mem_Icc.mpr hab.le) hθ.2⟩
        have h_ae_y : ∀ᵐ y : ℝ, y ∈ uIoc c d →
            K' θ y = w θ * {y | y ≤ α θ}.indicator (fun _ => (1 : ℝ)) y := by
          have hne : ∀ᵐ y : ℝ, y ≠ α θ := by simp [ae_iff, measure_singleton]
          filter_upwards [hne] with y hneq _
          dsimp only [K']
          rw [hα'_eq θ hθ]
          rcases lt_or_gt_of_ne hneq with hlt | hgt
          · simp [hlt, hlt.le, Set.indicator]
          · simp [not_lt_of_gt hgt, not_le_of_gt hgt, Set.indicator]
        dsimp only
        rw [intervalIntegral.integral_congr_ae h_ae_y, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_indicator hα_mem, intervalIntegral.integral_const, smul_eq_mul,
          mul_one]
        ring
      have h_zero : ∫ θ in a..b, w θ = 0 :=
        integral_mul_sub_ironedFn_ab hab hf_int hf_pos hf_prob hfh_int h_bound
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_sub hwα_int (hw_int.mul_const c),
        intervalIntegral.integral_mul_const, h_zero, zero_mul, sub_zero]
    have hrhs : (∫ y in c..d, ∫ θ in a..b, K' θ y) =
        ∫ y in c..d, ∫ θ in a..b, w θ * (if y < α θ then (1 : ℝ) else 0) := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le hab.le] at hθ
      dsimp only [K']
      rw [hα'_eq θ hθ]
    rw [hlhs, hswap, hrhs]
  exact ⟨hcd, hwα_int, h_y_slice, h_swap_eq⟩

/-- **Myerson Ironing Inequality**: for any monotone function `α` on `[a, b]`, replacing `h` by
its ironed version `ironedFn f h a b M` can only increase `∫ f * h * α`. -/
theorem ironed_integral_le {f h α : ℝ → ℝ} {a b : ℝ} {M : ℝ≥0} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hfh_int : IntervalIntegrable (fun θ => f θ * h θ) volume a b)
    (h_bound : ∀ θ ∈ Icc a b, |h θ| ≤ (M : ℝ))
    (hα_mono : MonotoneOn α (Icc a b)) :
    IntervalIntegrable (fun θ => f θ * (h θ - ironedFn f h a b M θ) * α θ) volume a b ∧
    ∫ θ in a..b, f θ * (h θ - ironedFn f h a b M θ) * α θ ≤ 0 := by
  obtain ⟨hcd, hwα_int, h_y_slice, h_swap_eq⟩ :=
    ironed_layerCake_aux hab hf_int hf_pos hf_prob hfh_int h_bound hα_mono
  refine ⟨hwα_int, ?_⟩
  rw [h_swap_eq]
  rw [intervalIntegral.integral_of_le hcd]
  refine setIntegral_nonpos_of_ae_restrict ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
  have hned : ∀ᵐ y : ℝ, y ≠ α b := by simp [ae_iff, measure_singleton]
  filter_upwards [hned] with y hne hy
  have hy_oo : y ∈ Ioo (α a) (α b) := ⟨hy.1, lt_of_le_of_ne hy.2 hne⟩
  obtain ⟨θ_y, hθy_mem, _, _, heq⟩ := h_y_slice y hy_oo
  rw [heq]
  exact neg_nonpos.mpr (ironedGap_nonneg hab hf_int hf_pos hf_prob hfh_int h_bound hθy_mem)

/-- **Myerson Ironing Equality**: whenever `α` is monotone on `[a, b]` and locally constant on
every strict pooling point (`FlatOnPooled`), ironing preserves `∫ f * h * α` exactly. -/
theorem ironed_integral_eq_of_flat_on_pooled {f h α : ℝ → ℝ} {a b : ℝ} {M : ℝ≥0} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b) (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hfh_int : IntervalIntegrable (fun θ => f θ * h θ) volume a b)
    (h_bound : ∀ θ ∈ Icc a b, |h θ| ≤ (M : ℝ))
    (hα_mono : MonotoneOn α (Icc a b))
    (hflat : FlatOnPooled f h a b α) :
    ∫ θ in a..b, f θ * (h θ - ironedFn f h a b M θ) * α θ = 0 := by
  obtain ⟨hcd, _, h_y_slice, h_swap_eq⟩ :=
    ironed_layerCake_aux hab hf_int hf_pos hf_prob hfh_int h_bound hα_mono
  rw [h_swap_eq, intervalIntegral.integral_of_le hcd]
  have h_ae_zero : ∀ᵐ y ∂(volume.restrict (Ioc (α a) (α b))),
      (∫ θ in a..b, f θ * (h θ - ironedFn f h a b M θ) * (if y < α θ then (1 : ℝ) else 0)) = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hned : ∀ᵐ y : ℝ, y ≠ α b := by simp [ae_iff, measure_singleton]
    filter_upwards [hned] with y hne hy
    have hy_oo : y ∈ Ioo (α a) (α b) := ⟨hy.1, lt_of_le_of_ne hy.2 hne⟩
    obtain ⟨θ_y, hθy_mem, h_lt, h_gt, heq⟩ := h_y_slice y hy_oo
    rw [heq, neg_eq_zero]
    rcases eq_or_lt_of_le hθy_mem.1 with h_eqa | ha_lt
    · rw [← h_eqa]; exact ironedGap_left hab hf_int hf_pos hf_prob hfh_int h_bound
    · rcases eq_or_lt_of_le hθy_mem.2 with h_eqb | hlt_b
      · rw [h_eqb]; exact ironedGap_right hab hf_int hf_pos hf_prob hfh_int h_bound
      · have hθy_oo : θ_y ∈ Ioo a b := ⟨ha_lt, hlt_b⟩
        have hf_nn : ∀ θ ∈ Ioo a b, 0 ≤ f θ := fun θ hθ => (hf_pos θ hθ).le
        have hF_mem := initCDF_mem_Icc hab.le hf_int hf_nn hf_prob hθy_mem
        have hLip := lipschitzOnWith_cumWeighted hab hf_int hf_pos hf_prob hfh_int h_bound
        have hle := convexMinorant01_le hLip hF_mem
        suffices heq_GH :
            cumWeighted f h a b (initCDF f a θ_y) =
              convexMinorant01 (cumWeighted f h a b) (initCDF f a θ_y) by
          simp [ironedGap, heq_GH]
        symm
        by_contra hneq
        have hstrict := lt_of_le_of_ne hle hneq
        obtain ⟨δ, hδ_pos, K, hK⟩ := hflat θ_y hθy_oo hstrict
        let θ₁ : ℝ := (max a (θ_y - δ) + θ_y) / 2
        let θ₂ : ℝ := (θ_y + min b (θ_y + δ)) / 2
        have hθ₁_gt_max : max a (θ_y - δ) < θ₁ := by
          have h1 : max a (θ_y - δ) < θ_y := max_lt ha_lt (by linarith)
          dsimp only [θ₁]; linarith
        have hθ₁_lt : θ₁ < θ_y := by
          have h1 : max a (θ_y - δ) < θ_y := max_lt ha_lt (by linarith)
          dsimp only [θ₁]; linarith
        have hθ₁_mem : θ₁ ∈ Ioo (θ_y - δ) (θ_y + δ) ∩ Icc a b :=
          ⟨⟨(le_max_right a (θ_y - δ)).trans_lt hθ₁_gt_max, by linarith⟩,
           ⟨(le_max_left a (θ_y - δ)).trans hθ₁_gt_max.le, hθ₁_lt.le.trans hθy_mem.2⟩⟩
        have hθ₂_gt : θ_y < θ₂ := by
          have h2 : θ_y < min b (θ_y + δ) := lt_min hlt_b (by linarith)
          dsimp only [θ₂]; linarith
        have hθ₂_lt_min : θ₂ < min b (θ_y + δ) := by
          have h2 : θ_y < min b (θ_y + δ) := lt_min hlt_b (by linarith)
          dsimp only [θ₂]; linarith
        have hθ₂_mem : θ₂ ∈ Ioo (θ_y - δ) (θ_y + δ) ∩ Icc a b :=
          ⟨⟨by linarith, hθ₂_lt_min.trans_le (min_le_right b (θ_y + δ))⟩,
           ⟨hθy_mem.1.trans hθ₂_gt.le, hθ₂_lt_min.le.trans (min_le_left b (θ_y + δ))⟩⟩
        have hα₁ : α θ₁ ≤ y := h_lt θ₁ hθ₁_mem.2 hθ₁_lt
        have hα₂ : y < α θ₂ := h_gt θ₂ hθ₂_mem.2 hθ₂_gt
        have hK1 : α θ₁ = K := hK θ₁ hθ₁_mem
        have hK2 : α θ₂ = K := hK θ₂ hθ₂_mem
        linarith
  rw [integral_congr_ae h_ae_zero, integral_zero]

end DynamicIroning

section Theorem4Irregular

variable {T : ℕ} {E : Type*} [MeasurableSpace E]

/-- Ironed initial-type Myerson virtual value `h_bar(θ₁) = ironedDeriv01 H M (F(θ₁))`. -/
noncomputable def ironedVirtualValue0 (f : ℝ → ℝ) (a b : ℝ) (M : ℝ≥0) (θ₁ : ℝ) : ℝ :=
  ironedFn f (myersonVirtualValue f a) a b M θ₁

/-- Ironed dynamic virtual value in the linear-payoff environment (`u_t = θ_t x_t`):
`J_bar_t(θ₁, ε) = θ_t(θ₁, ε) - (θ₁ - h_bar(θ₁)) * I_0^t(θ₁, ε)`. -/
noncomputable def ironedDynamicVirtualValue (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (f : ℝ → ℝ) (a b : ℝ) (M : ℝ≥0) (hT : 0 < T) (θ₁ : ℝ) (ε : Fin T → E) (t : Fin T) : ℝ :=
  let θ := typePath φ hT θ₁ ε
  θ t - (θ₁ - ironedVirtualValue0 f a b M θ₁) * pathIRF φ θ ε ⟨0, hT⟩ t

/-- Period-`t` pathwise ironed dynamic virtual surplus for action `x_t`. -/
noncomputable def ironedPeriodDynamicVirtualSurplus (_δ : ℝ)
    (φ : Fin T → (Fin T → ℝ) → E → ℝ) (vP : Fin T → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ) (a b : ℝ) (M : ℝ≥0) (hT : 0 < T)
    (θ₁ : ℝ) (ε : Fin T → E) (t : Fin T) (x_t : ℝ) : ℝ :=
  ironedDynamicVirtualValue φ f a b M hT θ₁ ε t * x_t + vP t (typePath φ hT θ₁ ε t) x_t

/-- Total discounted pathwise ironed dynamic virtual surplus along `(θ₁, ε)`. -/
noncomputable def ironedPathDynamicVirtualSurplus (δ : ℝ)
    (φ : Fin T → (Fin T → ℝ) → E → ℝ) (vP : Fin T → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ) (a b : ℝ) (M : ℝ≥0) (hT : 0 < T)
    (alloc : Fin T → (Fin T → ℝ) → ℝ) (θ₁ : ℝ) (ε : Fin T → E) : ℝ :=
  let θ := typePath φ hT θ₁ ε
  ∑ t : Fin T, δ ^ (t : ℕ) * ironedPeriodDynamicVirtualSurplus δ φ vP f a b M hT θ₁ ε t (alloc t θ)

/-- Expected ironed dynamic virtual surplus conditional on initial type `θ₁`. -/
noncomputable def ironedExpectedDynamicVirtualSurplus (δ : ℝ)
    (φ : Fin T → (Fin T → ℝ) → E → ℝ) (vP : Fin T → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ) (a b : ℝ) (M : ℝ≥0) (μ : Measure (Fin T → E)) (hT : 0 < T)
    (alloc : Fin T → (Fin T → ℝ) → ℝ) (θ₁ : ℝ) : ℝ :=
  ∫ ε, ironedPathDynamicVirtualSurplus δ φ vP f a b M hT alloc θ₁ ε ∂μ

/-- Ex-ante expected ironed dynamic virtual surplus. -/
noncomputable def totalIronedDynamicVirtualSurplus (δ : ℝ)
    (φ : Fin T → (Fin T → ℝ) → E → ℝ) (vP : Fin T → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ) (a b : ℝ) (M : ℝ≥0) (μ : Measure (Fin T → E)) (hT : 0 < T)
    (alloc : Fin T → (Fin T → ℝ) → ℝ) : ℝ :=
  ∫ θ₁ in a..b, f θ₁ * ironedExpectedDynamicVirtualSurplus δ φ vP f a b M μ hT alloc θ₁

omit [MeasurableSpace E] in
lemma ironedPeriodDynamicVirtualSurplus_eq_add (δ : ℝ)
    (φ : Fin T → (Fin T → ℝ) → E → ℝ) (vP : Fin T → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ) (a b : ℝ) (M : ℝ≥0) (hT : 0 < T)
    (θ₁ : ℝ) (ε : Fin T → E) (t : Fin T) (x_t : ℝ) :
    ironedPeriodDynamicVirtualSurplus δ φ vP f a b M hT θ₁ ε t x_t =
      periodDynamicVirtualSurplus (linearEnv T δ φ) vP f a hT θ₁ ε t x_t +
        (ironedVirtualValue0 f a b M θ₁ - myersonVirtualValue f a θ₁) *
          x_t * pathIRF φ (typePath φ hT θ₁ ε) ε ⟨0, hT⟩ t := by
  simp only [ironedPeriodDynamicVirtualSurplus, ironedDynamicVirtualValue,
    periodDynamicVirtualSurplus, linearEnv, myersonVirtualValue]
  ring

omit [MeasurableSpace E] in
lemma intervalIntegrable_mul_myersonVirtualValue {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_int : IntervalIntegrable f volume a b)
    (hf_nz : ∀ᵐ θ₁, θ₁ ∈ Ioc a b → f θ₁ ≠ 0) :
    IntervalIntegrable (fun θ₁ => f θ₁ * myersonVirtualValue f a θ₁) volume a b := by
  have h1 : IntervalIntegrable (fun θ₁ : ℝ => f θ₁ * θ₁) volume a b :=
    hf_int.mul_continuousOn continuous_id.continuousOn
  have h2 : IntervalIntegrable (initSurvival f a) volume a b :=
    (continuousOn_initSurvival hf_int).intervalIntegrable
  refine (h1.sub h2).congr_ae ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
  filter_upwards [hf_nz] with θ₁ hnz hθ₁
  have hne := hnz hθ₁
  dsimp only [myersonVirtualValue, invHazardRate]
  rw [mul_sub, mul_div_cancel₀ _ hne]

/-- **Theorem 2 Corollary (Monotonicity of Envelope Integrand under State-Independent IRFs)**:
when period-0 IRFs `I_0^t(θ₁, ε)` are independent of initial type `θ₁ ∈ [a, b]` (e.g., all
AR(1) / affine shock transitions), Average Monotonicity (`dynamic_ic_average_monotonicity`)
implies that `D(θ₁) = E[ ∑_t δ^t x_t(θ) I_0^t | θ₀ = θ₁ ]` is monotone increasing on `[a, b]`. -/
theorem monotoneOn_dynamicEnvelopeIntegrand_of_indepIRF
    {δ : ℝ} {φ : Fin T → (Fin T → ℝ) → E → ℝ} {mech : DynamicMechanism T ℝ}
    {μ : Measure (Fin T → E)} {hT : 0 < T} {a b : ℝ}
    (reg : ContEnvelopeReg (linearEnv T δ φ) mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b)
    (hic : MimicIC (linearEnv T δ φ) mech μ hT a b)
    (hIRF_indep : ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, ∀ ε : Fin T → E, ∀ t : Fin T,
      pathIRF φ (typePath φ hT s₁ ε) ε ⟨0, hT⟩ t =
        pathIRF φ (typePath φ hT s₂ ε) ε ⟨0, hT⟩ t)
    (hD_eps_int : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => ∑ t : Fin T,
        δ ^ (t : ℕ) * mech.alloc t (typePath φ hT θ₁ ε) *
          pathIRF φ (typePath φ hT θ₁ ε) ε ⟨0, hT⟩ t) μ) :
    MonotoneOn (dynamicEnvelopeIntegrand (linearEnv T δ φ) mech μ hT) (Icc a b) := by
  let D := dynamicEnvelopeIntegrand (linearEnv T δ φ) mech μ hT
  have hcont_ic : ContMimicIC (linearEnv T δ φ) mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b := by
    intro z hz r hr
    simpa only [contExpectedPayoff, contValue, mimicExpectedPayoff, mechanismValue,
      typePath, contPayoff_zero_eq_pathPayoff] using hic z hz r hr
  have hIci0 : Finset.Ici (⟨0, hT⟩ : Fin T) = Finset.univ := by
    ext t; simp [Fin.le_def]
  have hint_cross : ∀ s ∈ Icc a b, ∀ r ∈ Icc a b,
      Integrable (fun ε => ∑ t ∈ Finset.Ici (⟨0, hT⟩ : Fin T),
        δ ^ (t.val - (⟨0, hT⟩ : Fin T).val) *
          mech.alloc t (contTypePath φ ⟨0, hT⟩ (fun _ => 0) r ε) *
          pathIRF φ (contTypePath φ ⟨0, hT⟩ (fun _ => 0) s ε) ε ⟨0, hT⟩ t) μ := by
    intro s hs r hr
    have heq : (fun ε => ∑ t ∈ Finset.Ici (⟨0, hT⟩ : Fin T),
        δ ^ (t.val - (⟨0, hT⟩ : Fin T).val) *
          mech.alloc t (contTypePath φ ⟨0, hT⟩ (fun _ => 0) r ε) *
          pathIRF φ (contTypePath φ ⟨0, hT⟩ (fun _ => 0) s ε) ε ⟨0, hT⟩ t) =
        (fun ε => ∑ t : Fin T,
          δ ^ (t : ℕ) * mech.alloc t (typePath φ hT r ε) *
            pathIRF φ (typePath φ hT r ε) ε ⟨0, hT⟩ t) := by
      ext ε
      rw [hIci0]
      dsimp only [typePath] at hIRF_indep
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Nat.sub_zero, typePath]
      rw [hIRF_indep s hs r hr ε t]
    rw [heq]
    exact hD_eps_int r hr
  have h_env_b := (dynamic_envelope_theorem reg hic (right_mem_Icc.mpr reg.hab)).1
  intro r hr z hz hrz
  rcases eq_or_lt_of_le hrz with rfl | hlt
  · exact le_rfl
  · have havg1 := dynamic_ic_average_monotonicity reg hcont_ic hint_cross hz hr
    have havg2 := dynamic_ic_average_monotonicity reg hcont_ic hint_cross hr hz
    have h_inner_eq : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
        (∫ ε, ∑ t ∈ Finset.Ici (⟨0, hT⟩ : Fin T),
          δ ^ (t.val - (⟨0, hT⟩ : Fin T).val) *
            (mech.alloc t (contTypePath φ ⟨0, hT⟩ (fun _ => 0) u ε) -
              mech.alloc t (contTypePath φ ⟨0, hT⟩ (fun _ => 0) v ε)) *
            pathIRF φ (contTypePath φ ⟨0, hT⟩ (fun _ => 0) u ε) ε ⟨0, hT⟩ t ∂μ) = D u - D v := by
      intro u hu v hv
      have hu_int : Integrable (fun ε => ∑ t : Fin T,
          δ ^ (t : ℕ) * mech.alloc t (typePath φ hT u ε) *
            pathIRF φ (typePath φ hT u ε) ε ⟨0, hT⟩ t) μ := hD_eps_int u hu
      have hv_int : Integrable (fun ε => ∑ t : Fin T,
          δ ^ (t : ℕ) * mech.alloc t (typePath φ hT v ε) *
            pathIRF φ (typePath φ hT v ε) ε ⟨0, hT⟩ t) μ := hD_eps_int v hv
      have heq_f : (fun ε => ∑ t ∈ Finset.Ici (⟨0, hT⟩ : Fin T),
          δ ^ (t.val - (⟨0, hT⟩ : Fin T).val) *
            (mech.alloc t (contTypePath φ ⟨0, hT⟩ (fun _ => 0) u ε) -
              mech.alloc t (contTypePath φ ⟨0, hT⟩ (fun _ => 0) v ε)) *
            pathIRF φ (contTypePath φ ⟨0, hT⟩ (fun _ => 0) u ε) ε ⟨0, hT⟩ t) =
          (fun ε =>
            (∑ t : Fin T, δ ^ (t : ℕ) * mech.alloc t (typePath φ hT u ε) *
              pathIRF φ (typePath φ hT u ε) ε ⟨0, hT⟩ t) -
            (∑ t : Fin T, δ ^ (t : ℕ) * mech.alloc t (typePath φ hT v ε) *
              pathIRF φ (typePath φ hT v ε) ε ⟨0, hT⟩ t)) := by
        ext ε
        rw [hIci0, ← Finset.sum_sub_distrib]
        dsimp only [typePath] at hIRF_indep
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [Nat.sub_zero, typePath]
        rw [hIRF_indep u hu v hv ε t]
        ring
      rw [heq_f, integral_sub hu_int hv_int]
      rfl
    have hcongr1 :
        (∫ s in r..z, ∫ ε, ∑ t ∈ Finset.Ici (⟨0, hT⟩ : Fin T),
          δ ^ (t.val - (⟨0, hT⟩ : Fin T).val) *
            (mech.alloc t (contTypePath φ ⟨0, hT⟩ (fun _ => 0) s ε) -
              mech.alloc t (contTypePath φ ⟨0, hT⟩ (fun _ => 0) r ε)) *
            pathIRF φ (contTypePath φ ⟨0, hT⟩ (fun _ => 0) s ε) ε ⟨0, hT⟩ t ∂μ) =
        ∫ s in r..z, (D s - D r) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hlt.le] at hs
      exact h_inner_eq s ⟨hr.1.trans hs.1, hs.2.trans hz.2⟩ r hr
    have hcongr2 :
        (∫ s in z..r, ∫ ε, ∑ t ∈ Finset.Ici (⟨0, hT⟩ : Fin T),
          δ ^ (t.val - (⟨0, hT⟩ : Fin T).val) *
            (mech.alloc t (contTypePath φ ⟨0, hT⟩ (fun _ => 0) s ε) -
              mech.alloc t (contTypePath φ ⟨0, hT⟩ (fun _ => 0) z ε)) *
            pathIRF φ (contTypePath φ ⟨0, hT⟩ (fun _ => 0) s ε) ε ⟨0, hT⟩ t ∂μ) =
        ∫ s in z..r, (D s - D z) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_comm, uIcc_of_le hlt.le] at hs
      exact h_inner_eq s ⟨hr.1.trans hs.1, hs.2.trans hz.2⟩ z hz
    rw [hcongr1] at havg1
    rw [hcongr2, intervalIntegral.integral_symm r z, ← intervalIntegral.integral_neg] at havg2
    have hD_rz : IntervalIntegrable D volume r z := by
      refine h_env_b.mono_set ?_
      rw [uIcc_of_le reg.hab, uIcc_of_le hlt.le]
      exact Icc_subset_Icc hr.1 hz.2
    have h_add := intervalIntegral.integral_add (hD_rz.sub (intervalIntegrable_const (c := D r)))
      ((intervalIntegrable_const (c := D z)).sub hD_rz)
    have h_sum_fn : (fun s => (D s - D r) + -(D s - D z)) = (fun _ => D z - D r) := by
      ext s; ring
    have h_add_pos : 0 ≤ (z - r) * (D z - D r) := by
      have hconst : ∫ (_ : ℝ) in r..z, (D z - D r) = (z - r) • (D z - D r) :=
        intervalIntegral.integral_const (D z - D r)
      rw [smul_eq_mul] at hconst
      have hsum : ∫ s in r..z, ((D s - D r) + -(D s - D z)) = (z - r) * (D z - D r) := by
        rw [h_sum_fn, hconst]
      have h_le : 0 ≤ (∫ s in r..z, (D s - D r)) + ∫ s in r..z, -(D s - D z) := add_nonneg havg1 havg2
      have h_eq' : (∫ s in r..z, (D s - D r)) + ∫ s in r..z, -(D s - D z) =
          ∫ s in r..z, ((D s - D r) + -(D s - D z)) := by
        have h_neg_int : (∫ s in r..z, -(D s - D z)) = ∫ s in r..z, (D z - D s) :=
          intervalIntegral.integral_congr fun s _ => by ring
        rw [h_neg_int, ← h_add]
        exact intervalIntegral.integral_congr fun s _ => by ring
      linarith
    have hdz_nonneg : 0 ≤ D z - D r := by
      by_contra hneg
      have hlt_diff : D z - D r < 0 := lt_of_not_ge hneg
      have hmul_neg : (z - r) * (D z - D r) < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hlt_diff
      linarith
    linarith

lemma totalDynamicVirtualSurplus_sub_ironed
    {δ : ℝ} {φ : Fin T → (Fin T → ℝ) → E → ℝ} {vP : Fin T → ℝ → ℝ → ℝ}
    {mech : DynamicMechanism T ℝ} {μ : Measure (Fin T → E)} {hT : 0 < T}
    {f : ℝ → ℝ} {a b : ℝ} {M : ℝ≥0} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b)
    (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hf_nz : ∀ᵐ θ₁, θ₁ ∈ Ioc a b → f θ₁ ≠ 0)
    (hM_bound : ∀ θ₁ ∈ Icc a b, |myersonVirtualValue f a θ₁| ≤ (M : ℝ))
    (hint : OptimalMechIntegrability (linearEnv T δ φ) vP mech μ hT f a b)
    (hD_mono : MonotoneOn (dynamicEnvelopeIntegrand (linearEnv T δ φ) mech μ hT) (Icc a b)) :
    IntervalIntegrable
      (fun θ₁ => f θ₁ * ironedExpectedDynamicVirtualSurplus δ φ vP f a b M μ hT mech.alloc θ₁)
      volume a b ∧
    totalDynamicVirtualSurplus (linearEnv T δ φ) vP f a b μ hT mech.alloc -
      totalIronedDynamicVirtualSurplus δ φ vP f a b M μ hT mech.alloc =
      ∫ θ₁ in a..b,
        f θ₁ * (myersonVirtualValue f a θ₁ - ironedVirtualValue0 f a b M θ₁) *
          dynamicEnvelopeIntegrand (linearEnv T δ φ) mech μ hT θ₁ := by
  let D := dynamicEnvelopeIntegrand (linearEnv T δ φ) mech μ hT
  have hfh_int := intervalIntegrable_mul_myersonVirtualValue hab.le hf_int hf_nz
  obtain ⟨hwD_int, _⟩ := ironed_integral_le hab hf_int hf_pos hf_prob hfh_int hM_bound hD_mono
  have hpointwise : ∀ θ₁ ∈ Icc a b,
      ironedExpectedDynamicVirtualSurplus δ φ vP f a b M μ hT mech.alloc θ₁ =
        expectedDynamicVirtualSurplus (linearEnv T δ φ) vP f a μ hT mech.alloc θ₁ -
          (myersonVirtualValue f a θ₁ - ironedVirtualValue0 f a b M θ₁) * D θ₁ := by
    intro θ₁ hθ₁
    dsimp only [ironedExpectedDynamicVirtualSurplus, expectedDynamicVirtualSurplus, D,
      dynamicEnvelopeIntegrand]
    have hvs_int := integrable_pathDynamicVirtualSurplus (f := f) (a := a)
      (hint.hsurp_int θ₁ hθ₁) (hint.hvP_int θ₁ hθ₁) (hint.hD_eps_int θ₁ hθ₁)
    have hD_int' : Integrable (fun ε =>
        (myersonVirtualValue f a θ₁ - ironedVirtualValue0 f a b M θ₁) *
          ∑ t : Fin T, δ ^ (t : ℕ) *
            (linearEnv T δ φ).uθ t (typePath (linearEnv T δ φ).φ hT θ₁ ε t)
              (mech.alloc t (typePath (linearEnv T δ φ).φ hT θ₁ ε)) *
            pathIRF (linearEnv T δ φ).φ (typePath (linearEnv T δ φ).φ hT θ₁ ε) ε ⟨0, hT⟩ t) μ :=
      (hint.hD_eps_int θ₁ hθ₁).const_mul _
    have heq_ε : (fun ε => ironedPathDynamicVirtualSurplus δ φ vP f a b M hT mech.alloc θ₁ ε) =
        (fun ε => pathDynamicVirtualSurplus (linearEnv T δ φ) vP f a hT mech.alloc θ₁ ε -
          (myersonVirtualValue f a θ₁ - ironedVirtualValue0 f a b M θ₁) *
            ∑ t : Fin T, δ ^ (t : ℕ) *
              (linearEnv T δ φ).uθ t (typePath (linearEnv T δ φ).φ hT θ₁ ε t)
                (mech.alloc t (typePath (linearEnv T δ φ).φ hT θ₁ ε)) *
              pathIRF (linearEnv T δ φ).φ (typePath (linearEnv T δ φ).φ hT θ₁ ε) ε ⟨0, hT⟩ t) := by
      ext ε
      dsimp only [ironedPathDynamicVirtualSurplus, pathDynamicVirtualSurplus]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [ironedPeriodDynamicVirtualSurplus_eq_add]
      dsimp only [linearEnv]
      ring
    rw [heq_ε, integral_sub hvs_int hD_int', integral_const_mul]
    dsimp only [linearEnv]
  have hcongr_uicc :
      EqOn (fun θ₁ => f θ₁ * ironedExpectedDynamicVirtualSurplus δ φ vP f a b M μ hT mech.alloc θ₁)
        (fun θ₁ => f θ₁ * expectedDynamicVirtualSurplus (linearEnv T δ φ) vP f a μ hT mech.alloc θ₁ -
          f θ₁ * (myersonVirtualValue f a θ₁ - ironedVirtualValue0 f a b M θ₁) * D θ₁)
        (uIcc a b) := by
    intro θ₁ hθ₁
    rw [uIcc_of_le hab.le] at hθ₁
    dsimp only
    rw [hpointwise θ₁ hθ₁]
    ring
  have h_ironed_int :
      IntervalIntegrable
        (fun θ₁ => f θ₁ * ironedExpectedDynamicVirtualSurplus δ φ vP f a b M μ hT mech.alloc θ₁)
        volume a b :=
    (hint.hf_vs_int.sub hwD_int).congr (hcongr_uicc.symm.mono uIoc_subset_uIcc)
  refine ⟨h_ironed_int, ?_⟩
  dsimp only [totalDynamicVirtualSurplus, totalIronedDynamicVirtualSurplus]
  have h_diff_eq :
      (∫ θ₁ in a..b, f θ₁ * expectedDynamicVirtualSurplus (linearEnv T δ φ) vP f a μ hT mech.alloc θ₁) -
        ∫ θ₁ in a..b, f θ₁ * ironedExpectedDynamicVirtualSurplus δ φ vP f a b M μ hT mech.alloc θ₁ =
      ∫ θ₁ in a..b,
        f θ₁ * (myersonVirtualValue f a θ₁ - ironedVirtualValue0 f a b M θ₁) * D θ₁ := by
    have hwD_int' : IntervalIntegrable
        (fun θ => f θ * (myersonVirtualValue f a θ - ironedVirtualValue0 f a b M θ) * D θ)
        volume a b := hwD_int
    rw [intervalIntegral.integral_congr hcongr_uicc,
      intervalIntegral.integral_sub hint.hf_vs_int hwD_int']
    ring
  exact h_diff_eq

/-- **Theorem 4 (Irregular Case — Dynamic Ironing Profit Bound)**:
for any mimicking-IC mechanism whose envelope integrand `D(θ₁)` is monotone on `[a, b]` and
which satisfies `0 ≤ V(a)`, ex-ante expected profit is bounded above by the ironed dynamic
virtual surplus. -/
theorem ironed_profit_bound
    {δ : ℝ} {φ : Fin T → (Fin T → ℝ) → E → ℝ} {vP : Fin T → ℝ → ℝ → ℝ}
    {mech : DynamicMechanism T ℝ} {μ : Measure (Fin T → E)} {hT : 0 < T}
    {f : ℝ → ℝ} {a b : ℝ} {M : ℝ≥0} (hab : a < b)
    (hf_int : IntervalIntegrable f volume a b)
    (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hf_nz : ∀ᵐ θ₁, θ₁ ∈ Ioc a b → f θ₁ ≠ 0)
    (hM_bound : ∀ θ₁ ∈ Icc a b, |myersonVirtualValue f a θ₁| ≤ (M : ℝ))
    (reg : ContEnvelopeReg (linearEnv T δ φ) mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b)
    (hic : MimicIC (linearEnv T δ φ) mech μ hT a b)
    (hir : 0 ≤ mechanismValue (linearEnv T δ φ) mech μ hT a)
    (hint : OptimalMechIntegrability (linearEnv T δ φ) vP mech μ hT f a b)
    (hD_mono : MonotoneOn (dynamicEnvelopeIntegrand (linearEnv T δ φ) mech μ hT) (Icc a b)) :
    expectedProfit (linearEnv T δ φ) vP mech μ hT f a b ≤
      totalIronedDynamicVirtualSurplus δ φ vP f a b M μ hT mech.alloc := by
  have hrep := profit_eq_totalDynamicVirtualSurplus hab.le hf_int hf_prob hf_nz reg hic
    hint.hsurp_int hint.hvP_int hint.hD_eps_int hint.hpay_int hint.hf_surp_int hint.hf_vP_int
  have hfh_int := intervalIntegrable_mul_myersonVirtualValue hab.le hf_int hf_nz
  obtain ⟨_, hdiff⟩ := totalDynamicVirtualSurplus_sub_ironed hab hf_int hf_pos hf_prob hf_nz
    hM_bound hint hD_mono
  obtain ⟨_, hle0⟩ := ironed_integral_le hab hf_int hf_pos hf_prob hfh_int hM_bound hD_mono
  dsimp only [ironedVirtualValue0] at hdiff
  linarith

/-- **Theorem 4 (Irregular Case — `DynamicIC` + Independent-IRF Ironing Profit Bound)**. -/
theorem ironed_profit_bound_of_dynamicIC
    {δ : ℝ} {φ : Fin T → (Fin T → ℝ) → E → ℝ} {vP : Fin T → ℝ → ℝ → ℝ}
    {mech : DynamicMechanism T ℝ} {μ : Measure (Fin T → E)} {hT : 0 < T}
    {f : ℝ → ℝ} {a b : ℝ} {M : ℝ≥0} (hab : a < b)
    (hrec : ShockRecoverable φ hT a b)
    (hIRF_indep : ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, ∀ ε : Fin T → E, ∀ t : Fin T,
      pathIRF φ (typePath φ hT s₁ ε) ε ⟨0, hT⟩ t =
        pathIRF φ (typePath φ hT s₂ ε) ε ⟨0, hT⟩ t)
    (hf_int : IntervalIntegrable f volume a b)
    (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hf_nz : ∀ᵐ θ₁, θ₁ ∈ Ioc a b → f θ₁ ≠ 0)
    (hM_bound : ∀ θ₁ ∈ Icc a b, |myersonVirtualValue f a θ₁| ≤ (M : ℝ))
    (reg : ContEnvelopeReg (linearEnv T δ φ) mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b)
    (hic : DynamicIC (linearEnv T δ φ) mech μ hT a b)
    (hir : 0 ≤ mechanismValue (linearEnv T δ φ) mech μ hT a)
    (hint : OptimalMechIntegrability (linearEnv T δ φ) vP mech μ hT f a b) :
    expectedProfit (linearEnv T δ φ) vP mech μ hT f a b ≤
      totalIronedDynamicVirtualSurplus δ φ vP f a b M μ hT mech.alloc := by
  have hint_pair : ∀ θ₀ ∈ Icc a b, ∀ r₀ ∈ Icc a b,
      Integrable (fun ε => pathPayoff (linearEnv T δ φ) mech (typePath φ hT θ₀ ε)
        (typePath φ hT r₀ ε)) μ := fun θ₀ hθ₀ r₀ hr₀ => by
    have h := reg.hF_int r₀ hr₀ θ₀ hθ₀
    simp only [contPayoff_zero_eq_pathPayoff] at h
    exact h
  have hmimic := dynamicIC_implies_mimicIC (linearEnv T δ φ) mech μ hT a b hrec hint_pair hic
  have hD_eps : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => ∑ t : Fin T,
        δ ^ (t : ℕ) * mech.alloc t (typePath φ hT θ₁ ε) *
          pathIRF φ (typePath φ hT θ₁ ε) ε ⟨0, hT⟩ t) μ :=
    fun θ₁ hθ₁ => by simpa [linearEnv] using hint.hD_eps_int θ₁ hθ₁
  have hD_mono := monotoneOn_dynamicEnvelopeIntegrand_of_indepIRF reg hmimic hIRF_indep hD_eps
  exact ironed_profit_bound hab hf_int hf_pos hf_prob hf_nz hM_bound reg hmimic hir hint hD_mono

/-- Specialization of `ironed_profit_bound_of_dynamicIC` to principal revenue (`vP = 0`). -/
theorem ironed_revenue_bound_of_dynamicIC
    {δ : ℝ} {φ : Fin T → (Fin T → ℝ) → E → ℝ}
    {mech : DynamicMechanism T ℝ} {μ : Measure (Fin T → E)} {hT : 0 < T}
    {f : ℝ → ℝ} {a b : ℝ} {M : ℝ≥0} (hab : a < b)
    (hrec : ShockRecoverable φ hT a b)
    (hIRF_indep : ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, ∀ ε : Fin T → E, ∀ t : Fin T,
      pathIRF φ (typePath φ hT s₁ ε) ε ⟨0, hT⟩ t =
        pathIRF φ (typePath φ hT s₂ ε) ε ⟨0, hT⟩ t)
    (hf_int : IntervalIntegrable f volume a b)
    (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hf_nz : ∀ᵐ θ₁, θ₁ ∈ Ioc a b → f θ₁ ≠ 0)
    (hM_bound : ∀ θ₁ ∈ Icc a b, |myersonVirtualValue f a θ₁| ≤ (M : ℝ))
    (reg : ContEnvelopeReg (linearEnv T δ φ) mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b)
    (hic : DynamicIC (linearEnv T δ φ) mech μ hT a b)
    (hir : 0 ≤ mechanismValue (linearEnv T δ φ) mech μ hT a)
    (hint : OptimalMechIntegrability (linearEnv T δ φ) (fun _ _ _ => 0) mech μ hT f a b) :
    expectedRevenue (linearEnv T δ φ) mech μ hT f a b ≤
      totalIronedDynamicVirtualSurplus δ φ (fun _ _ _ => 0) f a b M μ hT mech.alloc := by
  have h := ironed_profit_bound_of_dynamicIC (vP := fun _ _ _ => 0) hab hrec hIRF_indep
    hf_int hf_pos hf_prob hf_nz hM_bound reg hic hir hint
  simpa only [expectedProfit_zero_eq_expectedRevenue] using h

/-- **Theorem 4 (Irregular Case — Dynamic Ironing Optimality)** (Pavan, Segal & Toikka 2014):
Among all feasible mechanisms satisfying mimicking IC, envelope regularity, lowest-type IR
(`0 ≤ V(a)`), and monotone envelope integrand `D`, any mechanism `mechStar` satisfying mimicking
IC, binding lowest-type IR (`V*(a) = 0`), monotone `D*`, flatness on strict pooling intervals
(`FlatOnPooled f (myersonVirtualValue f a) a b D*`), and pointwise maximization of ironed dynamic
virtual surplus maximizes ex-ante expected principal profit. -/
theorem optimal_dynamic_mechanism_ironed
    {δ : ℝ} {φ : Fin T → (Fin T → ℝ) → E → ℝ} {vP : Fin T → ℝ → ℝ → ℝ}
    {mechStar mech : DynamicMechanism T ℝ} {X_set : Fin T → Set ℝ}
    {μ : Measure (Fin T → E)} {hT : 0 < T}
    {f : ℝ → ℝ} {a b : ℝ} {M : ℝ≥0} (hab : a < b) (hδ : 0 ≤ δ)
    (hf_int : IntervalIntegrable f volume a b)
    (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hf_nz : ∀ᵐ θ₁, θ₁ ∈ Ioc a b → f θ₁ ≠ 0)
    (hM_bound : ∀ θ₁ ∈ Icc a b, |myersonVirtualValue f a θ₁| ≤ (M : ℝ))
    (regStar : ContEnvelopeReg (linearEnv T δ φ) mechStar ⟨0, hT⟩ mechStar.transfer μ (fun _ => 0) a b)
    (hicStar : MimicIC (linearEnv T δ φ) mechStar μ hT a b)
    (hirStar : mechanismValue (linearEnv T δ φ) mechStar μ hT a = 0)
    (hintStar : OptimalMechIntegrability (linearEnv T δ φ) vP mechStar μ hT f a b)
    (hDStar_mono : MonotoneOn (dynamicEnvelopeIntegrand (linearEnv T δ φ) mechStar μ hT) (Icc a b))
    (hflatStar : FlatOnPooled f (myersonVirtualValue f a) a b
      (dynamicEnvelopeIntegrand (linearEnv T δ φ) mechStar μ hT))
    (hopt : ∀ θ₁ ∈ Icc a b, ∀ ε : Fin T → E, ∀ t : Fin T, ∀ x ∈ X_set t,
      ironedPeriodDynamicVirtualSurplus δ φ vP f a b M hT θ₁ ε t x ≤
        ironedPeriodDynamicVirtualSurplus δ φ vP f a b M hT θ₁ ε t
          (mechStar.alloc t (typePath φ hT θ₁ ε)))
    (hfeas : ∀ t : Fin T, ∀ θ : Fin T → ℝ, mech.alloc t θ ∈ X_set t)
    (reg : ContEnvelopeReg (linearEnv T δ φ) mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b)
    (hic : MimicIC (linearEnv T δ φ) mech μ hT a b)
    (hir : 0 ≤ mechanismValue (linearEnv T δ φ) mech μ hT a)
    (hint : OptimalMechIntegrability (linearEnv T δ φ) vP mech μ hT f a b)
    (hD_mono : MonotoneOn (dynamicEnvelopeIntegrand (linearEnv T δ φ) mech μ hT) (Icc a b)) :
    expectedProfit (linearEnv T δ φ) vP mech μ hT f a b ≤
      expectedProfit (linearEnv T δ φ) vP mechStar μ hT f a b := by
  have h_ub := ironed_profit_bound hab hf_int hf_pos hf_prob hf_nz hM_bound
    reg hic hir hint hD_mono
  have hrepStar := profit_eq_totalDynamicVirtualSurplus hab.le hf_int hf_prob hf_nz
    regStar hicStar hintStar.hsurp_int hintStar.hvP_int hintStar.hD_eps_int
    hintStar.hpay_int hintStar.hf_surp_int hintStar.hf_vP_int
  have hfh_int := intervalIntegrable_mul_myersonVirtualValue hab.le hf_int hf_nz
  obtain ⟨hint_iron, hdiffStar⟩ := totalDynamicVirtualSurplus_sub_ironed hab hf_int hf_pos
    hf_prob hf_nz hM_bound hintStar hDStar_mono
  obtain ⟨hint_iron_m, _⟩ := totalDynamicVirtualSurplus_sub_ironed hab hf_int hf_pos
    hf_prob hf_nz hM_bound hint hD_mono
  have heq_iron_0 := ironed_integral_eq_of_flat_on_pooled hab hf_int hf_pos hf_prob
    hfh_int hM_bound hDStar_mono hflatStar
  have h_star_eq :
      expectedProfit (linearEnv T δ φ) vP mechStar μ hT f a b =
        totalIronedDynamicVirtualSurplus δ φ vP f a b M μ hT mechStar.alloc := by
    dsimp only [ironedVirtualValue0] at hdiffStar
    linarith
  have hvs_le :
      totalIronedDynamicVirtualSurplus δ φ vP f a b M μ hT mech.alloc ≤
        totalIronedDynamicVirtualSurplus δ φ vP f a b M μ hT mechStar.alloc := by
    dsimp only [totalIronedDynamicVirtualSurplus]
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hint_iron_m).mono_set
        Ioo_subset_Ioc_self)
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hint_iron).mono_set
        Ioo_subset_Ioc_self)
      measurableSet_Ioo fun θ₁ hθ₁ => ?_
    have hθ₁_icc : θ₁ ∈ Icc a b := Ioo_subset_Icc_self hθ₁
    have h_diff_bd : ∀ ε : Fin T → E,
        ironedPathDynamicVirtualSurplus δ φ vP f a b M hT mech.alloc θ₁ ε ≤
          ironedPathDynamicVirtualSurplus δ φ vP f a b M hT mechStar.alloc θ₁ ε := by
      intro ε
      refine Finset.sum_le_sum fun t _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hδ _)
      exact hopt θ₁ hθ₁_icc ε t (mech.alloc t (typePath φ hT θ₁ ε)) (hfeas t _)
    have h_int_m : Integrable
        (fun ε => ironedPathDynamicVirtualSurplus δ φ vP f a b M hT mech.alloc θ₁ ε) μ := by
      have h1 := integrable_pathDynamicVirtualSurplus (f := f) (a := a)
        (hint.hsurp_int θ₁ hθ₁_icc) (hint.hvP_int θ₁ hθ₁_icc) (hint.hD_eps_int θ₁ hθ₁_icc)
      have h2 := (hint.hD_eps_int θ₁ hθ₁_icc).const_mul
        (ironedVirtualValue0 f a b M θ₁ - myersonVirtualValue f a θ₁)
      have heq_m :
          (fun ε => ironedPathDynamicVirtualSurplus δ φ vP f a b M hT mech.alloc θ₁ ε) =
            (fun ε => pathDynamicVirtualSurplus (linearEnv T δ φ) vP f a hT mech.alloc θ₁ ε +
              (ironedVirtualValue0 f a b M θ₁ - myersonVirtualValue f a θ₁) *
                ∑ t : Fin T, δ ^ (t : ℕ) *
                  (linearEnv T δ φ).uθ t (typePath (linearEnv T δ φ).φ hT θ₁ ε t)
                    (mech.alloc t (typePath (linearEnv T δ φ).φ hT θ₁ ε)) *
                  pathIRF (linearEnv T δ φ).φ (typePath (linearEnv T δ φ).φ hT θ₁ ε) ε ⟨0, hT⟩ t) := by
        ext ε
        dsimp only [ironedPathDynamicVirtualSurplus, pathDynamicVirtualSurplus]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [ironedPeriodDynamicVirtualSurplus_eq_add]
        dsimp only [linearEnv]
        ring
      rw [heq_m]
      exact h1.add h2
    have h_int_star : Integrable
        (fun ε => ironedPathDynamicVirtualSurplus δ φ vP f a b M hT mechStar.alloc θ₁ ε) μ := by
      have h1 := integrable_pathDynamicVirtualSurplus (f := f) (a := a)
        (hintStar.hsurp_int θ₁ hθ₁_icc) (hintStar.hvP_int θ₁ hθ₁_icc) (hintStar.hD_eps_int θ₁ hθ₁_icc)
      have h2 := (hintStar.hD_eps_int θ₁ hθ₁_icc).const_mul
        (ironedVirtualValue0 f a b M θ₁ - myersonVirtualValue f a θ₁)
      have heq_s :
          (fun ε => ironedPathDynamicVirtualSurplus δ φ vP f a b M hT mechStar.alloc θ₁ ε) =
            (fun ε => pathDynamicVirtualSurplus (linearEnv T δ φ) vP f a hT mechStar.alloc θ₁ ε +
              (ironedVirtualValue0 f a b M θ₁ - myersonVirtualValue f a θ₁) *
                ∑ t : Fin T, δ ^ (t : ℕ) *
                  (linearEnv T δ φ).uθ t (typePath (linearEnv T δ φ).φ hT θ₁ ε t)
                    (mechStar.alloc t (typePath (linearEnv T δ φ).φ hT θ₁ ε)) *
                  pathIRF (linearEnv T δ φ).φ (typePath (linearEnv T δ φ).φ hT θ₁ ε) ε ⟨0, hT⟩ t) := by
        ext ε
        dsimp only [ironedPathDynamicVirtualSurplus, pathDynamicVirtualSurplus]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [ironedPeriodDynamicVirtualSurplus_eq_add]
        dsimp only [linearEnv]
        ring
      rw [heq_s]
      exact h1.add h2
    exact mul_le_mul_of_nonneg_left (integral_mono h_int_m h_int_star h_diff_bd)
      (hf_pos θ₁ hθ₁).le
  linarith

/-- **Theorem 4 (Irregular Case — `DynamicIC` + Independent-IRF Dynamic Ironing Optimality)**
(Pavan, Segal & Toikka 2014):
Among all feasible `DynamicIC` mechanisms satisfying envelope regularity and lowest-type IR
(`0 ≤ V(a)`), when period-0 IRFs are independent of `θ₁` (so `D` is automatically monotone by
Theorem 2), any `DynamicIC` mechanism `mechStar` that binds lowest-type IR (`V*(a) = 0`), is flat
on strict pooling intervals (`FlatOnPooled f (myersonVirtualValue f a) a b D*`), and pointwise
maximizes ironed dynamic virtual surplus maximizes ex-ante expected principal profit. -/
theorem optimal_dynamic_mechanism_ironed_of_dynamicIC
    {δ : ℝ} {φ : Fin T → (Fin T → ℝ) → E → ℝ} {vP : Fin T → ℝ → ℝ → ℝ}
    {mechStar mech : DynamicMechanism T ℝ} {X_set : Fin T → Set ℝ}
    {μ : Measure (Fin T → E)} {hT : 0 < T}
    {f : ℝ → ℝ} {a b : ℝ} {M : ℝ≥0} (hab : a < b) (hδ : 0 ≤ δ)
    (hrec : ShockRecoverable φ hT a b)
    (hIRF_indep : ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, ∀ ε : Fin T → E, ∀ t : Fin T,
      pathIRF φ (typePath φ hT s₁ ε) ε ⟨0, hT⟩ t =
        pathIRF φ (typePath φ hT s₂ ε) ε ⟨0, hT⟩ t)
    (hf_int : IntervalIntegrable f volume a b)
    (hf_pos : ∀ θ ∈ Ioo a b, 0 < f θ)
    (hf_prob : ∫ s in a..b, f s = 1)
    (hf_nz : ∀ᵐ θ₁, θ₁ ∈ Ioc a b → f θ₁ ≠ 0)
    (hM_bound : ∀ θ₁ ∈ Icc a b, |myersonVirtualValue f a θ₁| ≤ (M : ℝ))
    (regStar : ContEnvelopeReg (linearEnv T δ φ) mechStar ⟨0, hT⟩ mechStar.transfer μ (fun _ => 0) a b)
    (hicStar : DynamicIC (linearEnv T δ φ) mechStar μ hT a b)
    (hirStar : mechanismValue (linearEnv T δ φ) mechStar μ hT a = 0)
    (hintStar : OptimalMechIntegrability (linearEnv T δ φ) vP mechStar μ hT f a b)
    (hflatStar : FlatOnPooled f (myersonVirtualValue f a) a b
      (dynamicEnvelopeIntegrand (linearEnv T δ φ) mechStar μ hT))
    (hopt : ∀ θ₁ ∈ Icc a b, ∀ ε : Fin T → E, ∀ t : Fin T, ∀ x ∈ X_set t,
      ironedPeriodDynamicVirtualSurplus δ φ vP f a b M hT θ₁ ε t x ≤
        ironedPeriodDynamicVirtualSurplus δ φ vP f a b M hT θ₁ ε t
          (mechStar.alloc t (typePath φ hT θ₁ ε)))
    (hfeas : ∀ t : Fin T, ∀ θ : Fin T → ℝ, mech.alloc t θ ∈ X_set t)
    (reg : ContEnvelopeReg (linearEnv T δ φ) mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b)
    (hic : DynamicIC (linearEnv T δ φ) mech μ hT a b)
    (hir : 0 ≤ mechanismValue (linearEnv T δ φ) mech μ hT a)
    (hint : OptimalMechIntegrability (linearEnv T δ φ) vP mech μ hT f a b) :
    expectedProfit (linearEnv T δ φ) vP mech μ hT f a b ≤
      expectedProfit (linearEnv T δ φ) vP mechStar μ hT f a b := by
  have hint_pairStar : ∀ θ₀ ∈ Icc a b, ∀ r₀ ∈ Icc a b,
      Integrable (fun ε => pathPayoff (linearEnv T δ φ) mechStar (typePath φ hT θ₀ ε)
        (typePath φ hT r₀ ε)) μ := fun θ₀ hθ₀ r₀ hr₀ => by
    have h := regStar.hF_int r₀ hr₀ θ₀ hθ₀
    simp only [contPayoff_zero_eq_pathPayoff] at h
    exact h
  have hint_pair : ∀ θ₀ ∈ Icc a b, ∀ r₀ ∈ Icc a b,
      Integrable (fun ε => pathPayoff (linearEnv T δ φ) mech (typePath φ hT θ₀ ε)
        (typePath φ hT r₀ ε)) μ := fun θ₀ hθ₀ r₀ hr₀ => by
    have h := reg.hF_int r₀ hr₀ θ₀ hθ₀
    simp only [contPayoff_zero_eq_pathPayoff] at h
    exact h
  have hmimicStar := dynamicIC_implies_mimicIC (linearEnv T δ φ) mechStar μ hT a b hrec hint_pairStar hicStar
  have hmimic := dynamicIC_implies_mimicIC (linearEnv T δ φ) mech μ hT a b hrec hint_pair hic
  have hDStar_eps : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => ∑ t : Fin T,
        δ ^ (t : ℕ) * mechStar.alloc t (typePath φ hT θ₁ ε) *
          pathIRF φ (typePath φ hT θ₁ ε) ε ⟨0, hT⟩ t) μ :=
    fun θ₁ hθ₁ => by simpa [linearEnv] using hintStar.hD_eps_int θ₁ hθ₁
  have hD_eps : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => ∑ t : Fin T,
        δ ^ (t : ℕ) * mech.alloc t (typePath φ hT θ₁ ε) *
          pathIRF φ (typePath φ hT θ₁ ε) ε ⟨0, hT⟩ t) μ :=
    fun θ₁ hθ₁ => by simpa [linearEnv] using hint.hD_eps_int θ₁ hθ₁
  have hDStar_mono := monotoneOn_dynamicEnvelopeIntegrand_of_indepIRF regStar hmimicStar hIRF_indep hDStar_eps
  have hD_mono := monotoneOn_dynamicEnvelopeIntegrand_of_indepIRF reg hmimic hIRF_indep hD_eps
  exact optimal_dynamic_mechanism_ironed hab hδ hf_int hf_pos hf_prob hf_nz hM_bound
    regStar hmimicStar hirStar hintStar hDStar_mono hflatStar hopt hfeas reg hmimic hir hint hD_mono

end Theorem4Irregular

section AR1Witnesses

/-!
### Concrete Non-Vacuous AR(1) / Dynamic Ironing Witnesses for Theorems 1–4

We verify all hypotheses and conclusions of Theorems 1–4 on two concrete two-period (`T = 2`),
Boolean-shock (`E = Bool`, symmetric Bernoulli measure) AR(1) dynamic mechanisms (`θ₁' = (1/2) θ₀ + ε₁`):

1. `RegularAR1Witness`: uniform initial type `θ₀ ~ U[0, 2]`, `δ = 1/2`, `ε₁ ∈ {-1/4, +1/4}`.
   We check monotonicity (`Theorem 2`), global `DynamicIC` and `V*(0) = 0` (`Theorem 3`),
   the dynamic envelope identity (`Theorem 1`), global revenue optimality over all feasible
   `DynamicIC` and IR mechanisms (`Theorem 4`, regular case), shock-dependence at `θ₀ = 1`,
   and strictly positive expected revenue.
2. `IrregularAR1Witness`: piecewise-constant density on `[0, 7/2]` producing a strictly
   non-monotone Myerson virtual value (`J₀(3/2) = -2 < 0 = J₀(1)`), `δ = 1/2`,
   `ε₁ ∈ {-3/8, +3/8}`. We compute the exact greatest convex minorant `G_cand` on `[0, 1]`, prove
   `convexMinorant01 = G_cand`, verify pooling on `(1/2, 2)`, prove `FlatOnPooled`, establish
   Theorems 1–3, apply `optimal_dynamic_mechanism_ironed_of_dynamicIC` (`Theorem 4`, irregular
   dynamic ironing), and witness strict pooling (`θ₀ = 1`), shock-dependence at `θ₀ = 2`,
   and strictly positive expected revenue.
-/

lemma hT2 : (0 : ℕ) < 2 := Nat.zero_lt_two

noncomputable def νBool : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

lemma νBool_singleton (b : Bool) : νBool {b} = (2⁻¹ : ℝ≥0∞) := by
  cases b <;> simp [νBool, Measure.dirac_apply' _ (measurableSet_singleton _)]

instance instIsProbabilityMeasure_νBool : IsProbabilityMeasure νBool where
  measure_univ := by
    simp [νBool, ENNReal.inv_two_add_inv_two]

noncomputable def νAR1 : Fin 2 → Measure Bool := fun _ => νBool

instance instIsProbabilityMeasure_νAR1 (t : Fin 2) : IsProbabilityMeasure (νAR1 t) :=
  instIsProbabilityMeasure_νBool

def fin2BoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun ε := (ε 0, ε 1)
  invFun p t := if t.val = 0 then p.1 else p.2
  left_inv ε := by
    ext t
    rcases t with ⟨_ | _ | n, ht⟩
    · rfl
    · rfl
    · omega
  right_inv p := by ext <;> rfl

lemma fin2_eq (t : Fin 2) : t = 0 ∨ t = 1 := by
  rcases t with ⟨_ | _ | n, ht⟩
  · left; rfl
  · right; rfl
  · omega

lemma ar1_integral_eval (g : (Fin 2 → Bool) → ℝ) :
    ∫ ε : Fin 2 → Bool, g ε ∂(Measure.pi νAR1) =
      (1 / 4 : ℝ) * (g (fin2BoolEquiv.symm (true, true)) +
        g (fin2BoolEquiv.symm (true, false)) +
        g (fin2BoolEquiv.symm (false, true)) +
        g (fin2BoolEquiv.symm (false, false))) := by
  rw [integral_fintype Integrable.of_finite]
  have hwt : ∀ ε : Fin 2 → Bool,
      (Measure.pi νAR1).real {ε} • g ε = (1 / 4 : ℝ) * g ε := by
    intro ε
    dsimp only [Measure.real]
    rw [Measure.pi_singleton, Fin.prod_univ_two, smul_eq_mul]
    have h0 : νAR1 0 {ε 0} = 2⁻¹ := νBool_singleton (ε 0)
    have h1 : νAR1 1 {ε 1} = 2⁻¹ := νBool_singleton (ε 1)
    rw [h0, h1, ENNReal.toReal_mul, ENNReal.toReal_inv]
    norm_num
  simp_rw [hwt, ← Finset.mul_sum]
  congr 1
  rw [← Equiv.sum_comp fin2BoolEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  ring

lemma integrable_uncurry_interval_prod_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {μ : Measure ι} [IsFiniteMeasure μ]
    {r₁ r₂ : ℝ} {g : ℝ → ι → ℝ}
    (hg : ∀ i : ι, IntervalIntegrable (fun s => g s i) volume r₁ r₂) :
    Integrable (uncurry g) ((volume.restrict (uIoc r₁ r₂)).prod μ) := by
  have h_eq : uncurry g =
      fun p : ℝ × ι => ∑ i : ι, g p.1 i * (if p.2 = i then (1 : ℝ) else 0) := by
    ext ⟨s, i⟩
    simp [uncurry]
  rw [h_eq]
  refine integrable_finsetSum Finset.univ fun i _ => ?_
  have h1 : Integrable (fun s => g s i) (volume.restrict (uIoc r₁ r₂)) :=
    intervalIntegrable_iff.mp (hg i)
  have h2 : Integrable (fun j : ι => if j = i then (1 : ℝ) else 0) μ :=
    Integrable.of_finite
  exact h1.mul_prod h2

lemma intervalIntegrable_of_aestronglyMeasurable_bounded {a b C : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hm : AEStronglyMeasurable g (volume.restrict (Ioc a b)))
    (hbd : ∀ θ ∈ Ioc a b, |g θ| ≤ C) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hfin : (volume.restrict (Ioc a b)) univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨lt_top_iff_ne_top.mpr hfin⟩
  refine (integrable_const C).mono' hm ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun θ hθ => by
    simpa only [Real.norm_eq_abs] using hbd θ hθ

lemma monotoneOn_clamp_aestronglyMeasurable_bounded {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : MonotoneOn g (Icc a b)) :
    AEStronglyMeasurable g (volume.restrict (Ioc a b)) ∧
      ∀ θ ∈ Ioc a b, |g θ| ≤ max |g a| |g b| := by
  let g' : ℝ → ℝ := fun θ => if θ ≤ a then g a else if b ≤ θ then g b else g θ
  have hg'_eq : ∀ θ ∈ Icc a b, g' θ = g θ := by
    intro θ hθ
    dsimp only [g']
    split_ifs with h1 h2
    · rw [le_antisymm h1 hθ.1]
    · rw [le_antisymm hθ.2 h2]
    · rfl
  have hg'_mono : Monotone g' := by
    intro x y hxy
    have hmem : ∀ u, g' u ∈ Icc (g a) (g b) := by
      intro u
      dsimp only [g']
      split_ifs with ha hb
      · exact ⟨le_rfl, hg (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab⟩
      · exact ⟨hg (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab, le_rfl⟩
      · have hu : u ∈ Icc a b := ⟨(lt_of_not_ge ha).le, (lt_of_not_ge hb).le⟩
        exact ⟨hg (left_mem_Icc.mpr hab) hu hu.1, hg hu (right_mem_Icc.mpr hab) hu.2⟩
    rcases le_or_gt x a with hxa | hax
    · have : g' x = g a := by simp [g', hxa]
      rw [this]; exact (hmem y).1
    · rcases le_or_gt b y with hby | hyb
      · have hnay : ¬ y ≤ a := not_le_of_gt (hax.trans_le hxy)
        have : g' y = g b := by simp [g', hnay, hby]
        rw [this]; exact (hmem x).2
      · have hx : x ∈ Icc a b := ⟨hax.le, hxy.trans hyb.le⟩
        have hy : y ∈ Icc a b := ⟨(hax.trans_le hxy).le, hyb.le⟩
        rw [hg'_eq x hx, hg'_eq y hy]
        exact hg hx hy hxy
  have hm : AEStronglyMeasurable g (volume.restrict (Ioc a b)) := by
    refine hg'_mono.measurable.aestronglyMeasurable.congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun θ hθ => hg'_eq θ ⟨hθ.1.le, hθ.2⟩
  refine ⟨hm, fun θ hθ => ?_⟩
  have hθ_icc : θ ∈ Icc a b := ⟨hθ.1.le, hθ.2⟩
  have hga := hg (left_mem_Icc.mpr hab) hθ_icc hθ_icc.1
  have hgb := hg hθ_icc (right_mem_Icc.mpr hab) hθ_icc.2
  exact abs_le.mpr
    ⟨by linarith [neg_abs_le (g a), le_max_left |g a| |g b|],
     by linarith [le_abs_self (g b), le_max_right |g a| |g b|]⟩

lemma integral_affine (c d u v : ℝ) :
    ∫ s in u..v, (c * s + d) = c * (v ^ 2 - u ^ 2) / 2 + d * (v - u) := by
  have hd : ∀ x ∈ uIcc u v,
      HasDerivAt (fun s : ℝ => c * s ^ 2 / 2 + d * s) (c * x + d) x := by
    intro x _
    have hid := hasDerivAt_id x
    have h1 := (((hid.mul hid).const_mul c).div_const 2)
    have h2 := hid.const_mul d
    convert h1.add h2 using 1
    · ext s; dsimp; ring
    · dsimp; ring
  have hcont : Continuous (fun s : ℝ => c * s + d) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable u v)]
  ring

/-- Two-period AR(1) transition `θ₀' = 0` (unused at `t = 0`), `θ₁' = (1/2) θ₀ + εVal e₁`. -/
noncomputable def ar1Transition (εVal : Bool → ℝ) : Fin 2 → (Fin 2 → ℝ) → Bool → ℝ :=
  fun t θ e => if t.val = 0 then 0 else (1 / 2 : ℝ) * θ 0 + εVal e

lemma ar1Transition_causal (εVal : Bool → ℝ) : Causal (ar1Transition εVal) := by
  intro t θ θ' e h
  rcases fin2_eq t with rfl | rfl
  · simp [ar1Transition]
  · simp [ar1Transition, h 0 (by decide)]

lemma ar1Transition_markov (εVal : Bool → ℝ) : MarkovTransition (ar1Transition εVal) := by
  intro t θ θ' e h
  rcases fin2_eq t with rfl | rfl
  · simp [ar1Transition]
  · simp only [ar1Transition, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
    have h0 := h Nat.zero_lt_one
    have hidx : (⟨(1 : Fin 2).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (1 : Fin 2).isLt⟩ : Fin 2) = 0 :=
      rfl
    rw [hidx] at h0
    rw [h0]

lemma ar1Transition_mono (εVal : Bool → ℝ) :
    ∀ t (θ θ' : Fin 2 → ℝ) e, (∀ j < t, θ j ≤ θ' j) →
      ar1Transition εVal t θ e ≤ ar1Transition εVal t θ' e := by
  intro t θ θ' e h
  rcases fin2_eq t with rfl | rfl
  · simp [ar1Transition]
  · simp only [ar1Transition, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
    have h0 := h 0 (by decide)
    linarith

lemma ar1Transition_partialDeriv (εVal : Bool → ℝ) (t s : Fin 2) (θ : Fin 2 → ℝ) (e : Bool) :
    partialDerivTransition (ar1Transition εVal) t s θ e =
      if t.val = 1 ∧ s.val = 0 then (1 / 2 : ℝ) else 0 := by
  dsimp only [partialDerivTransition]
  rcases fin2_eq t with rfl | rfl
  · simp [ar1Transition]
  · rcases fin2_eq s with rfl | rfl
    · have hfun : (fun r => ar1Transition εVal 1 (Function.update θ 0 r) e) =
          fun r => (1 / 2 : ℝ) * r + εVal e := by
        ext r; simp [ar1Transition]
      have hd : HasDerivAt (fun r => (1 / 2 : ℝ) * r + εVal e) (1 / 2 : ℝ) (θ 0) := by
        simpa using ((hasDerivAt_id (θ 0)).const_mul (1 / 2 : ℝ)).add_const (εVal e)
      rw [hfun, hd.deriv]
      simp
    · have hfun : (fun r => ar1Transition εVal 1 (Function.update θ 1 r) e) =
          fun _ => (1 / 2 : ℝ) * θ 0 + εVal e := by
        ext r; simp [ar1Transition]
      rw [hfun, deriv_const']
      simp

lemma ar1Transition_hasDeriv (εVal : Bool → ℝ) :
    ∀ (k : Fin 2) (hk : k.val + 1 < 2) (s : ℝ) (e : Bool),
      HasDerivAt (fun z => ar1Transition εVal ⟨k.val + 1, hk⟩ (Function.update (fun _ => 0) k z) e)
        (partialDerivTransition (ar1Transition εVal) ⟨k.val + 1, hk⟩ k
          (Function.update (fun _ => 0) k s) e) s := by
  intro k hk s e
  rcases fin2_eq k with rfl | rfl
  · have hidx : (⟨(0 : Fin 2).val + 1, hk⟩ : Fin 2) = 1 := rfl
    rw [hidx, ar1Transition_partialDeriv]
    have hfun : (fun z => ar1Transition εVal 1 (Function.update (fun _ => 0) 0 z) e) =
        fun z => (1 / 2 : ℝ) * z + εVal e := by
      ext z; simp [ar1Transition]
    rw [hfun]
    simpa using ((hasDerivAt_id s).const_mul (1 / 2 : ℝ)).add_const (εVal e)
  · exfalso; revert hk; decide

lemma ar1Transition_partialDeriv_nonneg (εVal : Bool → ℝ) (t s : Fin 2) (θ : Fin 2 → ℝ) (e : Bool) :
    0 ≤ partialDerivTransition (ar1Transition εVal) t s θ e := by
  rw [ar1Transition_partialDeriv]
  split_ifs <;> norm_num

@[simp]
lemma ar1Transition_typePath_zero (εVal : Bool → ℝ) (θ₁ : ℝ) (ε : Fin 2 → Bool) :
    typePath (ar1Transition εVal) hT2 θ₁ ε 0 = θ₁ :=
  typePath_zero (ar1Transition εVal) hT2 θ₁ ε

@[simp]
lemma ar1Transition_typePath_one (εVal : Bool → ℝ) (θ₁ : ℝ) (ε : Fin 2 → Bool) :
    typePath (ar1Transition εVal) hT2 θ₁ ε 1 =
      (1 / 2 : ℝ) * θ₁ + εVal (ε 1) := by
  rw [typePath_of_pos (ar1Transition_causal εVal) hT2 θ₁ ε Nat.zero_lt_one]
  simp [ar1Transition]

@[simp]
lemma ar1Transition_pathIRF (εVal : Bool → ℝ) (θ : Fin 2 → ℝ) (ε : Fin 2 → Bool) (t : Fin 2) :
    pathIRF (ar1Transition εVal) θ ε 0 t = if t.val = 0 then 1 else (1 / 2 : ℝ) := by
  rcases fin2_eq t with rfl | rfl
  · rw [pathIRF, irfMat_self]
    simp
  · rw [pathIRF, irfMat_forward_eq _ (by decide : (0 : Fin 2) < 1)]
    have hioc : Finset.Ioc (0 : Fin 2) 1 = {1} := by
      ext j
      rcases fin2_eq j with rfl | rfl <;> decide
    rw [hioc, Finset.sum_singleton, irfMat_self, one_mul, ar1Transition_partialDeriv]
    simp

lemma ar1Transition_pathIRF_ge (εVal : Bool → ℝ) (θ : Fin 2 → ℝ) (ε : Fin 2 → Bool)
    {k t : Fin 2} (hkt : k ≤ t) :
    pathIRF (ar1Transition εVal) θ ε k t = if t = k then 1 else (1 / 2 : ℝ) := by
  rcases eq_or_lt_of_le hkt with rfl | hlt
  · rw [pathIRF, irfMat_self]; simp
  · rcases fin2_eq k with rfl | rfl
    · rcases fin2_eq t with rfl | rfl
      · exfalso; exact (Fin.lt_def.mp hlt).false
      · simp [ar1Transition_pathIRF]
    · rcases fin2_eq t with rfl | rfl <;> exfalso <;> revert hlt <;> decide

lemma ar1Transition_irf_indep (εVal : Bool → ℝ) (a b : ℝ) :
    ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, ∀ ε : Fin 2 → Bool, ∀ t : Fin 2,
      pathIRF (ar1Transition εVal) (typePath (ar1Transition εVal) hT2 s₁ ε) ε ⟨0, hT2⟩ t =
        pathIRF (ar1Transition εVal) (typePath (ar1Transition εVal) hT2 s₂ ε) ε ⟨0, hT2⟩ t := by
  intro _ _ _ _ ε t
  change pathIRF (ar1Transition εVal) (typePath (ar1Transition εVal) hT2 _ ε) ε 0 t =
    pathIRF (ar1Transition εVal) (typePath (ar1Transition εVal) hT2 _ ε) ε 0 t
  simp

lemma ar1Transition_shockRecoverable (εVal : Bool → ℝ) (a b : ℝ) :
    ShockRecoverable (ar1Transition εVal) hT2 a b := by
  intro r₀ _
  refine ⟨fun t θ => if t.val = 0 then r₀ else
      (1 / 2 : ℝ) * r₀ + (θ 1 - (1 / 2 : ℝ) * θ 0), ?_, ?_⟩
  · intro t θ θ' h
    rcases fin2_eq t with rfl | rfl
    · simp
    · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
      rw [h 1 le_rfl, h 0 (by decide)]
  · intro θ₀ _ ε t
    rcases fin2_eq t with rfl | rfl
    · simp [ar1Transition_typePath_zero]
    · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, ar1Transition_typePath_zero,
        ar1Transition_typePath_one]
      ring

lemma ar1_oneShotSlope_bounds_mono (εVal : Bool → ℝ) (alloc : Fin 2 → (Fin 2 → ℝ) → ℝ)
    (halloc_mono : ∀ t (θ θ' : Fin 2 → ℝ), (∀ j ≤ t, θ j ≤ θ' j) → alloc t θ ≤ alloc t θ')
    (halloc_01 : ∀ t θ, alloc t θ ∈ Icc (0 : ℝ) 1) (k : Fin 2) (r_base : Fin 2 → ℝ) :
    Monotone (fun s => oneShotSlope (1 / 2 : ℝ) (ar1Transition εVal) νAR1 alloc k r_base s s) ∧
    (∀ r_k : ℝ, Monotone
      (fun s => oneShotSlope (1 / 2 : ℝ) (ar1Transition εVal) νAR1 alloc k r_base s r_k)) ∧
    (∀ s r_k : ℝ, oneShotSlope (1 / 2 : ℝ) (ar1Transition εVal) νAR1 alloc k r_base s r_k ∈
      Icc (0 : ℝ) (3 / 2 : ℝ)) := by
  have hirf_nn : ∀ θ ε t, k ≤ t → 0 ≤ pathIRF (ar1Transition εVal) θ ε k t := by
    intro θ ε t hkt
    rw [ar1Transition_pathIRF_ge εVal θ ε hkt]
    split_ifs <;> norm_num
  have hterm_mono : ∀ (s₁ s₂ r₁ r₂ : ℝ), s₁ ≤ s₂ → r₁ ≤ r₂ → ∀ ε : Fin 2 → Bool,
      (∑ t ∈ Finset.Ici k, (1 / 2 : ℝ) ^ (t.val - k.val) *
        alloc t (oneShotReport k r_base r₁ (contTypePath (ar1Transition εVal) k (fun _ => 0) s₁ ε)) *
        pathIRF (ar1Transition εVal) (contTypePath (ar1Transition εVal) k (fun _ => 0) s₁ ε) ε k t) ≤
      ∑ t ∈ Finset.Ici k, (1 / 2 : ℝ) ^ (t.val - k.val) *
        alloc t (oneShotReport k r_base r₂ (contTypePath (ar1Transition εVal) k (fun _ => 0) s₂ ε)) *
        pathIRF (ar1Transition εVal) (contTypePath (ar1Transition εVal) k (fun _ => 0) s₂ ε) ε k t := by
    intro s₁ s₂ r₁ r₂ hs hr ε
    refine Finset.sum_le_sum fun t ht => ?_
    rw [Finset.mem_Ici] at ht
    rw [ar1Transition_pathIRF_ge _ _ _ ht, ar1Transition_pathIRF_ge _ _ _ ht]
    have hθ_mono : ∀ j : Fin 2,
        contTypePath (ar1Transition εVal) k (fun _ => 0) s₁ ε j ≤
          contTypePath (ar1Transition εVal) k (fun _ => 0) s₂ ε j :=
      contTypePath_mono (ar1Transition_causal εVal) (ar1Transition_mono εVal) k (fun _ => 0) hs ε
    have hrep_mono : ∀ j ≤ t,
        oneShotReport k r_base r₁ (contTypePath (ar1Transition εVal) k (fun _ => 0) s₁ ε) j ≤
          oneShotReport k r_base r₂ (contTypePath (ar1Transition εVal) k (fun _ => 0) s₂ ε) j := by
      intro j _
      dsimp only [oneShotReport]
      split_ifs
      · exact le_rfl
      · exact hr
      · exact hθ_mono j
    have ha_le := halloc_mono t _ _ hrep_mono
    have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ (t.val - k.val) := by positivity
    have hirf_nn' : 0 ≤ (if t = k then (1 : ℝ) else 1 / 2) := by split_ifs <;> norm_num
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le hpow_nn) hirf_nn'
  refine ⟨fun s₁ s₂ hs => ?_, fun r_k s₁ s₂ hs => ?_, fun s r_k => ?_⟩
  · exact integral_mono Integrable.of_finite Integrable.of_finite (hterm_mono s₁ s₂ s₁ s₂ hs hs)
  · exact integral_mono Integrable.of_finite Integrable.of_finite (hterm_mono s₁ s₂ r_k r_k hs le_rfl)
  · have hlo : ∀ ε : Fin 2 → Bool, (0 : ℝ) ≤
        ∑ t ∈ Finset.Ici k, (1 / 2 : ℝ) ^ (t.val - k.val) *
          alloc t (oneShotReport k r_base r_k (contTypePath (ar1Transition εVal) k (fun _ => 0) s ε)) *
          pathIRF (ar1Transition εVal) (contTypePath (ar1Transition εVal) k (fun _ => 0) s ε) ε k t := by
      intro ε
      refine Finset.sum_nonneg fun t ht => ?_
      rw [Finset.mem_Ici] at ht
      exact mul_nonneg (mul_nonneg (by positivity) (halloc_01 t _).1) (hirf_nn _ ε t ht)
    have hhi : ∀ ε : Fin 2 → Bool,
        (∑ t ∈ Finset.Ici k, (1 / 2 : ℝ) ^ (t.val - k.val) *
          alloc t (oneShotReport k r_base r_k (contTypePath (ar1Transition εVal) k (fun _ => 0) s ε)) *
          pathIRF (ar1Transition εVal) (contTypePath (ar1Transition εVal) k (fun _ => 0) s ε) ε k t) ≤
        (3 / 2 : ℝ) := by
      intro ε
      have hterm_le : ∀ t ∈ Finset.Ici k,
          (1 / 2 : ℝ) ^ (t.val - k.val) *
            alloc t (oneShotReport k r_base r_k (contTypePath (ar1Transition εVal) k (fun _ => 0) s ε)) *
            pathIRF (ar1Transition εVal) (contTypePath (ar1Transition εVal) k (fun _ => 0) s ε) ε k t ≤
          if t = k then (1 : ℝ) else 1 / 4 := by
        intro t ht
        rw [Finset.mem_Ici] at ht
        rw [ar1Transition_pathIRF_ge _ _ _ ht]
        have ha_nn : 0 ≤ alloc t
            (oneShotReport k r_base r_k (contTypePath (ar1Transition εVal) k (fun _ => 0) s ε)) :=
          (halloc_01 t _).1
        have ha_le : alloc t
            (oneShotReport k r_base r_k (contTypePath (ar1Transition εVal) k (fun _ => 0) s ε)) ≤ 1 :=
          (halloc_01 t _).2
        rcases eq_or_lt_of_le ht with rfl | hkt
        · simp only [Nat.sub_self, pow_zero, one_mul, ↓reduceIte, mul_one]; exact ha_le
        · rcases fin2_eq k with rfl | rfl
          · rcases fin2_eq t with rfl | rfl
            · exfalso; exact (Fin.lt_def.mp hkt).false
            · have hne : (1 : Fin 2) ≠ 0 := by decide
              simp only [hne, ↓reduceIte, Fin.val_one, Fin.val_zero, tsub_zero, pow_one]
              nlinarith
          · rcases fin2_eq t with rfl | rfl <;> exfalso <;> revert hkt <;> decide
      refine (Finset.sum_le_sum hterm_le).trans ?_
      rcases fin2_eq k with rfl | rfl
      · have hici : Finset.Ici (0 : Fin 2) = Finset.univ := by ext t; simp
        rw [hici, Fin.sum_univ_two]
        norm_num
      · have hici : Finset.Ici (1 : Fin 2) = {1} := by
          ext t
          rcases fin2_eq t with rfl | rfl <;> decide
        rw [hici, Finset.sum_singleton]
        norm_num
    refine ⟨?_, ?_⟩
    · have h0 := integral_mono (integrable_const (μ := Measure.pi νAR1) (0 : ℝ)) Integrable.of_finite hlo
      simpa [oneShotSlope] using h0
    · have h32 := integral_mono Integrable.of_finite (integrable_const (μ := Measure.pi νAR1) (3 / 2 : ℝ)) hhi
      simpa [oneShotSlope, probReal_univ] using h32

lemma ar1_canonicalMarkovReg (εVal : Bool → ℝ) (alloc : Fin 2 → (Fin 2 → ℝ) → ℝ)
    (halloc_mono : ∀ t (θ θ' : Fin 2 → ℝ), (∀ j ≤ t, θ j ≤ θ' j) → alloc t θ ≤ alloc t θ')
    (halloc_01 : ∀ t θ, alloc t θ ∈ Icc (0 : ℝ) 1)
    (c_anchor : Fin 2 → ℝ) (a b : ℝ) :
    CanonicalMarkovReg 2 (1 / 2 : ℝ) (ar1Transition εVal) νAR1 alloc c_anchor 0 a b where
  hφ_deriv := ar1Transition_hasDeriv εVal
  h_oneShot_term_int _ _ _ _ _ _ := Integrable.of_finite
  h_canonV_int _ _ _ _ _ := Integrable.of_finite
  h_cont_int _ _ _ _ _ := Integrable.of_finite
  h_slope_term_int _ _ _ _ := Integrable.of_finite
  h_slope_diag_int k r_base z₁ z₂ :=
    ((ar1_oneShotSlope_bounds_mono εVal alloc halloc_mono halloc_01 k r_base).1).intervalIntegrable
  h_slope_cross_int k r_base z₁ z₂ r_k :=
    ((ar1_oneShotSlope_bounds_mono εVal alloc halloc_mono halloc_01 k r_base).2.1 r_k).intervalIntegrable
  h_sub_int k hk r_base θ_k r_k ε_k :=
    ((ar1_oneShotSlope_bounds_mono εVal alloc halloc_mono halloc_01 ⟨k.val + 1, hk⟩
      (Function.update r_base k r_k)).1).intervalIntegrable
  h_swap_int k hk r_base θ_k r_k := by
    refine integrable_uncurry_interval_prod_fintype fun ε => ?_
    have hcomp_mono : Monotone (fun s : ℝ =>
        oneShotSlope (1 / 2 : ℝ) (ar1Transition εVal) νAR1 alloc ⟨k.val + 1, hk⟩
          (Function.update r_base k r_k)
          (ar1Transition εVal ⟨k.val + 1, hk⟩ (Function.update (fun _ => 0) k s) (ε ⟨k.val + 1, hk⟩))
          (ar1Transition εVal ⟨k.val + 1, hk⟩ (Function.update (fun _ => 0) k s) (ε ⟨k.val + 1, hk⟩)) *
        partialDerivTransition (ar1Transition εVal) ⟨k.val + 1, hk⟩ k
          (Function.update (fun _ => 0) k s) (ε ⟨k.val + 1, hk⟩)) := by
      rcases fin2_eq k with rfl | rfl
      · intro s₁ s₂ hs
        have hidx : (⟨(0 : Fin 2).val + 1, hk⟩ : Fin 2) = 1 := rfl
        dsimp only
        rw [hidx]
        have htr : ar1Transition εVal 1 (Function.update (fun _ => 0) 0 s₁) (ε 1) ≤
            ar1Transition εVal 1 (Function.update (fun _ => 0) 0 s₂) (ε 1) := by
          simp [ar1Transition]; linarith
        have hp1 : partialDerivTransition (ar1Transition εVal) 1 0
            (Function.update (fun _ => 0) 0 s₁) (ε 1) = 1 / 2 := by
          rw [ar1Transition_partialDeriv]; simp
        have hp2 : partialDerivTransition (ar1Transition εVal) 1 0
            (Function.update (fun _ => 0) 0 s₂) (ε 1) = 1 / 2 := by
          rw [ar1Transition_partialDeriv]; simp
        rw [hp1, hp2]
        have hsl := (ar1_oneShotSlope_bounds_mono εVal alloc halloc_mono halloc_01
          1 (Function.update r_base 0 r_k)).1 htr
        linarith
      · exfalso; revert hk; decide
    exact hcomp_mono.intervalIntegrable
  h_slope_prod_int _ _ _ _ _ := Integrable.of_finite
  hint_splice _ _ _ _ _ _ _ _ := Integrable.of_finite

noncomputable def ar1_contEnvelopeReg (εVal : Bool → ℝ) (alloc : Fin 2 → (Fin 2 → ℝ) → ℝ)
    (halloc_01 : ∀ t θ, alloc t θ ∈ Icc (0 : ℝ) 1)
    (transfer : (Fin 2 → ℝ) → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ContEnvelopeReg (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal))
      ⟨alloc, transfer⟩ ⟨0, hT2⟩ transfer (Measure.pi νAR1) (fun _ => 0) a b where
  hφ := ar1Transition_causal εVal
  hab := hab
  bound := fun _ => 2
  hbound_int := integrable_const 2
  hbound_nonneg := fun _ => by norm_num
  hF_meas _ _ _ _ := Integrable.of_finite.aestronglyMeasurable
  hF_int _ _ _ _ := Integrable.of_finite
  hF'_meas _ _ _ _ := Integrable.of_finite.aestronglyMeasurable
  hcont_ae r _ := Eventually.of_forall fun ε => by
    have heq : (fun z => contPayoff (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal))
        ⟨alloc, transfer⟩ ⟨0, hT2⟩ transfer
        (contTypePath (ar1Transition εVal) ⟨0, hT2⟩ (fun _ => 0) z ε)
        (contTypePath (ar1Transition εVal) ⟨0, hT2⟩ (fun _ => 0) r ε)) =
        fun z => z * alloc 0 (typePath (ar1Transition εVal) hT2 r ε) +
          (1 / 2 : ℝ) * (((1 / 2 : ℝ) * z + εVal (ε 1)) *
            alloc 1 (typePath (ar1Transition εVal) hT2 r ε)) -
          transfer (typePath (ar1Transition εVal) hT2 r ε) := by
      ext z
      dsimp only [contPayoff, linearEnv]
      have hici : Finset.Ici (⟨0, hT2⟩ : Fin 2) = Finset.univ := by ext t; simp
      rw [hici, Fin.sum_univ_two]
      change (1 / 2 : ℝ) ^ (0 - 0) * (typePath (ar1Transition εVal) hT2 z ε 0 *
          alloc 0 (typePath (ar1Transition εVal) hT2 r ε)) +
        (1 / 2 : ℝ) ^ (1 - 0) * (typePath (ar1Transition εVal) hT2 z ε 1 *
          alloc 1 (typePath (ar1Transition εVal) hT2 r ε)) -
        transfer (typePath (ar1Transition εVal) hT2 r ε) = _
      rw [ar1Transition_typePath_zero, ar1Transition_typePath_one]
      norm_num
    change ContinuousOn (fun z => contPayoff (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal))
        ⟨alloc, transfer⟩ ⟨0, hT2⟩ transfer
        (contTypePath (ar1Transition εVal) ⟨0, hT2⟩ (fun _ => 0) z ε)
        (contTypePath (ar1Transition εVal) ⟨0, hT2⟩ (fun _ => 0) r ε)) (Icc a b)
    rw [heq]
    have hc : Continuous (fun z : ℝ =>
        z * alloc 0 (typePath (ar1Transition εVal) hT2 r ε) +
          (1 / 2 : ℝ) * (((1 / 2 : ℝ) * z + εVal (ε 1)) *
            alloc 1 (typePath (ar1Transition εVal) hT2 r ε)) -
          transfer (typePath (ar1Transition εVal) hT2 r ε)) := by
      fun_prop
    exact hc.continuousOn
  hφ_diff_ae := Eventually.of_forall fun ε z _ t ht => by
    dsimp only [linearEnv]
    rcases fin2_eq t with rfl | rfl
    · exfalso; exact (Fin.lt_def.mp ht).false
    · have hfun : (fun u : Fin 2 → ℝ => ar1Transition εVal 1 u (ε 1)) =
          fun u => (1 / 2 : ℝ) * u 0 + εVal (ε 1) := by
        ext u; simp [ar1Transition]
      rw [hfun]
      have hproj : DifferentiableAt ℝ (fun u : Fin 2 → ℝ => u 0)
          (contTypePath (ar1Transition εVal) ⟨0, hT2⟩ (fun _ => 0) z ε) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).differentiableAt
      exact (hproj.const_mul (1 / 2 : ℝ)).add_const _
  hu_diff_ae r _ := Eventually.of_forall fun ε z _ t _ => by
    dsimp only [linearEnv]
    have hid : HasDerivAt (fun θt : ℝ => θt) 1
        (contTypePath (ar1Transition εVal) ⟨0, hT2⟩ (fun _ => 0) z ε t) :=
      hasDerivAt_id _
    simpa only [one_mul] using
      hid.mul_const (alloc t (contTypePath (ar1Transition εVal) ⟨0, hT2⟩ (fun _ => 0) r ε))
  hbound_le r _ := Eventually.of_forall fun ε z _ => by
    have hici : Finset.Ici (⟨0, hT2⟩ : Fin 2) = Finset.univ := by ext t; simp
    rw [hici, Fin.sum_univ_two]
    dsimp only [linearEnv]
    have hirf0 : pathIRF (ar1Transition εVal)
        (contTypePath (ar1Transition εVal) ⟨0, hT2⟩ (fun _ => 0) z ε) ε ⟨0, hT2⟩ 0 = 1 :=
      (ar1Transition_pathIRF εVal _ ε 0).trans (by simp)
    have hirf1 : pathIRF (ar1Transition εVal)
        (contTypePath (ar1Transition εVal) ⟨0, hT2⟩ (fun _ => 0) z ε) ε ⟨0, hT2⟩ 1 = 1 / 2 :=
      (ar1Transition_pathIRF εVal _ ε 1).trans (by simp)
    simp only [Fin.val_zero, Fin.val_one, tsub_zero, pow_zero, one_mul, pow_one]
    change |alloc 0 (contTypePath (ar1Transition εVal) ⟨0, hT2⟩ (fun _ => 0) r ε) *
        pathIRF (ar1Transition εVal) (contTypePath (ar1Transition εVal) ⟨0, hT2⟩ (fun _ => 0) z ε) ε ⟨0, hT2⟩ 0 +
      (1 / 2 : ℝ) * alloc 1 (contTypePath (ar1Transition εVal) ⟨0, hT2⟩ (fun _ => 0) r ε) *
        pathIRF (ar1Transition εVal) (contTypePath (ar1Transition εVal) ⟨0, hT2⟩ (fun _ => 0) z ε) ε ⟨0, hT2⟩ 1| ≤ 2
    rw [hirf0, hirf1, mul_one]
    have h0 := halloc_01 0 (contTypePath (ar1Transition εVal) ⟨0, hT2⟩ (fun _ => 0) r ε)
    have h1 := halloc_01 1 (contTypePath (ar1Transition εVal) ⟨0, hT2⟩ (fun _ => 0) r ε)
    rw [abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

lemma ar1_optimalMechIntegrability (εVal : Bool → ℝ) (alloc : Fin 2 → (Fin 2 → ℝ) → ℝ)
    (halloc_01 : ∀ t θ, alloc t θ ∈ Icc (0 : ℝ) 1)
    (halloc_meas : ∀ t (ε : Fin 2 → Bool),
      Measurable (fun θ₁ => alloc t (typePath (ar1Transition εVal) hT2 θ₁ ε)))
    (transfer : (Fin 2 → ℝ) → ℝ) (f_lo f_hi E_bd : ℝ)
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_int : IntervalIntegrable f volume a b)
    (hf_meas : Measurable f)
    (hf_bounds : ∀ θ₁ ∈ Icc a b, f_lo ≤ f θ₁ ∧ f θ₁ ≤ f_hi) (hf_lo : 0 < f_lo)
    (hE_bd : ∀ e : Bool, |εVal e| ≤ E_bd) :
    OptimalMechIntegrability (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal))
      (fun _ _ _ => 0) ⟨alloc, transfer⟩ (Measure.pi νAR1) hT2 f a b where
  hsurp_int _ _ := Integrable.of_finite
  hvP_int _ _ := Integrable.of_finite
  hD_eps_int _ _ := Integrable.of_finite
  hpay_int _ _ := Integrable.of_finite
  hf_surp_int := by
    have hmeas_ε : ∀ ε : Fin 2 → Bool, Measurable (fun θ₁ : ℝ =>
        f θ₁ * pathSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal)) ⟨alloc, transfer⟩
          (typePath (ar1Transition εVal) hT2 θ₁ ε) (typePath (ar1Transition εVal) hT2 θ₁ ε)) := by
      intro ε
      have heq : (fun θ₁ : ℝ => f θ₁ * pathSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal))
          ⟨alloc, transfer⟩ (typePath (ar1Transition εVal) hT2 θ₁ ε)
          (typePath (ar1Transition εVal) hT2 θ₁ ε)) =
          fun θ₁ => f θ₁ * (θ₁ * alloc 0 (typePath (ar1Transition εVal) hT2 θ₁ ε) +
            (1 / 2 : ℝ) * (((1 / 2 : ℝ) * θ₁ + εVal (ε 1)) *
              alloc 1 (typePath (ar1Transition εVal) hT2 θ₁ ε))) := by
        ext θ₁
        dsimp only [pathSurplus, linearEnv]
        rw [Fin.sum_univ_two, ar1Transition_typePath_zero, ar1Transition_typePath_one]
        simp
      rw [heq]
      have hm1 : Measurable (fun θ₁ : ℝ => ((1 / 2 : ℝ) * θ₁ + εVal (ε 1))) :=
        (measurable_const.mul measurable_id).add_const _
      exact hf_meas.mul
        ((measurable_id.mul (halloc_meas 0 ε)).add
          (measurable_const.mul (hm1.mul (halloc_meas 1 ε))))
    have hsum_eq : (fun θ₁ : ℝ => f θ₁ *
        expectedAgentSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal)) alloc
          (Measure.pi νAR1) hT2 θ₁) =
        fun θ₁ => (1 / 4 : ℝ) *
          (f θ₁ * pathSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal)) ⟨alloc, transfer⟩
            (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true)))
            (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true))) +
          f θ₁ * pathSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal)) ⟨alloc, transfer⟩
            (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false)))
            (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false))) +
          f θ₁ * pathSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal)) ⟨alloc, transfer⟩
            (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, true)))
            (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, true))) +
          f θ₁ * pathSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal)) ⟨alloc, transfer⟩
            (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, false)))
            (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, false)))) := by
      ext θ₁
      dsimp only [expectedAgentSurplus, linearEnv]
      rw [ar1_integral_eval]
      dsimp only [pathSurplus, linearEnv]
      ring
    have hm : Measurable (fun θ₁ : ℝ => f θ₁ *
        expectedAgentSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal)) alloc
          (Measure.pi νAR1) hT2 θ₁) := by
      rw [hsum_eq]
      exact measurable_const.mul
        ((((hmeas_ε _).add (hmeas_ε _)).add (hmeas_ε _)).add (hmeas_ε _))
    let B_θ := max |a| |b|
    let C := |f_hi| * (B_θ + (1 / 2 : ℝ) * ((1 / 2 : ℝ) * B_θ + max E_bd 0))
    refine intervalIntegrable_of_aestronglyMeasurable_bounded hab hm.aestronglyMeasurable (C := C)
      fun θ₁ hθ₁ => ?_
    have hθ₁_icc : θ₁ ∈ Icc a b := ⟨hθ₁.1.le, hθ₁.2⟩
    have hf_bd := hf_bounds θ₁ hθ₁_icc
    have hθ_bd : |θ₁| ≤ B_θ := abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hθ₁_icc.1],
       by linarith [le_abs_self b, le_max_right |a| |b|, hθ₁_icc.2]⟩
    have hsurp_bd : ∀ ε : Fin 2 → Bool,
        |pathSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal)) ⟨alloc, transfer⟩
          (typePath (ar1Transition εVal) hT2 θ₁ ε) (typePath (ar1Transition εVal) hT2 θ₁ ε)| ≤
          B_θ + (1 / 2 : ℝ) * ((1 / 2 : ℝ) * B_θ + max E_bd 0) := by
      intro ε
      dsimp only [pathSurplus, linearEnv]
      rw [Fin.sum_univ_two, ar1Transition_typePath_zero, ar1Transition_typePath_one]
      have h0 := halloc_01 0 (typePath (ar1Transition εVal) hT2 θ₁ ε)
      have h1 := halloc_01 1 (typePath (ar1Transition εVal) hT2 θ₁ ε)
      have h_a0 : |alloc 0 (typePath (ar1Transition εVal) hT2 θ₁ ε)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [h0.1], h0.2⟩
      have h_a1 : |alloc 1 (typePath (ar1Transition εVal) hT2 θ₁ ε)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [h1.1], h1.2⟩
      have he_bd : |εVal (ε 1)| ≤ max E_bd 0 := (hE_bd _).trans (le_max_left _ _)
      have ht1_bd : |(1 / 2 : ℝ) * θ₁ + εVal (ε 1)| ≤ (1 / 2 : ℝ) * B_θ + max E_bd 0 := by
        calc
          |(1 / 2 : ℝ) * θ₁ + εVal (ε 1)| ≤ |(1 / 2 : ℝ) * θ₁| + |εVal (ε 1)| := abs_add_le _ _
          _ = (1 / 2 : ℝ) * |θ₁| + |εVal (ε 1)| := by
              rw [abs_mul, abs_of_nonneg (by norm_num)]
          _ ≤ (1 / 2 : ℝ) * B_θ + max E_bd 0 := by gcongr
      have h_abs := abs_add_le
        ((1 / 2 : ℝ) ^ (0 : ℕ) * (θ₁ * alloc 0 (typePath (ar1Transition εVal) hT2 θ₁ ε)))
        ((1 / 2 : ℝ) ^ (1 : ℕ) * (((1 / 2 : ℝ) * θ₁ + εVal (ε 1)) *
          alloc 1 (typePath (ar1Transition εVal) hT2 θ₁ ε)))
      calc
        |(1 / 2 : ℝ) ^ (0 : ℕ) * (θ₁ * alloc 0 (typePath (ar1Transition εVal) hT2 θ₁ ε)) +
            (1 / 2 : ℝ) ^ (1 : ℕ) * (((1 / 2 : ℝ) * θ₁ + εVal (ε 1)) *
              alloc 1 (typePath (ar1Transition εVal) hT2 θ₁ ε))| ≤
            |θ₁ * alloc 0 (typePath (ar1Transition εVal) hT2 θ₁ ε)| +
              |(1 / 2 : ℝ) * (((1 / 2 : ℝ) * θ₁ + εVal (ε 1)) *
                alloc 1 (typePath (ar1Transition εVal) hT2 θ₁ ε))| := by
            simpa only [pow_zero, one_mul, pow_one] using h_abs
        _ ≤ |θ₁| * 1 + (1 / 2 : ℝ) * (((1 / 2 : ℝ) * B_θ + max E_bd 0) * 1) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            gcongr
        _ ≤ B_θ + (1 / 2 : ℝ) * ((1 / 2 : ℝ) * B_θ + max E_bd 0) := by linarith
    have hexp_bd :
        |expectedAgentSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal)) alloc
          (Measure.pi νAR1) hT2 θ₁| ≤ B_θ + (1 / 2 : ℝ) * ((1 / 2 : ℝ) * B_θ + max E_bd 0) := by
      dsimp only [expectedAgentSurplus, linearEnv]
      rw [ar1_integral_eval, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      dsimp only [pathSurplus, linearEnv] at hsurp_bd ⊢
      have h4 := abs_add_le
        (∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
            (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true)) t *
              alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true)))) +
          ∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
            (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false)) t *
              alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false)))) +
          ∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
            (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, true)) t *
              alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, true)))))
        (∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
          (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, false)) t *
            alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, false)))))
      have h3 := abs_add_le
        (∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
            (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true)) t *
              alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true)))) +
          ∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
            (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false)) t *
              alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false)))))
        (∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
          (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, true)) t *
            alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, true)))))
      have h2 := abs_add_le
        (∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
          (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true)) t *
            alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true)))))
        (∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
          (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false)) t *
            alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false)))))
      linarith [hsurp_bd (fin2BoolEquiv.symm (true, true)),
        hsurp_bd (fin2BoolEquiv.symm (true, false)),
        hsurp_bd (fin2BoolEquiv.symm (false, true)),
        hsurp_bd (fin2BoolEquiv.symm (false, false))]
    have hf_abs : |f θ₁| ≤ |f_hi| := by
      rw [abs_of_nonneg (hf_lo.le.trans hf_bd.1)]
      exact hf_bd.2.trans (le_abs_self f_hi)
    rw [abs_mul]
    exact mul_le_mul hf_abs hexp_bd (abs_nonneg _) (abs_nonneg _)
  hf_vP_int := by simp [expectedPrincipalFlow]
  hf_vs_int := by
    have hsurv_cont : ContinuousOn (initSurvival f a) (Icc a b) := by
      simpa [uIcc_of_le hab] using continuousOn_initSurvival hf_int
    have hsurv_meas : AEStronglyMeasurable (initSurvival f a) (volume.restrict (Ioc a b)) :=
      (hsurv_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hinv_meas : AEStronglyMeasurable (invHazardRate f a) (volume.restrict (Ioc a b)) :=
      (hsurv_meas.mul hf_meas.inv.aestronglyMeasurable).congr
        (Eventually.of_forall fun x => (div_eq_mul_inv _ _).symm)
    have hpath_meas : ∀ ε : Fin 2 → Bool,
        AEStronglyMeasurable (fun θ₁ : ℝ =>
          f θ₁ * pathDynamicVirtualSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal))
            (fun _ _ _ => 0) f a hT2 alloc θ₁ ε) (volume.restrict (Ioc a b)) := by
      intro ε
      have heq : (fun θ₁ : ℝ => f θ₁ *
          pathDynamicVirtualSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal))
            (fun _ _ _ => 0) f a hT2 alloc θ₁ ε) =
          fun θ₁ => f θ₁ *
            ((θ₁ - invHazardRate f a θ₁ * 1) * alloc 0 (typePath (ar1Transition εVal) hT2 θ₁ ε) +
              (1 / 2 : ℝ) * (((1 / 2 : ℝ) * θ₁ + εVal (ε 1) -
                invHazardRate f a θ₁ * (1 / 2 : ℝ)) *
                alloc 1 (typePath (ar1Transition εVal) hT2 θ₁ ε))) := by
        ext θ₁
        dsimp only [pathDynamicVirtualSurplus, periodDynamicVirtualSurplus, linearEnv]
        rw [Fin.sum_univ_two, ar1Transition_typePath_zero, ar1Transition_typePath_one]
        have hirf0 : pathIRF (ar1Transition εVal) (typePath (ar1Transition εVal) hT2 θ₁ ε) ε ⟨0, hT2⟩ 0 = 1 :=
          (ar1Transition_pathIRF εVal _ ε 0).trans (by simp)
        have hirf1 : pathIRF (ar1Transition εVal) (typePath (ar1Transition εVal) hT2 θ₁ ε) ε ⟨0, hT2⟩ 1 = 1 / 2 :=
          (ar1Transition_pathIRF εVal _ ε 1).trans (by simp)
        rw [hirf0, hirf1]
        congr 1
        norm_num
        ring
      rw [heq]
      have hm_id : AEStronglyMeasurable (fun θ₁ : ℝ => θ₁) (volume.restrict (Ioc a b)) :=
        measurable_id.aestronglyMeasurable
      have hm_a0 : AEStronglyMeasurable
          (fun θ₁ => alloc 0 (typePath (ar1Transition εVal) hT2 θ₁ ε))
          (volume.restrict (Ioc a b)) :=
        (halloc_meas 0 ε).aestronglyMeasurable
      have hm_a1 : AEStronglyMeasurable
          (fun θ₁ => alloc 1 (typePath (ar1Transition εVal) hT2 θ₁ ε))
          (volume.restrict (Ioc a b)) :=
        (halloc_meas 1 ε).aestronglyMeasurable
      have hm_f : AEStronglyMeasurable f (volume.restrict (Ioc a b)) :=
        hf_meas.aestronglyMeasurable
      have hm_t1 := ((hm_id.const_mul (1 / 2 : ℝ)).add_const (εVal (ε 1)))
      exact hm_f.mul
        (((hm_id.sub (hinv_meas.mul_const 1)).mul hm_a0).add
          (((hm_t1.sub (hinv_meas.mul_const (1 / 2 : ℝ))).mul hm_a1).const_mul (1 / 2 : ℝ)))
    have hsum_eq : (fun θ₁ : ℝ => f θ₁ *
        expectedDynamicVirtualSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal))
          (fun _ _ _ => 0) f a (Measure.pi νAR1) hT2 alloc θ₁) =
        fun θ₁ => (1 / 4 : ℝ) *
          (f θ₁ * pathDynamicVirtualSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal))
            (fun _ _ _ => 0) f a hT2 alloc θ₁ (fin2BoolEquiv.symm (true, true)) +
          f θ₁ * pathDynamicVirtualSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal))
            (fun _ _ _ => 0) f a hT2 alloc θ₁ (fin2BoolEquiv.symm (true, false)) +
          f θ₁ * pathDynamicVirtualSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal))
            (fun _ _ _ => 0) f a hT2 alloc θ₁ (fin2BoolEquiv.symm (false, true)) +
          f θ₁ * pathDynamicVirtualSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal))
            (fun _ _ _ => 0) f a hT2 alloc θ₁ (fin2BoolEquiv.symm (false, false))) := by
      ext θ₁
      dsimp only [expectedDynamicVirtualSurplus, linearEnv]
      rw [ar1_integral_eval]
      dsimp only [pathDynamicVirtualSurplus, periodDynamicVirtualSurplus, linearEnv]
      ring
    have hm : AEStronglyMeasurable (fun θ₁ : ℝ => f θ₁ *
        expectedDynamicVirtualSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal))
          (fun _ _ _ => 0) f a (Measure.pi νAR1) hT2 alloc θ₁) (volume.restrict (Ioc a b)) := by
      rw [hsum_eq]
      exact ((((hpath_meas _).add (hpath_meas _)).add (hpath_meas _)).add (hpath_meas _)).const_mul _
    obtain ⟨S_bd, hS_bd⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image
      (hsurv_cont.norm)
    let S_max := max S_bd 0
    have hsurv_le : ∀ θ₁ ∈ Icc a b, |initSurvival f a θ₁| ≤ S_max := fun θ₁ hθ₁ =>
      (hS_bd ⟨θ₁, hθ₁, rfl⟩).trans (le_max_left _ _)
    let B_θ := max |a| |b|
    let inv_bd := S_max / f_lo
    let C := |f_hi| * ((B_θ + inv_bd) + (1 / 2 : ℝ) * (((1 / 2 : ℝ) * B_θ + max E_bd 0) + (1 / 2 : ℝ) * inv_bd))
    refine intervalIntegrable_of_aestronglyMeasurable_bounded hab hm (C := C) fun θ₁ hθ₁ => ?_
    have hθ₁_icc : θ₁ ∈ Icc a b := ⟨hθ₁.1.le, hθ₁.2⟩
    have hf_bd := hf_bounds θ₁ hθ₁_icc
    have hf_pos_θ : 0 < f θ₁ := hf_lo.trans_le hf_bd.1
    have hinv_le : |invHazardRate f a θ₁| ≤ inv_bd := by
      dsimp only [invHazardRate]
      rw [abs_div, abs_of_pos hf_pos_θ]
      exact div_le_div₀ (le_max_right _ _) (hsurv_le θ₁ hθ₁_icc) hf_lo hf_bd.1
    have hθ_bd : |θ₁| ≤ B_θ := abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hθ₁_icc.1],
       by linarith [le_abs_self b, le_max_right |a| |b|, hθ₁_icc.2]⟩
    have hpath_bd : ∀ ε : Fin 2 → Bool,
        |pathDynamicVirtualSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal))
          (fun _ _ _ => 0) f a hT2 alloc θ₁ ε| ≤
          (B_θ + inv_bd) + (1 / 2 : ℝ) * (((1 / 2 : ℝ) * B_θ + max E_bd 0) + (1 / 2 : ℝ) * inv_bd) := by
      intro ε
      dsimp only [pathDynamicVirtualSurplus, periodDynamicVirtualSurplus, linearEnv]
      rw [Fin.sum_univ_two, ar1Transition_typePath_zero, ar1Transition_typePath_one]
      have hirf0 : pathIRF (ar1Transition εVal) (typePath (ar1Transition εVal) hT2 θ₁ ε) ε ⟨0, hT2⟩ 0 = 1 :=
        (ar1Transition_pathIRF εVal _ ε 0).trans (by simp)
      have hirf1 : pathIRF (ar1Transition εVal) (typePath (ar1Transition εVal) hT2 θ₁ ε) ε ⟨0, hT2⟩ 1 = 1 / 2 :=
        (ar1Transition_pathIRF εVal _ ε 1).trans (by simp)
      simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one, add_zero]
      rw [hirf0, hirf1]
      have h0 := halloc_01 0 (typePath (ar1Transition εVal) hT2 θ₁ ε)
      have h1 := halloc_01 1 (typePath (ar1Transition εVal) hT2 θ₁ ε)
      have h_a0 : |alloc 0 (typePath (ar1Transition εVal) hT2 θ₁ ε)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [h0.1], h0.2⟩
      have h_a1 : |alloc 1 (typePath (ar1Transition εVal) hT2 θ₁ ε)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [h1.1], h1.2⟩
      have he_bd : |εVal (ε 1)| ≤ max E_bd 0 := (hE_bd _).trans (le_max_left _ _)
      have ht0_bd : |θ₁ - invHazardRate f a θ₁ * 1| ≤ B_θ + inv_bd := by
        calc
          |θ₁ - invHazardRate f a θ₁ * 1| ≤ |θ₁| + |invHazardRate f a θ₁| := by
              rw [mul_one]; exact abs_sub _ _
          _ ≤ B_θ + inv_bd := add_le_add hθ_bd hinv_le
      have ht1_bd : |(1 / 2 : ℝ) * θ₁ + εVal (ε 1) -
          invHazardRate f a θ₁ * (1 / 2 : ℝ)| ≤
          ((1 / 2 : ℝ) * B_θ + max E_bd 0) + (1 / 2 : ℝ) * inv_bd := by
        calc
          |(1 / 2 : ℝ) * θ₁ + εVal (ε 1) - invHazardRate f a θ₁ * (1 / 2 : ℝ)| ≤
              |(1 / 2 : ℝ) * θ₁ + εVal (ε 1)| + |invHazardRate f a θ₁ * (1 / 2 : ℝ)| :=
            abs_sub _ _
          _ ≤ (|(1 / 2 : ℝ) * θ₁| + |εVal (ε 1)|) +
                (1 / 2 : ℝ) * |invHazardRate f a θ₁| := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_comm |invHazardRate f a θ₁| _]
            exact add_le_add (abs_add_le _ _) le_rfl
          _ ≤ ((1 / 2 : ℝ) * B_θ + max E_bd 0) + (1 / 2 : ℝ) * inv_bd := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            gcongr
      have h_fact :
          θ₁ * alloc 0 (typePath (ar1Transition εVal) hT2 θ₁ ε) -
              invHazardRate f a θ₁ * alloc 0 (typePath (ar1Transition εVal) hT2 θ₁ ε) * 1 +
            (1 / 2 : ℝ) * (((1 / 2 : ℝ) * θ₁ + εVal (ε 1)) *
                alloc 1 (typePath (ar1Transition εVal) hT2 θ₁ ε) -
              invHazardRate f a θ₁ * alloc 1 (typePath (ar1Transition εVal) hT2 θ₁ ε) * (1 / 2 : ℝ)) =
          (θ₁ - invHazardRate f a θ₁ * 1) * alloc 0 (typePath (ar1Transition εVal) hT2 θ₁ ε) +
            (1 / 2 : ℝ) * (((1 / 2 : ℝ) * θ₁ + εVal (ε 1) -
              invHazardRate f a θ₁ * (1 / 2 : ℝ)) *
              alloc 1 (typePath (ar1Transition εVal) hT2 θ₁ ε)) := by
        ring
      rw [h_fact]
      calc
        |(θ₁ - invHazardRate f a θ₁ * 1) * alloc 0 (typePath (ar1Transition εVal) hT2 θ₁ ε) +
            (1 / 2 : ℝ) * (((1 / 2 : ℝ) * θ₁ + εVal (ε 1) -
              invHazardRate f a θ₁ * (1 / 2 : ℝ)) *
              alloc 1 (typePath (ar1Transition εVal) hT2 θ₁ ε))| ≤
            |(θ₁ - invHazardRate f a θ₁ * 1) * alloc 0 (typePath (ar1Transition εVal) hT2 θ₁ ε)| +
              |(1 / 2 : ℝ) * (((1 / 2 : ℝ) * θ₁ + εVal (ε 1) -
                invHazardRate f a θ₁ * (1 / 2 : ℝ)) *
                alloc 1 (typePath (ar1Transition εVal) hT2 θ₁ ε))| := abs_add_le _ _
        _ ≤ (B_θ + inv_bd) * 1 +
              (1 / 2 : ℝ) * ((((1 / 2 : ℝ) * B_θ + max E_bd 0) + (1 / 2 : ℝ) * inv_bd) * 1) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            gcongr
        _ = (B_θ + inv_bd) + (1 / 2 : ℝ) * (((1 / 2 : ℝ) * B_θ + max E_bd 0) + (1 / 2 : ℝ) * inv_bd) := by
            ring
    have hexp_bd :
        |expectedDynamicVirtualSurplus (linearEnv 2 (1 / 2 : ℝ) (ar1Transition εVal))
          (fun _ _ _ => 0) f a (Measure.pi νAR1) hT2 alloc θ₁| ≤
          (B_θ + inv_bd) + (1 / 2 : ℝ) * (((1 / 2 : ℝ) * B_θ + max E_bd 0) + (1 / 2 : ℝ) * inv_bd) := by
      dsimp only [expectedDynamicVirtualSurplus, linearEnv]
      rw [ar1_integral_eval, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      dsimp only [pathDynamicVirtualSurplus, periodDynamicVirtualSurplus, linearEnv] at hpath_bd ⊢
      have h4 := abs_add_le
        (∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
              ((typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true)) t *
                  alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true))) + 0) -
                invHazardRate f a θ₁ * alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true))) *
                  pathIRF (ar1Transition εVal) (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true)))
                    (fin2BoolEquiv.symm (true, true)) ⟨0, hT2⟩ t) +
          ∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
              ((typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false)) t *
                  alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false))) + 0) -
                invHazardRate f a θ₁ * alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false))) *
                  pathIRF (ar1Transition εVal) (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false)))
                    (fin2BoolEquiv.symm (true, false)) ⟨0, hT2⟩ t) +
          ∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
              ((typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, true)) t *
                  alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, true))) + 0) -
                invHazardRate f a θ₁ * alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, true))) *
                  pathIRF (ar1Transition εVal) (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, true)))
                    (fin2BoolEquiv.symm (false, true)) ⟨0, hT2⟩ t))
        (∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
          ((typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, false)) t *
              alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, false))) + 0) -
            invHazardRate f a θ₁ * alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, false))) *
              pathIRF (ar1Transition εVal) (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, false)))
                (fin2BoolEquiv.symm (false, false)) ⟨0, hT2⟩ t))
      have h3 := abs_add_le
        (∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
              ((typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true)) t *
                  alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true))) + 0) -
                invHazardRate f a θ₁ * alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true))) *
                  pathIRF (ar1Transition εVal) (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true)))
                    (fin2BoolEquiv.symm (true, true)) ⟨0, hT2⟩ t) +
          ∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
              ((typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false)) t *
                  alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false))) + 0) -
                invHazardRate f a θ₁ * alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false))) *
                  pathIRF (ar1Transition εVal) (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false)))
                    (fin2BoolEquiv.symm (true, false)) ⟨0, hT2⟩ t))
        (∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
          ((typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, true)) t *
              alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, true))) + 0) -
            invHazardRate f a θ₁ * alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, true))) *
              pathIRF (ar1Transition εVal) (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (false, true)))
                (fin2BoolEquiv.symm (false, true)) ⟨0, hT2⟩ t))
      have h2 := abs_add_le
        (∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
          ((typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true)) t *
              alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true))) + 0) -
            invHazardRate f a θ₁ * alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true))) *
              pathIRF (ar1Transition εVal) (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, true)))
                (fin2BoolEquiv.symm (true, true)) ⟨0, hT2⟩ t))
        (∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
          ((typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false)) t *
              alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false))) + 0) -
            invHazardRate f a θ₁ * alloc t (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false))) *
              pathIRF (ar1Transition εVal) (typePath (ar1Transition εVal) hT2 θ₁ (fin2BoolEquiv.symm (true, false)))
                (fin2BoolEquiv.symm (true, false)) ⟨0, hT2⟩ t))
      linarith [hpath_bd (fin2BoolEquiv.symm (true, true)),
        hpath_bd (fin2BoolEquiv.symm (true, false)),
        hpath_bd (fin2BoolEquiv.symm (false, true)),
        hpath_bd (fin2BoolEquiv.symm (false, false))]
    have hf_abs : |f θ₁| ≤ |f_hi| := by
      rw [abs_of_nonneg (hf_lo.le.trans hf_bd.1)]
      exact hf_bd.2.trans (le_abs_self f_hi)
    rw [abs_mul]
    exact mul_le_mul hf_abs hexp_bd (abs_nonneg _) (abs_nonneg _)

/-!
#### Witness 1: Regular Two-Period AR(1) Mechanism (`θ₀ ~ U[0, 2]`, `δ = 1/2`)
-/
section RegularAR1Witness

noncomputable def f_reg : ℝ → ℝ := fun _ => 1 / 2

noncomputable def εValReg : Bool → ℝ := fun e => if e then 1 / 4 else -(1 / 4)

noncomputable def φ_reg : Fin 2 → (Fin 2 → ℝ) → Bool → ℝ := ar1Transition εValReg

noncomputable def cAnchorReg : Fin 2 → ℝ := fun t => if t.val = 0 then 0 else -1

noncomputable def ar1RegAllocStar : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  fun t θ =>
    if t.val = 0 then (if 0 ≤ 2 * θ 0 - 2 then 1 else 0)
    else (if 0 ≤ θ 1 + (1 / 2 : ℝ) * θ 0 - 1 then 1 else 0)

noncomputable def ar1RegMechStar : DynamicMechanism 2 ℝ :=
  ⟨ar1RegAllocStar, canonicalTransfer (1 / 2 : ℝ) φ_reg νAR1 ar1RegAllocStar cAnchorReg 0⟩

lemma f_reg_props :
    IntervalIntegrable f_reg volume 0 2 ∧
    (∀ θ₁ ∈ Ioc (0 : ℝ) 2, 0 ≤ f_reg θ₁) ∧
    (∫ s in (0 : ℝ)..2, f_reg s = 1) ∧
    (∀ᵐ θ₁, θ₁ ∈ Ioc (0 : ℝ) 2 → f_reg θ₁ ≠ 0) ∧
    (∀ θ₁ : ℝ, initCDF f_reg 0 θ₁ = θ₁ / 2) ∧
    (∀ θ₁ : ℝ, myersonVirtualValue f_reg 0 θ₁ = 2 * θ₁ - 2) := by
  have hc : ∀ θ₁ : ℝ, initCDF f_reg 0 θ₁ = θ₁ / 2 := by
    intro θ₁
    dsimp only [initCDF, f_reg]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  refine ⟨intervalIntegrable_const, fun _ _ => by norm_num [f_reg], ?_, ?_, hc, fun θ₁ => ?_⟩
  · simpa [initCDF] using hc 2
  · exact Eventually.of_forall fun _ _ => by norm_num [f_reg]
  · dsimp only [myersonVirtualValue, invHazardRate, initSurvival, f_reg]
    rw [hc θ₁]
    ring

lemma ar1RegAllocStar_causal : CausalAlloc ar1RegAllocStar := by
  intro t θ θ' h
  rcases fin2_eq t with rfl | rfl
  · simp [ar1RegAllocStar, h 0 le_rfl]
  · simp [ar1RegAllocStar, h 0 (by decide), h 1 le_rfl]

lemma ar1RegAllocStar_mono :
    ∀ t (θ θ' : Fin 2 → ℝ), (∀ j ≤ t, θ j ≤ θ' j) → ar1RegAllocStar t θ ≤ ar1RegAllocStar t θ' := by
  intro t θ θ' h
  rcases fin2_eq t with rfl | rfl
  · dsimp only [ar1RegAllocStar]
    simp only [Fin.val_zero, ↓reduceIte]
    have h0 := h 0 le_rfl
    split_ifs <;> linarith
  · dsimp only [ar1RegAllocStar]
    simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
    have h0 := h 0 (by decide)
    have h1 := h 1 le_rfl
    split_ifs <;> linarith

lemma ar1RegAllocStar_01 : ∀ t θ, ar1RegAllocStar t θ ∈ Icc (0 : ℝ) 1 := by
  intro t θ
  dsimp only [ar1RegAllocStar]
  split_ifs <;> norm_num

lemma ar1RegAllocStar_meas :
    ∀ t (ε : Fin 2 → Bool), Measurable (fun θ₁ => ar1RegAllocStar t (typePath φ_reg hT2 θ₁ ε)) := by
  intro t ε
  rcases fin2_eq t with rfl | rfl
  · have heq : (fun θ₁ : ℝ => ar1RegAllocStar 0 (typePath φ_reg hT2 θ₁ ε)) =
        fun θ₁ => if (1 : ℝ) ≤ θ₁ then 1 else 0 := by
      ext θ₁
      simp only [ar1RegAllocStar, φ_reg, Fin.val_zero, ↓reduceIte, ar1Transition_typePath_zero]
      split_ifs <;> norm_num <;> linarith
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
  · have heq : (fun θ₁ : ℝ => ar1RegAllocStar 1 (typePath φ_reg hT2 θ₁ ε)) =
        fun θ₁ => if (1 - εValReg (ε 1) : ℝ) ≤ θ₁ then 1 else 0 := by
      ext θ₁
      simp only [ar1RegAllocStar, φ_reg, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
        ar1Transition_typePath_zero, ar1Transition_typePath_one]
      split_ifs <;> norm_num <;> linarith
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

lemma ar1Reg_dynamicVirtualValue (θ₁ : ℝ) (ε : Fin 2 → Bool) (t : Fin 2) :
    dynamicVirtualValue φ_reg f_reg 0 hT2 θ₁ ε t =
      if t.val = 0 then 2 * θ₁ - 2
      else (typePath φ_reg hT2 θ₁ ε 1 + (1 / 2 : ℝ) * θ₁ - 1) := by
  dsimp only [dynamicVirtualValue, invHazardRate, initSurvival]
  rw [(f_reg_props).2.2.2.2.1 θ₁]
  have hf_eq : f_reg θ₁ = 1 / 2 := rfl
  rw [hf_eq]
  rcases fin2_eq t with rfl | rfl
  · have hirf0 : pathIRF φ_reg (typePath φ_reg hT2 θ₁ ε) ε ⟨0, hT2⟩ 0 = 1 :=
      (ar1Transition_pathIRF εValReg _ ε 0).trans (by simp)
    rw [hirf0]
    dsimp only [φ_reg]
    rw [ar1Transition_typePath_zero]
    simp; ring
  · have hirf1 : pathIRF φ_reg (typePath φ_reg hT2 θ₁ ε) ε ⟨0, hT2⟩ 1 = 1 / 2 :=
      (ar1Transition_pathIRF εValReg _ ε 1).trans (by simp)
    rw [hirf1]
    simp; ring

theorem ar1Reg_theorem3_ic_ir :
    DynamicIC (linearEnv 2 (1 / 2 : ℝ) φ_reg) ar1RegMechStar (Measure.pi νAR1) hT2 0 2 ∧
    mechanismValue (linearEnv 2 (1 / 2 : ℝ) φ_reg) ar1RegMechStar (Measure.pi νAR1) hT2 0 = 0 :=
  dynamic_ic_sufficiency_monotone_allocation cAnchorReg 0 hT2
    (ar1Transition_markov εValReg) (by norm_num) ar1RegAllocStar_causal ar1RegAllocStar_mono
    (ar1Transition_mono εValReg) (ar1Transition_partialDeriv_nonneg εValReg) rfl
    (ar1_canonicalMarkovReg εValReg ar1RegAllocStar ar1RegAllocStar_mono ar1RegAllocStar_01
      cAnchorReg 0 2)

theorem ar1Reg_theorem1_envelope {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) :
    IntervalIntegrable
        (dynamicEnvelopeIntegrand (linearEnv 2 (1 / 2 : ℝ) φ_reg) ar1RegMechStar (Measure.pi νAR1) hT2)
        volume 0 2 ∧
      mechanismValue (linearEnv 2 (1 / 2 : ℝ) φ_reg) ar1RegMechStar (Measure.pi νAR1) hT2 z =
        mechanismValue (linearEnv 2 (1 / 2 : ℝ) φ_reg) ar1RegMechStar (Measure.pi νAR1) hT2 0 +
          ∫ s in (0 : ℝ)..z,
            dynamicEnvelopeIntegrand (linearEnv 2 (1 / 2 : ℝ) φ_reg) ar1RegMechStar
              (Measure.pi νAR1) hT2 s := by
  have reg := ar1_contEnvelopeReg εValReg ar1RegAllocStar ar1RegAllocStar_01 ar1RegMechStar.transfer
    (by norm_num : (0 : ℝ) ≤ 2)
  have hrec := ar1Transition_shockRecoverable εValReg 0 2
  have h1 := (dynamic_envelope_theorem_of_dynamicIC reg hrec ar1Reg_theorem3_ic_ir.1
    (right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2))).1
  have h2 := (dynamic_envelope_theorem_of_dynamicIC reg hrec ar1Reg_theorem3_ic_ir.1 hz).2
  exact ⟨h1, h2⟩

theorem ar1Reg_theorem2_mono :
    MonotoneOn
      (dynamicEnvelopeIntegrand (linearEnv 2 (1 / 2 : ℝ) φ_reg) ar1RegMechStar (Measure.pi νAR1) hT2)
      (Icc 0 2) := by
  have reg := ar1_contEnvelopeReg εValReg ar1RegAllocStar ar1RegAllocStar_01 ar1RegMechStar.transfer
    (by norm_num : (0 : ℝ) ≤ 2)
  have hint_pair : ∀ θ₀ ∈ Icc (0 : ℝ) 2, ∀ r₀ ∈ Icc (0 : ℝ) 2,
      Integrable (fun ε => pathPayoff (linearEnv 2 (1 / 2 : ℝ) φ_reg) ar1RegMechStar
        (typePath φ_reg hT2 θ₀ ε) (typePath φ_reg hT2 r₀ ε)) (Measure.pi νAR1) := fun _ _ _ _ =>
    Integrable.of_finite
  have hmimic := dynamicIC_implies_mimicIC _ ar1RegMechStar _ hT2 0 2
    (ar1Transition_shockRecoverable εValReg 0 2) hint_pair ar1Reg_theorem3_ic_ir.1
  exact monotoneOn_dynamicEnvelopeIntegrand_of_indepIRF reg hmimic
    (ar1Transition_irf_indep εValReg 0 2) fun _ _ => Integrable.of_finite

theorem ar1Reg_theorem4_optimal :
    DynamicIC (linearEnv 2 (1 / 2 : ℝ) φ_reg) ar1RegMechStar (Measure.pi νAR1) hT2 0 2 ∧
    mechanismValue (linearEnv 2 (1 / 2 : ℝ) φ_reg) ar1RegMechStar (Measure.pi νAR1) hT2 0 = 0 ∧
    (∀ mech : DynamicMechanism 2 ℝ,
      (∀ t : Fin 2, ∀ θ : Fin 2 → ℝ, mech.alloc t θ ∈ Icc (0 : ℝ) 1) →
      ContEnvelopeReg (linearEnv 2 (1 / 2 : ℝ) φ_reg) mech ⟨0, hT2⟩ mech.transfer
        (Measure.pi νAR1) (fun _ => 0) 0 2 →
      DynamicIC (linearEnv 2 (1 / 2 : ℝ) φ_reg) mech (Measure.pi νAR1) hT2 0 2 →
      0 ≤ mechanismValue (linearEnv 2 (1 / 2 : ℝ) φ_reg) mech (Measure.pi νAR1) hT2 0 →
      OptimalMechIntegrability (linearEnv 2 (1 / 2 : ℝ) φ_reg) (fun _ _ _ => 0) mech
        (Measure.pi νAR1) hT2 f_reg 0 2 →
      expectedRevenue (linearEnv 2 (1 / 2 : ℝ) φ_reg) mech (Measure.pi νAR1) hT2 f_reg 0 2 ≤
        expectedRevenue (linearEnv 2 (1 / 2 : ℝ) φ_reg) ar1RegMechStar
          (Measure.pi νAR1) hT2 f_reg 0 2) := by
  have hf := f_reg_props
  have hintStar := ar1_optimalMechIntegrability εValReg ar1RegAllocStar ar1RegAllocStar_01
    ar1RegAllocStar_meas ar1RegMechStar.transfer (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 4 : ℝ)
    (by norm_num : (0 : ℝ) ≤ 2) hf.1 measurable_const
    (fun _ _ => ⟨by norm_num [f_reg], by norm_num [f_reg]⟩) (by norm_num)
    (fun e => by cases e <;> norm_num [εValReg])
  have hopt : ∀ θ₁ ∈ Icc (0 : ℝ) 2, ∀ ε : Fin 2 → Bool, ∀ t : Fin 2, ∀ x ∈ Icc (0 : ℝ) 1,
      dynamicVirtualValue φ_reg f_reg 0 hT2 θ₁ ε t * x + 0 ≤
        dynamicVirtualValue φ_reg f_reg 0 hT2 θ₁ ε t *
          ar1RegAllocStar t (typePath φ_reg hT2 θ₁ ε) + 0 := by
    intro θ₁ _ ε t x hx
    rw [ar1Reg_dynamicVirtualValue]
    rcases fin2_eq t with rfl | rfl
    · simp only [Fin.val_zero, ↓reduceIte, ar1RegAllocStar, φ_reg, ar1Transition_typePath_zero,
        add_zero]
      split_ifs with h <;> nlinarith [hx.1, hx.2]
    · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, ar1RegAllocStar, φ_reg,
        ar1Transition_typePath_zero, add_zero]
      split_ifs with h <;> nlinarith [hx.1, hx.2]
  have hmain := optimal_linear_dynamic_mechanism_canonical (ν := νAR1) (vP := fun _ _ _ => 0)
    (X_set := fun _ => Icc (0 : ℝ) 1) cAnchorReg (by norm_num : (0 : ℝ) ≤ 2) hT2
    (ar1Transition_markov εValReg) (by norm_num) (ar1Transition_shockRecoverable εValReg 0 2)
    hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 ar1RegAllocStar_causal ar1RegAllocStar_mono
    (ar1Transition_mono εValReg) (ar1Transition_partialDeriv_nonneg εValReg) rfl
    (ar1_canonicalMarkovReg εValReg ar1RegAllocStar ar1RegAllocStar_mono ar1RegAllocStar_01
      cAnchorReg 0 2)
    (ar1_contEnvelopeReg εValReg ar1RegAllocStar ar1RegAllocStar_01 _ (by norm_num))
    hintStar hopt
  refine ⟨hmain.1, hmain.2.1, fun mech hfeas reg hic hir hint => ?_⟩
  simpa only [expectedProfit_zero_eq_expectedRevenue, ar1RegMechStar, φ_reg] using
    hmain.2.2 mech hfeas reg hic hir hint

lemma ar1Reg_nontrivial_and_shock_dependent :
    ar1RegAllocStar 1 (typePath φ_reg hT2 1 (fun _ => true)) ≠
      ar1RegAllocStar 1 (typePath φ_reg hT2 1 (fun _ => false)) ∧
    0 < expectedRevenue (linearEnv 2 (1 / 2 : ℝ) φ_reg) ar1RegMechStar
      (Measure.pi νAR1) hT2 f_reg 0 2 := by
  refine ⟨?_, ?_⟩
  · have ht : ar1RegAllocStar 1 (typePath φ_reg hT2 1 (fun _ => true)) = 1 := by
      simp only [ar1RegAllocStar, φ_reg, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
        ar1Transition_typePath_zero, ar1Transition_typePath_one, εValReg]
      norm_num
    have hf_val : ar1RegAllocStar 1 (typePath φ_reg hT2 1 (fun _ => false)) = 0 := by
      simp only [ar1RegAllocStar, φ_reg, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
        ar1Transition_typePath_zero, ar1Transition_typePath_one, εValReg]
      norm_num
    rw [ht, hf_val]
    norm_num
  · have hf := f_reg_props
    have hintStar := ar1_optimalMechIntegrability εValReg ar1RegAllocStar ar1RegAllocStar_01
      ar1RegAllocStar_meas ar1RegMechStar.transfer (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 4 : ℝ)
      (by norm_num : (0 : ℝ) ≤ 2) hf.1 measurable_const
      (fun _ _ => ⟨by norm_num [f_reg], by norm_num [f_reg]⟩) (by norm_num)
      (fun e => by cases e <;> norm_num [εValReg])
    have hrep := revenue_eq_totalDynamicVirtualSurplus_of_dynamicIC (by norm_num : (0 : ℝ) ≤ 2)
      hf.1 hf.2.2.1 hf.2.2.2.1
      (ar1_contEnvelopeReg εValReg ar1RegAllocStar ar1RegAllocStar_01 _ (by norm_num))
      (ar1Transition_shockRecoverable εValReg 0 2)
      ar1Reg_theorem3_ic_ir.1
      hintStar.hsurp_int hintStar.hD_eps_int hintStar.hpay_int hintStar.hf_surp_int
    have hir0 := ar1Reg_theorem3_ic_ir.2
    dsimp only [ar1RegMechStar, φ_reg] at hrep hir0 ⊢
    rw [hrep, hir0, sub_zero]
    dsimp only [totalDynamicVirtualSurplus]
    have hg_nonneg : ∀ θ₁ : ℝ,
        0 ≤ f_reg θ₁ * expectedDynamicVirtualSurplus (linearEnv 2 (1 / 2 : ℝ) φ_reg)
          (fun _ _ _ => 0) f_reg 0 (Measure.pi νAR1) hT2 ar1RegAllocStar θ₁ := by
      intro θ₁
      refine mul_nonneg (by norm_num [f_reg]) ?_
      dsimp only [expectedDynamicVirtualSurplus]
      refine integral_nonneg fun ε => Finset.sum_nonneg fun t _ => ?_
      refine mul_nonneg (pow_nonneg (by dsimp only [linearEnv]; norm_num) _) ?_
      rw [periodDynamicVirtualSurplus_linearEnv, ar1Reg_dynamicVirtualValue]
      rcases fin2_eq t with rfl | rfl
      · simp only [Fin.val_zero, ↓reduceIte, ar1RegAllocStar, φ_reg, linearEnv,
          ar1Transition_typePath_zero, add_zero]
        split_ifs with h <;> nlinarith
      · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, ar1RegAllocStar, φ_reg, linearEnv,
          ar1Transition_typePath_zero, add_zero]
        split_ifs with h <;> nlinarith
    have hg_pos : ∀ θ₁ ∈ Ioc (3 / 2 : ℝ) 2,
        (1 / 4 : ℝ) ≤ f_reg θ₁ * expectedDynamicVirtualSurplus (linearEnv 2 (1 / 2 : ℝ) φ_reg)
          (fun _ _ _ => 0) f_reg 0 (Measure.pi νAR1) hT2 ar1RegAllocStar θ₁ := by
      intro θ₁ hθ₁
      have hterm0 : ∀ ε : Fin 2 → Bool,
          (2 * θ₁ - 2 : ℝ) * ar1RegAllocStar 0 (typePath φ_reg hT2 θ₁ ε) ≥ 2 * θ₁ - 2 := by
        intro ε
        simp only [ar1RegAllocStar, φ_reg, Fin.val_zero, ↓reduceIte, ar1Transition_typePath_zero]
        split_ifs with h
        · linarith
        · exfalso; apply h; linarith [hθ₁.1]
      have hterm1 : ∀ ε : Fin 2 → Bool,
          0 ≤ (typePath φ_reg hT2 θ₁ ε 1 + (1 / 2 : ℝ) * θ₁ - 1) *
            ar1RegAllocStar 1 (typePath φ_reg hT2 θ₁ ε) := by
        intro ε
        simp only [ar1RegAllocStar, φ_reg, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
          ar1Transition_typePath_zero]
        split_ifs with h <;> nlinarith
      have hexp_ge : (1 / 2 : ℝ) ≤
          expectedDynamicVirtualSurplus (linearEnv 2 (1 / 2 : ℝ) φ_reg)
            (fun _ _ _ => 0) f_reg 0 (Measure.pi νAR1) hT2 ar1RegAllocStar θ₁ := by
        dsimp only [expectedDynamicVirtualSurplus]
        have htt_ge : (2 * θ₁ - 2 : ℝ) ≤
            pathDynamicVirtualSurplus (linearEnv 2 (1 / 2 : ℝ) φ_reg) (fun _ _ _ => 0)
              f_reg 0 hT2 ar1RegAllocStar θ₁ (fin2BoolEquiv.symm (true, false)) := by
          dsimp only [pathDynamicVirtualSurplus]
          rw [Fin.sum_univ_two, periodDynamicVirtualSurplus_linearEnv,
            periodDynamicVirtualSurplus_linearEnv, ar1Reg_dynamicVirtualValue,
            ar1Reg_dynamicVirtualValue]
          dsimp only [linearEnv]
          simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one, add_zero, ↓reduceIte,
            Nat.one_ne_zero]
          linarith [hterm0 (fin2BoolEquiv.symm (true, false)),
            hterm1 (fin2BoolEquiv.symm (true, false))]
        have hff_ge : (2 * θ₁ - 2 : ℝ) ≤
            pathDynamicVirtualSurplus (linearEnv 2 (1 / 2 : ℝ) φ_reg) (fun _ _ _ => 0)
              f_reg 0 hT2 ar1RegAllocStar θ₁ (fin2BoolEquiv.symm (false, false)) := by
          dsimp only [pathDynamicVirtualSurplus]
          rw [Fin.sum_univ_two, periodDynamicVirtualSurplus_linearEnv,
            periodDynamicVirtualSurplus_linearEnv, ar1Reg_dynamicVirtualValue,
            ar1Reg_dynamicVirtualValue]
          dsimp only [linearEnv]
          simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one, add_zero, ↓reduceIte,
            Nat.one_ne_zero]
          linarith [hterm0 (fin2BoolEquiv.symm (false, false)),
            hterm1 (fin2BoolEquiv.symm (false, false))]
        have h_pos_tt : (2 * θ₁ - 2 : ℝ) ≤ pathDynamicVirtualSurplus (linearEnv 2 (1 / 2 : ℝ) φ_reg)
            (fun _ _ _ => 0) f_reg 0 hT2 ar1RegAllocStar θ₁ (fin2BoolEquiv.symm (true, true)) := by
          dsimp only [pathDynamicVirtualSurplus]
          rw [Fin.sum_univ_two, periodDynamicVirtualSurplus_linearEnv,
            periodDynamicVirtualSurplus_linearEnv, ar1Reg_dynamicVirtualValue,
            ar1Reg_dynamicVirtualValue]
          dsimp only [linearEnv]
          simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one, add_zero, ↓reduceIte,
            Nat.one_ne_zero]
          linarith [hterm0 (fin2BoolEquiv.symm (true, true)),
            hterm1 (fin2BoolEquiv.symm (true, true))]
        have h_pos_ft : (2 * θ₁ - 2 : ℝ) ≤ pathDynamicVirtualSurplus (linearEnv 2 (1 / 2 : ℝ) φ_reg)
            (fun _ _ _ => 0) f_reg 0 hT2 ar1RegAllocStar θ₁ (fin2BoolEquiv.symm (false, true)) := by
          dsimp only [pathDynamicVirtualSurplus]
          rw [Fin.sum_univ_two, periodDynamicVirtualSurplus_linearEnv,
            periodDynamicVirtualSurplus_linearEnv, ar1Reg_dynamicVirtualValue,
            ar1Reg_dynamicVirtualValue]
          dsimp only [linearEnv]
          simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one, add_zero, ↓reduceIte,
            Nat.one_ne_zero]
          linarith [hterm0 (fin2BoolEquiv.symm (false, true)),
            hterm1 (fin2BoolEquiv.symm (false, true))]
        rw [ar1_integral_eval]
        linarith [hθ₁.1]
      dsimp only [f_reg]
      nlinarith
    let g := fun θ₁ => f_reg θ₁ * expectedDynamicVirtualSurplus (linearEnv 2 (1 / 2 : ℝ) φ_reg)
      (fun _ _ _ => 0) f_reg 0 (Measure.pi νAR1) hT2 ar1RegAllocStar θ₁
    have hint_g : IntervalIntegrable g volume 0 2 := hintStar.hf_vs_int
    have hint_g032 : IntervalIntegrable g volume 0 (3 / 2) := hint_g.mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Icc_subset_Icc_right (by norm_num))
    have hint_g322 : IntervalIntegrable g volume (3 / 2) 2 := hint_g.mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2), uIcc_of_le (by norm_num : (3 / 2 : ℝ) ≤ 2)]
      exact Icc_subset_Icc_left (by norm_num))
    have hsplit : (∫ θ₁ in (0 : ℝ)..2, g θ₁) =
        (∫ θ₁ in (0 : ℝ)..(3 / 2), g θ₁) + ∫ θ₁ in (3 / 2)..2, g θ₁ :=
      (intervalIntegral.integral_add_adjacent_intervals hint_g032 hint_g322).symm
    have h032 : 0 ≤ ∫ θ₁ in (0 : ℝ)..(3 / 2), g θ₁ :=
      intervalIntegral.integral_nonneg (by norm_num) fun θ₁ _ => hg_nonneg θ₁
    have h322 : (1 / 8 : ℝ) ≤ ∫ θ₁ in (3 / 2)..2, g θ₁ := by
      have hc32 : ∫ (_ : ℝ) in (3 / 2 : ℝ)..2, (1 / 4 : ℝ) = 1 / 8 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
      rw [← hc32]
      refine intervalIntegral.integral_mono_ae_restrict (by norm_num) intervalIntegrable_const hint_g322 ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [show ∀ᵐ θ₁ : ℝ, θ₁ ≠ 3 / 2 by simp [ae_iff, measure_singleton]] with θ₁ hne hθ₁
      exact hg_pos θ₁ ⟨lt_of_le_of_ne hθ₁.1 hne.symm, hθ₁.2⟩
    have h_goal : 0 < ∫ θ₁ in (0 : ℝ)..2, g θ₁ := by linarith
    exact h_goal

end RegularAR1Witness

/-!
#### Witness 2: Irregular Dynamic Ironing Two-Period AR(1) Mechanism (`θ₀ ∈ [0, 7/2]`)
-/
section IrregularAR1Witness

noncomputable def f_irr : ℝ → ℝ := fun θ => if θ ≤ 1 then 1 / 2 else if θ ≤ 2 then 1 / 8 else 1 / 4

noncomputable def εValIrr : Bool → ℝ := fun e => if e then 3 / 8 else -(3 / 8)

noncomputable def φ_irr : Fin 2 → (Fin 2 → ℝ) → Bool → ℝ := ar1Transition εValIrr

noncomputable def cAnchorIrr : Fin 2 → ℝ := fun t => if t.val = 0 then 0 else -1

noncomputable def M_irr : ℝ≥0 := ⟨4, by norm_num⟩

noncomputable def ar1IrregAllocStar : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  fun t θ =>
    if t.val = 0 then (if 2 ≤ θ 0 then 1 else 0)
    else (if 2 ≤ θ 0 ∧ 0 ≤ θ 1 + (1 / 2 : ℝ) * θ 0 - 7 / 4 then 1 else 0)

noncomputable def ar1IrregMechStar : DynamicMechanism 2 ℝ :=
  ⟨ar1IrregAllocStar, canonicalTransfer (1 / 2 : ℝ) φ_irr νAR1 ar1IrregAllocStar cAnchorIrr 0⟩

lemma f_irr_measurable : Measurable f_irr :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const)

lemma f_irr_bounds (θ : ℝ) : (1 / 8 : ℝ) ≤ f_irr θ ∧ f_irr θ ≤ (1 / 2 : ℝ) := by
  dsimp only [f_irr]; split_ifs <;> norm_num

lemma f_irr_intervalIntegrable : IntervalIntegrable f_irr volume 0 (7 / 2) :=
  intervalIntegrable_of_aestronglyMeasurable_bounded (by norm_num)
    f_irr_measurable.aestronglyMeasurable (C := 1 / 2) fun θ _ => by
      have hb := f_irr_bounds θ
      rw [abs_le]; constructor <;> linarith

lemma initCDF_f_irr_0_1 {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    initCDF f_irr 0 θ = θ / 2 := by
  dsimp only [initCDF]
  have hae : ∀ᵐ s : ℝ, s ∈ uIoc 0 θ → f_irr s = 1 / 2 := by
    refine Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le hθ.1] at hs
    have hs1 : s ≤ 1 := hs.2.trans hθ.2
    simp [f_irr, hs1]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma initCDF_f_irr_1_2 {θ : ℝ} (hθ : θ ∈ Icc (1 : ℝ) 2) :
    initCDF f_irr 0 θ = (θ + 3) / 8 := by
  dsimp only [initCDF]
  have hint_0_1 : IntervalIntegrable f_irr volume 0 1 :=
    f_irr_intervalIntegrable.mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 7 / 2), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_right (by norm_num))
  have hint_1_θ : IntervalIntegrable f_irr volume 1 θ :=
    f_irr_intervalIntegrable.mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 7 / 2), uIcc_of_le hθ.1]
      exact Icc_subset_Icc (by norm_num) (by linarith [hθ.2]))
  have hsplit : (∫ s in (0 : ℝ)..θ, f_irr s) =
      (∫ s in (0 : ℝ)..1, f_irr s) + ∫ s in (1 : ℝ)..θ, f_irr s :=
    (intervalIntegral.integral_add_adjacent_intervals hint_0_1 hint_1_θ).symm
  have h01 : (∫ s in (0 : ℝ)..1, f_irr s) = 1 / 2 := by
    simpa [initCDF] using initCDF_f_irr_0_1 (right_mem_Icc.mpr zero_le_one)
  have h1θ : (∫ s in (1 : ℝ)..θ, f_irr s) = (θ - 1) / 8 := by
    have hae : ∀ᵐ s : ℝ, s ∈ uIoc 1 θ → f_irr s = 1 / 8 := by
      refine Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le hθ.1] at hs
      have hns1 : ¬ s ≤ 1 := not_le_of_gt hs.1
      have hs2 : s ≤ 2 := hs.2.trans hθ.2
      simp [f_irr, hns1, hs2]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hsplit, h01, h1θ]
  ring

lemma initCDF_f_irr_2_7_2 {θ : ℝ} (hθ : θ ∈ Icc (2 : ℝ) (7 / 2)) :
    initCDF f_irr 0 θ = (2 * θ + 1) / 8 := by
  dsimp only [initCDF]
  have hint_0_2 : IntervalIntegrable f_irr volume 0 2 :=
    f_irr_intervalIntegrable.mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 7 / 2), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      exact Icc_subset_Icc_right (by norm_num))
  have hint_2_θ : IntervalIntegrable f_irr volume 2 θ :=
    f_irr_intervalIntegrable.mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 7 / 2), uIcc_of_le hθ.1]
      exact Icc_subset_Icc (by norm_num) hθ.2)
  have hsplit : (∫ s in (0 : ℝ)..θ, f_irr s) =
      (∫ s in (0 : ℝ)..2, f_irr s) + ∫ s in (2 : ℝ)..θ, f_irr s :=
    (intervalIntegral.integral_add_adjacent_intervals hint_0_2 hint_2_θ).symm
  have h02 : (∫ s in (0 : ℝ)..2, f_irr s) = 5 / 8 := by
    have := initCDF_f_irr_1_2 (right_mem_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2))
    dsimp only [initCDF] at this
    linarith
  have h2θ : (∫ s in (2 : ℝ)..θ, f_irr s) = (θ - 2) / 4 := by
    have hae : ∀ᵐ s : ℝ, s ∈ uIoc 2 θ → f_irr s = 1 / 4 := by
      refine Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le hθ.1] at hs
      have hns1 : ¬ s ≤ 1 := not_le_of_gt (by linarith [hs.1])
      have hns2 : ¬ s ≤ 2 := not_le_of_gt hs.1
      simp [f_irr, hns1, hns2]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hsplit, h02, h2θ]
  ring

lemma f_irr_props :
    IntervalIntegrable f_irr volume 0 (7 / 2) ∧
    (∀ θ ∈ Ioo (0 : ℝ) (7 / 2), 0 < f_irr θ) ∧
    (∫ s in (0 : ℝ)..(7 / 2), f_irr s = 1) ∧
    (∀ᵐ θ₁, θ₁ ∈ Ioc (0 : ℝ) (7 / 2) → f_irr θ₁ ≠ 0) := by
  refine ⟨f_irr_intervalIntegrable, fun θ _ => by linarith [(f_irr_bounds θ).1], ?_, ?_⟩
  · have h := initCDF_f_irr_2_7_2 (right_mem_Icc.mpr (by norm_num : (2 : ℝ) ≤ 7 / 2))
    dsimp only [initCDF] at h
    linarith
  · exact Eventually.of_forall fun θ _ => by linarith [(f_irr_bounds θ).1]

lemma myersonVirtualValue_f_irr_0_1 {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    myersonVirtualValue f_irr 0 θ = 2 * θ - 2 := by
  dsimp only [myersonVirtualValue, invHazardRate, initSurvival]
  rw [initCDF_f_irr_0_1 hθ]
  have hf : f_irr θ = 1 / 2 := by simp [f_irr, hθ.2]
  rw [hf]; ring

lemma myersonVirtualValue_f_irr_1_2 {θ : ℝ} (hθ : θ ∈ Ioc (1 : ℝ) 2) :
    myersonVirtualValue f_irr 0 θ = 2 * θ - 5 := by
  dsimp only [myersonVirtualValue, invHazardRate, initSurvival]
  rw [initCDF_f_irr_1_2 ⟨hθ.1.le, hθ.2⟩]
  have hf : f_irr θ = 1 / 8 := by simp [f_irr, not_le_of_gt hθ.1, hθ.2]
  rw [hf]; ring

lemma myersonVirtualValue_f_irr_2_7_2 {θ : ℝ} (hθ : θ ∈ Ioc (2 : ℝ) (7 / 2)) :
    myersonVirtualValue f_irr 0 θ = 2 * θ - 7 / 2 := by
  dsimp only [myersonVirtualValue, invHazardRate, initSurvival]
  rw [initCDF_f_irr_2_7_2 ⟨hθ.1.le, hθ.2⟩]
  have hf : f_irr θ = 1 / 4 := by
    simp [f_irr, not_le_of_gt (by linarith [hθ.1] : 1 < θ), not_le_of_gt hθ.1]
  rw [hf]; ring

lemma myersonVirtualValue_f_irr_bound :
    ∀ θ₁ ∈ Icc (0 : ℝ) (7 / 2), |myersonVirtualValue f_irr 0 θ₁| ≤ (M_irr : ℝ) := by
  intro θ₁ hθ₁
  change |myersonVirtualValue f_irr 0 θ₁| ≤ 4
  rcases le_or_gt θ₁ 1 with h1 | h1
  · rw [myersonVirtualValue_f_irr_0_1 ⟨hθ₁.1, h1⟩, abs_le]
    constructor <;> linarith [hθ₁.1]
  · rcases le_or_gt θ₁ 2 with h2 | h2
    · rw [myersonVirtualValue_f_irr_1_2 ⟨h1, h2⟩, abs_le]
      constructor <;> linarith
    · rw [myersonVirtualValue_f_irr_2_7_2 ⟨h2, hθ₁.2⟩, abs_le]
      constructor <;> linarith [hθ₁.2]

lemma myersonVirtualValue_f_irr_not_monotone :
    (1 : ℝ) ≤ 3 / 2 ∧
      myersonVirtualValue f_irr 0 (3 / 2) < myersonVirtualValue f_irr 0 1 := by
  refine ⟨by norm_num, ?_⟩
  rw [myersonVirtualValue_f_irr_1_2 ⟨by norm_num, by norm_num⟩,
    myersonVirtualValue_f_irr_0_1 ⟨by norm_num, by norm_num⟩]
  norm_num

noncomputable def Q_irr (q : ℝ) : ℝ :=
  if q ≤ 1 / 2 then 2 * q else if q ≤ 5 / 8 then 8 * q - 3 else 4 * q - 1 / 2

lemma initQuantile_f_irr_eq {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    initQuantile f_irr 0 (7 / 2) q = Q_irr q := by
  have hf := f_irr_props
  have hQ_mem : Q_irr q ∈ Icc (0 : ℝ) (7 / 2) := by
    dsimp only [Q_irr]
    split_ifs with h1 h2 <;> constructor <;> linarith [hq.1, hq.2]
  have hF_Q : initCDF f_irr 0 (Q_irr q) = q := by
    dsimp only [Q_irr]
    split_ifs with h1 h2
    · rw [initCDF_f_irr_0_1 ⟨by linarith [hq.1], by linarith⟩]; ring
    · rw [initCDF_f_irr_1_2 ⟨by linarith, by linarith⟩]; ring
    · rw [initCDF_f_irr_2_7_2 ⟨by linarith, by linarith [hq.2]⟩]; ring
  calc
    initQuantile f_irr 0 (7 / 2) q = initQuantile f_irr 0 (7 / 2) (initCDF f_irr 0 (Q_irr q)) := by
      rw [hF_Q]
    _ = Q_irr q := initQuantile_initCDF (by norm_num) hf.1 hf.2.1 hf.2.2.1 hQ_mem

noncomputable def H_irr (q : ℝ) : ℝ :=
  if q ≤ 1 / 2 then 2 * q ^ 2 - 2 * q
  else if q ≤ 5 / 8 then 8 * q ^ 2 - 11 * q + 3
  else -3 / 4 + 4 * (q - 5 / 8) ^ 2 + (1 / 2) * (q - 5 / 8)

lemma cumWeighted_f_irr_eq {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    cumWeighted f_irr (myersonVirtualValue f_irr 0) 0 (7 / 2) q = H_irr q := by
  have hf := f_irr_props
  have hfh_int := intervalIntegrable_mul_myersonVirtualValue (by norm_num : (0 : ℝ) ≤ 7 / 2)
    hf.1 hf.2.2.2
  dsimp only [cumWeighted]
  rw [initQuantile_f_irr_eq hq]
  have h_0_1 : ∀ θ ∈ Icc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..θ, f_irr s * myersonVirtualValue f_irr 0 s) = θ ^ 2 / 2 - θ := by
    intro θ hθ
    have hae : ∀ᵐ s : ℝ, s ∈ uIoc 0 θ →
        f_irr s * myersonVirtualValue f_irr 0 s = s - 1 := by
      refine Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le hθ.1] at hs
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hθ.2⟩
      rw [myersonVirtualValue_f_irr_0_1 hs_icc]
      have hfs : f_irr s = 1 / 2 := by simp [f_irr, hs_icc.2]
      rw [hfs]; ring
    rw [intervalIntegral.integral_congr_ae hae, show (fun s : ℝ => s - 1) = fun s => 1 * s + (-1) by
      ext s; ring, integral_affine]
    ring
  have h_1_2 : ∀ θ ∈ Icc (1 : ℝ) 2,
      (∫ s in (0 : ℝ)..θ, f_irr s * myersonVirtualValue f_irr 0 s) = θ ^ 2 / 8 - (5 / 8) * θ := by
    intro θ hθ
    have h01_int : IntervalIntegrable (fun θ₁ => f_irr θ₁ * myersonVirtualValue f_irr 0 θ₁)
        volume 0 1 := hfh_int.mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 7 / 2), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc_right (by norm_num))
    have h1θ_int : IntervalIntegrable (fun θ₁ => f_irr θ₁ * myersonVirtualValue f_irr 0 θ₁)
        volume 1 θ := hfh_int.mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 7 / 2), uIcc_of_le hθ.1]
      exact Icc_subset_Icc (by norm_num) (by linarith [hθ.2]))
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals h01_int h1θ_int).symm
    have h01 := h_0_1 1 (right_mem_Icc.mpr zero_le_one)
    have h1θ : (∫ s in (1 : ℝ)..θ, f_irr s * myersonVirtualValue f_irr 0 s) =
        θ ^ 2 / 8 - (5 / 8) * θ + 1 / 2 := by
      have hae : ∀ᵐ s : ℝ, s ∈ uIoc 1 θ →
          f_irr s * myersonVirtualValue f_irr 0 s = (1 / 4 : ℝ) * s + -(5 / 8 : ℝ) := by
        refine Eventually.of_forall fun s hs => ?_
        rw [uIoc_of_le hθ.1] at hs
        have hs_ioc : s ∈ Ioc (1 : ℝ) 2 := ⟨hs.1, hs.2.trans hθ.2⟩
        rw [myersonVirtualValue_f_irr_1_2 hs_ioc]
        have hfs : f_irr s = 1 / 8 := by simp [f_irr, not_le_of_gt hs_ioc.1, hs_ioc.2]
        rw [hfs]; ring
      rw [intervalIntegral.integral_congr_ae hae, integral_affine]
      ring
    rw [hsplit, h01, h1θ]
    ring
  have h_2_7_2 : ∀ θ ∈ Icc (2 : ℝ) (7 / 2),
      (∫ s in (0 : ℝ)..θ, f_irr s * myersonVirtualValue f_irr 0 s) = θ ^ 2 / 4 - (7 / 8) * θ := by
    intro θ hθ
    have h02_int : IntervalIntegrable (fun θ₁ => f_irr θ₁ * myersonVirtualValue f_irr 0 θ₁)
        volume 0 2 := hfh_int.mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 7 / 2), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      exact Icc_subset_Icc_right (by norm_num))
    have h2θ_int : IntervalIntegrable (fun θ₁ => f_irr θ₁ * myersonVirtualValue f_irr 0 θ₁)
        volume 2 θ := hfh_int.mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 7 / 2), uIcc_of_le hθ.1]
      exact Icc_subset_Icc (by norm_num) hθ.2)
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals h02_int h2θ_int).symm
    have h02 := h_1_2 2 (right_mem_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2))
    have h2θ : (∫ s in (2 : ℝ)..θ, f_irr s * myersonVirtualValue f_irr 0 s) =
        θ ^ 2 / 4 - (7 / 8) * θ + 3 / 4 := by
      have hae : ∀ᵐ s : ℝ, s ∈ uIoc 2 θ →
          f_irr s * myersonVirtualValue f_irr 0 s = (1 / 2 : ℝ) * s + -(7 / 8 : ℝ) := by
        refine Eventually.of_forall fun s hs => ?_
        rw [uIoc_of_le hθ.1] at hs
        have hs_ioc : s ∈ Ioc (2 : ℝ) (7 / 2) := ⟨hs.1, hs.2.trans hθ.2⟩
        rw [myersonVirtualValue_f_irr_2_7_2 hs_ioc]
        have hfs : f_irr s = 1 / 4 := by
          simp [f_irr, not_le_of_gt (by linarith [hs_ioc.1] : 1 < s), not_le_of_gt hs_ioc.1]
        rw [hfs]; ring
      rw [intervalIntegral.integral_congr_ae hae, integral_affine]
      ring
    rw [hsplit, h02, h2θ]
    ring
  dsimp only [Q_irr, H_irr]
  split_ifs with h1 h2
  · rw [h_0_1 (2 * q) ⟨by linarith [hq.1], by linarith⟩]; ring
  · rw [h_1_2 (8 * q - 3) ⟨by linarith, by linarith⟩]; ring
  · rw [h_2_7_2 (4 * q - 1 / 2) ⟨by linarith, by linarith [hq.2]⟩]; ring

noncomputable def G_cand (q : ℝ) : ℝ :=
  if q ≤ 1 / 4 then 2 * q ^ 2 - 2 * q
  else if q ≤ 5 / 8 then -q - 1 / 8
  else -3 / 4 + 4 * (q - 5 / 8) ^ 2 + (1 / 2) * (q - 5 / 8)

lemma G_cand_eq_convex_decomp (q : ℝ) :
    G_cand q = 2 * (max 0 (1 / 4 - q)) ^ 2 +
      (4 * (max 0 (q - 5 / 8)) ^ 2 + (3 / 2) * max 0 (q - 5 / 8)) - q - 1 / 8 := by
  dsimp only [G_cand]
  split_ifs with h1 h2
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

lemma convexOn_sq_nonneg_max (c : ℝ) {g : ℝ → ℝ} (hg_conv : ConvexOn ℝ univ g)
    (hg_nn : ∀ u, 0 ≤ g u) (hc : 0 ≤ c) :
    ConvexOn ℝ univ (fun u => c * (g u) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h1 : g (a * x + b * y) ≤ a * g x + b * g y := by
    simpa [smul_eq_mul] using hg_conv.2 (mem_univ x) (mem_univ y) ha hb hab
  have h0 : 0 ≤ g (a * x + b * y) := hg_nn _
  have hsq : (g (a * x + b * y)) ^ 2 ≤ (a * g x + b * g y) ^ 2 := by
    nlinarith
  have hquad : (a * g x + b * g y) ^ 2 ≤ a * (g x) ^ 2 + b * (g y) ^ 2 := by
    have hdiff : a * (g x) ^ 2 + b * (g y) ^ 2 - (a * g x + b * g y) ^ 2 =
        a * b * (g x - g y) ^ 2 := by
      calc
        a * (g x) ^ 2 + b * (g y) ^ 2 - (a * g x + b * g y) ^ 2
            = (a + b) * (a * (g x) ^ 2 + b * (g y) ^ 2) - (a * g x + b * g y) ^ 2 := by
              rw [hab, one_mul]
        _ = a * b * (g x - g y) ^ 2 := by ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (g x - g y)]
  nlinarith

lemma convexOn_G_cand : ConvexOn ℝ (Icc 0 1) G_cand := by
  have heq : G_cand = fun q => 2 * (max 0 (1 / 4 - q)) ^ 2 +
      (4 * (max 0 (q - 5 / 8)) ^ 2 + (3 / 2) * max 0 (q - 5 / 8)) + (-1 * q + (-1 / 8)) := by
    ext q; rw [G_cand_eq_convex_decomp]; ring
  rw [heq]
  have hmax1 : ConvexOn ℝ univ (fun q : ℝ => max 0 (1 / 4 - q)) :=
    (convexOn_const 0 convex_univ).sup
      ⟨convex_univ, fun x _ y _ a b _ _ hab => by
        simp only [smul_eq_mul]
        exact le_of_eq (calc (1 / 4 : ℝ) - (a * x + b * y)
            = (a + b) * (1 / 4) - (a * x + b * y) := by rw [hab, one_mul]
          _ = a * (1 / 4 - x) + b * (1 / 4 - y) := by ring)⟩
  have hmax2 : ConvexOn ℝ univ (fun q : ℝ => max 0 (q - 5 / 8)) :=
    (convexOn_const 0 convex_univ).sup
      ⟨convex_univ, fun x _ y _ a b _ _ hab => by
        simp only [smul_eq_mul]
        exact le_of_eq (calc (a * x + b * y) - (5 / 8 : ℝ)
            = (a * x + b * y) - (a + b) * (5 / 8) := by rw [hab, one_mul]
          _ = a * (x - 5 / 8) + b * (y - 5 / 8) := by ring)⟩
  have h1 := convexOn_sq_nonneg_max 2 hmax1 (fun _ => le_max_left _ _) (by norm_num)
  have h2 := (convexOn_sq_nonneg_max 4 hmax2 (fun _ => le_max_left _ _) (by norm_num)).add
    (hmax2.smul (by norm_num : (0 : ℝ) ≤ 3 / 2))
  have h3 : ConvexOn ℝ univ (fun q : ℝ => (-1 : ℝ) * q + (-1 / 8)) :=
    ⟨convex_univ, fun x _ y _ a b _ _ hab => by
      simp only [smul_eq_mul]
      exact le_of_eq (calc (-1 : ℝ) * (a * x + b * y) + (-1 / 8)
          = (-1) * (a * x + b * y) + (a + b) * (-1 / 8) := by rw [hab, one_mul]
        _ = a * (-1 * x + (-1 / 8)) + b * (-1 * y + (-1 / 8)) := by ring)⟩
  exact ((h1.add h2).add h3).subset (subset_univ _) (convex_Icc 0 1)

lemma G_cand_le_H_irr (q : ℝ) : G_cand q ≤ H_irr q := by
  dsimp only [G_cand, H_irr]
  split_ifs with h1 h2 h3 h4 h5 <;> nlinarith [sq_nonneg (q - 1 / 4), sq_nonneg (q - 5 / 8)]

lemma convexMinorant01_H_irr_eq {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    convexMinorant01 (cumWeighted f_irr (myersonVirtualValue f_irr 0) 0 (7 / 2)) q = G_cand q := by
  have hf := f_irr_props
  have hfh_int := intervalIntegrable_mul_myersonVirtualValue (by norm_num : (0 : ℝ) ≤ 7 / 2)
    hf.1 hf.2.2.2
  have hLip := lipschitzOnWith_cumWeighted (by norm_num : (0 : ℝ) < 7 / 2)
    hf.1 hf.2.1 hf.2.2.1 hfh_int myersonVirtualValue_f_irr_bound
  have hG_mem : G_cand ∈ MinorantFamily (cumWeighted f_irr (myersonVirtualValue f_irr 0) 0 (7 / 2)) := by
    refine ⟨convexOn_G_cand, fun u hu => ?_⟩
    rw [cumWeighted_f_irr_eq hu]
    exact G_cand_le_H_irr u
  refine le_antisymm ?_ (le_convexMinorant01 hG_mem hq)
  refine csSup_le ((minorantFamily_nonempty hLip).image _) ?_
  rintro _ ⟨g, hg, rfl⟩
  rcases le_or_gt q (1 / 4) with h1 | h1
  · have hgu : g q ≤ cumWeighted f_irr (myersonVirtualValue f_irr 0) 0 (7 / 2) q := hg.2 q hq
    rw [cumWeighted_f_irr_eq hq] at hgu
    have hH : H_irr q = G_cand q := by
      dsimp only [H_irr, G_cand]
      split_ifs <;> first | rfl | linarith
    linarith
  · rcases le_or_gt q (5 / 8) with h2 | h2
    · have h14_mem : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
      have h58_mem : (5 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
      let α : ℝ := (5 / 8 - q) / (3 / 8)
      let β : ℝ := (q - 1 / 4) / (3 / 8)
      have hα : 0 ≤ α := div_nonneg (by linarith) (by norm_num)
      have hβ : 0 ≤ β := div_nonneg (by linarith) (by norm_num)
      have hαβ : α + β = 1 := by dsimp only [α, β]; ring
      have hq_combo : α • (1 / 4 : ℝ) + β • (5 / 8 : ℝ) = q := by
        simp only [smul_eq_mul, α, β]; ring
      have hconv := hg.1.2 h14_mem h58_mem hα hβ hαβ
      rw [hq_combo, smul_eq_mul, smul_eq_mul] at hconv
      have hg14 : g (1 / 4) ≤ -(3 / 8 : ℝ) := by
        have := hg.2 (1 / 4) h14_mem
        rw [cumWeighted_f_irr_eq h14_mem] at this
        norm_num [H_irr] at this
        linarith
      have hg58 : g (5 / 8) ≤ -(3 / 4 : ℝ) := by
        have := hg.2 (5 / 8) h58_mem
        rw [cumWeighted_f_irr_eq h58_mem] at this
        norm_num [H_irr] at this
        linarith
      have hG_val : G_cand q = α * -(3 / 8 : ℝ) + β * -(3 / 4 : ℝ) := by
        dsimp only [G_cand, α, β]
        simp only [not_le_of_gt h1, ↓reduceIte, h2]
        ring
      have hle1 : α * g (1 / 4) ≤ α * -(3 / 8 : ℝ) := mul_le_mul_of_nonneg_left hg14 hα
      have hle2 : β * g (5 / 8) ≤ β * -(3 / 4 : ℝ) := mul_le_mul_of_nonneg_left hg58 hβ
      linarith
    · have hgu : g q ≤ cumWeighted f_irr (myersonVirtualValue f_irr 0) 0 (7 / 2) q := hg.2 q hq
      rw [cumWeighted_f_irr_eq hq] at hgu
      have hH : H_irr q = G_cand q := by
        dsimp only [H_irr, G_cand]
        split_ifs <;> first | rfl | linarith
      linarith

lemma derivWithin_Ioi_eq_of_Ico {f g : ℝ → ℝ} {q r c : ℝ} (hqr : q < r)
    (heq : ∀ u ∈ Ico q r, f u = g u) (hg : HasDerivAt g c q) :
    derivWithin f (Ioi q) q = c := by
  have h_ev : f =ᶠ[𝓝[Ioi q] q] g := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hqr] with u hu hui
    exact heq u ⟨le_of_lt hui, hu⟩
  have h_eq0 : f q = g q := heq q (left_mem_Ico.mpr hqr)
  exact ((hg.hasDerivWithinAt).congr_of_eventuallyEq h_ev h_eq0).derivWithin
    (uniqueDiffWithinAt_Ioi q)

lemma ironedVirtualValue0_irr_eq (θ₁ : ℝ) (hθ₁ : θ₁ ∈ Icc (0 : ℝ) (7 / 2)) :
    (θ₁ = 0 → ironedVirtualValue0 f_irr 0 (7 / 2) M_irr θ₁ = -4) ∧
    (0 < θ₁ → θ₁ < 2 → ironedVirtualValue0 f_irr 0 (7 / 2) M_irr θ₁ ≤ -1) ∧
    (2 ≤ θ₁ → θ₁ < 7 / 2 → ironedVirtualValue0 f_irr 0 (7 / 2) M_irr θ₁ = 2 * θ₁ - 7 / 2) ∧
    (θ₁ = 7 / 2 → ironedVirtualValue0 f_irr 0 (7 / 2) M_irr θ₁ = 4) := by
  dsimp only [ironedVirtualValue0, ironedFn, ironedDeriv01, M_irr]
  refine ⟨fun h0 => ?_, fun hgt0 hlt2 => ?_, fun hge2 hlt72 => ?_, fun h72 => ?_⟩
  · subst h0
    simp only [initCDF_self, le_rfl, ↓reduceIte]
    rfl
  · rcases lt_or_ge θ₁ (1 / 2) with h12 | h12
    · have hF_val : initCDF f_irr 0 θ₁ = θ₁ / 2 :=
        initCDF_f_irr_0_1 ⟨hgt0.le, by linarith⟩
      have hF_oo : initCDF f_irr 0 θ₁ ∈ Ioo (0 : ℝ) (1 / 4) := by
        rw [hF_val]; constructor <;> linarith
      rw [hF_val]
      have hn0 : ¬ (θ₁ / 2 ≤ 0) := not_le_of_gt (by linarith)
      have hn1 : ¬ (1 ≤ θ₁ / 2) := not_le_of_gt (by linarith)
      simp only [hn0, hn1, ↓reduceIte]
      have hd := derivWithin_Ioi_eq_of_Ico
        (f := convexMinorant01 (cumWeighted f_irr (myersonVirtualValue f_irr 0) 0 (7 / 2)))
        (q := θ₁ / 2) (r := 1 / 4)
        (g := fun u => 2 * u ^ 2 - 2 * u) (c := 4 * (θ₁ / 2) - 2) (by linarith)
        (fun u hu => by
          have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hF_oo.1, hu.1], by linarith [hu.2]⟩
          rw [convexMinorant01_H_irr_eq hu01]
          dsimp only [G_cand]
          split_ifs <;> first | rfl | (simp only [not_le] at *; linarith [hu.1, hu.2]))
        (by
          have h_id := hasDerivAt_id (θ₁ / 2)
          convert ((h_id.mul h_id).const_mul (2 : ℝ)).sub (h_id.const_mul (2 : ℝ)) using 1
          · ext u; dsimp; ring
          · dsimp; ring)
      rw [hd]
      linarith
    · have hF_ge : 1 / 4 ≤ initCDF f_irr 0 θ₁ := by
        rcases le_or_gt θ₁ 1 with h1 | h1
        · rw [initCDF_f_irr_0_1 ⟨hgt0.le, h1⟩]; linarith
        · rw [initCDF_f_irr_1_2 ⟨h1.le, hlt2.le⟩]; linarith
      have hF_lt : initCDF f_irr 0 θ₁ < 5 / 8 := by
        rcases le_or_gt θ₁ 1 with h1 | h1
        · rw [initCDF_f_irr_0_1 ⟨hgt0.le, h1⟩]; linarith
        · rw [initCDF_f_irr_1_2 ⟨h1.le, hlt2.le⟩]; linarith
      have hn0 : ¬ (initCDF f_irr 0 θ₁ ≤ 0) := not_le_of_gt (by linarith)
      have hn1 : ¬ (1 ≤ initCDF f_irr 0 θ₁) := not_le_of_gt (by linarith)
      simp only [hn0, hn1, ↓reduceIte]
      have hd := derivWithin_Ioi_eq_of_Ico
        (f := convexMinorant01 (cumWeighted f_irr (myersonVirtualValue f_irr 0) 0 (7 / 2)))
        (q := initCDF f_irr 0 θ₁) (r := 5 / 8)
        (g := fun u => -u - 1 / 8) (c := -1) hF_lt
        (fun u hu => by
          have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hF_ge, hu.1], by linarith [hu.2]⟩
          rw [convexMinorant01_H_irr_eq hu01]
          rcases eq_or_lt_of_le (show 1 / 4 ≤ u by linarith [hF_ge, hu.1]) with rfl | hgt14
          · norm_num [G_cand]
          · dsimp only [G_cand]
            split_ifs <;> first | rfl | (simp only [not_le] at *; linarith [hu.1, hu.2]))
        (by
          have h_id := hasDerivAt_id (initCDF f_irr 0 θ₁)
          simpa using (h_id.neg).sub_const (1 / 8 : ℝ))
      rw [hd]
  · have hF_val : initCDF f_irr 0 θ₁ = (2 * θ₁ + 1) / 8 :=
      initCDF_f_irr_2_7_2 ⟨hge2, hlt72.le⟩
    rw [hF_val]
    have hn0 : ¬ ((2 * θ₁ + 1) / 8 ≤ 0) := not_le_of_gt (by linarith)
    have hn1 : ¬ (1 ≤ (2 * θ₁ + 1) / 8) := not_le_of_gt (by linarith)
    simp only [hn0, hn1, ↓reduceIte]
    have hd := derivWithin_Ioi_eq_of_Ico
      (f := convexMinorant01 (cumWeighted f_irr (myersonVirtualValue f_irr 0) 0 (7 / 2)))
      (q := (2 * θ₁ + 1) / 8) (r := 1)
      (g := fun u => -3 / 4 + 4 * (u - 5 / 8) ^ 2 + (1 / 2) * (u - 5 / 8))
      (c := 8 * ((2 * θ₁ + 1) / 8) - 9 / 2) (by linarith)
      (fun u hu => by
        have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [convexMinorant01_H_irr_eq hu01]
        rcases eq_or_lt_of_le (show 5 / 8 ≤ u by linarith [hu.1]) with rfl | hgt58
        · norm_num [G_cand]
        · dsimp only [G_cand]
          split_ifs <;> first | rfl | linarith)
      (by
        have h_sub : HasDerivAt (fun u : ℝ => u - 5 / 8) 1 ((2 * θ₁ + 1) / 8) := by
          simpa using (hasDerivAt_id ((2 * θ₁ + 1) / 8)).sub_const (5 / 8 : ℝ)
        have h_sq : HasDerivAt (fun u : ℝ => 4 * (u - 5 / 8) ^ 2)
            (4 * (1 * ((2 * θ₁ + 1) / 8 - 5 / 8) + ((2 * θ₁ + 1) / 8 - 5 / 8) * 1))
            ((2 * θ₁ + 1) / 8) := by
          simpa [sq] using (h_sub.mul h_sub).const_mul (4 : ℝ)
        have h_lin := h_sub.const_mul (1 / 2 : ℝ)
        convert ((hasDerivAt_const ((2 * θ₁ + 1) / 8) (-3 / 4 : ℝ)).add h_sq).add h_lin using 1
        ring)
    rw [hd]
    ring
  · subst h72
    have hF1 : initCDF f_irr 0 (7 / 2) = 1 :=
      (initCDF_f_irr_2_7_2 (right_mem_Icc.mpr (by norm_num : (2 : ℝ) ≤ 7 / 2))).trans (by norm_num)
    rw [hF1]
    simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, le_rfl, ↓reduceIte]
    rfl

lemma ar1IrregAllocStar_causal : CausalAlloc ar1IrregAllocStar := by
  intro t θ θ' h
  rcases fin2_eq t with rfl | rfl
  · simp [ar1IrregAllocStar, h 0 le_rfl]
  · simp [ar1IrregAllocStar, h 0 (by decide), h 1 le_rfl]

lemma ar1IrregAllocStar_mono :
    ∀ t (θ θ' : Fin 2 → ℝ), (∀ j ≤ t, θ j ≤ θ' j) → ar1IrregAllocStar t θ ≤ ar1IrregAllocStar t θ' := by
  intro t θ θ' h
  rcases fin2_eq t with rfl | rfl
  · dsimp only [ar1IrregAllocStar]
    simp only [Fin.val_zero, ↓reduceIte]
    have h0 := h 0 le_rfl
    split_ifs <;> linarith
  · dsimp only [ar1IrregAllocStar]
    simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
    have h0 := h 0 (by decide)
    have h1 := h 1 le_rfl
    split_ifs with ha hb
    · rfl
    · exfalso; apply hb; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    · norm_num
    · rfl

lemma ar1IrregAllocStar_01 : ∀ t θ, ar1IrregAllocStar t θ ∈ Icc (0 : ℝ) 1 := by
  intro t θ
  dsimp only [ar1IrregAllocStar]
  split_ifs <;> norm_num

lemma ar1IrregAllocStar_meas :
    ∀ t (ε : Fin 2 → Bool), Measurable (fun θ₁ => ar1IrregAllocStar t (typePath φ_irr hT2 θ₁ ε)) := by
  intro t ε
  rcases fin2_eq t with rfl | rfl
  · have heq : (fun θ₁ : ℝ => ar1IrregAllocStar 0 (typePath φ_irr hT2 θ₁ ε)) =
        fun θ₁ => if (2 : ℝ) ≤ θ₁ then 1 else 0 := by
      ext θ₁
      simp [ar1IrregAllocStar, φ_irr, ar1Transition_typePath_zero]
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
  · have heq : (fun θ₁ : ℝ => ar1IrregAllocStar 1 (typePath φ_irr hT2 θ₁ ε)) =
        fun θ₁ => if max (2 : ℝ) (7 / 4 - εValIrr (ε 1)) ≤ θ₁ then 1 else 0 := by
      ext θ₁
      simp only [ar1IrregAllocStar, φ_irr, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
        ar1Transition_typePath_zero, ar1Transition_typePath_one, max_le_iff]
      split_ifs with h1 h2 h3
      · rfl
      · exfalso; apply h2; exact ⟨h1.1, by linarith [h1.2]⟩
      · exfalso; apply h1; exact ⟨h3.1, by linarith [h3.2]⟩
      · rfl
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

theorem ar1Irreg_theorem3_ic_ir :
    DynamicIC (linearEnv 2 (1 / 2 : ℝ) φ_irr) ar1IrregMechStar (Measure.pi νAR1) hT2 0 (7 / 2) ∧
    mechanismValue (linearEnv 2 (1 / 2 : ℝ) φ_irr) ar1IrregMechStar (Measure.pi νAR1) hT2 0 = 0 :=
  dynamic_ic_sufficiency_monotone_allocation cAnchorIrr 0 hT2
    (ar1Transition_markov εValIrr) (by norm_num) ar1IrregAllocStar_causal ar1IrregAllocStar_mono
    (ar1Transition_mono εValIrr) (ar1Transition_partialDeriv_nonneg εValIrr) rfl
    (ar1_canonicalMarkovReg εValIrr ar1IrregAllocStar ar1IrregAllocStar_mono ar1IrregAllocStar_01
      cAnchorIrr 0 (7 / 2))

theorem ar1Irreg_theorem1_envelope {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (7 / 2)) :
    IntervalIntegrable
        (dynamicEnvelopeIntegrand (linearEnv 2 (1 / 2 : ℝ) φ_irr) ar1IrregMechStar
          (Measure.pi νAR1) hT2)
        volume 0 (7 / 2) ∧
      mechanismValue (linearEnv 2 (1 / 2 : ℝ) φ_irr) ar1IrregMechStar (Measure.pi νAR1) hT2 z =
        mechanismValue (linearEnv 2 (1 / 2 : ℝ) φ_irr) ar1IrregMechStar (Measure.pi νAR1) hT2 0 +
          ∫ s in (0 : ℝ)..z,
            dynamicEnvelopeIntegrand (linearEnv 2 (1 / 2 : ℝ) φ_irr) ar1IrregMechStar
              (Measure.pi νAR1) hT2 s := by
  have reg := ar1_contEnvelopeReg εValIrr ar1IrregAllocStar ar1IrregAllocStar_01
    ar1IrregMechStar.transfer (by norm_num : (0 : ℝ) ≤ 7 / 2)
  have hrec := ar1Transition_shockRecoverable εValIrr 0 (7 / 2)
  have h1 := (dynamic_envelope_theorem_of_dynamicIC reg hrec ar1Irreg_theorem3_ic_ir.1
    (right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 7 / 2))).1
  have h2 := (dynamic_envelope_theorem_of_dynamicIC reg hrec ar1Irreg_theorem3_ic_ir.1 hz).2
  exact ⟨h1, h2⟩

theorem ar1Irreg_theorem2_mono :
    MonotoneOn
      (dynamicEnvelopeIntegrand (linearEnv 2 (1 / 2 : ℝ) φ_irr) ar1IrregMechStar
        (Measure.pi νAR1) hT2)
      (Icc 0 (7 / 2)) := by
  have reg := ar1_contEnvelopeReg εValIrr ar1IrregAllocStar ar1IrregAllocStar_01
    ar1IrregMechStar.transfer (by norm_num : (0 : ℝ) ≤ 7 / 2)
  have hint_pair : ∀ θ₀ ∈ Icc (0 : ℝ) (7 / 2), ∀ r₀ ∈ Icc (0 : ℝ) (7 / 2),
      Integrable (fun ε => pathPayoff (linearEnv 2 (1 / 2 : ℝ) φ_irr) ar1IrregMechStar
        (typePath φ_irr hT2 θ₀ ε) (typePath φ_irr hT2 r₀ ε)) (Measure.pi νAR1) := fun _ _ _ _ =>
    Integrable.of_finite
  have hmimic := dynamicIC_implies_mimicIC _ ar1IrregMechStar _ hT2 0 (7 / 2)
    (ar1Transition_shockRecoverable εValIrr 0 (7 / 2)) hint_pair ar1Irreg_theorem3_ic_ir.1
  exact monotoneOn_dynamicEnvelopeIntegrand_of_indepIRF reg hmimic
    (ar1Transition_irf_indep εValIrr 0 (7 / 2)) fun _ _ => Integrable.of_finite

lemma ar1Irreg_flatOnPooled :
    FlatOnPooled f_irr (myersonVirtualValue f_irr 0) 0 (7 / 2)
      (dynamicEnvelopeIntegrand (linearEnv 2 (1 / 2 : ℝ) φ_irr) ar1IrregMechStar
        (Measure.pi νAR1) hT2) := by
  intro θ₀ hθ₀ hstrict
  have hθ₀_lt2 : θ₀ < 2 := by
    by_contra hge2
    have hθ₂ : θ₀ ∈ Icc (2 : ℝ) (7 / 2) := ⟨not_lt.mp hge2, hθ₀.2.le⟩
    have hF_val : initCDF f_irr 0 θ₀ = (2 * θ₀ + 1) / 8 := initCDF_f_irr_2_7_2 hθ₂
    have hF_mem : initCDF f_irr 0 θ₀ ∈ Icc (0 : ℝ) 1 := by
      rw [hF_val]; constructor <;> linarith [hθ₂.1, hθ₂.2]
    rw [convexMinorant01_H_irr_eq hF_mem, cumWeighted_f_irr_eq hF_mem] at hstrict
    have hF_ge58 : 5 / 8 ≤ initCDF f_irr 0 θ₀ := by rw [hF_val]; linarith [hθ₂.1]
    have heq : G_cand (initCDF f_irr 0 θ₀) = H_irr (initCDF f_irr 0 θ₀) := by
      rcases eq_or_lt_of_le hF_ge58 with heq58 | hgt58
      · rw [← heq58]; norm_num [G_cand, H_irr]
      · dsimp only [G_cand, H_irr]
        split_ifs <;> first | rfl | linarith
    linarith
  let δ_flat : ℝ := 2 - θ₀
  have hδ_pos : 0 < δ_flat := by linarith
  refine ⟨δ_flat, hδ_pos, 0, fun θ hθ => ?_⟩
  have hθ_lt2 : θ < 2 := by dsimp only [δ_flat] at hθ; linarith [hθ.1.2]
  dsimp only [dynamicEnvelopeIntegrand, linearEnv, ar1IrregMechStar]
  have hzero : ∀ ε : Fin 2 → Bool,
      (∑ t : Fin 2, (1 / 2 : ℝ) ^ (t : ℕ) *
        ar1IrregAllocStar t (typePath φ_irr hT2 θ ε) *
        pathIRF φ_irr (typePath φ_irr hT2 θ ε) ε ⟨0, hT2⟩ t) = 0 := by
    intro ε
    rw [Fin.sum_univ_two]
    have ha0 : ar1IrregAllocStar 0 (typePath φ_irr hT2 θ ε) = 0 := by
      simp [ar1IrregAllocStar, φ_irr, ar1Transition_typePath_zero, not_le_of_gt hθ_lt2]
    have ha1 : ar1IrregAllocStar 1 (typePath φ_irr hT2 θ ε) = 0 := by
      simp [ar1IrregAllocStar, φ_irr, ar1Transition_typePath_zero, not_le_of_gt hθ_lt2]
    rw [ha0, ha1]
    simp
  simp_rw [hzero, integral_zero]

lemma ar1Irreg_ironed_opt (θ₁ : ℝ) (hθ₁ : θ₁ ∈ Icc (0 : ℝ) (7 / 2)) (ε : Fin 2 → Bool) (t : Fin 2)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ironedPeriodDynamicVirtualSurplus (1 / 2 : ℝ) φ_irr (fun _ _ _ => 0) f_irr 0 (7 / 2)
      M_irr hT2 θ₁ ε t x ≤
      ironedPeriodDynamicVirtualSurplus (1 / 2 : ℝ) φ_irr (fun _ _ _ => 0) f_irr 0 (7 / 2)
        M_irr hT2 θ₁ ε t (ar1IrregAllocStar t (typePath φ_irr hT2 θ₁ ε)) := by
  dsimp only [ironedPeriodDynamicVirtualSurplus, ironedDynamicVirtualValue]
  simp only [add_zero]
  have hv := ironedVirtualValue0_irr_eq θ₁ hθ₁
  rcases fin2_eq t with rfl | rfl
  · have hirf0 : pathIRF φ_irr (typePath φ_irr hT2 θ₁ ε) ε ⟨0, hT2⟩ 0 = 1 :=
      (ar1Transition_pathIRF εValIrr _ ε 0).trans (by simp)
    rw [hirf0]
    dsimp only [φ_irr]
    rw [ar1Transition_typePath_zero, mul_one]
    simp only [ar1IrregAllocStar, Fin.val_zero, ↓reduceIte, ar1Transition_typePath_zero]
    have hsimp : θ₁ - (θ₁ - ironedVirtualValue0 f_irr 0 (7 / 2) M_irr θ₁) =
        ironedVirtualValue0 f_irr 0 (7 / 2) M_irr θ₁ := by ring
    rw [hsimp]
    rcases lt_or_ge θ₁ 2 with hlt2 | hge2
    · split_ifs with h
      · exfalso; linarith
      · rw [mul_zero]
        have hneg : ironedVirtualValue0 f_irr 0 (7 / 2) M_irr θ₁ ≤ 0 := by
          rcases eq_or_lt_of_le hθ₁.1 with rfl | hgt0
          · rw [hv.1 rfl]; norm_num
          · linarith [hv.2.1 hgt0 hlt2]
        exact mul_nonpos_of_nonpos_of_nonneg hneg hx.1
    · split_ifs with h
      · rw [mul_one]
        have hpos : 0 ≤ ironedVirtualValue0 f_irr 0 (7 / 2) M_irr θ₁ := by
          rcases eq_or_lt_of_le hθ₁.2 with h72 | hlt72
          · rw [hv.2.2.2 h72]; norm_num
          · rw [hv.2.2.1 hge2 hlt72]; linarith
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2 hpos
      · exfalso; exact h hge2
  · have hirf1 : pathIRF φ_irr (typePath φ_irr hT2 θ₁ ε) ε ⟨0, hT2⟩ 1 = 1 / 2 :=
      (ar1Transition_pathIRF εValIrr _ ε 1).trans (by simp)
    rw [hirf1]
    have hcoeff : typePath φ_irr hT2 θ₁ ε 1 -
        (θ₁ - ironedVirtualValue0 f_irr 0 (7 / 2) M_irr θ₁) * (1 / 2 : ℝ) =
        εValIrr (ε 1) + ironedVirtualValue0 f_irr 0 (7 / 2) M_irr θ₁ / 2 := by
      have : typePath φ_irr hT2 θ₁ ε 1 = (1 / 2 : ℝ) * θ₁ + εValIrr (ε 1) :=
        ar1Transition_typePath_one εValIrr θ₁ ε
      rw [this]; ring
    rw [hcoeff]
    have he_bd : εValIrr (ε 1) ≤ 3 / 8 := by cases ε 1 <;> norm_num [εValIrr]
    have he_lo : -(3 / 8 : ℝ) ≤ εValIrr (ε 1) := by cases ε 1 <;> norm_num [εValIrr]
    rcases lt_or_ge θ₁ 2 with hlt2 | hge2
    · have ha0 : ar1IrregAllocStar 1 (typePath φ_irr hT2 θ₁ ε) = 0 := by
        simp [ar1IrregAllocStar, φ_irr, ar1Transition_typePath_zero, not_le_of_gt hlt2]
      rw [ha0, mul_zero]
      have hneg : εValIrr (ε 1) +
          ironedVirtualValue0 f_irr 0 (7 / 2) M_irr θ₁ / 2 ≤ 0 := by
        rcases eq_or_lt_of_le hθ₁.1 with rfl | hgt0
        · rw [hv.1 rfl]; linarith
        · linarith [hv.2.1 hgt0 hlt2]
      exact mul_nonpos_of_nonpos_of_nonneg hneg hx.1
    · rcases eq_or_lt_of_le hθ₁.2 with h72 | hlt72
      · subst h72
        have hpos : 0 ≤ εValIrr (ε 1) +
            ironedVirtualValue0 f_irr 0 (7 / 2) M_irr (7 / 2) / 2 := by
          rw [hv.2.2.2 rfl]; linarith
        have ha1 : ar1IrregAllocStar 1 (typePath φ_irr hT2 (7 / 2) ε) = 1 := by
          simp only [ar1IrregAllocStar, φ_irr, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
            ar1Transition_typePath_zero, ar1Transition_typePath_one]
          split_ifs with h
          · rfl
          · exfalso; exact h ⟨by norm_num, by linarith⟩
        rw [ha1, mul_one]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2 hpos
      · have h_eq_t1 : εValIrr (ε 1) +
            ironedVirtualValue0 f_irr 0 (7 / 2) M_irr θ₁ / 2 =
            typePath φ_irr hT2 θ₁ ε 1 + (1 / 2 : ℝ) * θ₁ - 7 / 4 := by
          dsimp only [φ_irr]
          rw [hv.2.2.1 hge2 hlt72, ar1Transition_typePath_one]; ring
        rw [h_eq_t1]
        simp only [ar1IrregAllocStar, φ_irr, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
          ar1Transition_typePath_zero, hge2, true_and]
        split_ifs with h <;> nlinarith [hx.1, hx.2]

theorem ar1Irreg_theorem4_optimal :
    DynamicIC (linearEnv 2 (1 / 2 : ℝ) φ_irr) ar1IrregMechStar (Measure.pi νAR1) hT2 0 (7 / 2) ∧
    mechanismValue (linearEnv 2 (1 / 2 : ℝ) φ_irr) ar1IrregMechStar (Measure.pi νAR1) hT2 0 = 0 ∧
    (∀ mech : DynamicMechanism 2 ℝ,
      (∀ t : Fin 2, ∀ θ : Fin 2 → ℝ, mech.alloc t θ ∈ Icc (0 : ℝ) 1) →
      ContEnvelopeReg (linearEnv 2 (1 / 2 : ℝ) φ_irr) mech ⟨0, hT2⟩ mech.transfer
        (Measure.pi νAR1) (fun _ => 0) 0 (7 / 2) →
      DynamicIC (linearEnv 2 (1 / 2 : ℝ) φ_irr) mech (Measure.pi νAR1) hT2 0 (7 / 2) →
      0 ≤ mechanismValue (linearEnv 2 (1 / 2 : ℝ) φ_irr) mech (Measure.pi νAR1) hT2 0 →
      OptimalMechIntegrability (linearEnv 2 (1 / 2 : ℝ) φ_irr) (fun _ _ _ => 0) mech
        (Measure.pi νAR1) hT2 f_irr 0 (7 / 2) →
      expectedRevenue (linearEnv 2 (1 / 2 : ℝ) φ_irr) mech (Measure.pi νAR1) hT2 f_irr 0 (7 / 2) ≤
        expectedRevenue (linearEnv 2 (1 / 2 : ℝ) φ_irr) ar1IrregMechStar
          (Measure.pi νAR1) hT2 f_irr 0 (7 / 2)) := by
  have hf := f_irr_props
  have hintStar := ar1_optimalMechIntegrability εValIrr ar1IrregAllocStar ar1IrregAllocStar_01
    ar1IrregAllocStar_meas ar1IrregMechStar.transfer (1 / 8 : ℝ) (1 / 2 : ℝ) (3 / 8 : ℝ)
    (by norm_num : (0 : ℝ) ≤ 7 / 2) hf.1 f_irr_measurable (fun θ _ => f_irr_bounds θ)
    (by norm_num) (fun e => by cases e <;> norm_num [εValIrr])
  refine ⟨ar1Irreg_theorem3_ic_ir.1, ar1Irreg_theorem3_ic_ir.2, fun mech hfeas reg hic hir hint => ?_⟩
  have hmain := optimal_dynamic_mechanism_ironed_of_dynamicIC (vP := fun _ _ _ => 0)
    (X_set := fun _ => Icc (0 : ℝ) 1) (M := M_irr)
    (by norm_num : (0 : ℝ) < 7 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (ar1Transition_shockRecoverable εValIrr 0 (7 / 2))
    (ar1Transition_irf_indep εValIrr 0 (7 / 2))
    hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 myersonVirtualValue_f_irr_bound
    (ar1_contEnvelopeReg εValIrr ar1IrregAllocStar ar1IrregAllocStar_01 _ (by norm_num))
    ar1Irreg_theorem3_ic_ir.1 ar1Irreg_theorem3_ic_ir.2 hintStar ar1Irreg_flatOnPooled
    ar1Irreg_ironed_opt hfeas reg hic hir hint
  simpa only [expectedProfit_zero_eq_expectedRevenue, ar1IrregMechStar, φ_irr] using hmain

lemma ar1Irreg_pooling_shock_revenue :
    convexMinorant01 (cumWeighted f_irr (myersonVirtualValue f_irr 0) 0 (7 / 2)) (initCDF f_irr 0 1) <
      cumWeighted f_irr (myersonVirtualValue f_irr 0) 0 (7 / 2) (initCDF f_irr 0 1) ∧
    ar1IrregAllocStar 1 (typePath φ_irr hT2 2 (fun _ => true)) ≠
      ar1IrregAllocStar 1 (typePath φ_irr hT2 2 (fun _ => false)) ∧
    0 < expectedRevenue (linearEnv 2 (1 / 2 : ℝ) φ_irr) ar1IrregMechStar
      (Measure.pi νAR1) hT2 f_irr 0 (7 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have hF1 : initCDF f_irr 0 1 = 1 / 2 :=
      (initCDF_f_irr_0_1 (right_mem_Icc.mpr zero_le_one)).trans (by norm_num)
    have hF1_mem : initCDF f_irr 0 1 ∈ Icc (0 : ℝ) 1 := by rw [hF1]; norm_num
    rw [convexMinorant01_H_irr_eq hF1_mem, cumWeighted_f_irr_eq hF1_mem, hF1]
    simp only [G_cand, H_irr]
    norm_num
  · have ht : ar1IrregAllocStar 1 (typePath φ_irr hT2 2 (fun _ => true)) = 1 := by
      simp only [ar1IrregAllocStar, φ_irr, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
        ar1Transition_typePath_zero, ar1Transition_typePath_one, εValIrr]
      norm_num
    have hf_val : ar1IrregAllocStar 1 (typePath φ_irr hT2 2 (fun _ => false)) = 0 := by
      simp only [ar1IrregAllocStar, φ_irr, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
        ar1Transition_typePath_zero, ar1Transition_typePath_one, εValIrr]
      norm_num
    rw [ht, hf_val]
    norm_num
  · have hf := f_irr_props
    have hintStar := ar1_optimalMechIntegrability εValIrr ar1IrregAllocStar ar1IrregAllocStar_01
      ar1IrregAllocStar_meas ar1IrregMechStar.transfer (1 / 8 : ℝ) (1 / 2 : ℝ) (3 / 8 : ℝ)
      (by norm_num : (0 : ℝ) ≤ 7 / 2) hf.1 f_irr_measurable (fun θ _ => f_irr_bounds θ)
      (by norm_num) (fun e => by cases e <;> norm_num [εValIrr])
    have regStar := ar1_contEnvelopeReg εValIrr ar1IrregAllocStar ar1IrregAllocStar_01
      ar1IrregMechStar.transfer (by norm_num : (0 : ℝ) ≤ 7 / 2)
    have hint_pair : ∀ θ₀ ∈ Icc (0 : ℝ) (7 / 2), ∀ r₀ ∈ Icc (0 : ℝ) (7 / 2),
        Integrable (fun ε => pathPayoff (linearEnv 2 (1 / 2 : ℝ) φ_irr) ar1IrregMechStar
          (typePath φ_irr hT2 θ₀ ε) (typePath φ_irr hT2 r₀ ε)) (Measure.pi νAR1) := fun _ _ _ _ =>
      Integrable.of_finite
    have hmimic := dynamicIC_implies_mimicIC _ ar1IrregMechStar _ hT2 0 (7 / 2)
      (ar1Transition_shockRecoverable εValIrr 0 (7 / 2)) hint_pair ar1Irreg_theorem3_ic_ir.1
    have hrep := profit_eq_totalDynamicVirtualSurplus (by norm_num : (0 : ℝ) ≤ 7 / 2)
      hf.1 hf.2.2.1 hf.2.2.2 regStar hmimic
      hintStar.hsurp_int hintStar.hvP_int hintStar.hD_eps_int hintStar.hpay_int
      hintStar.hf_surp_int hintStar.hf_vP_int
    have hfh_int := intervalIntegrable_mul_myersonVirtualValue (by norm_num : (0 : ℝ) ≤ 7 / 2)
      hf.1 hf.2.2.2
    obtain ⟨hint_iron, hdiff⟩ := totalDynamicVirtualSurplus_sub_ironed (by norm_num : (0 : ℝ) < 7 / 2)
      hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 myersonVirtualValue_f_irr_bound hintStar ar1Irreg_theorem2_mono
    have heq_iron := ironed_integral_eq_of_flat_on_pooled (by norm_num : (0 : ℝ) < 7 / 2)
      hf.1 hf.2.1 hf.2.2.1 hfh_int myersonVirtualValue_f_irr_bound ar1Irreg_theorem2_mono
      ar1Irreg_flatOnPooled
    have hrev_eq : expectedRevenue (linearEnv 2 (1 / 2 : ℝ) φ_irr) ar1IrregMechStar
        (Measure.pi νAR1) hT2 f_irr 0 (7 / 2) =
        totalIronedDynamicVirtualSurplus (1 / 2 : ℝ) φ_irr (fun _ _ _ => 0) f_irr 0 (7 / 2)
          M_irr (Measure.pi νAR1) hT2 ar1IrregAllocStar := by
      have hir0 := ar1Irreg_theorem3_ic_ir.2
      dsimp only [ironedVirtualValue0, φ_irr, ar1IrregMechStar] at hrep hdiff heq_iron hir0 ⊢
      rw [← expectedProfit_zero_eq_expectedRevenue]
      linarith
    rw [hrev_eq]
    dsimp only [totalIronedDynamicVirtualSurplus]
    let g := fun θ₁ => f_irr θ₁ * ironedExpectedDynamicVirtualSurplus (1 / 2 : ℝ) φ_irr
      (fun _ _ _ => 0) f_irr 0 (7 / 2) M_irr (Measure.pi νAR1) hT2 ar1IrregAllocStar θ₁
    have hg_nonneg : ∀ θ₁ ∈ Icc (0 : ℝ) (7 / 2), 0 ≤ g θ₁ := by
      intro θ₁ hθ₁
      refine mul_nonneg (by linarith [(f_irr_bounds θ₁).1]) ?_
      dsimp only [ironedExpectedDynamicVirtualSurplus]
      refine integral_nonneg fun ε => Finset.sum_nonneg fun t _ => ?_
      refine mul_nonneg (by positivity) ?_
      have h0 := ar1Irreg_ironed_opt θ₁ hθ₁ ε t 0 (by norm_num)
      simpa [ironedPeriodDynamicVirtualSurplus] using h0
    have hg_pos : ∀ θ₁ ∈ Ioc (2 : ℝ) (7 / 2), (1 / 8 : ℝ) ≤ g θ₁ := by
      intro θ₁ hθ₁
      have hθ₁_icc : θ₁ ∈ Icc (0 : ℝ) (7 / 2) := ⟨by linarith [hθ₁.1], hθ₁.2⟩
      have h_all : ∀ ε : Fin 2 → Bool, (1 / 2 : ℝ) ≤
          ironedPathDynamicVirtualSurplus (1 / 2 : ℝ) φ_irr (fun _ _ _ => 0) f_irr 0 (7 / 2)
            M_irr hT2 ar1IrregAllocStar θ₁ ε := by
        intro ε
        dsimp only [ironedPathDynamicVirtualSurplus]
        rw [Fin.sum_univ_two]
        have h0_val : ironedPeriodDynamicVirtualSurplus (1 / 2 : ℝ) φ_irr (fun _ _ _ => 0) f_irr
            0 (7 / 2) M_irr hT2 θ₁ ε 0 (ar1IrregAllocStar 0 (typePath φ_irr hT2 θ₁ ε)) ≥ 1 / 2 := by
          dsimp only [ironedPeriodDynamicVirtualSurplus, ironedDynamicVirtualValue]
          have hirf0 : pathIRF φ_irr (typePath φ_irr hT2 θ₁ ε) ε ⟨0, hT2⟩ 0 = 1 :=
            (ar1Transition_pathIRF εValIrr _ ε 0).trans (by simp)
          rw [hirf0]
          dsimp only [φ_irr]
          rw [ar1Transition_typePath_zero, mul_one]
          have ha0 : ar1IrregAllocStar 0 (typePath (ar1Transition εValIrr) hT2 θ₁ ε) = 1 := by
            simp [ar1IrregAllocStar, ar1Transition_typePath_zero, hθ₁.1.le]
          rw [ha0, mul_one, add_zero]
          have hsimp : θ₁ - (θ₁ - ironedVirtualValue0 f_irr 0 (7 / 2) M_irr θ₁) =
              ironedVirtualValue0 f_irr 0 (7 / 2) M_irr θ₁ := by ring
          rw [hsimp]
          rcases eq_or_lt_of_le hθ₁.2 with h72 | hlt72
          · rw [(ironedVirtualValue0_irr_eq θ₁ hθ₁_icc).2.2.2 h72]; norm_num
          · rw [(ironedVirtualValue0_irr_eq θ₁ hθ₁_icc).2.2.1 hθ₁.1.le hlt72]; linarith [hθ₁.1]
        have h1_val : 0 ≤ ironedPeriodDynamicVirtualSurplus (1 / 2 : ℝ) φ_irr (fun _ _ _ => 0) f_irr
            0 (7 / 2) M_irr hT2 θ₁ ε 1 (ar1IrregAllocStar 1 (typePath φ_irr hT2 θ₁ ε)) := by
          have h0 := ar1Irreg_ironed_opt θ₁ hθ₁_icc ε 1 0 (by norm_num)
          simpa [ironedPeriodDynamicVirtualSurplus] using h0
        simp only [Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one]
        linarith
      have hexp_ge : (1 / 2 : ℝ) ≤
          ironedExpectedDynamicVirtualSurplus (1 / 2 : ℝ) φ_irr (fun _ _ _ => 0) f_irr 0 (7 / 2)
            M_irr (Measure.pi νAR1) hT2 ar1IrregAllocStar θ₁ := by
        dsimp only [ironedExpectedDynamicVirtualSurplus]
        rw [ar1_integral_eval]
        linarith [h_all (fin2BoolEquiv.symm (true, true)),
          h_all (fin2BoolEquiv.symm (true, false)),
          h_all (fin2BoolEquiv.symm (false, true)),
          h_all (fin2BoolEquiv.symm (false, false))]
      have hf_ge : (1 / 4 : ℝ) = f_irr θ₁ := by
        simp [f_irr, not_le_of_gt (by linarith [hθ₁.1] : 1 < θ₁), not_le_of_gt hθ₁.1]
      dsimp only [g]
      rw [← hf_ge]
      linarith
    have hint_g02 : IntervalIntegrable g volume 0 2 := hint_iron.mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 7 / 2), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      exact Icc_subset_Icc_right (by norm_num))
    have hint_g272 : IntervalIntegrable g volume 2 (7 / 2) := hint_iron.mono_set (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 7 / 2), uIcc_of_le (by norm_num : (2 : ℝ) ≤ 7 / 2)]
      exact Icc_subset_Icc_left (by norm_num))
    have hsplit : (∫ θ₁ in (0 : ℝ)..(7 / 2), g θ₁) =
        (∫ θ₁ in (0 : ℝ)..2, g θ₁) + ∫ θ₁ in (2 : ℝ)..(7 / 2), g θ₁ :=
      (intervalIntegral.integral_add_adjacent_intervals hint_g02 hint_g272).symm
    have h02 : 0 ≤ ∫ θ₁ in (0 : ℝ)..2, g θ₁ := by
      refine intervalIntegral.integral_nonneg (by norm_num) fun θ₁ hθ₁ => ?_
      exact hg_nonneg θ₁ ⟨hθ₁.1, by linarith [hθ₁.2]⟩
    have h272 : (3 / 16 : ℝ) ≤ ∫ θ₁ in (2 : ℝ)..(7 / 2), g θ₁ := by
      have hc2 : ∫ (_ : ℝ) in (2 : ℝ)..(7 / 2), (1 / 8 : ℝ) = 3 / 16 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
      rw [← hc2]
      refine intervalIntegral.integral_mono_ae_restrict (by norm_num) intervalIntegrable_const hint_g272 ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [show ∀ᵐ θ₁ : ℝ, θ₁ ≠ 2 by simp [ae_iff, measure_singleton]] with θ₁ hne hθ₁
      exact hg_pos θ₁ ⟨lt_of_le_of_ne hθ₁.1 hne.symm, hθ₁.2⟩
    linarith

end IrregularAR1Witness

end AR1Witnesses

end PavanSegalToikkaDynamicMechanism

