import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Milgrom–Segal (2002) General Envelope Theorem

This module formalizes the general envelope theorem on a compact interval `[a, b]`,
serving as the analytic foundation for the Myersonian dynamic mechanism design framework
of Pavan, Segal, and Toikka (2014).

## Main Results
- `equiLipschitz_of_hasDerivAt_bound`: uniform derivative bounds imply equi-Lipschitzness on `[a, b]`.
- `envelope_lipschitzOnWith`: the value function `V` of an equi-Lipschitz family is Lipschitz on `[a, b]`.
- `envelope_absolutelyContinuousOnInterval`: `V` is absolutely continuous on `[a, b]`.
- `envelope_deriv_eq_of_differentiableAt`: at any interior differentiability point of `V`,
  `deriv V θ = fθ (xStar θ) θ`.
- `envelope_integral_formula`: the Milgrom–Segal integral envelope identity
  `V θ = V a + ∫ s in a..θ, fθ (xStar s) s`.
- `envelope_hasDerivAt_of_continuousAt`, `envelope_hasDerivWithinAt_right`,
  `envelope_hasDerivWithinAt_left`: differentiability and directional derivative identities
  at points of continuity (or one-sided continuity) of `s ↦ fθ (xStar s) s`.
-/

namespace PavanSegalToikkaDynamicMechanism

open MeasureTheory Set Filter
open scoped NNReal Topology

section EquiLipschitz

/-- A function continuous on `[a, b]` with derivative bounded by `L` on `(a, b)` is
`L`-Lipschitz on `[a, b]`. -/
lemma lipschitzOnWith_of_continuousOn_hasDerivAt_bound {g g' : ℝ → ℝ} {a b : ℝ} {L : ℝ≥0}
    (hcont : ContinuousOn g (Icc a b))
    (hderiv : ∀ θ ∈ Ioo a b, HasDerivAt g (g' θ) θ)
    (hbound : ∀ θ ∈ Ioo a b, |g' θ| ≤ (L : ℝ)) :
    LipschitzOnWith L g (Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro θ₁ hθ₁ θ₂ hθ₂
  rcases lt_trichotomy θ₁ θ₂ with hlt | rfl | hgt
  · have hsub : Icc θ₁ θ₂ ⊆ Icc a b := Icc_subset_Icc hθ₁.1 hθ₂.2
    have hsub_oo : Ioo θ₁ θ₂ ⊆ Ioo a b := Ioo_subset_Ioo hθ₁.1 hθ₂.2
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt (hcont.mono hsub)
      (fun t ht => hderiv t (hsub_oo ht))
    have hξ_bound := hbound ξ (hsub_oo hξ_mem)
    have hdiff_pos : 0 < θ₂ - θ₁ := sub_pos.mpr hlt
    have heq : g θ₂ - g θ₁ = g' ξ * (θ₂ - θ₁) := by
      field_simp [hdiff_pos.ne'] at hξ_eq
      linarith
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm θ₁ θ₂, abs_of_pos hdiff_pos,
      abs_sub_comm (g θ₁) (g θ₂), heq, abs_mul, abs_of_pos hdiff_pos]
    exact mul_le_mul_of_nonneg_right hξ_bound hdiff_pos.le
  · simp
  · have hsub : Icc θ₂ θ₁ ⊆ Icc a b := Icc_subset_Icc hθ₂.1 hθ₁.2
    have hsub_oo : Ioo θ₂ θ₁ ⊆ Ioo a b := Ioo_subset_Ioo hθ₂.1 hθ₁.2
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g' hgt (hcont.mono hsub)
      (fun t ht => hderiv t (hsub_oo ht))
    have hξ_bound := hbound ξ (hsub_oo hξ_mem)
    have hdiff_pos : 0 < θ₁ - θ₂ := sub_pos.mpr hgt
    have heq : g θ₁ - g θ₂ = g' ξ * (θ₁ - θ₂) := by
      field_simp [hdiff_pos.ne'] at hξ_eq
      linarith
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos hdiff_pos, heq, abs_mul, abs_of_pos hdiff_pos]
    exact mul_le_mul_of_nonneg_right hξ_bound hdiff_pos.le

/-- Uniform derivative bounds on `(a, b)` yield an equi-Lipschitz family on `[a, b]`. -/
theorem equiLipschitz_of_hasDerivAt_bound {X : Type*} {f fθ : X → ℝ → ℝ} {a b : ℝ} {L : ℝ≥0}
    (hcont : ∀ x : X, ContinuousOn (f x) (Icc a b))
    (hderiv : ∀ x : X, ∀ θ ∈ Ioo a b, HasDerivAt (f x) (fθ x θ) θ)
    (hbound : ∀ x : X, ∀ θ ∈ Ioo a b, |fθ x θ| ≤ (L : ℝ)) :
    ∀ x : X, LipschitzOnWith L (f x) (Icc a b) :=
  fun x => lipschitzOnWith_of_continuousOn_hasDerivAt_bound (hcont x) (hderiv x) (hbound x)

end EquiLipschitz

section EnvelopeTheorem

variable {X : Type*} {f fθ : X → ℝ → ℝ} {V : ℝ → ℝ} {xStar : ℝ → X} {a b : ℝ} {L : ℝ≥0}

/-- If `θ ↦ f x θ` is equi-`L`-Lipschitz on `[a, b]` and `V` attains the pointwise supremum at
`xStar`, then `V` is `L`-Lipschitz on `[a, b]`. -/
theorem envelope_lipschitzOnWith
    (hlip : ∀ x : X, LipschitzOnWith L (f x) (Icc a b))
    (hle : ∀ θ ∈ Icc a b, ∀ x : X, f x θ ≤ V θ)
    (hatt : ∀ θ ∈ Icc a b, V θ = f (xStar θ) θ) :
    LipschitzOnWith L V (Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro θ₁ hθ₁ θ₂ hθ₂
  have h12 : V θ₁ - V θ₂ ≤ (L : ℝ) * dist θ₁ θ₂ := by
    calc
      V θ₁ - V θ₂ = f (xStar θ₁) θ₁ - V θ₂ := by rw [hatt θ₁ hθ₁]
      _ ≤ f (xStar θ₁) θ₁ - f (xStar θ₁) θ₂ := sub_le_sub_left (hle θ₂ hθ₂ (xStar θ₁)) _
      _ ≤ dist (f (xStar θ₁) θ₁) (f (xStar θ₁) θ₂) := by
        rw [Real.dist_eq]; exact le_abs_self _
      _ ≤ (L : ℝ) * dist θ₁ θ₂ :=
        lipschitzOnWith_iff_dist_le_mul.mp (hlip (xStar θ₁)) θ₁ hθ₁ θ₂ hθ₂
  have h21 : V θ₂ - V θ₁ ≤ (L : ℝ) * dist θ₁ θ₂ := by
    calc
      V θ₂ - V θ₁ = f (xStar θ₂) θ₂ - V θ₁ := by rw [hatt θ₂ hθ₂]
      _ ≤ f (xStar θ₂) θ₂ - f (xStar θ₂) θ₁ := sub_le_sub_left (hle θ₁ hθ₁ (xStar θ₂)) _
      _ ≤ dist (f (xStar θ₂) θ₂) (f (xStar θ₂) θ₁) := by
        rw [Real.dist_eq]; exact le_abs_self _
      _ ≤ (L : ℝ) * dist θ₂ θ₁ :=
        lipschitzOnWith_iff_dist_le_mul.mp (hlip (xStar θ₂)) θ₂ hθ₂ θ₁ hθ₁
      _ = (L : ℝ) * dist θ₁ θ₂ := by rw [dist_comm]
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨h12, h21⟩

/-- Supremum version of `envelope_lipschitzOnWith` without requiring attainment. -/
theorem envelope_lipschitzOnWith_iSup [Nonempty X]
    (hlip : ∀ x : X, LipschitzOnWith L (f x) (Icc a b))
    (hbdd : ∀ θ ∈ Icc a b, BddAbove (Set.range fun x : X => f x θ)) :
    LipschitzOnWith L (fun θ => ⨆ x : X, f x θ) (Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro θ₁ hθ₁ θ₂ hθ₂
  have h12 : (⨆ x : X, f x θ₁) - (⨆ x : X, f x θ₂) ≤ (L : ℝ) * dist θ₁ θ₂ := by
    rw [sub_le_iff_le_add]
    refine ciSup_le fun x => ?_
    have hx_le : f x θ₂ ≤ ⨆ y : X, f y θ₂ := le_ciSup (hbdd θ₂ hθ₂) x
    have hdist : f x θ₁ - f x θ₂ ≤ (L : ℝ) * dist θ₁ θ₂ := by
      calc
        f x θ₁ - f x θ₂ ≤ dist (f x θ₁) (f x θ₂) := by rw [Real.dist_eq]; exact le_abs_self _
        _ ≤ (L : ℝ) * dist θ₁ θ₂ := lipschitzOnWith_iff_dist_le_mul.mp (hlip x) θ₁ hθ₁ θ₂ hθ₂
    linarith
  have h21 : (⨆ x : X, f x θ₂) - (⨆ x : X, f x θ₁) ≤ (L : ℝ) * dist θ₁ θ₂ := by
    rw [sub_le_iff_le_add]
    refine ciSup_le fun x => ?_
    have hx_le : f x θ₁ ≤ ⨆ y : X, f y θ₁ := le_ciSup (hbdd θ₁ hθ₁) x
    have hdist : f x θ₂ - f x θ₁ ≤ (L : ℝ) * dist θ₁ θ₂ := by
      calc
        f x θ₂ - f x θ₁ ≤ dist (f x θ₂) (f x θ₁) := by rw [Real.dist_eq]; exact le_abs_self _
        _ ≤ (L : ℝ) * dist θ₂ θ₁ := lipschitzOnWith_iff_dist_le_mul.mp (hlip x) θ₂ hθ₂ θ₁ hθ₁
        _ = (L : ℝ) * dist θ₁ θ₂ := by rw [dist_comm]
    linarith
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨h12, h21⟩

/-- The value function `V` is absolutely continuous on `[a, b]` whenever `a ≤ b`. -/
theorem envelope_absolutelyContinuousOnInterval (hab : a ≤ b)
    (hlip : ∀ x : X, LipschitzOnWith L (f x) (Icc a b))
    (hle : ∀ θ ∈ Icc a b, ∀ x : X, f x θ ≤ V θ)
    (hatt : ∀ θ ∈ Icc a b, V θ = f (xStar θ) θ) :
    AbsolutelyContinuousOnInterval V a b := by
  have hVlip := envelope_lipschitzOnWith hlip hle hatt
  rw [← uIcc_of_le hab] at hVlip
  exact hVlip.absolutelyContinuousOnInterval

/-- The value function `V` is differentiable almost everywhere on `[a, b]`. -/
theorem envelope_ae_differentiableAt (hab : a ≤ b)
    (hlip : ∀ x : X, LipschitzOnWith L (f x) (Icc a b))
    (hle : ∀ θ ∈ Icc a b, ∀ x : X, f x θ ≤ V θ)
    (hatt : ∀ θ ∈ Icc a b, V θ = f (xStar θ) θ) :
    ∀ᵐ θ, θ ∈ Icc a b → DifferentiableAt ℝ V θ := by
  have hac := envelope_absolutelyContinuousOnInterval hab hlip hle hatt
  simpa [uIcc_of_le hab] using hac.ae_differentiableAt

/-- Directional difference inequalities for the value function `V` on `[a, b]`. -/
theorem envelope_directional_ineq
    (hle : ∀ θ ∈ Icc a b, ∀ x : X, f x θ ≤ V θ)
    (hatt : ∀ θ ∈ Icc a b, V θ = f (xStar θ) θ)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Icc a b) (hθ₂ : θ₂ ∈ Icc a b) :
    f (xStar θ₁) θ₂ - f (xStar θ₁) θ₁ ≤ V θ₂ - V θ₁ ∧
      V θ₂ - V θ₁ ≤ f (xStar θ₂) θ₂ - f (xStar θ₂) θ₁ := by
  constructor
  · have h1 := hatt θ₁ hθ₁
    have h2 := hle θ₂ hθ₂ (xStar θ₁)
    linarith
  · have h1 := hatt θ₂ hθ₂
    have h2 := hle θ₁ hθ₁ (xStar θ₂)
    linarith

/-- Pointwise envelope theorem (Milgrom–Segal 2002, Theorem 1): at any interior point `θ ∈ (a, b)`
where `V` is differentiable and `s ↦ f (xStar θ) s` has derivative `fθ (xStar θ) θ`, the
derivative of `V` equals `fθ (xStar θ) θ`. -/
theorem envelope_hasDerivAt_of_differentiableAt
    (hle : ∀ θ ∈ Icc a b, ∀ x : X, f x θ ≤ V θ)
    (hatt : ∀ θ ∈ Icc a b, V θ = f (xStar θ) θ)
    {θ : ℝ} (hθ : θ ∈ Ioo a b)
    (hV_diff : DifferentiableAt ℝ V θ)
    (hf_diff : HasDerivAt (fun s => f (xStar θ) s) (fθ (xStar θ) θ) θ) :
    HasDerivAt V (fθ (xStar θ) θ) θ := by
  let g : ℝ → ℝ := fun s => V s - f (xStar θ) s
  have hg_min : IsLocalMin g θ := by
    refine Filter.Eventually.mono (Icc_mem_nhds hθ.1 hθ.2) fun s hs => ?_
    have hθ_icc : θ ∈ Icc a b := Ioo_subset_Icc_self hθ
    change g θ ≤ g s
    simp only [g, hatt θ hθ_icc, sub_self]
    exact sub_nonneg.mpr (hle s hs (xStar θ))
  have hg_deriv : HasDerivAt g (deriv V θ - fθ (xStar θ) θ) θ :=
    hV_diff.hasDerivAt.sub hf_diff
  have hzero : deriv V θ - fθ (xStar θ) θ = 0 := hg_min.hasDerivAt_eq_zero hg_deriv
  have heq : deriv V θ = fθ (xStar θ) θ := sub_eq_zero.mp hzero
  rw [← heq]
  exact hV_diff.hasDerivAt

/-- `deriv` form of `envelope_hasDerivAt_of_differentiableAt`. -/
theorem envelope_deriv_eq_of_differentiableAt
    (hle : ∀ θ ∈ Icc a b, ∀ x : X, f x θ ≤ V θ)
    (hatt : ∀ θ ∈ Icc a b, V θ = f (xStar θ) θ)
    {θ : ℝ} (hθ : θ ∈ Ioo a b)
    (hV_diff : DifferentiableAt ℝ V θ)
    (hf_diff : HasDerivAt (fun s => f (xStar θ) s) (fθ (xStar θ) θ) θ) :
    deriv V θ = fθ (xStar θ) θ :=
  (envelope_hasDerivAt_of_differentiableAt hle hatt hθ hV_diff hf_diff).deriv

/-- Almost-everywhere equality between `deriv V` and `s ↦ fθ (xStar s) s` on `Icc a b`. -/
lemma envelope_ae_deriv_eq (hab : a ≤ b)
    (hlip : ∀ x : X, LipschitzOnWith L (f x) (Icc a b))
    (hle : ∀ θ ∈ Icc a b, ∀ x : X, f x θ ≤ V θ)
    (hatt : ∀ θ ∈ Icc a b, V θ = f (xStar θ) θ)
    (hdiff : ∀ᵐ θ, θ ∈ Ioo a b → HasDerivAt (fun s => f (xStar θ) s) (fθ (xStar θ) θ) θ) :
    ∀ᵐ θ, θ ∈ Icc a b → deriv V θ = fθ (xStar θ) θ := by
  have hae_diff := envelope_ae_differentiableAt hab hlip hle hatt
  have ha : ∀ᵐ θ : ℝ, θ ≠ a := by simp [ae_iff, measure_singleton]
  have hb : ∀ᵐ θ : ℝ, θ ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hae_diff, hdiff, ha, hb] with θ hV hf hnea hneb hθ
  have hθ_oo : θ ∈ Ioo a b := ⟨lt_of_le_of_ne hθ.1 hnea.symm, lt_of_le_of_ne hθ.2 hneb⟩
  exact envelope_deriv_eq_of_differentiableAt hle hatt hθ_oo (hV hθ) (hf hθ_oo)

/-- Integral envelope theorem (Milgrom–Segal 2002, Theorem 2), a.e. differentiability version:
for every `θ₁, θ₂ ∈ [a, b]`, `s ↦ fθ (xStar s) s` is interval integrable on `θ₁..θ₂` and
`V θ₂ - V θ₁ = ∫ s in θ₁..θ₂, fθ (xStar s) s`. -/
theorem envelope_integral_sub_ae (hab : a ≤ b)
    (hlip : ∀ x : X, LipschitzOnWith L (f x) (Icc a b))
    (hle : ∀ θ ∈ Icc a b, ∀ x : X, f x θ ≤ V θ)
    (hatt : ∀ θ ∈ Icc a b, V θ = f (xStar θ) θ)
    (hdiff : ∀ᵐ θ, θ ∈ Ioo a b → HasDerivAt (fun s => f (xStar θ) s) (fθ (xStar θ) θ) θ)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Icc a b) (hθ₂ : θ₂ ∈ Icc a b) :
    IntervalIntegrable (fun s => fθ (xStar s) s) volume θ₁ θ₂ ∧
      V θ₂ - V θ₁ = ∫ s in θ₁..θ₂, fθ (xStar s) s := by
  have hac_ab : AbsolutelyContinuousOnInterval V a b :=
    envelope_absolutelyContinuousOnInterval hab hlip hle hatt
  have hsub : uIcc θ₁ θ₂ ⊆ uIcc a b := by
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc hθ₁ hθ₂
  have hac_12 : AbsolutelyContinuousOnInterval V θ₁ θ₂ := hac_ab.mono hsub
  have hint_deriv : IntervalIntegrable (deriv V) volume θ₁ θ₂ :=
    hac_12.intervalIntegrable_deriv
  have hae_eq : ∀ᵐ s, s ∈ uIoc θ₁ θ₂ → deriv V s = fθ (xStar s) s := by
    filter_upwards [envelope_ae_deriv_eq hab hlip hle hatt hdiff] with s hs hmem
    have hs_icc : s ∈ Icc a b := by
      rw [← uIcc_of_le hab]
      exact hsub (uIoc_subset_uIcc hmem)
    exact hs hs_icc
  have hint_fθ : IntervalIntegrable (fun s => fθ (xStar s) s) volume θ₁ θ₂ := by
    refine hint_deriv.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    exact hae_eq
  have heq_int : ∫ s in θ₁..θ₂, fθ (xStar s) s = ∫ s in θ₁..θ₂, deriv V s := by
    symm
    exact intervalIntegral.integral_congr_ae hae_eq
  refine ⟨hint_fθ, ?_⟩
  rw [heq_int, hac_12.integral_deriv_eq_sub]

/-- Integral envelope formula (Milgrom–Segal 2002, Theorem 2) anchored at `a`:
for every `θ ∈ [a, b]`, `V θ = V a + ∫ s in a..θ, fθ (xStar s) s`. -/
theorem envelope_integral_formula (hab : a ≤ b)
    (hlip : ∀ x : X, LipschitzOnWith L (f x) (Icc a b))
    (hle : ∀ θ ∈ Icc a b, ∀ x : X, f x θ ≤ V θ)
    (hatt : ∀ θ ∈ Icc a b, V θ = f (xStar θ) θ)
    (hdiff : ∀ θ ∈ Ioo a b, HasDerivAt (fun s => f (xStar θ) s) (fθ (xStar θ) θ) θ)
    {θ : ℝ} (hθ : θ ∈ Icc a b) :
    IntervalIntegrable (fun s => fθ (xStar s) s) volume a θ ∧
      V θ = V a + ∫ s in a..θ, fθ (xStar s) s := by
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  obtain ⟨hint, hsub⟩ := envelope_integral_sub_ae hab hlip hle hatt
    (Filter.Eventually.of_forall hdiff) ha_mem hθ
  exact ⟨hint, by linarith⟩

/-- At any interior point `θ ∈ (a, b)` where `s ↦ fθ (xStar s) s` is continuous, the value
function `V` is differentiable with derivative `fθ (xStar θ) θ` (without assuming `V` is
differentiable a priori). -/
theorem envelope_hasDerivAt_of_continuousAt (hab : a ≤ b)
    (hlip : ∀ x : X, LipschitzOnWith L (f x) (Icc a b))
    (hle : ∀ θ ∈ Icc a b, ∀ x : X, f x θ ≤ V θ)
    (hatt : ∀ θ ∈ Icc a b, V θ = f (xStar θ) θ)
    (hdiff : ∀ s ∈ Ioo a b, HasDerivAt (fun t => f (xStar s) t) (fθ (xStar s) s) s)
    {θ : ℝ} (hθ : θ ∈ Ioo a b)
    (hcont : ContinuousAt (fun s => fθ (xStar s) s) θ) :
    HasDerivAt V (fθ (xStar θ) θ) θ := by
  have hac := envelope_absolutelyContinuousOnInterval hab hlip hle hatt
  have hsub_aθ : uIcc a θ ⊆ uIcc a b := by
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self hθ)
  have hint : IntervalIntegrable (deriv V) volume a θ := (hac.mono hsub_aθ).intervalIntegrable_deriv
  have hint_ab : IntervalIntegrable (deriv V) volume a b := hac.intervalIntegrable_deriv
  have hmeas : StronglyMeasurableAtFilter (deriv V) (𝓝 θ) := by
    refine ⟨Ioc a b, Ioc_mem_nhds hθ.1 hθ.2, ?_⟩
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint_ab).aestronglyMeasurable
  have hae_eq : deriv V =ᶠ[𝓝 θ ⊓ ae volume] fun s => fθ (xStar s) s := by
    have hmem_nhds : Icc a b ∈ 𝓝 θ ⊓ ae volume := mem_inf_of_left (Icc_mem_nhds hθ.1 hθ.2)
    have hae_icc := envelope_ae_deriv_eq hab hlip hle hatt (Filter.Eventually.of_forall hdiff)
    filter_upwards [hae_icc.filter_mono inf_le_right, hmem_nhds] with s hs hs_icc
    exact hs hs_icc
  have htend : Tendsto (deriv V) (𝓝 θ ⊓ ae volume) (𝓝 (fθ (xStar θ) θ)) :=
    hcont.tendsto.mono_left inf_le_left |>.congr' hae_eq.symm
  have h_int_deriv := intervalIntegral.integral_hasDerivAt_of_tendsto_ae_right hint hmeas htend
  have h_add := h_int_deriv.const_add (V a)
  have h_ev_eq : (fun u => V a + ∫ x in a..u, deriv V x) =ᶠ[𝓝 θ] V := by
    refine Filter.Eventually.mono (Icc_mem_nhds hθ.1 hθ.2) fun u hu => ?_
    dsimp only
    have hac_au : AbsolutelyContinuousOnInterval V a u :=
      hac.mono (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab) hu)
    rw [hac_au.integral_deriv_eq_sub]
    ring
  exact h_add.congr_of_eventuallyEq h_ev_eq.symm

/-- Right-directional derivative of `V` at a point `θ ∈ [a, b)` where `s ↦ fθ (xStar s) s` is
right-continuous. -/
theorem envelope_hasDerivWithinAt_right (hab : a ≤ b)
    (hlip : ∀ x : X, LipschitzOnWith L (f x) (Icc a b))
    (hle : ∀ θ ∈ Icc a b, ∀ x : X, f x θ ≤ V θ)
    (hatt : ∀ θ ∈ Icc a b, V θ = f (xStar θ) θ)
    (hdiff : ∀ s ∈ Ioo a b, HasDerivAt (fun t => f (xStar s) t) (fθ (xStar s) s) s)
    {θ : ℝ} (hθ : θ ∈ Ico a b)
    (hcont : ContinuousWithinAt (fun s => fθ (xStar s) s) (Ici θ) θ) :
    HasDerivWithinAt V (fθ (xStar θ) θ) (Ici θ) θ := by
  have hac := envelope_absolutelyContinuousOnInterval hab hlip hle hatt
  have hsub_aθ : uIcc a θ ⊆ uIcc a b := by
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc (left_mem_Icc.mpr hab) (Ico_subset_Icc_self hθ)
  have hint : IntervalIntegrable (deriv V) volume a θ := (hac.mono hsub_aθ).intervalIntegrable_deriv
  have hint_ab : IntervalIntegrable (deriv V) volume a b := hac.intervalIntegrable_deriv
  have hmeas : StronglyMeasurableAtFilter (deriv V) (𝓝[>] θ) := by
    refine ⟨Ioc θ b, Ioc_mem_nhdsGT hθ.2, ?_⟩
    have hsub : Ioc θ b ⊆ Ioc a b := Ioc_subset_Ioc_left hθ.1
    exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint_ab).mono_set
      hsub).aestronglyMeasurable
  have hae_eq : deriv V =ᶠ[𝓝[>] θ ⊓ ae volume] fun s => fθ (xStar s) s := by
    have hmem_nhds : Ioc θ b ∈ 𝓝[>] θ ⊓ ae volume := mem_inf_of_left (Ioc_mem_nhdsGT hθ.2)
    have hae_icc := envelope_ae_deriv_eq hab hlip hle hatt (Filter.Eventually.of_forall hdiff)
    filter_upwards [hae_icc.filter_mono inf_le_right, hmem_nhds] with s hs hs_ioc
    exact hs ⟨le_trans hθ.1 hs_ioc.1.le, hs_ioc.2⟩
  have hcont_ioi : ContinuousWithinAt (fun s => fθ (xStar s) s) (Ioi θ) θ :=
    hcont.mono Ioi_subset_Ici_self
  have htend : Tendsto (deriv V) (𝓝[>] θ ⊓ ae volume) (𝓝 (fθ (xStar θ) θ)) :=
    hcont_ioi.tendsto.mono_left inf_le_left |>.congr' hae_eq.symm
  have h_int_deriv := intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right
    (s := Ici θ) (t := Ioi θ) hint hmeas htend
  have h_add := h_int_deriv.const_add (V a)
  have h_ev_eq : (fun u => V a + ∫ x in a..u, deriv V x) =ᶠ[𝓝[≥] θ] V := by
    refine Filter.Eventually.mono (Icc_mem_nhdsGE hθ.2) fun u hu => ?_
    dsimp only
    have hu_icc : u ∈ Icc a b := ⟨le_trans hθ.1 hu.1, hu.2⟩
    have hac_au : AbsolutelyContinuousOnInterval V a u :=
      hac.mono (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab) hu_icc)
    rw [hac_au.integral_deriv_eq_sub]
    ring
  refine h_add.congr_of_eventuallyEq h_ev_eq.symm ?_
  rw [(hac.mono hsub_aθ).integral_deriv_eq_sub]
  ring

/-- Left-directional derivative of `V` at a point `θ ∈ (a, b]` where `s ↦ fθ (xStar s) s` is
left-continuous. -/
theorem envelope_hasDerivWithinAt_left (hab : a ≤ b)
    (hlip : ∀ x : X, LipschitzOnWith L (f x) (Icc a b))
    (hle : ∀ θ ∈ Icc a b, ∀ x : X, f x θ ≤ V θ)
    (hatt : ∀ θ ∈ Icc a b, V θ = f (xStar θ) θ)
    (hdiff : ∀ s ∈ Ioo a b, HasDerivAt (fun t => f (xStar s) t) (fθ (xStar s) s) s)
    {θ : ℝ} (hθ : θ ∈ Ioc a b)
    (hcont : ContinuousWithinAt (fun s => fθ (xStar s) s) (Iic θ) θ) :
    HasDerivWithinAt V (fθ (xStar θ) θ) (Iic θ) θ := by
  have hac := envelope_absolutelyContinuousOnInterval hab hlip hle hatt
  have hsub_aθ : uIcc a θ ⊆ uIcc a b := by
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc (left_mem_Icc.mpr hab) (Ioc_subset_Icc_self hθ)
  have hint : IntervalIntegrable (deriv V) volume a θ := (hac.mono hsub_aθ).intervalIntegrable_deriv
  have hint_ab : IntervalIntegrable (deriv V) volume a b := hac.intervalIntegrable_deriv
  have hmeas : StronglyMeasurableAtFilter (deriv V) (𝓝[≤] θ) := by
    refine ⟨Ioc a θ, Ioc_mem_nhdsLE hθ.1, ?_⟩
    have hsub : Ioc a θ ⊆ Ioc a b := Ioc_subset_Ioc_right hθ.2
    exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint_ab).mono_set
      hsub).aestronglyMeasurable
  have hae_eq : deriv V =ᶠ[𝓝[≤] θ ⊓ ae volume] fun s => fθ (xStar s) s := by
    have hmem_nhds : Ioc a θ ∈ 𝓝[≤] θ ⊓ ae volume := mem_inf_of_left (Ioc_mem_nhdsLE hθ.1)
    have hae_icc := envelope_ae_deriv_eq hab hlip hle hatt (Filter.Eventually.of_forall hdiff)
    filter_upwards [hae_icc.filter_mono inf_le_right, hmem_nhds] with s hs hs_ioc
    exact hs ⟨hs_ioc.1.le, le_trans hs_ioc.2 hθ.2⟩
  have htend : Tendsto (deriv V) (𝓝[≤] θ ⊓ ae volume) (𝓝 (fθ (xStar θ) θ)) :=
    hcont.tendsto.mono_left inf_le_left |>.congr' hae_eq.symm
  have h_int_deriv := intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right
    (s := Iic θ) (t := Iic θ) hint hmeas htend
  have h_add := h_int_deriv.const_add (V a)
  have h_ev_eq : (fun u => V a + ∫ x in a..u, deriv V x) =ᶠ[𝓝[≤] θ] V := by
    refine Filter.Eventually.mono (Icc_mem_nhdsLE hθ.1) fun u hu => ?_
    dsimp only
    have hu_icc : u ∈ Icc a b := ⟨hu.1, le_trans hu.2 hθ.2⟩
    have hac_au : AbsolutelyContinuousOnInterval V a u :=
      hac.mono (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc (left_mem_Icc.mpr hab) hu_icc)
    rw [hac_au.integral_deriv_eq_sub]
    ring
  refine h_add.congr_of_eventuallyEq h_ev_eq.symm ?_
  rw [(hac.mono hsub_aθ).integral_deriv_eq_sub]
  ring

end EnvelopeTheorem

end PavanSegalToikkaDynamicMechanism
