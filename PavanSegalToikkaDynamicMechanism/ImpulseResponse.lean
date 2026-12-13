import PavanSegalToikkaDynamicMechanism.Envelope
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Impulse Response Functions, Pathwise Differentiation, and Theorem 1

This module formalizes the shock-representation dynamic environment, Impulse Response
Functions (IRFs), the Pathwise Differentiation Lemma, and Theorem 1 (Dynamic Envelope
Theorem, Continuation Envelope Formula, and Dynamic Revenue Equivalence) from:

  Alessandro Pavan, Ilya Segal, and Juuso Toikka (2014),
  "Dynamic Mechanism Design: A Myersonian Approach", Econometrica 82(2): 601–653.

## Conventions
Periods are indexed by `t : Fin T`, corresponding to 1-indexed periods `1, ..., T`,
so period `t` carries discount factor `δ ^ (t : ℕ)`.

## Main Results
- `irfMat`, `irfMat_of_gt`, `irfMat_forward_eq`: recursive backward and forward IRF characterizations.
- `irfMat_markov`, `pathIRF_markov`: Markov multiplicative chain rule
  `I_k^t = ∏_{s = k}^{t - 1} ∂_{θ_s} φ_{s + 1}`.
- `pathwise_differentiation_lemma`: `d/dθ_k θ_t = I_k^t` along realized shock paths.
- `pathwise_envelope_formula`, `finite_shock_envelope_formula`,
  `continuation_envelope_formula`, `dynamic_envelope_theorem`,
  `dynamic_envelope_theorem_of_dynamicIC`: Theorem 1 (Dynamic Envelope Theorem).
- `dynamic_revenue_equivalence`: Theorem 1 (Dynamic Revenue Equivalence).
-/

namespace PavanSegalToikkaDynamicMechanism

open MeasureTheory Set Filter Finset
open scoped NNReal Topology

section IRFMatrix

variable {T : ℕ}

/-- Impulse Response Function (IRF) generated recursively from the one-step transition
partial derivative matrix `A t s = ∂_{θ_s} φ_t`. -/
def irfMat (A : Fin T → Fin T → ℝ) (k t : Fin T) : ℝ :=
  if _htk : t < k then 0
  else if _hkt : k = t then 1
  else ∑ s : Fin T, if h : k ≤ s ∧ s < t then let _ := h; A t s * irfMat A k s else 0
termination_by t.val
decreasing_by
  exact h.2

@[simp]
lemma irfMat_of_lt (A : Fin T → Fin T → ℝ) {k t : Fin T} (h : t < k) :
    irfMat A k t = 0 := by
  conv_lhs => rw [irfMat]
  simp only [h, ↓reduceDIte]

@[simp]
lemma irfMat_self (A : Fin T → Fin T → ℝ) (k : Fin T) :
    irfMat A k k = 1 := by
  conv_lhs => rw [irfMat]
  simp only [lt_irrefl k, ↓reduceDIte]

lemma irfMat_of_gt (A : Fin T → Fin T → ℝ) {k t : Fin T} (h : k < t) :
    irfMat A k t = ∑ s ∈ Finset.Ico k t, A t s * irfMat A k s := by
  conv_lhs => rw [irfMat]
  simp only [not_lt_of_gt h, ↓reduceDIte, h.ne, dite_eq_ite]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]

/-- Nonnegativity of IRFs whenever one-step transition partial derivatives are nonnegative. -/
lemma irfMat_nonneg (A : Fin T → Fin T → ℝ) (k : Fin T)
    (hA : ∀ t s : Fin T, k ≤ s → s < t → 0 ≤ A t s) :
    ∀ t : Fin T, 0 ≤ irfMat A k t := by
  intro t
  induction htv : t.val using Nat.strong_induction_on generalizing t with
  | h n ih =>
    subst htv
    rcases lt_trichotomy t k with hlt | rfl | hgt
    · rw [irfMat_of_lt _ hlt]
    · rw [irfMat_self]; norm_num
    · rw [irfMat_of_gt _ hgt]
      refine Finset.sum_nonneg fun s hs => ?_
      rw [Finset.mem_Ico] at hs
      exact mul_nonneg (hA t s hs.1 hs.2) (ih s.val hs.2 s rfl)

/-- Forward recursive IRF characterization: `I_k^t = ∑_{s ∈ (k, t]} I_s^t * ∂_{θ_k} φ_s`. -/
theorem irfMat_forward_eq (A : Fin T → Fin T → ℝ) {k t : Fin T} (hkt : k < t) :
    irfMat A k t = ∑ s ∈ Finset.Ioc k t, irfMat A s t * A s k := by
  suffices hmain : ∀ n : ℕ, ∀ t' : Fin T, t'.val = n → k < t' →
      irfMat A k t' = ∑ s ∈ Finset.Ioc k t', irfMat A s t' * A s k from
    hmain t.val t rfl hkt
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t htv hkt
    subst htv
    rw [irfMat_of_gt _ hkt]
    have hIco_split : Finset.Ico k t = insert k (Finset.Ioo k t) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]
      omega
    have hk_not_Ioo : k ∉ Finset.Ioo k t := by simp
    rw [hIco_split, Finset.sum_insert hk_not_Ioo, irfMat_self, mul_one]
    have h_inner :
        ∑ s ∈ Finset.Ioo k t, A t s * irfMat A k s =
          ∑ s ∈ Finset.Ioo k t, A t s * ∑ r ∈ Finset.Ioc k s, irfMat A r s * A r k := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_Ioo] at hs
      rw [ih s.val hs.2 s rfl hs.1]
    rw [h_inner]
    simp_rw [Finset.mul_sum]
    have hswap :
        (∑ s ∈ Finset.Ioo k t, ∑ r ∈ Finset.Ioc k s, A t s * (irfMat A r s * A r k)) =
          ∑ r ∈ Finset.Ioo k t, ∑ s ∈ Finset.Ico r t, (A t s * irfMat A r s) * A r k := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_Ioc, Finset.mem_Ico] at hp ⊢
        exact ⟨⟨hp.2.1, lt_of_le_of_lt hp.2.2 hp.1.2⟩, hp.2.2, hp.1.2⟩
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_Ico, Finset.mem_Ioc] at hp ⊢
        exact ⟨⟨lt_of_lt_of_le hp.1.1 hp.2.1, hp.2.2⟩, hp.1.1, hp.2.1⟩
      · intro _ _; rfl
      · intro _ _; rfl
      · intro p _; ring
    rw [hswap]
    have hcollapse :
        (∑ r ∈ Finset.Ioo k t, ∑ s ∈ Finset.Ico r t, (A t s * irfMat A r s) * A r k) =
          ∑ r ∈ Finset.Ioo k t, irfMat A r t * A r k := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_Ioo] at hr
      rw [← Finset.sum_mul, irfMat_of_gt _ hr.2]
    rw [hcollapse]
    have hIoc_split : Finset.Ioc k t = insert t (Finset.Ioo k t) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]
      omega
    have ht_not_Ioo : t ∉ Finset.Ioo k t := by simp
    rw [hIoc_split, Finset.sum_insert ht_not_Ioo, irfMat_self, one_mul, add_comm]

/-- A transition derivative matrix `A` is Markov when only immediately adjacent steps
`s.val + 1 = t.val` can be nonzero. -/
def IsMarkovMatrix (A : Fin T → Fin T → ℝ) : Prop :=
  ∀ t s : Fin T, s.val + 1 ≠ t.val → A t s = 0

/-- Single-step Markov transition coefficient from `s` to `s + 1`. -/
def markovStep (A : Fin T → Fin T → ℝ) (s : Fin T) : ℝ :=
  if h : s.val + 1 < T then A ⟨s.val + 1, h⟩ s else 0

/-- Single-step Markov recursion: `I_k^t = ∂_{θ_{t-1}} φ_t * I_k^{t-1}` for `k < t`. -/
lemma irfMat_markov_step {A : Fin T → Fin T → ℝ} (hM : IsMarkovMatrix A)
    {k t : Fin T} (hkt : k < t) :
    let prev : Fin T := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
    irfMat A k t = A t prev * irfMat A k prev := by
  intro prev
  have hprev_mem : prev ∈ Finset.Ico k t := by
    rw [Finset.mem_Ico]
    have hkt_val : k.val < t.val := hkt
    exact ⟨Nat.le_sub_one_of_lt hkt_val, Nat.sub_lt (Nat.zero_lt_of_lt hkt_val) Nat.one_pos⟩
  rw [irfMat_of_gt _ hkt]
  refine Finset.sum_eq_single prev ?_ (fun h => False.elim (h hprev_mem))
  intro s hs hs_ne
  rw [Finset.mem_Ico] at hs
  have hne_val : s.val + 1 ≠ t.val := by
    intro heq
    apply hs_ne
    apply Fin.ext
    change s.val = t.val - 1
    omega
  rw [hM t s hne_val, zero_mul]

/-- Markov multiplicative chain rule: for Markov transitions and `k ≤ t`,
`I_k^t = ∏_{s ∈ [k, t)} ∂_{θ_s} φ_{s+1}`. -/
theorem irfMat_markov {A : Fin T → Fin T → ℝ} (hM : IsMarkovMatrix A)
    {k t : Fin T} (hkt : k ≤ t) :
    irfMat A k t = ∏ s ∈ Finset.Ico k t, markovStep A s := by
  suffices hmain : ∀ n : ℕ, ∀ t' : Fin T, t'.val = n → k ≤ t' →
      irfMat A k t' = ∏ s ∈ Finset.Ico k t', markovStep A s from
    hmain t.val t rfl hkt
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t htv hkt
    subst htv
    rcases eq_or_lt_of_le hkt with rfl | hlt
    · simp
    · let prev : Fin T := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
      have hkt_val : k.val < t.val := hlt
      have ht_pos : 0 < t.val := Nat.zero_lt_of_lt hkt_val
      have hk_prev : k ≤ prev := Nat.le_sub_one_of_lt hkt_val
      have hprev_lt : prev < t := Nat.sub_lt ht_pos Nat.one_pos
      have h_step := irfMat_markov_step hM hlt
      have ih_prev := ih prev.val hprev_lt prev rfl hk_prev
      have hIco_prev : Finset.Ico k t = insert prev (Finset.Ico k prev) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        change (k.val ≤ x.val ∧ x.val < t.val) ↔ (x = prev ∨ k.val ≤ x.val ∧ x.val < prev.val)
        rw [Fin.ext_iff]
        change _ ↔ (x.val = t.val - 1 ∨ k.val ≤ x.val ∧ x.val < t.val - 1)
        omega
      have hprev_not_in : prev ∉ Finset.Ico k prev := by simp
      have hmarkov_prev : markovStep A prev = A t prev := by
        have hlt_T : prev.val + 1 < T := by
          have : prev.val + 1 = t.val := Nat.sub_add_cancel (Nat.succ_le_of_lt ht_pos)
          rw [this]
          exact t.isLt
        simp only [markovStep, hlt_T, ↓reduceDIte]
        have heq_fin : (⟨prev.val + 1, hlt_T⟩ : Fin T) = t := by
          apply Fin.ext
          exact Nat.sub_add_cancel (Nat.succ_le_of_lt ht_pos)
        rw [heq_fin]
      rw [h_step, ih_prev, hIco_prev, Finset.prod_insert hprev_not_in, hmarkov_prev]

/-- Splitting the first Markov step: `I_k^t = I_{k+1}^t * ∂_{θ_k} φ_{k+1}` for `k < t`. -/
lemma irfMat_markov_split_bot {A : Fin T → Fin T → ℝ} (hM : IsMarkovMatrix A)
    {k t : Fin T} (hkt : k < t) :
    let next : Fin T := ⟨k.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hkt) t.isLt⟩
    irfMat A k t = irfMat A next t * markovStep A k := by
  intro next
  have hnext_le : next ≤ t := Nat.succ_le_of_lt hkt
  rw [irfMat_markov hM hkt.le, irfMat_markov hM hnext_le]
  have hIco_bot : Finset.Ico k t = insert k (Finset.Ico next t) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    change (k.val ≤ x.val ∧ x.val < t.val) ↔ (x = k ∨ k.val + 1 ≤ x.val ∧ x.val < t.val)
    rw [Fin.ext_iff]
    omega
  have hk_not_in : k ∉ Finset.Ico next t := by
    rw [Finset.mem_Ico]
    change ¬(k.val + 1 ≤ k.val ∧ k.val < t.val)
    omega
  rw [hIco_bot, Finset.prod_insert hk_not_in, mul_comm]

/-- Specialization of `irfMat` to a constant AR(1) persistence parameter `ρ`. -/
lemma irfMat_ar1 (ρ : ℝ) {k t : Fin T} (hkt : k ≤ t) :
    irfMat (fun t' s' : Fin T => if s'.val + 1 = t'.val then ρ else 0) k t =
      ρ ^ (t.val - k.val) := by
  let A : Fin T → Fin T → ℝ := fun t' s' => if s'.val + 1 = t'.val then ρ else 0
  have hM : IsMarkovMatrix A := by
    intro t' s' hne
    simp [A, hne]
  rw [irfMat_markov hM hkt]
  have hconst : ∀ s ∈ Finset.Ico k t, markovStep A s = ρ := by
    intro s hs
    rw [Finset.mem_Ico] at hs
    have hlt : s.val + 1 < T := lt_of_le_of_lt (Nat.succ_le_of_lt hs.2) t.isLt
    simp [markovStep, A, hlt]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  have hcard : (Finset.Ico k t).card = t.val - k.val := by
    rw [Fin.card_Ico]
  rw [hcard]

end IRFMatrix

section ShockRepresentation

variable {T : ℕ} {E X : Type*}

/-- Causality (non-anticipation) of a shock transition `φ`: period-`t` type depends only on
types realized prior to `t`. -/
def Causal (φ : Fin T → (Fin T → ℝ) → E → ℝ) : Prop :=
  ∀ t (θ θ' : Fin T → ℝ) e, (∀ j < t, θ j = θ' j) → φ t θ e = φ t θ' e

/-- Causality of an allocation rule: period-`t` allocation depends only on reports up to and
including `t`. -/
def CausalAlloc (x : Fin T → (Fin T → ℝ) → X) : Prop :=
  ∀ t (θ θ' : Fin T → ℝ), (∀ j ≤ t, θ j = θ' j) → x t θ = x t θ'

/-- Causality of a reporting strategy: period-`t` report depends only on true types up to `t`. -/
def CausalStrategy (σ : Fin T → (Fin T → ℝ) → ℝ) : Prop :=
  ∀ t (θ θ' : Fin T → ℝ), (∀ j ≤ t, θ j = θ' j) → σ t θ = σ t θ'

/-- A transition `φ` is Markov when period-`t` type depends only on `θ_{t-1}` and `ε_t`. -/
def MarkovTransition (φ : Fin T → (Fin T → ℝ) → E → ℝ) : Prop :=
  ∀ t (θ θ' : Fin T → ℝ) e,
    (∀ _h : 0 < t.val, θ ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ =
      θ' ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩) →
    φ t θ e = φ t θ' e

lemma MarkovTransition.causal {φ : Fin T → (Fin T → ℝ) → E → ℝ} (hM : MarkovTransition φ) :
    Causal φ := by
  intro t θ θ' e hprev
  apply hM t θ θ' e
  intro ht_pos
  exact hprev ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
    (Nat.sub_lt ht_pos Nat.one_pos)

/-- Iterative construction of the continuation type path starting at period `k` with past
history `θ_base`, period-`k` type `z`, and shocks `ε`. -/
def contTypePathStep (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (k : Fin T) (θ_base : Fin T → ℝ) (z : ℝ) (ε : Fin T → E) : ℕ → (Fin T → ℝ)
  | 0 => θ_base
  | n + 1 =>
    if hn : n < T then
      let t : Fin T := ⟨n, hn⟩
      let prev := contTypePathStep φ k θ_base z ε n
      let val := if t < k then θ_base t else if t = k then z else φ t prev (ε t)
      Function.update prev t val
    else contTypePathStep φ k θ_base z ε n

/-- Realized continuation type path from period `k` onward with past types `θ_base` (`< k`),
period-`k` type `z`, and shocks `ε`. -/
def contTypePath (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (k : Fin T) (θ_base : Fin T → ℝ) (z : ℝ) (ε : Fin T → E) : Fin T → ℝ :=
  contTypePathStep φ k θ_base z ε T

/-- Period-1 (`k = 0`) realized type path starting at initial type `θ₀`. -/
def typePath (φ : Fin T → (Fin T → ℝ) → E → ℝ) (hT : 0 < T)
    (θ₀ : ℝ) (ε : Fin T → E) : Fin T → ℝ :=
  contTypePath φ ⟨0, hT⟩ (fun _ => 0) θ₀ ε

lemma contTypePathStep_stable (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (k : Fin T) (θ_base : Fin T → ℝ) (z : ℝ) (ε : Fin T → E)
    {j : Fin T} {n : ℕ} (hjn : j.val < n) :
    contTypePathStep φ k θ_base z ε n j =
      contTypePathStep φ k θ_base z ε (j.val + 1) j := by
  induction n with
  | zero => exact absurd hjn (Nat.not_lt_zero _)
  | succ m ih =>
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjn) with hlt | heq
    · have ih_m := ih hlt
      rw [← ih_m]
      dsimp only [contTypePathStep]
      by_cases hm : m < T
      · simp only [hm, ↓reduceDIte]
        have hne : j ≠ ⟨m, hm⟩ := by
          intro h; apply Nat.ne_of_lt hlt; exact congrArg Fin.val h
        exact Function.update_of_ne hne _ _
      · simp only [hm, ↓reduceDIte]
    · have heq' : j.val + 1 = m + 1 := by omega
      rw [heq']

lemma contTypePath_eq_step_succ (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (k : Fin T) (θ_base : Fin T → ℝ) (z : ℝ) (ε : Fin T → E) (t : Fin T) :
    contTypePath φ k θ_base z ε t = contTypePathStep φ k θ_base z ε (t.val + 1) t :=
  contTypePathStep_stable φ k θ_base z ε t.isLt

lemma contTypePath_prefix_agree (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (k : Fin T) (θ_base : Fin T → ℝ) (z : ℝ) (ε : Fin T → E) (t : Fin T) :
    ∀ j < t, contTypePathStep φ k θ_base z ε t.val j = contTypePath φ k θ_base z ε j := by
  intro j hjt
  rw [contTypePath_eq_step_succ, contTypePathStep_stable φ k θ_base z ε hjt]

lemma contTypePath_of_lt (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (k : Fin T) (θ_base : Fin T → ℝ) (z : ℝ) (ε : Fin T → E)
    {t : Fin T} (htk : t < k) :
    contTypePath φ k θ_base z ε t = θ_base t := by
  rw [contTypePath_eq_step_succ]
  dsimp only [contTypePathStep]
  simp only [t.isLt, ↓reduceDIte]
  have hfin : (⟨t.val, t.isLt⟩ : Fin T) = t := Fin.ext rfl
  simp [hfin, htk]

lemma contTypePath_self (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (k : Fin T) (θ_base : Fin T → ℝ) (z : ℝ) (ε : Fin T → E) :
    contTypePath φ k θ_base z ε k = z := by
  rw [contTypePath_eq_step_succ]
  dsimp only [contTypePathStep]
  simp only [k.isLt, ↓reduceDIte]
  have hfin : (⟨k.val, k.isLt⟩ : Fin T) = k := Fin.ext rfl
  simp [hfin]

lemma contTypePath_of_gt {φ : Fin T → (Fin T → ℝ) → E → ℝ} (hφ : Causal φ)
    (k : Fin T) (θ_base : Fin T → ℝ) (z : ℝ) (ε : Fin T → E)
    {t : Fin T} (hkt : k < t) :
    contTypePath φ k θ_base z ε t = φ t (contTypePath φ k θ_base z ε) (ε t) := by
  rw [contTypePath_eq_step_succ]
  dsimp only [contTypePathStep]
  simp only [t.isLt, ↓reduceDIte]
  have hfin : (⟨t.val, t.isLt⟩ : Fin T) = t := Fin.ext rfl
  rw [Function.update_self]
  simp only [hfin, not_lt_of_gt hkt, ↓reduceIte, hkt.ne']
  exact hφ t _ _ (ε t) (contTypePath_prefix_agree φ k θ_base z ε t)

@[simp]
lemma typePath_zero (φ : Fin T → (Fin T → ℝ) → E → ℝ) (hT : 0 < T)
    (θ₀ : ℝ) (ε : Fin T → E) :
    typePath φ hT θ₀ ε ⟨0, hT⟩ = θ₀ :=
  contTypePath_self φ ⟨0, hT⟩ (fun _ => 0) θ₀ ε

lemma typePath_of_pos {φ : Fin T → (Fin T → ℝ) → E → ℝ} (hφ : Causal φ)
    (hT : 0 < T) (θ₀ : ℝ) (ε : Fin T → E) {t : Fin T} (ht : 0 < t.val) :
    typePath φ hT θ₀ ε t = φ t (typePath φ hT θ₀ ε) (ε t) :=
  contTypePath_of_gt hφ ⟨0, hT⟩ (fun _ => 0) θ₀ ε ht

/-- In a Markov transition system, continuation paths from `k` onward do not depend on the
past history `θ_base`. -/
lemma contTypePath_markov_indep {φ : Fin T → (Fin T → ℝ) → E → ℝ}
    (hM : MarkovTransition φ) (k : Fin T) (θ_base θ_base' : Fin T → ℝ)
    (z : ℝ) (ε : Fin T → E) :
    ∀ t : Fin T, k ≤ t →
      contTypePath φ k θ_base z ε t = contTypePath φ k θ_base' z ε t := by
  intro t
  induction htv : t.val using Nat.strong_induction_on generalizing t with
  | h n ih =>
    subst htv
    intro hkt
    rcases eq_or_lt_of_le hkt with rfl | hlt
    · rw [contTypePath_self, contTypePath_self]
    · rw [contTypePath_of_gt hM.causal k θ_base z ε hlt,
          contTypePath_of_gt hM.causal k θ_base' z ε hlt]
      refine hM t _ _ (ε t) fun ht_pos => ?_
      let prev : Fin T := ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
      have hlt_prev : prev < t := Nat.sub_lt ht_pos Nat.one_pos
      have hk_prev : k ≤ prev := Nat.le_sub_one_of_lt hlt
      exact ih prev.val hlt_prev prev rfl hk_prev

/-- Consistency of continuation paths: resetting at period `m ≥ k` to `θ m` reproduces `θ`. -/
lemma contTypePath_self_idem {φ : Fin T → (Fin T → ℝ) → E → ℝ} (hφ : Causal φ)
    (k : Fin T) (θ_base : Fin T → ℝ) (z : ℝ) (ε : Fin T → E)
    {m : Fin T} (hkm : k ≤ m) :
    let θ := contTypePath φ k θ_base z ε
    contTypePath φ m θ (θ m) ε = θ := by
  intro θ
  ext t
  induction htv : t.val using Nat.strong_induction_on generalizing t with
  | h n ih =>
    subst htv
    rcases lt_trichotomy t m with htm | htm_eq | hmt
    · exact contTypePath_of_lt φ m θ (θ m) ε htm
    · rw [htm_eq]; exact contTypePath_self φ m θ (θ m) ε
    · rw [contTypePath_of_gt hφ m θ (θ m) ε hmt]
      dsimp only [θ]
      rw [contTypePath_of_gt hφ k θ_base z ε (lt_of_le_of_lt hkm hmt)]
      exact hφ t _ _ (ε t) fun j hj => ih j.val hj j rfl

/-- Partial derivative of `φ_t` with respect to period-`s` type along path `θ`. -/
noncomputable def partialDerivTransition (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (t s : Fin T) (θ : Fin T → ℝ) (e : E) : ℝ :=
  deriv (fun r => φ t (Function.update θ s r) e) (θ s)

/-- Pathwise Impulse Response Function `I_k^t` along path `(θ, ε)`. -/
noncomputable def pathIRF (φ : Fin T → (Fin T → ℝ) → E → ℝ)
    (θ : Fin T → ℝ) (ε : Fin T → E) (k t : Fin T) : ℝ :=
  irfMat (fun t' s' => partialDerivTransition φ t' s' θ (ε t')) k t

lemma partialDerivTransition_causal_zero {φ : Fin T → (Fin T → ℝ) → E → ℝ}
    (hφ : Causal φ) {t s : Fin T} (hts : t ≤ s) (θ : Fin T → ℝ) (e : E) :
    partialDerivTransition φ t s θ e = 0 := by
  have hconst : (fun r => φ t (Function.update θ s r) e) = fun _ => φ t θ e := by
    ext r
    refine hφ t _ _ e fun j hj => ?_
    have hne : j ≠ s := ne_of_lt (lt_of_lt_of_le hj hts)
    exact Function.update_of_ne hne r θ
  simp [partialDerivTransition, hconst]

lemma partialDerivTransition_markov {φ : Fin T → (Fin T → ℝ) → E → ℝ}
    (hM : MarkovTransition φ) (θ : Fin T → ℝ) (ε : Fin T → E) :
    IsMarkovMatrix (fun t s => partialDerivTransition φ t s θ (ε t)) := by
  intro t s hne
  have hconst : (fun r => φ t (Function.update θ s r) (ε t)) = fun _ => φ t θ (ε t) := by
    ext r
    refine hM t _ _ (ε t) fun ht_pos => ?_
    have hne_fin : (⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ : Fin T) ≠ s := by
      intro heq
      apply hne
      have : s.val = t.val - 1 := (congrArg Fin.val heq).symm
      omega
    exact Function.update_of_ne hne_fin r θ
  simp [partialDerivTransition, hconst]

/-- Markov multiplicative chain rule for `pathIRF`. -/
theorem pathIRF_markov {φ : Fin T → (Fin T → ℝ) → E → ℝ}
    (hM : MarkovTransition φ) (θ : Fin T → ℝ) (ε : Fin T → E)
    {k t : Fin T} (hkt : k ≤ t) :
    pathIRF φ θ ε k t =
      ∏ s ∈ Finset.Ico k t,
        markovStep (fun t' s' => partialDerivTransition φ t' s' θ (ε t')) s :=
  irfMat_markov (partialDerivTransition_markov hM θ ε) hkt

/-- Helper: partial derivative equals directional Fréchet derivative on coordinate basis vector. -/
lemma fderiv_single_eq_partialDerivTransition {φ : Fin T → (Fin T → ℝ) → E → ℝ}
    {t s : Fin T} {θ : Fin T → ℝ} {e : E}
    (hdiff : DifferentiableAt ℝ (fun u => φ t u e) θ) :
    fderiv ℝ (fun u => φ t u e) θ (Pi.single s 1) =
      partialDerivTransition φ t s θ e := by
  have hupd : HasFDerivAt (Function.update θ s)
      (.pi (Pi.single s (.id ℝ ℝ))) (θ s) := hasFDerivAt_update θ (θ s)
  have hf_at : HasFDerivAt (fun u => φ t u e)
      (fderiv ℝ (fun u => φ t u e) θ) (Function.update θ s (θ s)) := by
    rw [Function.update_eq_self]
    exact hdiff.hasFDerivAt
  have hcomp : HasFDerivAt (fun r => φ t (Function.update θ s r) e)
      ((fderiv ℝ (fun u => φ t u e) θ).comp (.pi (Pi.single s (.id ℝ ℝ)))) (θ s) :=
    hf_at.comp (θ s) hupd
  have hderiv := hcomp.hasDerivAt
  have hvec : ((fderiv ℝ (fun u => φ t u e) θ).comp (.pi (Pi.single s (.id ℝ ℝ)))) 1 =
      fderiv ℝ (fun u => φ t u e) θ (Pi.single s 1) := by
    simp only [ContinuousLinearMap.comp_apply]
    congr 1
    ext j
    rcases eq_or_ne j s with rfl | hne
    · simp
    · simp [hne]
  rw [hvec] at hderiv
  exact hderiv.deriv.symm

/-- **Pathwise Differentiation Lemma** (Pavan, Segal & Toikka 2014):
Along any shock path `ε`, the derivative of `θ_t` with respect to period-`k` type `θ_k`
equals the pathwise Impulse Response Function `I_k^t`. -/
theorem pathwise_differentiation_lemma {φ : Fin T → (Fin T → ℝ) → E → ℝ}
    (hφ : Causal φ) (k : Fin T) (θ_base : Fin T → ℝ) (z₀ : ℝ) (ε : Fin T → E)
    (hdiff : ∀ t : Fin T, k < t →
      DifferentiableAt ℝ (fun u => φ t u (ε t)) (contTypePath φ k θ_base z₀ ε)) :
    ∀ t : Fin T,
      HasDerivAt (fun z => contTypePath φ k θ_base z ε t)
        (pathIRF φ (contTypePath φ k θ_base z₀ ε) ε k t) z₀ := by
  set θ₀ := contTypePath φ k θ_base z₀ ε
  let A : Fin T → Fin T → ℝ := fun t' s' => partialDerivTransition φ t' s' θ₀ (ε t')
  suffices h : ∀ n : ℕ, ∀ t : Fin T, t.val < n →
      HasDerivAt (fun z => contTypePath φ k θ_base z ε t) (irfMat A k t) z₀ by
    intro t
    exact h T t t.isLt
  intro n
  induction n with
  | zero =>
    intro t ht
    exact absurd ht (Nat.not_lt_zero _)
  | succ m ih =>
    intro t ht
    rcases lt_trichotomy t k with hlt | htk_eq | hgt
    · rw [irfMat_of_lt _ hlt]
      have hconst : (fun z => contTypePath φ k θ_base z ε t) = fun _ => θ_base t := by
        ext z; exact contTypePath_of_lt φ k θ_base z ε hlt
      rw [hconst]
      exact hasDerivAt_const z₀ (θ_base t)
    · rw [htk_eq, irfMat_self]
      have hid : (fun z => contTypePath φ k θ_base z ε k) = id := by
        ext z; exact contTypePath_self φ k θ_base z ε
      rw [hid]
      exact hasDerivAt_id z₀
    · let w : ℝ → Fin T → ℝ := fun z j =>
        if j < t then contTypePath φ k θ_base z ε j else θ₀ j
      let v : Fin T → ℝ := fun j => if j < t then irfMat A k j else 0
      have hw_z₀ : w z₀ = θ₀ := by
        ext j
        dsimp [w]
        split_ifs <;> rfl
      have hw_deriv : HasDerivAt w v z₀ := by
        rw [hasDerivAt_pi]
        intro j
        dsimp [w, v]
        split_ifs with hjt
        · exact ih j (lt_of_lt_of_le hjt (Nat.lt_succ_iff.mp ht))
        · exact hasDerivAt_const z₀ (θ₀ j)
      have hφ_fderiv : HasFDerivAt (fun u => φ t u (ε t))
          (fderiv ℝ (fun u => φ t u (ε t)) θ₀) (w z₀) := by
        rw [hw_z₀]
        exact (hdiff t hgt).hasFDerivAt
      have hcomp := hφ_fderiv.comp_hasDerivAt z₀ hw_deriv
      have heq_fun : (fun z => contTypePath φ k θ_base z ε t) = fun z => φ t (w z) (ε t) := by
        ext z
        rw [contTypePath_of_gt hφ k θ_base z ε hgt]
        refine hφ t _ _ (ε t) fun j hj => ?_
        simp [w, hj]
      have hv_sum : v = ∑ j : Fin T, v j • Pi.single j (1 : ℝ) := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      have hderiv_val :
          fderiv ℝ (fun u => φ t u (ε t)) θ₀ v = irfMat A k t := by
        conv_lhs => rw [hv_sum]
        rw [map_sum]
        simp_rw [map_smul, smul_eq_mul]
        have hterm : ∀ j : Fin T,
            v j * fderiv ℝ (fun u => φ t u (ε t)) θ₀ (Pi.single j 1) =
              if j ∈ Finset.Ico k t then A t j * irfMat A k j else 0 := by
          intro j
          rw [fderiv_single_eq_partialDerivTransition (hdiff t hgt)]
          dsimp [v, A]
          by_cases hjt : j < t
          · by_cases hjk : k ≤ j
            · have hmem : j ∈ Finset.Ico k t := Finset.mem_Ico.mpr ⟨hjk, hjt⟩
              simp [hjt, hmem, mul_comm]
            · have hlt_jk : j < k := lt_of_not_ge hjk
              have hnot : j ∉ Finset.Ico k t := by simp [hjk]
              simp [hjt, hlt_jk, hnot]
          · have hnot : j ∉ Finset.Ico k t := by simp [hjt]
            simp [hjt, hnot]
        simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
        rw [irfMat_of_gt _ hgt]
      rw [heq_fun]
      rw [← hderiv_val]
      exact hcomp

/-- Specialization of `pathwise_differentiation_lemma` to `typePath` (`k = 0`). -/
theorem pathwise_differentiation_lemma_typePath {φ : Fin T → (Fin T → ℝ) → E → ℝ}
    (hφ : Causal φ) (hT : 0 < T) (θ₀ : ℝ) (ε : Fin T → E)
    (hdiff : ∀ t : Fin T, 0 < t.val →
      DifferentiableAt ℝ (fun u => φ t u (ε t)) (typePath φ hT θ₀ ε)) :
    ∀ t : Fin T,
      HasDerivAt (fun z => typePath φ hT z ε t)
        (pathIRF φ (typePath φ hT θ₀ ε) ε ⟨0, hT⟩ t) θ₀ :=
  pathwise_differentiation_lemma hφ ⟨0, hT⟩ (fun _ => 0) θ₀ ε hdiff

end ShockRepresentation

section DynamicEnvironmentAndTheorem1

variable {T : ℕ} {X E : Type*}

/-- Finite-horizon dynamic mechanism design environment in shock representation. -/
structure DynamicEnv (T : ℕ) (X E : Type*) where
  δ : ℝ
  φ : Fin T → (Fin T → ℝ) → E → ℝ
  u : Fin T → ℝ → X → ℝ
  uθ : Fin T → ℝ → X → ℝ

/-- Direct dynamic mechanism consisting of allocation rule `alloc` and transfer rule `transfer`. -/
structure DynamicMechanism (T : ℕ) (X : Type*) where
  alloc : Fin T → (Fin T → ℝ) → X
  transfer : (Fin T → ℝ) → ℝ

/-- Period-0 (total) pathwise quasilinear payoff of true type path `θ` and report path `r`. -/
def pathPayoff (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (θ r : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, env.δ ^ (t : ℕ) * env.u t (θ t) (mech.alloc t r) - mech.transfer r

/-- Period-`k` continuation pathwise quasilinear payoff (discounted from period `k`) given
continuation transfer function `p_cont`. -/
def contPayoff (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (k : Fin T) (p_cont : (Fin T → ℝ) → ℝ) (θ r : Fin T → ℝ) : ℝ :=
  ∑ t ∈ Finset.Ici k, env.δ ^ (t.val - k.val) * env.u t (θ t) (mech.alloc t r) - p_cont r

/-- Period-`k` continuation gross surplus (excluding transfers). -/
def contSurplus (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (k : Fin T) (θ r : Fin T → ℝ) : ℝ :=
  ∑ t ∈ Finset.Ici k, env.δ ^ (t.val - k.val) * env.u t (θ t) (mech.alloc t r)

/-- Total period-0 gross surplus (excluding transfers). -/
def pathSurplus (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (θ r : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, env.δ ^ (t : ℕ) * env.u t (θ t) (mech.alloc t r)

lemma contPayoff_zero_eq_pathPayoff (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (hT : 0 < T) (θ r : Fin T → ℝ) :
    contPayoff env mech ⟨0, hT⟩ mech.transfer θ r = pathPayoff env mech θ r := by
  have hIci : Finset.Ici (⟨0, hT⟩ : Fin T) = Finset.univ := by
    ext t; simp [Fin.le_def]
  simp [contPayoff, pathPayoff, hIci]

/-- Pathwise derivative of continuation payoff with respect to current type `θ_k = z`
holding the report path `r` fixed. -/
lemma hasDerivAt_contPayoff (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (k : Fin T) (p_cont : (Fin T → ℝ) → ℝ) (θ_base r : Fin T → ℝ)
    (z₀ : ℝ) (ε : Fin T → E)
    (hφ : Causal env.φ)
    (hφ_diff : ∀ t : Fin T, k < t →
      DifferentiableAt ℝ (fun u => env.φ t u (ε t)) (contTypePath env.φ k θ_base z₀ ε))
    (hu_diff : ∀ t ∈ Finset.Ici k,
      HasDerivAt (fun θt => env.u t θt (mech.alloc t r))
        (env.uθ t (contTypePath env.φ k θ_base z₀ ε t) (mech.alloc t r))
        (contTypePath env.φ k θ_base z₀ ε t)) :
    HasDerivAt
      (fun z => contPayoff env mech k p_cont (contTypePath env.φ k θ_base z ε) r)
      (∑ t ∈ Finset.Ici k,
        env.δ ^ (t.val - k.val) *
          env.uθ t (contTypePath env.φ k θ_base z₀ ε t) (mech.alloc t r) *
          pathIRF env.φ (contTypePath env.φ k θ_base z₀ ε) ε k t)
      z₀ := by
  have hpath := pathwise_differentiation_lemma hφ k θ_base z₀ ε hφ_diff
  have hsum :
      HasDerivAt
        (fun z => ∑ t ∈ Finset.Ici k,
          env.δ ^ (t.val - k.val) *
            env.u t (contTypePath env.φ k θ_base z ε t) (mech.alloc t r))
        (∑ t ∈ Finset.Ici k,
          env.δ ^ (t.val - k.val) *
            (env.uθ t (contTypePath env.φ k θ_base z₀ ε t) (mech.alloc t r) *
              pathIRF env.φ (contTypePath env.φ k θ_base z₀ ε) ε k t))
        z₀ := by
    refine HasDerivAt.fun_sum fun t ht => ?_
    exact ((hu_diff t ht).comp z₀ (hpath t)).const_mul (env.δ ^ (t.val - k.val))
  have heq_deriv :
      (∑ t ∈ Finset.Ici k,
        env.δ ^ (t.val - k.val) *
          (env.uθ t (contTypePath env.φ k θ_base z₀ ε t) (mech.alloc t r) *
            pathIRF env.φ (contTypePath env.φ k θ_base z₀ ε) ε k t)) =
      (∑ t ∈ Finset.Ici k,
        env.δ ^ (t.val - k.val) *
          env.uθ t (contTypePath env.φ k θ_base z₀ ε t) (mech.alloc t r) *
          pathIRF env.φ (contTypePath env.φ k θ_base z₀ ε) ε k t) := by
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [heq_deriv] at hsum
  exact hsum.sub_const (p_cont r)

/-- **Pathwise Dynamic Envelope Formula**: for a fixed shock realization `ε` and period `k`,
if mimicking report `r = z` maximizes continuation payoff over `r ∈ [a, b]` with uniform
derivative bound `L`, then `V_path` satisfies the IRF integral envelope formula. -/
theorem pathwise_envelope_formula (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (k : Fin T) (p_cont : (Fin T → ℝ) → ℝ) (θ_base : Fin T → ℝ) (ε : Fin T → E)
    {a b : ℝ} (hab : a ≤ b) {L : ℝ≥0}
    (hφ : Causal env.φ)
    (hφ_cont : ∀ t ∈ Finset.Ici k,
      ContinuousOn (fun z => contTypePath env.φ k θ_base z ε t) (Icc a b))
    (hu_cont : ∀ r ∈ Icc a b, ∀ t ∈ Finset.Ici k,
      ContinuousOn (fun θt => env.u t θt (mech.alloc t (contTypePath env.φ k θ_base r ε)))
        ((fun z => contTypePath env.φ k θ_base z ε t) '' Icc a b))
    (hφ_diff : ∀ z ∈ Ioo a b, ∀ t : Fin T, k < t →
      DifferentiableAt ℝ (fun u => env.φ t u (ε t)) (contTypePath env.φ k θ_base z ε))
    (hu_diff : ∀ r ∈ Icc a b, ∀ z ∈ Ioo a b, ∀ t ∈ Finset.Ici k,
      HasDerivAt (fun θt => env.u t θt (mech.alloc t (contTypePath env.φ k θ_base r ε)))
        (env.uθ t (contTypePath env.φ k θ_base z ε t)
          (mech.alloc t (contTypePath env.φ k θ_base r ε)))
        (contTypePath env.φ k θ_base z ε t))
    (hbound : ∀ r ∈ Icc a b, ∀ z ∈ Ioo a b,
      |∑ t ∈ Finset.Ici k,
        env.δ ^ (t.val - k.val) *
          env.uθ t (contTypePath env.φ k θ_base z ε t)
            (mech.alloc t (contTypePath env.φ k θ_base r ε)) *
          pathIRF env.φ (contTypePath env.φ k θ_base z ε) ε k t| ≤ (L : ℝ))
    (hic : ∀ z ∈ Icc a b, ∀ r ∈ Icc a b,
      contPayoff env mech k p_cont (contTypePath env.φ k θ_base z ε)
        (contTypePath env.φ k θ_base r ε) ≤
      contPayoff env mech k p_cont (contTypePath env.φ k θ_base z ε)
        (contTypePath env.φ k θ_base z ε))
    {z : ℝ} (hz : z ∈ Icc a b) :
    let V_path := fun s =>
      contPayoff env mech k p_cont (contTypePath env.φ k θ_base s ε)
        (contTypePath env.φ k θ_base s ε)
    let D_path := fun s =>
      ∑ t ∈ Finset.Ici k,
        env.δ ^ (t.val - k.val) *
          env.uθ t (contTypePath env.φ k θ_base s ε t)
            (mech.alloc t (contTypePath env.φ k θ_base s ε)) *
          pathIRF env.φ (contTypePath env.φ k θ_base s ε) ε k t
    IntervalIntegrable D_path volume a z ∧ V_path z = V_path a + ∫ s in a..z, D_path s := by
  intro V_path D_path
  let f : Icc a b → ℝ → ℝ := fun r s =>
    contPayoff env mech k p_cont (contTypePath env.φ k θ_base s ε)
      (contTypePath env.φ k θ_base r.1 ε)
  let fθ : Icc a b → ℝ → ℝ := fun r s =>
    ∑ t ∈ Finset.Ici k,
      env.δ ^ (t.val - k.val) *
        env.uθ t (contTypePath env.φ k θ_base s ε t)
          (mech.alloc t (contTypePath env.φ k θ_base r.1 ε)) *
        pathIRF env.φ (contTypePath env.φ k θ_base s ε) ε k t
  have hf_cont : ∀ r : Icc a b, ContinuousOn (f r) (Icc a b) := by
    intro r
    refine (continuousOn_finsetSum (Finset.Ici k) fun t ht => ?_).sub continuousOn_const
    refine continuousOn_const.mul ?_
    exact (hu_cont r.1 r.2 t ht).comp (hφ_cont t ht) (Set.mapsTo_image _ _)
  have hf_deriv : ∀ r : Icc a b, ∀ s ∈ Ioo a b, HasDerivAt (f r) (fθ r s) s := by
    intro r s hs
    exact hasDerivAt_contPayoff env mech k p_cont θ_base (contTypePath env.φ k θ_base r.1 ε) s ε
      hφ (hφ_diff s hs) (hu_diff r.1 r.2 s hs)
  have hlip : ∀ r : Icc a b, LipschitzOnWith L (f r) (Icc a b) :=
    equiLipschitz_of_hasDerivAt_bound hf_cont hf_deriv fun r s hs => hbound r.1 r.2 s hs
  let xStar : ℝ → Icc a b := fun s =>
    if hs : s ∈ Icc a b then ⟨s, hs⟩ else ⟨a, left_mem_Icc.mpr hab⟩
  have hxStar_val : ∀ s ∈ Icc a b, (xStar s : ℝ) = s := fun s hs => by
    simp only [xStar, hs, ↓reduceDIte]
  have hle : ∀ s ∈ Icc a b, ∀ r : Icc a b, f r s ≤ V_path s :=
    fun s hs r => hic s hs r.1 r.2
  have hatt : ∀ s ∈ Icc a b, V_path s = f (xStar s) s := by
    intro s hs
    dsimp [f, V_path]
    rw [hxStar_val s hs]
  have hf_xstar_deriv : ∀ s ∈ Ioo a b, HasDerivAt (fun t => f (xStar s) t) (fθ (xStar s) s) s :=
    fun s hs => hf_deriv (xStar s) s hs
  have h_env := envelope_integral_formula hab hlip hle hatt hf_xstar_deriv hz
  have hsub_uIoc : uIoc a z ⊆ Icc a b := by
    rw [uIoc_of_le hz.1]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hz.2)
  have hd_eq : ∀ᵐ s, s ∈ uIoc a z → fθ (xStar s) s = D_path s := by
    refine Filter.Eventually.of_forall fun s hs => ?_
    have hs_icc := hsub_uIoc hs
    dsimp [fθ, D_path]
    rw [hxStar_val s hs_icc]
  have hint : IntervalIntegrable D_path volume a z := by
    refine h_env.1.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    exact hd_eq
  refine ⟨hint, ?_⟩
  rw [h_env.2, intervalIntegral.integral_congr_ae hd_eq]

/-- **Finite-Shock Dynamic Envelope Formula**: for a discrete shock distribution `(Ω, w)`
supported on a finite set `Ωs`, the expected continuation payoff satisfies the dynamic
envelope formula. -/
theorem finite_shock_envelope_formula {Ω : Type*} (Ωs : Finset Ω) (w : Ω → ℝ)
    (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (k : Fin T) (p_cont : (Fin T → ℝ) → ℝ) (θ_base : Fin T → ℝ) (ε : Ω → Fin T → E)
    {a b : ℝ} (hab : a ≤ b) {L : ℝ≥0}
    (hw_nonneg : ∀ ω ∈ Ωs, 0 ≤ w ω)
    (hφ : Causal env.φ)
    (hφ_cont : ∀ ω ∈ Ωs, ∀ t ∈ Finset.Ici k,
      ContinuousOn (fun z => contTypePath env.φ k θ_base z (ε ω) t) (Icc a b))
    (hu_cont : ∀ ω ∈ Ωs, ∀ r ∈ Icc a b, ∀ t ∈ Finset.Ici k,
      ContinuousOn (fun θt => env.u t θt (mech.alloc t (contTypePath env.φ k θ_base r (ε ω))))
        ((fun z => contTypePath env.φ k θ_base z (ε ω) t) '' Icc a b))
    (hφ_diff : ∀ ω ∈ Ωs, ∀ z ∈ Ioo a b, ∀ t : Fin T, k < t →
      DifferentiableAt ℝ (fun u => env.φ t u (ε ω t)) (contTypePath env.φ k θ_base z (ε ω)))
    (hu_diff : ∀ ω ∈ Ωs, ∀ r ∈ Icc a b, ∀ z ∈ Ioo a b, ∀ t ∈ Finset.Ici k,
      HasDerivAt (fun θt => env.u t θt (mech.alloc t (contTypePath env.φ k θ_base r (ε ω))))
        (env.uθ t (contTypePath env.φ k θ_base z (ε ω) t)
          (mech.alloc t (contTypePath env.φ k θ_base r (ε ω))))
        (contTypePath env.φ k θ_base z (ε ω) t))
    (hbound : ∀ r ∈ Icc a b, ∀ z ∈ Ioo a b,
      |∑ ω ∈ Ωs, w ω * ∑ t ∈ Finset.Ici k,
        env.δ ^ (t.val - k.val) *
          env.uθ t (contTypePath env.φ k θ_base z (ε ω) t)
            (mech.alloc t (contTypePath env.φ k θ_base r (ε ω))) *
          pathIRF env.φ (contTypePath env.φ k θ_base z (ε ω)) (ε ω) k t| ≤ (L : ℝ))
    (hic : ∀ z ∈ Icc a b, ∀ r ∈ Icc a b,
      (∑ ω ∈ Ωs, w ω * contPayoff env mech k p_cont (contTypePath env.φ k θ_base z (ε ω))
        (contTypePath env.φ k θ_base r (ε ω))) ≤
      (∑ ω ∈ Ωs, w ω * contPayoff env mech k p_cont (contTypePath env.φ k θ_base z (ε ω))
        (contTypePath env.φ k θ_base z (ε ω))))
    {z : ℝ} (hz : z ∈ Icc a b) :
    let V_fin := fun s =>
      ∑ ω ∈ Ωs, w ω * contPayoff env mech k p_cont (contTypePath env.φ k θ_base s (ε ω))
        (contTypePath env.φ k θ_base s (ε ω))
    let D_fin := fun s =>
      ∑ ω ∈ Ωs, w ω * ∑ t ∈ Finset.Ici k,
        env.δ ^ (t.val - k.val) *
          env.uθ t (contTypePath env.φ k θ_base s (ε ω) t)
            (mech.alloc t (contTypePath env.φ k θ_base s (ε ω))) *
          pathIRF env.φ (contTypePath env.φ k θ_base s (ε ω)) (ε ω) k t
    IntervalIntegrable D_fin volume a z ∧ V_fin z = V_fin a + ∫ s in a..z, D_fin s := by
  intro V_fin D_fin
  let _ := hw_nonneg
  let f : Icc a b → ℝ → ℝ := fun r s =>
    ∑ ω ∈ Ωs, w ω * contPayoff env mech k p_cont (contTypePath env.φ k θ_base s (ε ω))
      (contTypePath env.φ k θ_base r.1 (ε ω))
  let fθ : Icc a b → ℝ → ℝ := fun r s =>
    ∑ ω ∈ Ωs, w ω * ∑ t ∈ Finset.Ici k,
      env.δ ^ (t.val - k.val) *
        env.uθ t (contTypePath env.φ k θ_base s (ε ω) t)
          (mech.alloc t (contTypePath env.φ k θ_base r.1 (ε ω))) *
        pathIRF env.φ (contTypePath env.φ k θ_base s (ε ω)) (ε ω) k t
  have hf_cont : ∀ r : Icc a b, ContinuousOn (f r) (Icc a b) := by
    intro r
    refine continuousOn_finsetSum Ωs fun ω hω => ?_
    refine continuousOn_const.mul ?_
    refine (continuousOn_finsetSum (Finset.Ici k) fun t ht => ?_).sub continuousOn_const
    refine continuousOn_const.mul ?_
    exact (hu_cont ω hω r.1 r.2 t ht).comp (hφ_cont ω hω t ht) (Set.mapsTo_image _ _)
  have hf_deriv : ∀ r : Icc a b, ∀ s ∈ Ioo a b, HasDerivAt (f r) (fθ r s) s := by
    intro r s hs
    refine HasDerivAt.fun_sum fun ω hω => ?_
    exact (hasDerivAt_contPayoff env mech k p_cont θ_base
      (contTypePath env.φ k θ_base r.1 (ε ω)) s (ε ω) hφ
      (hφ_diff ω hω s hs) (hu_diff ω hω r.1 r.2 s hs)).const_mul (w ω)
  have hlip : ∀ r : Icc a b, LipschitzOnWith L (f r) (Icc a b) :=
    equiLipschitz_of_hasDerivAt_bound hf_cont hf_deriv fun r s hs => hbound r.1 r.2 s hs
  let xStar : ℝ → Icc a b := fun s =>
    if hs : s ∈ Icc a b then ⟨s, hs⟩ else ⟨a, left_mem_Icc.mpr hab⟩
  have hxStar_val : ∀ s ∈ Icc a b, (xStar s : ℝ) = s := fun s hs => by
    simp only [xStar, hs, ↓reduceDIte]
  have hle : ∀ s ∈ Icc a b, ∀ r : Icc a b, f r s ≤ V_fin s :=
    fun s hs r => hic s hs r.1 r.2
  have hatt : ∀ s ∈ Icc a b, V_fin s = f (xStar s) s := by
    intro s hs
    dsimp [f, V_fin]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hxStar_val s hs]
  have hf_xstar_deriv : ∀ s ∈ Ioo a b, HasDerivAt (fun t => f (xStar s) t) (fθ (xStar s) s) s :=
    fun s hs => hf_deriv (xStar s) s hs
  have h_env := envelope_integral_formula hab hlip hle hatt hf_xstar_deriv hz
  have hsub_uIoc : uIoc a z ⊆ Icc a b := by
    rw [uIoc_of_le hz.1]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hz.2)
  have hd_eq : ∀ᵐ s, s ∈ uIoc a z → fθ (xStar s) s = D_fin s := by
    refine Filter.Eventually.of_forall fun s hs => ?_
    have hs_icc := hsub_uIoc hs
    dsimp [fθ, D_fin]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hxStar_val s hs_icc]
  have hint : IntervalIntegrable D_fin volume a z := by
    refine h_env.1.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    exact hd_eq
  refine ⟨hint, ?_⟩
  rw [h_env.2, intervalIntegral.integral_congr_ae hd_eq]

section IntegralExpectation

variable [MeasurableSpace E]

/-- Expected continuation payoff under conditional shock measure `μ_k` when true period-`k`
type is `z` and the agent follows the type-`r` mimicking strategy. -/
noncomputable def contExpectedPayoff (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (k : Fin T) (p_cont : (Fin T → ℝ) → ℝ) (μ_k : Measure (Fin T → E))
    (θ_base : Fin T → ℝ) (z r : ℝ) : ℝ :=
  ∫ ε, contPayoff env mech k p_cont (contTypePath env.φ k θ_base z ε)
    (contTypePath env.φ k θ_base r ε) ∂μ_k

/-- Truthful expected continuation value at `(θ_base, z)`. -/
noncomputable def contValue (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (k : Fin T) (p_cont : (Fin T → ℝ) → ℝ) (μ_k : Measure (Fin T → E))
    (θ_base : Fin T → ℝ) (z : ℝ) : ℝ :=
  contExpectedPayoff env mech k p_cont μ_k θ_base z z

/-- Period-0 expected payoff of true type `θ₀` using mimicking report `r₀`. -/
noncomputable def mimicExpectedPayoff (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (μ : Measure (Fin T → E)) (hT : 0 < T) (θ₀ r₀ : ℝ) : ℝ :=
  ∫ ε, pathPayoff env mech (typePath env.φ hT θ₀ ε) (typePath env.φ hT r₀ ε) ∂μ

/-- Period-0 truthful expected value `V(θ₀)`. -/
noncomputable def mechanismValue (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (μ : Measure (Fin T → E)) (hT : 0 < T) (θ₀ : ℝ) : ℝ :=
  mimicExpectedPayoff env mech μ hT θ₀ θ₀

/-- Continuation envelope integrand `E[ ∑_{t ≥ k} δ^{t-k} ∂_{θ_t} u_t * I_k^t | θ_base, θ_k = s ]`
(cross-evaluated at true type `s` and mimicking report `r`). -/
noncomputable def contEnvelopeCrossIntegrand (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (k : Fin T) (μ_k : Measure (Fin T → E)) (θ_base : Fin T → ℝ) (s r : ℝ) : ℝ :=
  ∫ ε, ∑ t ∈ Finset.Ici k,
    env.δ ^ (t.val - k.val) *
      env.uθ t (contTypePath env.φ k θ_base s ε t)
        (mech.alloc t (contTypePath env.φ k θ_base r ε)) *
      pathIRF env.φ (contTypePath env.φ k θ_base s ε) ε k t ∂μ_k

/-- Continuation envelope integrand evaluated on-path (`r = s`). -/
noncomputable def contEnvelopeIntegrand (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (k : Fin T) (μ_k : Measure (Fin T → E)) (θ_base : Fin T → ℝ) (s : ℝ) : ℝ :=
  contEnvelopeCrossIntegrand env mech k μ_k θ_base s s

/-- Period-0 envelope integrand `E[ ∑_t δ^t ∂_{θ_t} u_t * I_0^t | θ_0 = s ]`. -/
noncomputable def dynamicEnvelopeIntegrand (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (μ : Measure (Fin T → E)) (hT : 0 < T) (s : ℝ) : ℝ :=
  ∫ ε, ∑ t : Fin T,
    env.δ ^ (t : ℕ) *
      env.uθ t (typePath env.φ hT s ε t) (mech.alloc t (typePath env.φ hT s ε)) *
      pathIRF env.φ (typePath env.φ hT s ε) ε ⟨0, hT⟩ t ∂μ

lemma contEnvelopeIntegrand_zero_eq (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (μ : Measure (Fin T → E)) (hT : 0 < T) (s : ℝ) :
    contEnvelopeIntegrand env mech ⟨0, hT⟩ μ (fun _ => 0) s =
      dynamicEnvelopeIntegrand env mech μ hT s := by
  have hIci : Finset.Ici (⟨0, hT⟩ : Fin T) = Finset.univ := by
    ext t; simp [Fin.le_def]
  simp only [contEnvelopeIntegrand, contEnvelopeCrossIntegrand, dynamicEnvelopeIntegrand,
    typePath, hIci, Nat.sub_zero]

lemma contValue_zero_eq (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (μ : Measure (Fin T → E)) (hT : 0 < T) (θ₀ : ℝ) :
    contValue env mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) θ₀ =
      mechanismValue env mech μ hT θ₀ := by
  simp only [contValue, contExpectedPayoff, mechanismValue, mimicExpectedPayoff, typePath]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ε => ?_)
  exact contPayoff_zero_eq_pathPayoff env mech hT _ _

/-- **Global Dynamic Incentive Compatibility**: truthful reporting beats every causal reporting
strategy `σ` for every initial type `θ₀ ∈ [a, b]`. -/
def DynamicIC (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (μ : Measure (Fin T → E)) (hT : 0 < T) (a b : ℝ) : Prop :=
  ∀ θ₀ ∈ Icc a b, ∀ σ : Fin T → (Fin T → ℝ) → ℝ, CausalStrategy σ →
    Integrable (fun ε => pathPayoff env mech (typePath env.φ hT θ₀ ε)
      (fun t => σ t (typePath env.φ hT θ₀ ε))) μ →
    ∫ ε, pathPayoff env mech (typePath env.φ hT θ₀ ε)
      (fun t => σ t (typePath env.φ hT θ₀ ε)) ∂μ ≤
    ∫ ε, pathPayoff env mech (typePath env.φ hT θ₀ ε)
      (typePath env.φ hT θ₀ ε) ∂μ

/-- **Mimicking Incentive Compatibility** at period 0 over `[a, b]`. -/
def MimicIC (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (μ : Measure (Fin T → E)) (hT : 0 < T) (a b : ℝ) : Prop :=
  ∀ θ₀ ∈ Icc a b, ∀ r₀ ∈ Icc a b,
    mimicExpectedPayoff env mech μ hT θ₀ r₀ ≤ mechanismValue env mech μ hT θ₀

/-- **Continuation Mimicking IC** at period `k` over `[a, b]`. -/
def ContMimicIC (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (k : Fin T) (p_cont : (Fin T → ℝ) → ℝ) (μ_k : Measure (Fin T → E))
    (θ_base : Fin T → ℝ) (a b : ℝ) : Prop :=
  ∀ z ∈ Icc a b, ∀ r ∈ Icc a b,
    contExpectedPayoff env mech k p_cont μ_k θ_base z r ≤
      contValue env mech k p_cont μ_k θ_base z

/-- Shock recoverability: every initial-type mimicking path `typePath φ r₀ ε` can be generated
as a causal reporting strategy applied to the true path `typePath φ θ₀ ε`. -/
def ShockRecoverable (φ : Fin T → (Fin T → ℝ) → E → ℝ) (hT : 0 < T) (a b : ℝ) : Prop :=
  ∀ r₀ ∈ Icc a b, ∃ σ : Fin T → (Fin T → ℝ) → ℝ, CausalStrategy σ ∧
    ∀ θ₀ ∈ Icc a b, ∀ ε : Fin T → E, ∀ t : Fin T,
      σ t (typePath φ hT θ₀ ε) = typePath φ hT r₀ ε t

lemma dynamicIC_implies_mimicIC (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (μ : Measure (Fin T → E)) (hT : 0 < T) (a b : ℝ)
    (hrec : ShockRecoverable env.φ hT a b)
    (hint : ∀ θ₀ ∈ Icc a b, ∀ r₀ ∈ Icc a b,
      Integrable (fun ε => pathPayoff env mech (typePath env.φ hT θ₀ ε)
        (typePath env.φ hT r₀ ε)) μ)
    (hic : DynamicIC env mech μ hT a b) :
    MimicIC env mech μ hT a b := by
  intro θ₀ hθ₀ r₀ hr₀
  obtain ⟨σ, hσ_causal, hσ_eq⟩ := hrec r₀ hr₀
  have heq_fun :
      (fun ε => pathPayoff env mech (typePath env.φ hT θ₀ ε)
        (fun t => σ t (typePath env.φ hT θ₀ ε))) =
      (fun ε => pathPayoff env mech (typePath env.φ hT θ₀ ε)
        (typePath env.φ hT r₀ ε)) := by
    ext ε
    have hpath_eq : (fun t => σ t (typePath env.φ hT θ₀ ε)) = typePath env.φ hT r₀ ε := by
      ext t; exact hσ_eq θ₀ hθ₀ ε t
    rw [hpath_eq]
  have hint_σ : Integrable (fun ε => pathPayoff env mech (typePath env.φ hT θ₀ ε)
      (fun t => σ t (typePath env.φ hT θ₀ ε))) μ := by
    simpa [heq_fun] using hint θ₀ hθ₀ r₀ hr₀
  have h := hic θ₀ hθ₀ σ hσ_causal hint_σ
  simpa [mimicExpectedPayoff, mechanismValue, heq_fun] using h

/-- Regularity and integrability package for differentiation under the integral sign along
continuation paths in `[a, b]`. -/
structure ContEnvelopeReg (env : DynamicEnv T X E) (mech : DynamicMechanism T X)
    (k : Fin T) (p_cont : (Fin T → ℝ) → ℝ) (μ_k : Measure (Fin T → E))
    (θ_base : Fin T → ℝ) (a b : ℝ) where
  hφ : Causal env.φ
  hab : a ≤ b
  bound : (Fin T → E) → ℝ
  hbound_int : Integrable bound μ_k
  hbound_nonneg : ∀ ε, 0 ≤ bound ε
  hF_meas : ∀ r ∈ Icc a b, ∀ z ∈ Icc a b,
    AEStronglyMeasurable (fun ε => contPayoff env mech k p_cont
      (contTypePath env.φ k θ_base z ε) (contTypePath env.φ k θ_base r ε)) μ_k
  hF_int : ∀ r ∈ Icc a b, ∀ z ∈ Icc a b,
    Integrable (fun ε => contPayoff env mech k p_cont
      (contTypePath env.φ k θ_base z ε) (contTypePath env.φ k θ_base r ε)) μ_k
  hF'_meas : ∀ r ∈ Icc a b, ∀ z ∈ Ioo a b,
    AEStronglyMeasurable (fun ε => ∑ t ∈ Finset.Ici k,
      env.δ ^ (t.val - k.val) *
        env.uθ t (contTypePath env.φ k θ_base z ε t)
          (mech.alloc t (contTypePath env.φ k θ_base r ε)) *
        pathIRF env.φ (contTypePath env.φ k θ_base z ε) ε k t) μ_k
  hcont_ae : ∀ r ∈ Icc a b, ∀ᵐ ε ∂μ_k,
    ContinuousOn (fun z => contPayoff env mech k p_cont
      (contTypePath env.φ k θ_base z ε) (contTypePath env.φ k θ_base r ε)) (Icc a b)
  hφ_diff_ae : ∀ᵐ ε ∂μ_k, ∀ z ∈ Ioo a b, ∀ t : Fin T, k < t →
    DifferentiableAt ℝ (fun u => env.φ t u (ε t)) (contTypePath env.φ k θ_base z ε)
  hu_diff_ae : ∀ r ∈ Icc a b, ∀ᵐ ε ∂μ_k, ∀ z ∈ Ioo a b, ∀ t ∈ Finset.Ici k,
    HasDerivAt (fun θt => env.u t θt (mech.alloc t (contTypePath env.φ k θ_base r ε)))
      (env.uθ t (contTypePath env.φ k θ_base z ε t)
        (mech.alloc t (contTypePath env.φ k θ_base r ε)))
      (contTypePath env.φ k θ_base z ε t)
  hbound_le : ∀ r ∈ Icc a b, ∀ᵐ ε ∂μ_k, ∀ z ∈ Ioo a b,
    |∑ t ∈ Finset.Ici k,
      env.δ ^ (t.val - k.val) *
        env.uθ t (contTypePath env.φ k θ_base z ε t)
          (mech.alloc t (contTypePath env.φ k θ_base r ε)) *
        pathIRF env.φ (contTypePath env.φ k θ_base z ε) ε k t| ≤ bound ε

lemma ContEnvelopeReg.hasDerivAt_contExpectedPayoff
    {env : DynamicEnv T X E} {mech : DynamicMechanism T X}
    {k : Fin T} {p_cont : (Fin T → ℝ) → ℝ} {μ_k : Measure (Fin T → E)}
    {θ_base : Fin T → ℝ} {a b : ℝ}
    (reg : ContEnvelopeReg env mech k p_cont μ_k θ_base a b)
    {r : ℝ} (hr : r ∈ Icc a b) {z₀ : ℝ} (hz₀ : z₀ ∈ Ioo a b) :
    HasDerivAt (fun z => contExpectedPayoff env mech k p_cont μ_k θ_base z r)
      (contEnvelopeCrossIntegrand env mech k μ_k θ_base z₀ r) z₀ := by
  let F : ℝ → (Fin T → E) → ℝ := fun z ε =>
    contPayoff env mech k p_cont (contTypePath env.φ k θ_base z ε)
      (contTypePath env.φ k θ_base r ε)
  let F' : ℝ → (Fin T → E) → ℝ := fun z ε =>
    ∑ t ∈ Finset.Ici k,
      env.δ ^ (t.val - k.val) *
        env.uθ t (contTypePath env.φ k θ_base z ε t)
          (mech.alloc t (contTypePath env.φ k θ_base r ε)) *
        pathIRF env.φ (contTypePath env.φ k θ_base z ε) ε k t
  have hs : Ioo a b ∈ 𝓝 z₀ := Ioo_mem_nhds hz₀.1 hz₀.2
  have hF_meas_nhds : ∀ᶠ x in 𝓝 z₀, AEStronglyMeasurable (F x) μ_k :=
    Filter.Eventually.mono hs fun x hx => reg.hF_meas r hr x (Ioo_subset_Icc_self hx)
  have hF_int_z₀ : Integrable (F z₀) μ_k := reg.hF_int r hr z₀ (Ioo_subset_Icc_self hz₀)
  have hF'_meas_z₀ : AEStronglyMeasurable (F' z₀) μ_k := reg.hF'_meas r hr z₀ hz₀
  have h_bound_ae : ∀ᵐ ε ∂μ_k, ∀ x ∈ Ioo a b, ‖F' x ε‖ ≤ reg.bound ε := by
    filter_upwards [reg.hbound_le r hr] with ε hε x hx
    simpa [Real.norm_eq_abs] using hε x hx
  have h_diff_ae : ∀ᵐ ε ∂μ_k, ∀ x ∈ Ioo a b, HasDerivAt (F · ε) (F' x ε) x := by
    filter_upwards [reg.hφ_diff_ae, reg.hu_diff_ae r hr] with ε hφ_ε hu_ε x hx
    exact hasDerivAt_contPayoff env mech k p_cont θ_base
      (contTypePath env.φ k θ_base r ε) x ε reg.hφ (hφ_ε x hx) (hu_ε x hx)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas_nhds hF_int_z₀
    hF'_meas_z₀ h_bound_ae reg.hbound_int h_diff_ae).2

lemma ContEnvelopeReg.lipschitzOnWith_contExpectedPayoff
    {env : DynamicEnv T X E} {mech : DynamicMechanism T X}
    {k : Fin T} {p_cont : (Fin T → ℝ) → ℝ} {μ_k : Measure (Fin T → E)}
    {θ_base : Fin T → ℝ} {a b : ℝ}
    (reg : ContEnvelopeReg env mech k p_cont μ_k θ_base a b)
    {r : ℝ} (hr : r ∈ Icc a b) :
    LipschitzOnWith (Real.nnabs (∫ ε, reg.bound ε ∂μ_k))
      (fun z => contExpectedPayoff env mech k p_cont μ_k θ_base z r) (Icc a b) := by
  let F : ℝ → (Fin T → E) → ℝ := fun z ε =>
    contPayoff env mech k p_cont (contTypePath env.φ k θ_base z ε)
      (contTypePath env.φ k θ_base r ε)
  let F' : ℝ → (Fin T → E) → ℝ := fun z ε =>
    ∑ t ∈ Finset.Ici k,
      env.δ ^ (t.val - k.val) *
        env.uθ t (contTypePath env.φ k θ_base z ε t)
          (mech.alloc t (contTypePath env.φ k θ_base r ε)) *
        pathIRF env.φ (contTypePath env.φ k θ_base z ε) ε k t
  have hint_bound_nonneg : 0 ≤ ∫ ε, reg.bound ε ∂μ_k :=
    integral_nonneg reg.hbound_nonneg
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro z₁ hz₁ z₂ hz₂
  have h_ae_lip : ∀ᵐ ε ∂μ_k, |F z₁ ε - F z₂ ε| ≤ reg.bound ε * |z₁ - z₂| := by
    filter_upwards [reg.hcont_ae r hr, reg.hφ_diff_ae, reg.hu_diff_ae r hr,
      reg.hbound_le r hr] with ε hcont_ε hφ_ε hu_ε hbd_ε
    have hderiv_ε : ∀ x ∈ Ioo a b, HasDerivAt (fun z => F z ε) (F' x ε) x :=
      fun x hx => hasDerivAt_contPayoff env mech k p_cont θ_base
        (contTypePath env.φ k θ_base r ε) x ε reg.hφ (hφ_ε x hx) (hu_ε x hx)
    have hlip_ε : LipschitzOnWith (Real.nnabs (reg.bound ε)) (fun z => F z ε) (Icc a b) := by
      refine lipschitzOnWith_of_continuousOn_hasDerivAt_bound hcont_ε hderiv_ε fun x hx => ?_
      rw [Real.coe_nnabs, abs_of_nonneg (reg.hbound_nonneg ε)]
      exact hbd_ε x hx
    have hdist_ε := lipschitzOnWith_iff_dist_le_mul.mp hlip_ε z₁ hz₁ z₂ hz₂
    rw [Real.coe_nnabs, abs_of_nonneg (reg.hbound_nonneg ε), Real.dist_eq, Real.dist_eq] at hdist_ε
    exact hdist_ε
  have h1 : Integrable (fun ε => F z₁ ε - F z₂ ε) μ_k :=
    (reg.hF_int r hr z₁ hz₁).sub (reg.hF_int r hr z₂ hz₂)
  have h_sub_eq :
      contExpectedPayoff env mech k p_cont μ_k θ_base z₁ r -
        contExpectedPayoff env mech k p_cont μ_k θ_base z₂ r =
      ∫ ε, (F z₁ ε - F z₂ ε) ∂μ_k := by
    simp only [contExpectedPayoff]
    rw [← integral_sub (reg.hF_int r hr z₁ hz₁) (reg.hF_int r hr z₂ hz₂)]
  have h_abs_le :
      |∫ ε, (F z₁ ε - F z₂ ε) ∂μ_k| ≤ ∫ ε, |F z₁ ε - F z₂ ε| ∂μ_k := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ε => F z₁ ε - F z₂ ε)
  have h_int_mono :
      ∫ ε, |F z₁ ε - F z₂ ε| ∂μ_k ≤ ∫ ε, reg.bound ε * |z₁ - z₂| ∂μ_k :=
    integral_mono_ae h1.abs (reg.hbound_int.mul_const _) h_ae_lip
  have h_mul_eq : ∫ ε, reg.bound ε * |z₁ - z₂| ∂μ_k = (∫ ε, reg.bound ε ∂μ_k) * |z₁ - z₂| :=
    integral_mul_const _ _
  rw [Real.dist_eq, Real.dist_eq, h_sub_eq, Real.coe_nnabs, abs_of_nonneg hint_bound_nonneg]
  linarith

/-- Fundamental theorem of calculus for `contExpectedPayoff` with a fixed mimicking report `r`:
`E[contPayoff(z₂, r)] - E[contPayoff(z₁, r)] = ∫ s in z₁..z₂, contEnvelopeCrossIntegrand s r`. -/
lemma ContEnvelopeReg.contExpectedPayoff_sub_eq_integral
    {env : DynamicEnv T X E} {mech : DynamicMechanism T X}
    {k : Fin T} {p_cont : (Fin T → ℝ) → ℝ} {μ_k : Measure (Fin T → E)}
    {θ_base : Fin T → ℝ} {a b : ℝ}
    (reg : ContEnvelopeReg env mech k p_cont μ_k θ_base a b)
    {r z₁ z₂ : ℝ} (hr : r ∈ Icc a b) (hz₁ : z₁ ∈ Icc a b) (hz₂ : z₂ ∈ Icc a b) :
    IntervalIntegrable (fun s => contEnvelopeCrossIntegrand env mech k μ_k θ_base s r)
      volume z₁ z₂ ∧
    contExpectedPayoff env mech k p_cont μ_k θ_base z₂ r -
      contExpectedPayoff env mech k p_cont μ_k θ_base z₁ r =
      ∫ s in z₁..z₂, contEnvelopeCrossIntegrand env mech k μ_k θ_base s r := by
  let g : ℝ → ℝ := fun z => contExpectedPayoff env mech k p_cont μ_k θ_base z r
  let g' : ℝ → ℝ := fun z => contEnvelopeCrossIntegrand env mech k μ_k θ_base z r
  have hlip := reg.lipschitzOnWith_contExpectedPayoff hr
  rw [← uIcc_of_le reg.hab] at hlip
  have hac_ab : AbsolutelyContinuousOnInterval g a b := hlip.absolutelyContinuousOnInterval
  have hsub : uIcc z₁ z₂ ⊆ uIcc a b := by
    rw [uIcc_of_le reg.hab]; exact uIcc_subset_Icc hz₁ hz₂
  have hac_12 : AbsolutelyContinuousOnInterval g z₁ z₂ := hac_ab.mono hsub
  have ha : ∀ᵐ s : ℝ, s ≠ a := by simp [ae_iff, measure_singleton]
  have hb : ∀ᵐ s : ℝ, s ≠ b := by simp [ae_iff, measure_singleton]
  have hae_eq : ∀ᵐ s, s ∈ uIoc z₁ z₂ → deriv g s = g' s := by
    filter_upwards [ha, hb] with s hnea hneb hs
    have hs_icc : s ∈ Icc a b := by
      rw [← uIcc_of_le reg.hab]
      exact hsub (uIoc_subset_uIcc hs)
    have hs_oo : s ∈ Ioo a b := ⟨lt_of_le_of_ne hs_icc.1 hnea.symm, lt_of_le_of_ne hs_icc.2 hneb⟩
    exact (reg.hasDerivAt_contExpectedPayoff hr hs_oo).deriv
  have hint_g' : IntervalIntegrable g' volume z₁ z₂ := by
    refine hac_12.intervalIntegrable_deriv.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    exact hae_eq
  refine ⟨hint_g', ?_⟩
  rw [← hac_12.integral_deriv_eq_sub]
  symm
  exact intervalIntegral.integral_congr_ae (hae_eq.mono fun s hs h => (hs h).symm)

/-- **Theorem 1 (Continuation Envelope Formula)** (Pavan, Segal & Toikka 2014):
Under continuation mimicking IC and `ContEnvelopeReg`, the truthful continuation value
`V_k(z)` satisfies the integral IRF envelope formula on `[a, b]`. -/
theorem continuation_envelope_formula
    {env : DynamicEnv T X E} {mech : DynamicMechanism T X}
    {k : Fin T} {p_cont : (Fin T → ℝ) → ℝ} {μ_k : Measure (Fin T → E)}
    {θ_base : Fin T → ℝ} {a b : ℝ}
    (reg : ContEnvelopeReg env mech k p_cont μ_k θ_base a b)
    (hic : ContMimicIC env mech k p_cont μ_k θ_base a b)
    {z : ℝ} (hz : z ∈ Icc a b) :
    IntervalIntegrable (contEnvelopeIntegrand env mech k μ_k θ_base) volume a z ∧
    contValue env mech k p_cont μ_k θ_base z =
      contValue env mech k p_cont μ_k θ_base a +
        ∫ s in a..z, contEnvelopeIntegrand env mech k μ_k θ_base s := by
  let L : ℝ≥0 := Real.nnabs (∫ ε, reg.bound ε ∂μ_k)
  let f : Icc a b → ℝ → ℝ := fun r s =>
    contExpectedPayoff env mech k p_cont μ_k θ_base s r.1
  let fθ : Icc a b → ℝ → ℝ := fun r s =>
    contEnvelopeCrossIntegrand env mech k μ_k θ_base s r.1
  let V := contValue env mech k p_cont μ_k θ_base
  have hlip : ∀ r : Icc a b, LipschitzOnWith L (f r) (Icc a b) :=
    fun r => reg.lipschitzOnWith_contExpectedPayoff r.2
  have hle : ∀ s ∈ Icc a b, ∀ r : Icc a b, f r s ≤ V s :=
    fun s hs r => hic s hs r.1 r.2
  let xStar : ℝ → Icc a b := fun s =>
    if hs : s ∈ Icc a b then ⟨s, hs⟩ else ⟨a, left_mem_Icc.mpr reg.hab⟩
  have hxStar_val : ∀ s ∈ Icc a b, (xStar s : ℝ) = s := fun s hs => by
    simp only [xStar, hs, ↓reduceDIte]
  have hatt : ∀ s ∈ Icc a b, V s = f (xStar s) s := by
    intro s hs; dsimp [f, V, contValue]; rw [hxStar_val s hs]
  have hf_diff : ∀ s ∈ Ioo a b, HasDerivAt (fun t => f (xStar s) t) (fθ (xStar s) s) s := by
    intro s hs
    exact reg.hasDerivAt_contExpectedPayoff (xStar s).2 hs
  have h_env := envelope_integral_formula reg.hab hlip hle hatt hf_diff hz
  have hsub_uIoc : uIoc a z ⊆ Icc a b := by
    rw [uIoc_of_le hz.1]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hz.2)
  have hd_eq : ∀ᵐ s, s ∈ uIoc a z →
      fθ (xStar s) s = contEnvelopeIntegrand env mech k μ_k θ_base s := by
    refine Filter.Eventually.of_forall fun s hs => ?_
    have hs_icc := hsub_uIoc hs
    dsimp [fθ, contEnvelopeIntegrand]
    rw [hxStar_val s hs_icc]
  have hint : IntervalIntegrable (contEnvelopeIntegrand env mech k μ_k θ_base) volume a z := by
    refine h_env.1.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    exact hd_eq
  refine ⟨hint, ?_⟩
  change V z = V a + ∫ s in a..z, contEnvelopeIntegrand env mech k μ_k θ_base s
  rw [h_env.2, intervalIntegral.integral_congr_ae hd_eq]

/-- **Theorem 1 (Dynamic Envelope Theorem)** (Pavan, Segal & Toikka 2014):
Under mimicking IC (in particular implied by global `DynamicIC` + `ShockRecoverable`) and
regularity on `[a, b]`, the initial-period expected utility `V(θ₁)` satisfies
`V(θ₁) = V(a) + ∫ s in a..θ₁, E[ ∑ t, δ^t ∂_{θ_t} u_t * I_0^t | θ₀ = s ]`. -/
theorem dynamic_envelope_theorem
    {env : DynamicEnv T X E} {mech : DynamicMechanism T X}
    {μ : Measure (Fin T → E)} {hT : 0 < T} {a b : ℝ}
    (reg : ContEnvelopeReg env mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b)
    (hic : MimicIC env mech μ hT a b)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc a b) :
    IntervalIntegrable (dynamicEnvelopeIntegrand env mech μ hT) volume a θ₁ ∧
    mechanismValue env mech μ hT θ₁ =
      mechanismValue env mech μ hT a +
        ∫ s in a..θ₁, dynamicEnvelopeIntegrand env mech μ hT s := by
  have hcont_ic : ContMimicIC env mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b := by
    intro z hz r hr
    simpa only [contExpectedPayoff, contValue, mimicExpectedPayoff, mechanismValue,
      typePath, contPayoff_zero_eq_pathPayoff] using hic z hz r hr
  obtain ⟨hint, heq⟩ := continuation_envelope_formula reg hcont_ic hθ₁
  have hint' : IntervalIntegrable (dynamicEnvelopeIntegrand env mech μ hT) volume a θ₁ := by
    refine hint.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    exact Filter.Eventually.of_forall fun s _ => contEnvelopeIntegrand_zero_eq env mech μ hT s
  refine ⟨hint', ?_⟩
  rw [← contValue_zero_eq env mech μ hT θ₁, ← contValue_zero_eq env mech μ hT a, heq]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  exact Filter.Eventually.of_forall fun s _ => contEnvelopeIntegrand_zero_eq env mech μ hT s

/-- Version of `dynamic_envelope_theorem` taking full `DynamicIC` and `ShockRecoverable`. -/
theorem dynamic_envelope_theorem_of_dynamicIC
    {env : DynamicEnv T X E} {mech : DynamicMechanism T X}
    {μ : Measure (Fin T → E)} {hT : 0 < T} {a b : ℝ}
    (reg : ContEnvelopeReg env mech ⟨0, hT⟩ mech.transfer μ (fun _ => 0) a b)
    (hrec : ShockRecoverable env.φ hT a b)
    (hic : DynamicIC env mech μ hT a b)
    {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Icc a b) :
    IntervalIntegrable (dynamicEnvelopeIntegrand env mech μ hT) volume a θ₁ ∧
    mechanismValue env mech μ hT θ₁ =
      mechanismValue env mech μ hT a +
        ∫ s in a..θ₁, dynamicEnvelopeIntegrand env mech μ hT s := by
  have hint_pair : ∀ θ₀ ∈ Icc a b, ∀ r₀ ∈ Icc a b,
      Integrable (fun ε => pathPayoff env mech (typePath env.φ hT θ₀ ε)
        (typePath env.φ hT r₀ ε)) μ := by
    intro θ₀ hθ₀ r₀ hr₀
    simpa only [typePath, contPayoff_zero_eq_pathPayoff] using reg.hF_int r₀ hr₀ θ₀ hθ₀
  exact dynamic_envelope_theorem reg (dynamicIC_implies_mimicIC env mech μ hT a b hrec hint_pair hic) hθ₁

/-- **Theorem 1 (Dynamic Revenue Equivalence)** (Pavan, Segal & Toikka 2014):
Any two incentive-compatible dynamic mechanisms with the same allocation rule and the same
lowest-type expected utility `V(a)` yield identical expected payoffs for every initial type,
identical expected transfers for every initial type, and identical ex-ante expected revenue. -/
theorem dynamic_revenue_equivalence
    {env : DynamicEnv T X E} {mech₁ mech₂ : DynamicMechanism T X}
    {μ : Measure (Fin T → E)} {hT : 0 < T} {a b : ℝ}
    (halloc : mech₁.alloc = mech₂.alloc)
    (reg₁ : ContEnvelopeReg env mech₁ ⟨0, hT⟩ mech₁.transfer μ (fun _ => 0) a b)
    (reg₂ : ContEnvelopeReg env mech₂ ⟨0, hT⟩ mech₂.transfer μ (fun _ => 0) a b)
    (hic₁ : MimicIC env mech₁ μ hT a b)
    (hic₂ : MimicIC env mech₂ μ hT a b)
    (hV_base : mechanismValue env mech₁ μ hT a = mechanismValue env mech₂ μ hT a)
    (hsurp_int : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => pathSurplus env mech₁ (typePath env.φ hT θ₁ ε)
        (typePath env.φ hT θ₁ ε)) μ)
    (hpay_int₁ : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => mech₁.transfer (typePath env.φ hT θ₁ ε)) μ)
    (hpay_int₂ : ∀ θ₁ ∈ Icc a b,
      Integrable (fun ε => mech₂.transfer (typePath env.φ hT θ₁ ε)) μ) :
    (∀ θ₁ ∈ Icc a b, mechanismValue env mech₁ μ hT θ₁ = mechanismValue env mech₂ μ hT θ₁) ∧
    (∀ θ₁ ∈ Icc a b,
      ∫ ε, mech₁.transfer (typePath env.φ hT θ₁ ε) ∂μ =
        ∫ ε, mech₂.transfer (typePath env.φ hT θ₁ ε) ∂μ) ∧
    (∀ f₁ : ℝ → ℝ,
      ∫ θ₁ in a..b, (∫ ε, mech₁.transfer (typePath env.φ hT θ₁ ε) ∂μ) * f₁ θ₁ =
        ∫ θ₁ in a..b, (∫ ε, mech₂.transfer (typePath env.φ hT θ₁ ε) ∂μ) * f₁ θ₁) := by
  have hV_eq : ∀ θ₁ ∈ Icc a b,
      mechanismValue env mech₁ μ hT θ₁ = mechanismValue env mech₂ μ hT θ₁ := by
    intro θ₁ hθ₁
    have h1 := (dynamic_envelope_theorem reg₁ hic₁ hθ₁).2
    have h2 := (dynamic_envelope_theorem reg₂ hic₂ hθ₁).2
    have hD_eq : dynamicEnvelopeIntegrand env mech₁ μ hT =
        dynamicEnvelopeIntegrand env mech₂ μ hT := by
      ext s
      simp only [dynamicEnvelopeIntegrand, halloc]
    rw [h1, h2, hV_base, hD_eq]
  have hp_eq : ∀ θ₁ ∈ Icc a b,
      ∫ ε, mech₁.transfer (typePath env.φ hT θ₁ ε) ∂μ =
        ∫ ε, mech₂.transfer (typePath env.φ hT θ₁ ε) ∂μ := by
    intro θ₁ hθ₁
    have hV12 := hV_eq θ₁ hθ₁
    have hdecomp₁ :
        mechanismValue env mech₁ μ hT θ₁ =
          (∫ ε, pathSurplus env mech₁ (typePath env.φ hT θ₁ ε) (typePath env.φ hT θ₁ ε) ∂μ) -
            (∫ ε, mech₁.transfer (typePath env.φ hT θ₁ ε) ∂μ) := by
      simp only [mechanismValue, mimicExpectedPayoff, pathPayoff, pathSurplus]
      exact integral_sub (hsurp_int θ₁ hθ₁) (hpay_int₁ θ₁ hθ₁)
    have hdecomp₂ :
        mechanismValue env mech₂ μ hT θ₁ =
          (∫ ε, pathSurplus env mech₁ (typePath env.φ hT θ₁ ε) (typePath env.φ hT θ₁ ε) ∂μ) -
            (∫ ε, mech₂.transfer (typePath env.φ hT θ₁ ε) ∂μ) := by
      simp only [mechanismValue, mimicExpectedPayoff, pathPayoff]
      have heq_sub :
          (fun ε => (∑ t : Fin T, env.δ ^ (t : ℕ) *
            env.u t (typePath env.φ hT θ₁ ε t) (mech₂.alloc t (typePath env.φ hT θ₁ ε))) -
            mech₂.transfer (typePath env.φ hT θ₁ ε)) =
          (fun ε => pathSurplus env mech₁ (typePath env.φ hT θ₁ ε) (typePath env.φ hT θ₁ ε) -
            mech₂.transfer (typePath env.φ hT θ₁ ε)) := by
        ext ε; simp only [pathSurplus, halloc]
      rw [heq_sub]
      exact integral_sub (hsurp_int θ₁ hθ₁) (hpay_int₂ θ₁ hθ₁)
    linarith
  refine ⟨hV_eq, hp_eq, fun f₁ => ?_⟩
  refine intervalIntegral.integral_congr ?_
  intro θ₁ hθ₁
  dsimp only
  rw [uIcc_of_le reg₁.hab] at hθ₁
  rw [hp_eq θ₁ hθ₁]

end IntegralExpectation

end DynamicEnvironmentAndTheorem1

end PavanSegalToikkaDynamicMechanism
