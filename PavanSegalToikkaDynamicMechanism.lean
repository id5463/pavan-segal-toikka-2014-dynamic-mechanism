import PavanSegalToikkaDynamicMechanism.Envelope
import PavanSegalToikkaDynamicMechanism.ImpulseResponse
import PavanSegalToikkaDynamicMechanism.DynamicIC
import PavanSegalToikkaDynamicMechanism.OptimalMechanism

/-!
# Pavan, Segal & Toikka (2014): Dynamic Mechanism Design: A Myersonian Approach

Root library module re-exporting all formalized components from:
- Alessandro Pavan, Ilya Segal, and Juuso Toikka (2014),
  "Dynamic Mechanism Design: A Myersonian Approach",
  *Econometrica*, 82(2): 601–653 (DOI: 10.3982/ECTA10269).

Modules:
- `PavanSegalToikkaDynamicMechanism.Envelope`: Milgrom–Segal (2002) general envelope theorem on
  compact intervals (equi-Lipschitzness, absolute continuity, pointwise/directional derivatives,
  and integral envelope formula).
- `PavanSegalToikkaDynamicMechanism.ImpulseResponse`: Shock-representation dynamic environments,
  recursive backward/forward Impulse Response Functions (IRFs), Markov multiplicative chain rule,
  Pathwise Differentiation Lemma, and Theorem 1 (Dynamic Envelope Theorem, Continuation Envelope
  Formula, and Dynamic Revenue Equivalence).
- `PavanSegalToikkaDynamicMechanism.DynamicIC`: Theorem 2 (Integral Monotonicity and Average
  Monotonicity), the Markov one-shot deviation principle over finite horizon `T`, and Theorem 3
  (Sufficiency of Envelope Formula + Average Monotonicity and explicit backward-recursive
  Myersonian canonical transfers for monotone allocations).
- `PavanSegalToikkaDynamicMechanism.OptimalMechanism`: Initial-type distribution and quantile
  inversion, dynamic virtual surplus and revenue/profit representations, Theorem 4 (regular case
  and irregular Dynamic Ironing via greatest convex minorant in quantile space), and concrete
  two-period Boolean-shock AR(1) regular and irregular witnesses verifying Theorems 1–4.
-/
