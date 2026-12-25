import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Basic
import Lean.AlgebraicLift

open MeasureTheory ProbabilityMeasure Set

variable {d : ℕ} [Fact (0 < d)]

/-- The unit sphere in R^d. -/
abbrev Sphere := {x : EuclideanSpace ℝ (Fin d) // ‖x‖ = 1}

/-- Energy functional for a continuous potential f on the sphere. -/
noncomputable def energy (f : ℝ → ℝ) (μ : ProbabilityMeasure Sphere) : ℝ :=
  ∫ x, ∫ y, f (inner x.val y.val) ∂μ.toMeasure ∂μ.toMeasure

/-- Rank bound for p-frame with even/odd numerator a. Matches R_{d,a} from arXiv:2609.32973. -/
def rankBound (d a : ℕ) : ℕ :=
  if a % 2 = 0 then Nat.choose (d + a - 1) a else Nat.choose (d + 2 * a - 1) (2 * a)

/-- L_d(q) bound from arXiv:2610.40475 for polynomial correlation potentials. -/
def LBound (d q : ℕ) : ℕ :=
  Nat.choose (d + q - 1) q + Nat.choose (d + q - 2) (q - 1)

/-- Finite-replacement principle for rational p-frame energies (arXiv:2609.32973, Thm 1.1(1)).
    Every minimizer has a finitely supported minimizing replacement of size ≤ rankBound d a.
    The rank bound is supplied by finite_rank_algebraic_lift. -/
theorem finite_replacement_rational_p (a b : ℕ) (hab : Nat.Coprime a b) (p : ℝ) (hp : p = (a : ℝ) / b)
    (μ : ProbabilityMeasure Sphere) (hmin : IsMinimizer energy (fun t => |t| ^ p) μ) :
    ∃ ν : ProbabilityMeasure Sphere, IsMinimizer energy (fun t => |t| ^ p) ν ∧
      (ν.toMeasure).support.Finite ∧ (ν.toMeasure).support.ncard ≤ rankBound d a := by
  sorry

/-- Full discreteness when denominator b ≥ d (arXiv:2609.32973, Thm 1.1(2)).
    Relies on finite-rank algebraic lift + Nash curve selection + Wronskian multiplicity bound.
    See wronskian_order_divisibility_implies_constancy. -/
theorem full_discreteness_when_b_ge_d (a b : ℕ) (hab : Nat.Coprime a b) (hb : b ≥ d)
    (p : ℝ) (hp : p = (a : ℝ) / b)
    (μ : ProbabilityMeasure Sphere) (hmin : IsMinimizer energy (fun t => |t| ^ p) μ) :
    (μ.toMeasure).support.Finite := by
  sorry

-- remaining theorems unchanged for now
