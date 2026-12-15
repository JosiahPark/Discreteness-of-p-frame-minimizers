import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Nat.Choose.Basic

open MeasureTheory ProbabilityMeasure

variable {d : ℕ} [Fact (0 < d)]

abbrev Sphere := {x : EuclideanSpace ℝ (Fin d) // ‖x‖ = 1}

noncomputable def energy (f : ℝ → ℝ) (μ : ProbabilityMeasure Sphere) : ℝ :=
  ∫ x, ∫ y, f (⟨x.val, y.val⟩) ∂μ.toMeasure ∂μ.toMeasure

def rankBound (d a : ℕ) : ℕ :=
  if a % 2 = 0 then Nat.choose (d + a - 1) a else Nat.choose (d + 2 * a - 1) (2 * a)

theorem finite_replacement_rational_p (a b : ℕ) (hab : Nat.Coprime a b) (p : ℝ) (hp : p = (a : ℝ) / b)
    (μ : ProbabilityMeasure Sphere) (hmin : IsMinimizer energy (fun t => |t| ^ p) μ) :
    ∃ ν : ProbabilityMeasure Sphere, IsMinimizer energy (fun t => |t| ^ p) ν ∧
      (ν.toMeasure).support.Finite ∧ (ν.toMeasure).support.ncard ≤ rankBound d a := by
  sorry
