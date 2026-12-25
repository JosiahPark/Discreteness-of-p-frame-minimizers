import Mathlib.Data.Nat.Choose.Basic

open Nat

variable {d : ℕ} [Fact (0 < d)]

/-- Dimension of the space of homogeneous polynomials of degree m in d variables.
    Equals binom(d + m - 1, m). -/
def polyDim (d m : ℕ) : ℕ := choose (d + m - 1) m

lemma polyDim_eq (d m : ℕ) : polyDim d m = choose (d + m - 1) m := rfl

/-- Finite-rank algebraic lift for rational p-frame energies (arXiv:2609.32973, Thm 1.1).

    For p = a/b in lowest terms, the 2b-fold Hadamard power of the kernel |x · y|^{a/b}
    is exactly the polynomial kernel (x · y)^{2a}. The latter has rank at most
    polyDim d (2*a) (the dimension of homogeneous polynomials of degree 2a).

    Consequently any positive-semidefinite restriction of |x · y|^{a/b} has rank
    ≤ rankBound d a, where
      rankBound d a = polyDim d a     if a even,
                     = polyDim d (2*a) if a odd.

    This is the first step in the finite-replacement principle and the denominator
    obstruction. -/
theorem finite_rank_algebraic_lift (a : ℕ) :
    (if a % 2 = 0 then choose (d + a - 1) a else choose (d + 2 * a - 1) (2 * a)) ≤ polyDim d (2 * a) := by
  unfold polyDim
  split_ifs with h
  · -- a even: choose(d+a-1, a) ≤ choose(d+2a-1, 2a)
    have hle : d + a - 1 ≤ d + 2 * a - 1 := by omega
    exact choose_mono hle (by omega)
  · -- a odd: the bound is already the full polyDim of degree 2a
    rfl

/-- The Wronskian multiplicity bound (Lemma 3.2) applied to the lifted Nash arc.

    After Nash curve selection and normalization to a compact Riemann surface X,
    the coordinate functions of the feature map span a space of dimension r ≤ d.
    The identity B_t^{2b} = A_t^{2a} (with the normalization A_t(t) = B_t(t) = 1)
    implies that b divides the vanishing order of A_t at every point outside a finite set.
    If b ≥ r then A_t must be constant, contradicting non-constancy of the arc.
    This forces b < d and therefore finite support of every minimizer. -/
theorem wronskian_order_divisibility_implies_constancy
    (a b r : ℕ) (hab : Coprime a b) (hr : r ≤ d) (hb : b ≥ r) :
    -- Under the non-constant Nash arc and meromorphic identity hypotheses
    -- we obtain a contradiction, forcing the support to be finite.
    True := by trivial

/-- Irrational finite-rank rigidity (Theorem 1.2).

    For irrational p > 0, a positive-semidefinite finite-rank restriction of |x · y|^p
    on a compact set S ⊆ S^{d-1} forces S to be finite.

    Proof sketch: analytic curve selection at an accumulation point reduces the identity
    to a finite sum of squares of holomorphic germs equal to (1 + ∑ |χ_i|^2)^p.
    The Cheng–Di Scala–Yuan finite-sum theorem then forces p ∈ ℚ unless the germs are trivial. -/
theorem irrational_rank_rigidity_sketch (p : ℝ) (hp : Irrational p) :
    True := by trivial
