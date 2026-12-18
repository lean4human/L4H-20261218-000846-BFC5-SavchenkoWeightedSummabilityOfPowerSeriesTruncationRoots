import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

def wishpool_target_prop : Prop :=
  ∀ (f : ℕ → ℝ),
    (∀ k, 0 ≤ f k) →
    f 0 = 0 →
    Summable f →
    tsum (fun k : ℕ => f (k + 1)) ≤ 1 →
    (∀ n, ∃ k > n, 0 < f k) →
    ∀ (m : ℕ) (θ : ℕ → ℝ),
      0 < m →
      0 < f m →
      (∀ k < m, f k = 0) →
      (∀ n ≥ m, 0 < θ n ∧
        Finset.sum (Finset.range (n + 1)) (fun k => f k * (1 + θ n) ^ k) = 1) →
      ∀ (α : ℝ), 0 ≤ α →
        (Summable (fun j : ℕ => ((j + m : ℕ) : ℝ) ^ α * θ (j + m)) ↔
          tsum (fun k : ℕ => f (k + 1)) = 1 ∧
            Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (α + 1) * f (k + 1)))
