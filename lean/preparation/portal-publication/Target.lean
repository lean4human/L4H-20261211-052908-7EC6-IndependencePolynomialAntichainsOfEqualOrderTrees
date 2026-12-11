import Mathlib

def wishpool_target_prop : Prop :=
  let independenceEval {n : ℕ} (G : SimpleGraph (Fin n)) (x : ℝ) : ℝ :=
    Finset.sum ((Finset.univ : Finset (Fin n)).powerset) fun vertices =>
      let independent : Prop := ∀ u ∈ vertices, ∀ v ∈ vertices, ¬ G.Adj u v
      @ite ℝ independent (Classical.propDecidable independent) (x ^ vertices.card) 0
  ∀ k : ℕ, 0 < k →
    ∃ n : ℕ, 0 < n ∧
      ∃ (trees : Fin k → SimpleGraph (Fin n)) (greatestRoot : Fin k → ℝ),
        (∀ i : Fin k,
          (trees i).IsTree ∧
          IsGreatest {x : ℝ | independenceEval (trees i) x = 0} (greatestRoot i)) ∧
        ∀ i j : Fin k, i ≠ j →
          ¬ (∀ x ∈ Set.Icc (greatestRoot j) (0 : ℝ),
            independenceEval (trees j) x ≤ independenceEval (trees i) x)
