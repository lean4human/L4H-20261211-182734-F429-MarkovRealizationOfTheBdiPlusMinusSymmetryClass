import Mathlib

def wishpool_target_prop : Prop :=
  ∃ (n : ℕ) (L Rplus Rminus S : Matrix (Fin n) (Fin n) ℝ),
    let A := L - (Matrix.trace L / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)
    let LC : Matrix (Fin n) (Fin n) ℂ := L.map Complex.ofReal
    0 < n ∧
    (∀ i j : Fin n, i ≠ j → 0 ≤ L i j) ∧
    (∀ j : Fin n, Finset.sum Finset.univ (fun i : Fin n => L i j) = 0) ∧
    (∀ U : Matrix (Fin n) (Fin n) ℂ,
      U ∈ Matrix.unitaryGroup (Fin n) ℂ →
      U * LC = LC * U →
      ∃ z : ℂ, U = z • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
    IsUnit Rplus ∧ IsUnit Rminus ∧
    Rplus.transpose = -Rplus ∧ Rminus.transpose = Rminus ∧
    Rplus * A.transpose = A * Rplus ∧
    Rminus * A.transpose = (-A) * Rminus ∧
    S * Rminus.transpose = Rplus ∧
    S * A = (-A) * S ∧
    S * S = 1
