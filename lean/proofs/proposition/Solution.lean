import Target
import BdiCommutant

open Matrix

private noncomputable def bdiA : Matrix (Fin 6) (Fin 6) ℝ :=
  bdiL - (Matrix.trace bdiL / (6 : ℝ)) • 1

private lemma bdiShift : bdiA = bdiL + (2 : ℝ) • 1 := by
  have ht : Matrix.trace bdiL = -12 := by
    norm_num [Matrix.trace, Fin.sum_univ_succ, bdiL]
  unfold bdiA
  rw [ht, sub_eq_add_neg, ← neg_smul]
  norm_num

private lemma bdiUnitaryScalar (U : Matrix (Fin 6) (Fin 6) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 6) ℂ) (h : U * bdiLC = bdiLC * U) :
    ∃ z : ℂ, U = z • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  have hleft := Matrix.mem_unitaryGroup_iff'.mp hU
  have hright := Matrix.mem_unitaryGroup_iff.mp hU
  have hstar : star U * star bdiLC = star bdiLC * star U := by
    have hs := congrArg star h.symm
    simpa only [star_mul] using hs
  have hcomm : U * star bdiLC = star bdiLC * U := by
    calc
      U * star bdiLC = U * (star bdiLC * (star U * U)) := by rw [hleft, mul_one]
      _ = U * ((star bdiLC * star U) * U) := by rw [mul_assoc]
      _ = star bdiLC * U := by
        rw [← hstar, ← mul_assoc U (star U * star bdiLC) U,
          ← mul_assoc U (star U) (star bdiLC), hright, one_mul]
  have hb : star bdiLC = bdiLC.transpose := by
    ext i j
    simp [bdiLC, Matrix.star_apply]
  rw [hb] at hcomm
  exact ⟨U 0 0, bdiScalar U h hcomm⟩

private lemma bdiOffdiag : ∀ i j : Fin 6, i ≠ j → 0 ≤ bdiL i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | norm_num [bdiL]

private lemma bdiColumns : ∀ j : Fin 6, Finset.sum Finset.univ (fun i : Fin 6 => bdiL i j) = 0 := by
  intro j
  fin_cases j <;> norm_num [Fin.sum_univ_succ, bdiL]

private lemma bdiUnitPlus : IsUnit bdiPlus := by
  apply IsUnit.of_mul_eq_one bdiPlusInv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bdiPlusInv, bdiPlus, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private lemma bdiUnitMinus : IsUnit bdiMinus := by
  apply IsUnit.of_mul_eq_one bdiMinusInv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bdiMinusInv, bdiMinus, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private lemma bdiPlusSkew : bdiPlus.transpose = -bdiPlus := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [bdiPlus]

private lemma bdiMinusSymm : bdiMinus.transpose = bdiMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [bdiMinus]

private lemma bdiPlusIntertwines : bdiPlus * bdiA.transpose = bdiA * bdiPlus := by
  rw [bdiShift]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bdiPlus, bdiL, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private lemma bdiMinusIntertwines : bdiMinus * bdiA.transpose = -bdiA * bdiMinus := by
  rw [bdiShift]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bdiMinus, bdiL, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private lemma bdiSProduct : bdiS * bdiMinus.transpose = bdiPlus := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bdiS, bdiMinus, bdiPlus, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private lemma bdiSAnticommutes : bdiS * bdiA = -bdiA * bdiS := by
  rw [bdiShift]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bdiS, bdiL, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private lemma bdiSSquare : bdiS * bdiS = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bdiS, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem wishpool_solution : wishpool_target_prop := by
  exact ⟨6, bdiL, bdiPlus, bdiMinus, bdiS, by decide, bdiOffdiag, bdiColumns,
    bdiUnitaryScalar, bdiUnitPlus, bdiUnitMinus, bdiPlusSkew, bdiMinusSymm,
    bdiPlusIntertwines, bdiMinusIntertwines, bdiSProduct, bdiSAnticommutes, bdiSSquare⟩
