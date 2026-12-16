import BdiMatrices

open Matrix

noncomputable def bdiLC : Matrix (Fin 6) (Fin 6) ℂ :=
  bdiL.map Complex.ofReal

theorem bdiScalar (U : Matrix (Fin 6) (Fin 6) ℂ)
    (h : U * bdiLC = bdiLC * U)
    (hT : U * bdiLC.transpose = bdiLC.transpose * U) :
    U = U 0 0 • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  have e0 : -1 * U 0 0 + U 0 1 = -1 * U 0 0 + 3 * U 1 0 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 0) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e1 : 3 * U 0 0 + -3 * U 0 1 = -1 * U 0 1 + 3 * U 1 1 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 1) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e2 : -1 * U 0 2 + U 0 3 = -1 * U 0 2 + 3 * U 1 2 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 2) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e3 : 3 * U 0 2 + -3 * U 0 3 = -1 * U 0 3 + 3 * U 1 3 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 3) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e4 : 2 * U 0 2 + -2 * U 0 4 = -1 * U 0 4 + 3 * U 1 4 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 4) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e5 : U 0 1 + U 0 3 + -2 * U 0 5 = -1 * U 0 5 + 3 * U 1 5 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 5) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e6 : -1 * U 1 0 + U 1 1 = U 0 0 + -3 * U 1 0 + U 5 0 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 1 0) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e7 : 3 * U 1 0 + -3 * U 1 1 = U 0 1 + -3 * U 1 1 + U 5 1 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 1 1) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e8 : -1 * U 1 2 + U 1 3 = U 0 2 + -3 * U 1 2 + U 5 2 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 1 2) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e9 : 3 * U 1 2 + -3 * U 1 3 = U 0 3 + -3 * U 1 3 + U 5 3 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 1 3) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e10 : 2 * U 1 2 + -2 * U 1 4 = U 0 4 + -3 * U 1 4 + U 5 4 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 1 4) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e11 : U 1 1 + U 1 3 + -2 * U 1 5 = U 0 5 + -3 * U 1 5 + U 5 5 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 1 5) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e12 : -1 * U 2 0 + U 2 1 = -1 * U 2 0 + 3 * U 3 0 + 2 * U 4 0 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 2 0) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e13 : 3 * U 2 0 + -3 * U 2 1 = -1 * U 2 1 + 3 * U 3 1 + 2 * U 4 1 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 2 1) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e14 : -1 * U 2 2 + U 2 3 = -1 * U 2 2 + 3 * U 3 2 + 2 * U 4 2 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 2 2) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e15 : 3 * U 2 2 + -3 * U 2 3 = -1 * U 2 3 + 3 * U 3 3 + 2 * U 4 3 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 2 3) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e16 : 2 * U 2 2 + -2 * U 2 4 = -1 * U 2 4 + 3 * U 3 4 + 2 * U 4 4 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 2 4) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e17 : U 2 1 + U 2 3 + -2 * U 2 5 = -1 * U 2 5 + 3 * U 3 5 + 2 * U 4 5 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 2 5) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e18 : -1 * U 3 0 + U 3 1 = U 2 0 + -3 * U 3 0 + U 5 0 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 3 0) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e19 : 3 * U 3 0 + -3 * U 3 1 = U 2 1 + -3 * U 3 1 + U 5 1 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 3 1) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e20 : -1 * U 3 2 + U 3 3 = U 2 2 + -3 * U 3 2 + U 5 2 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 3 2) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e21 : 3 * U 3 2 + -3 * U 3 3 = U 2 3 + -3 * U 3 3 + U 5 3 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 3 3) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e22 : 2 * U 3 2 + -2 * U 3 4 = U 2 4 + -3 * U 3 4 + U 5 4 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 3 4) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e23 : U 3 1 + U 3 3 + -2 * U 3 5 = U 2 5 + -3 * U 3 5 + U 5 5 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 3 5) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e36 : -1 * U 0 0 + 3 * U 0 1 = -1 * U 0 0 + U 1 0 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 0) hT
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e37 : U 0 0 + -3 * U 0 1 + U 0 5 = -1 * U 0 1 + U 1 1 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 1) hT
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e38 : -1 * U 0 2 + 3 * U 0 3 + 2 * U 0 4 = -1 * U 0 2 + U 1 2 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 2) hT
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e39 : U 0 2 + -3 * U 0 3 + U 0 5 = -1 * U 0 3 + U 1 3 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 3) hT
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e40 : -2 * U 0 4 = -1 * U 0 4 + U 1 4 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 0 4) hT
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e48 : -1 * U 2 0 + 3 * U 2 1 = -1 * U 2 0 + U 3 0 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 2 0) hT
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e49 : U 2 0 + -3 * U 2 1 + U 2 5 = -1 * U 2 1 + U 3 1 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 2 1) hT
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e50 : -1 * U 2 2 + 3 * U 2 3 + 2 * U 2 4 = -1 * U 2 2 + U 3 2 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 2 2) hT
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e51 : U 2 2 + -3 * U 2 3 + U 2 5 = -1 * U 2 3 + U 3 3 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 2 3) hT
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e53 : -2 * U 2 5 = -1 * U 2 5 + U 3 5 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 2 5) hT
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  have e60 : -1 * U 4 0 + 3 * U 4 1 = 2 * U 2 0 + -2 * U 4 0 := by
    have e := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 4 0) hT
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, bdiLC, bdiL] at e
    linear_combination e
  ext i j
  fin_cases i <;> fin_cases j
  · norm_num [Matrix.one_apply]
  · norm_num [Matrix.one_apply]
    linear_combination ((-1 / 8) : ℂ) * e0 + ((3 / 8) : ℂ) * e36
  · norm_num [Matrix.one_apply]
    linear_combination ((-1 / 6) : ℂ) * e0 + ((-1 / 3) : ℂ) * e1 + ((1 / 6) : ℂ) * e2 + ((1 / 3) : ℂ) * e3 + ((1 / 2) : ℂ) * e4 + ((1 / 2) : ℂ) * e36 + e37 + ((-1 / 2) : ℂ) * e38 + (-1 : ℂ) * e39 + ((-3 / 2) : ℂ) * e40
  · norm_num [Matrix.one_apply]
    linear_combination ((-1 / 8) : ℂ) * e0 + ((-1 / 4) : ℂ) * e1 + ((1 / 4) : ℂ) * e3 + ((3 / 8) : ℂ) * e36 + ((3 / 4) : ℂ) * e37 + ((-3 / 4) : ℂ) * e39
  · norm_num [Matrix.one_apply]
    linear_combination ((1 / 6) : ℂ) * e0 + ((1 / 3) : ℂ) * e1 + ((-1 / 6) : ℂ) * e2 + ((-1 / 3) : ℂ) * e3 + ((-1 / 2) : ℂ) * e36 + (-1 : ℂ) * e37 + ((1 / 2) : ℂ) * e38 + e39
  · norm_num [Matrix.one_apply]
    linear_combination ((-1 / 6) : ℂ) * e0 + ((-1 / 3) : ℂ) * e1 + ((1 / 2) : ℂ) * e36 + e37
  · norm_num [Matrix.one_apply]
    linear_combination ((-3 / 8) : ℂ) * e0 + ((1 / 8) : ℂ) * e36
  · norm_num [Matrix.one_apply]
    linear_combination ((1 / 12) : ℂ) * e0 + ((-1 / 3) : ℂ) * e1 + ((-1 / 4) : ℂ) * e36
  · norm_num [Matrix.one_apply]
    linear_combination ((-1 / 24) : ℂ) * e0 + ((-1 / 12) : ℂ) * e1 + ((-1 / 3) : ℂ) * e2 + ((1 / 12) : ℂ) * e3 + ((1 / 8) : ℂ) * e36 + ((1 / 4) : ℂ) * e37 + ((-1 / 4) : ℂ) * e39
  · norm_num [Matrix.one_apply]
    linear_combination ((-1 / 12) : ℂ) * e0 + ((-1 / 6) : ℂ) * e1 + ((1 / 6) : ℂ) * e2 + ((-1 / 6) : ℂ) * e3 + ((1 / 2) : ℂ) * e4 + ((1 / 4) : ℂ) * e36 + ((1 / 2) : ℂ) * e37 + ((-1 / 2) : ℂ) * e38 + ((-1 / 2) : ℂ) * e39 + ((-3 / 2) : ℂ) * e40
  · norm_num [Matrix.one_apply]
    linear_combination ((-1 / 6) : ℂ) * e0 + ((-1 / 3) : ℂ) * e1 + ((1 / 6) : ℂ) * e2 + ((1 / 3) : ℂ) * e3 + ((1 / 2) : ℂ) * e36 + e37 + ((-1 / 2) : ℂ) * e38 + (-1 : ℂ) * e39 + (-1 : ℂ) * e40
  · norm_num [Matrix.one_apply]
    linear_combination ((-1 / 36) : ℂ) * e0 + ((1 / 36) : ℂ) * e1 + ((1 / 12) : ℂ) * e3 + ((-1 / 3) : ℂ) * e5 + ((1 / 12) : ℂ) * e36 + ((-1 / 12) : ℂ) * e37 + ((-1 / 4) : ℂ) * e39
  · norm_num [Matrix.one_apply]
    linear_combination ((1 / 4) : ℂ) * e0 + ((3 / 4) : ℂ) * e1 + ((9 / 4) : ℂ) * e6 + ((-5 / 4) : ℂ) * e7 + ((-1 / 4) : ℂ) * e12 + ((-3 / 4) : ℂ) * e13 + ((-9 / 4) : ℂ) * e18 + ((5 / 4) : ℂ) * e19 + ((-1 / 2) : ℂ) * e60
  · norm_num [Matrix.one_apply]
    linear_combination ((-1 / 8) : ℂ) * e0 + ((-1 / 8) : ℂ) * e7 + ((1 / 8) : ℂ) * e19 + ((3 / 8) : ℂ) * e48
  · norm_num [Matrix.one_apply]
    linear_combination ((-11 / 18) : ℂ) * e0 + ((-25 / 18) : ℂ) * e1 + ((1 / 6) : ℂ) * e2 + ((5 / 12) : ℂ) * e3 + ((1 / 2) : ℂ) * e4 + ((-1 / 3) : ℂ) * e5 + ((-15 / 4) : ℂ) * e6 + ((7 / 4) : ℂ) * e7 + ((3 / 2) : ℂ) * e8 + (-1 : ℂ) * e9 + (-1 : ℂ) * e11 + ((1 / 4) : ℂ) * e12 + ((3 / 4) : ℂ) * e13 + ((15 / 4) : ℂ) * e18 + ((-7 / 4) : ℂ) * e19 + ((-3 / 2) : ℂ) * e20 + e21 + e23 + ((-5 / 12) : ℂ) * e36 + ((-7 / 12) : ℂ) * e37 + ((-1 / 2) : ℂ) * e38 + ((-3 / 4) : ℂ) * e39 + ((-3 / 2) : ℂ) * e40 + ((3 / 2) : ℂ) * e48 + ((5 / 2) : ℂ) * e49 + ((-1 / 2) : ℂ) * e51 + e53 + ((1 / 2) : ℂ) * e60
  · norm_num [Matrix.one_apply]
    linear_combination ((-1 / 8) : ℂ) * e0 + ((-1 / 4) : ℂ) * e1 + ((1 / 4) : ℂ) * e3 + ((-3 / 4) : ℂ) * e6 + ((3 / 8) : ℂ) * e7 + ((3 / 4) : ℂ) * e8 + ((-1 / 2) : ℂ) * e9 + ((3 / 4) : ℂ) * e18 + ((-3 / 8) : ℂ) * e19 + ((-3 / 4) : ℂ) * e20 + ((1 / 2) : ℂ) * e21 + ((3 / 8) : ℂ) * e48 + ((3 / 4) : ℂ) * e49 + ((-3 / 4) : ℂ) * e51
  · norm_num [Matrix.one_apply]
    linear_combination ((1 / 6) : ℂ) * e0 + ((1 / 3) : ℂ) * e1 + ((-1 / 6) : ℂ) * e2 + ((-1 / 3) : ℂ) * e3 + e6 + ((-1 / 2) : ℂ) * e7 + (-1 : ℂ) * e8 + ((1 / 2) : ℂ) * e9 + (-1 : ℂ) * e18 + ((1 / 2) : ℂ) * e19 + e20 + ((-1 / 2) : ℂ) * e21 + ((-1 / 2) : ℂ) * e48 + (-1 : ℂ) * e49 + ((1 / 2) : ℂ) * e50 + e51
  · norm_num [Matrix.one_apply]
    linear_combination ((-1 / 6) : ℂ) * e0 + ((-1 / 3) : ℂ) * e1 + (-1 : ℂ) * e6 + ((1 / 2) : ℂ) * e7 + e18 + ((-1 / 2) : ℂ) * e19 + ((1 / 2) : ℂ) * e48 + e49
  · norm_num [Matrix.one_apply]
    linear_combination ((-3 / 8) : ℂ) * e0 + ((-3 / 8) : ℂ) * e7 + ((3 / 8) : ℂ) * e19 + ((1 / 8) : ℂ) * e48
  · norm_num [Matrix.one_apply]
    linear_combination ((1 / 3) : ℂ) * e0 + ((5 / 12) : ℂ) * e1 + ((5 / 4) : ℂ) * e6 + ((-1 / 2) : ℂ) * e7 + ((-1 / 4) : ℂ) * e12 + ((-3 / 4) : ℂ) * e13 + ((-5 / 4) : ℂ) * e18 + ((1 / 2) : ℂ) * e19 + ((-1 / 4) : ℂ) * e48 + ((-1 / 2) : ℂ) * e60
  · norm_num [Matrix.one_apply]
    linear_combination ((-1 / 24) : ℂ) * e0 + ((-1 / 12) : ℂ) * e1 + ((-1 / 3) : ℂ) * e2 + ((1 / 12) : ℂ) * e3 + ((-1 / 4) : ℂ) * e6 + ((1 / 8) : ℂ) * e7 + ((1 / 4) : ℂ) * e8 + ((-1 / 2) : ℂ) * e9 + ((1 / 4) : ℂ) * e18 + ((-1 / 8) : ℂ) * e19 + ((-1 / 4) : ℂ) * e20 + ((1 / 2) : ℂ) * e21 + ((1 / 8) : ℂ) * e48 + ((1 / 4) : ℂ) * e49 + ((-1 / 4) : ℂ) * e51
  · norm_num [Matrix.one_apply]
    linear_combination ((-19 / 36) : ℂ) * e0 + ((-11 / 9) : ℂ) * e1 + ((1 / 6) : ℂ) * e2 + ((-1 / 12) : ℂ) * e3 + ((1 / 2) : ℂ) * e4 + ((-1 / 3) : ℂ) * e5 + ((-13 / 4) : ℂ) * e6 + ((3 / 2) : ℂ) * e7 + (-1 : ℂ) * e11 + ((1 / 4) : ℂ) * e12 + ((3 / 4) : ℂ) * e13 + ((13 / 4) : ℂ) * e18 + ((-3 / 2) : ℂ) * e19 + e23 + ((-5 / 12) : ℂ) * e36 + ((-7 / 12) : ℂ) * e37 + ((-1 / 2) : ℂ) * e38 + ((-3 / 4) : ℂ) * e39 + ((-3 / 2) : ℂ) * e40 + ((5 / 4) : ℂ) * e48 + (2 : ℂ) * e49 + e53 + ((1 / 2) : ℂ) * e60
  · norm_num [Matrix.one_apply]
    linear_combination ((-1 / 6) : ℂ) * e0 + ((-1 / 3) : ℂ) * e1 + ((1 / 6) : ℂ) * e2 + ((1 / 3) : ℂ) * e3 + ((3 / 2) : ℂ) * e6 + ((-3 / 4) : ℂ) * e7 + ((-3 / 2) : ℂ) * e8 + ((3 / 2) : ℂ) * e9 + (-1 : ℂ) * e10 + ((-3 / 2) : ℂ) * e18 + ((3 / 4) : ℂ) * e19 + ((3 / 2) : ℂ) * e20 + ((-3 / 2) : ℂ) * e21 + e22 + ((5 / 4) : ℂ) * e36 + ((5 / 2) : ℂ) * e37 + (-1 : ℂ) * e38 + ((-5 / 2) : ℂ) * e39 + (-1 : ℂ) * e40 + ((-3 / 4) : ℂ) * e48 + ((-3 / 2) : ℂ) * e49 + ((1 / 2) : ℂ) * e50 + ((3 / 2) : ℂ) * e51
  · norm_num [Matrix.one_apply]
    linear_combination ((1 / 6) : ℂ) * e0 + ((1 / 3) : ℂ) * e1 + e6 + ((-1 / 2) : ℂ) * e7 + (-1 : ℂ) * e18 + ((1 / 2) : ℂ) * e19 + ((-1 / 2) : ℂ) * e48 + (-1 : ℂ) * e49 + (-1 : ℂ) * e53
  · norm_num [Matrix.one_apply]
    linear_combination ((1 / 2) : ℂ) * e0 + ((1 / 2) : ℂ) * e7 + ((-1 / 2) : ℂ) * e12 + ((-1 / 2) : ℂ) * e19
  · norm_num [Matrix.one_apply]
    linear_combination ((1 / 2) : ℂ) * e1 + ((3 / 2) : ℂ) * e6 + (-1 : ℂ) * e7 + ((-1 / 2) : ℂ) * e13 + ((-3 / 2) : ℂ) * e18 + e19
  · norm_num [Matrix.one_apply]
    linear_combination ((1 / 2) : ℂ) * e2 + ((1 / 2) : ℂ) * e9 + ((-1 / 2) : ℂ) * e14 + ((-1 / 2) : ℂ) * e21
  · norm_num [Matrix.one_apply]
    linear_combination ((1 / 2) : ℂ) * e3 + ((3 / 2) : ℂ) * e8 + (-1 : ℂ) * e9 + ((-1 / 2) : ℂ) * e15 + ((-3 / 2) : ℂ) * e20 + e21
  · norm_num [Matrix.one_apply]
    linear_combination ((-4 / 9) : ℂ) * e0 + ((-19 / 18) : ℂ) * e1 + ((1 / 12) : ℂ) * e3 + ((1 / 2) : ℂ) * e4 + ((-1 / 3) : ℂ) * e5 + ((-13 / 2) : ℂ) * e6 + ((25 / 8) : ℂ) * e7 + ((17 / 4) : ℂ) * e8 + ((-7 / 2) : ℂ) * e9 + ((3 / 2) : ℂ) * e10 + (-1 : ℂ) * e11 + ((1 / 4) : ℂ) * e12 + ((3 / 4) : ℂ) * e13 + ((-1 / 2) : ℂ) * e16 + ((13 / 2) : ℂ) * e18 + ((-25 / 8) : ℂ) * e19 + ((-17 / 4) : ℂ) * e20 + ((7 / 2) : ℂ) * e21 + ((-3 / 2) : ℂ) * e22 + e23 + ((-55 / 24) : ℂ) * e36 + ((-13 / 3) : ℂ) * e37 + e38 + (3 : ℂ) * e39 + ((23 / 8) : ℂ) * e48 + ((21 / 4) : ℂ) * e49 + (-1 : ℂ) * e50 + ((-13 / 4) : ℂ) * e51 + e53 + ((1 / 2) : ℂ) * e60
  · norm_num [Matrix.one_apply]
    linear_combination ((-7 / 24) : ℂ) * e0 + ((-11 / 24) : ℂ) * e1 + ((1 / 8) : ℂ) * e3 + ((-11 / 8) : ℂ) * e6 + ((5 / 8) : ℂ) * e7 + ((3 / 8) : ℂ) * e8 + ((-1 / 4) : ℂ) * e9 + ((-1 / 2) : ℂ) * e17 + ((11 / 8) : ℂ) * e18 + ((-5 / 8) : ℂ) * e19 + ((-3 / 8) : ℂ) * e20 + ((1 / 4) : ℂ) * e21 + ((7 / 8) : ℂ) * e48 + ((11 / 8) : ℂ) * e49 + ((-3 / 8) : ℂ) * e51 + ((3 / 2) : ℂ) * e53
  · norm_num [Matrix.one_apply]
    linear_combination ((-2 / 3) : ℂ) * e0 + ((-1 / 3) : ℂ) * e1 + (-1 : ℂ) * e6
  · norm_num [Matrix.one_apply]
    linear_combination (-1 : ℂ) * e0 + (-1 : ℂ) * e7
  · norm_num [Matrix.one_apply]
    linear_combination ((-2 / 3) : ℂ) * e2 + ((-1 / 3) : ℂ) * e3 + (-1 : ℂ) * e8
  · norm_num [Matrix.one_apply]
    linear_combination (-1 : ℂ) * e2 + (-1 : ℂ) * e9
  · norm_num [Matrix.one_apply]
    linear_combination ((-5 / 12) : ℂ) * e0 + ((-5 / 6) : ℂ) * e1 + ((-1 / 3) : ℂ) * e2 + ((5 / 6) : ℂ) * e3 + (-1 : ℂ) * e10 + ((5 / 4) : ℂ) * e36 + ((5 / 2) : ℂ) * e37 + (-1 : ℂ) * e38 + ((-5 / 2) : ℂ) * e39 + (-1 : ℂ) * e40
  · norm_num [Matrix.one_apply]
    linear_combination ((5 / 36) : ℂ) * e0 + ((-5 / 36) : ℂ) * e1 + ((1 / 6) : ℂ) * e2 + ((-1 / 12) : ℂ) * e3 + ((1 / 2) : ℂ) * e4 + ((-1 / 3) : ℂ) * e5 + (-1 : ℂ) * e11 + ((-5 / 12) : ℂ) * e36 + ((-7 / 12) : ℂ) * e37 + ((-1 / 2) : ℂ) * e38 + ((-3 / 4) : ℂ) * e39 + ((-3 / 2) : ℂ) * e40
