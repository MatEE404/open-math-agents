import OMAStatements.S_mo_416182
import Mathlib

namespace OMA.P_mo_416182

open OMA.S_mo_416182 Matrix

lemma det_toReal (u : Mat ℤ) : (toReal u).det = (u.det : ℝ) := by
  have := RingHom.map_det (Int.castRingHom ℝ) u
  simpa [toReal] using this.symm

lemma toReal_neg (u : Mat ℤ) : toReal (-u) = -toReal u := by
  ext i j
  simp [toReal]

lemma toReal_one : toReal (1 : Mat ℤ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toReal]

end OMA.P_mo_416182

open OMA.S_mo_416182 OMA.P_mo_416182 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_416182.main := by
  intro N hN
  refine ⟨fun a b ha hb => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨u, hu, hN', rfl⟩
    exact ⟨1, u, one_ne_zero, Or.inl hu, hN', (one_smul _ _).symm⟩
  · rintro ⟨t, u, ht, hu, hN', rfl⟩
    have hdet : (t • (toReal u * a)).det = t ^ 2 * (u.det : ℝ) := by
      rw [Matrix.det_smul, Matrix.det_mul, det_toReal, ha, Fintype.card_fin, mul_one]
    rw [hdet] at hb
    rcases hu with hu | hu
    · rw [hu] at hb
      push_cast at hb
      have ht2 : t = 1 ∨ t = -1 := by
        have h0 : (t - 1) * (t + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp h0 with h | h
        · left; linarith
        · right; linarith
      rcases ht2 with rfl | rfl
      · exact ⟨u, hu, hN', by simp⟩
      · refine ⟨-u, ?_, ?_, ?_⟩
        · rw [Matrix.det_neg]; simp [hu]
        · simpa using hN'
        · rw [toReal_neg, Matrix.neg_mul, neg_one_smul]
    · rw [hu] at hb
      push_cast at hb
      nlinarith [sq_nonneg t]
  · intro b hb
    rcases lt_or_gt_of_ne hb with hneg | hpos
    · set t := Real.sqrt (-b.det) with ht_def
      have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
      have htt : t ^ 2 = -b.det := Real.sq_sqrt (by linarith)
      let u : Mat ℤ := !![1, 0; 0, -1]
      have huu : toReal u * toReal u = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [u, toReal, Matrix.mul_apply, Fin.sum_univ_two]
      have hud : (toReal u).det = -1 := by
        rw [det_toReal]; simp [u, Matrix.det_fin_two]
      refine ⟨t⁻¹ • (toReal u * b), ?_, t, u, ht.ne', Or.inr (by simp [u, Matrix.det_fin_two]),
        by simp [u], ?_⟩
      · rw [Matrix.det_smul, Matrix.det_mul, hud, Fintype.card_fin, inv_pow, htt]
        have : -b.det ≠ 0 := by linarith
        field_simp
      · rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, ← Matrix.mul_assoc, huu,
          Matrix.one_mul]
    · set t := Real.sqrt b.det with ht_def
      have ht : 0 < t := Real.sqrt_pos.mpr hpos
      have htt : t ^ 2 = b.det := Real.sq_sqrt hpos.le
      refine ⟨t⁻¹ • b, ?_, t, 1, ht.ne', Or.inl (by simp), by simp, ?_⟩
      · rw [Matrix.det_smul, Fintype.card_fin, inv_pow, htt]
        field_simp
      · rw [toReal_one, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
