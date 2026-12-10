import OMAStatements.S_mo_302356
import Mathlib

open scoped ContDiff

namespace OMA.P_mo_302356

lemma no_solution (f g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : f 0 = 1)
    (heq : ∀ x, g x - deriv (deriv g) x = f x) : False := by
  have hd := (contDiff_infty_iff_deriv.mp hg)
  have hg1 : Differentiable ℝ g := hd.1
  have hd2 := (contDiff_infty_iff_deriv.mp hd.2)
  have hg2 : Differentiable ℝ (deriv g) := hd2.1
  set h : ℝ → ℝ := fun x => (g x - deriv g x) * Real.exp x with h_def
  have hder : ∀ x, HasDerivAt h (f x * Real.exp x) x := by
    intro x
    have h1 : HasDerivAt (fun x => g x - deriv g x) (deriv g x - deriv (deriv g) x) x :=
      (hg1 x).hasDerivAt.sub (hg2 x).hasDerivAt
    have h2 : HasDerivAt h ((deriv g x - deriv (deriv g) x) * Real.exp x +
        (g x - deriv g x) * Real.exp x) x := h1.mul (Real.hasDerivAt_exp x)
    convert h2 using 1
    rw [← heq x]
    ring
  have hmono : Monotone h := by
    apply monotone_of_deriv_nonneg
    · intro x; exact (hder x).differentiableAt
    · intro x
      rw [(hder x).deriv]
      exact mul_nonneg (hf0 x) (Real.exp_pos x).le
  have hsupp : HasCompactSupport h :=
    (hgc.sub hgc.deriv).mul_right
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  have hout : ∀ x, R < |x| → h x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hR hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  have hzero : ∀ x, h x = 0 := by
    intro x
    have ha : h (-(|x| + |R| + 1)) = 0 := by
      apply hout
      rw [abs_neg, abs_of_pos (by positivity)]
      linarith [le_abs_self R, abs_nonneg x]
    have hb : h (|x| + |R| + 1) = 0 := by
      apply hout
      rw [abs_of_pos (by positivity)]
      linarith [le_abs_self R, abs_nonneg x]
    have h1 : h (-(|x| + |R| + 1)) ≤ h x := hmono (by linarith [neg_abs_le x, abs_nonneg R])
    have h2 : h x ≤ h (|x| + |R| + 1) := hmono (by linarith [le_abs_self x, abs_nonneg R])
    linarith
  have hconst : h = fun _ => 0 := funext hzero
  have hd0 := hder 0
  rw [hconst] at hd0
  have := hd0.unique (hasDerivAt_const 0 (0 : ℝ))
  rw [hf1, Real.exp_zero] at this
  norm_num at this

end OMA.P_mo_302356

theorem OMA.solution : type_of% @OMA.S_mo_302356.main := by
  rintro ⟨P, hP⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : OMA.S_mo_302356.TestFunction := ⟨b, b.contDiff, b.hasCompactSupport⟩
  exact OMA.P_mo_302356.no_solution b (P (P f)).val (P (P f)).2.1 (P (P f)).2.2
    (fun x => b.nonneg) (b.one_of_mem_closedBall (by simpa using b.rIn_pos.le)) (hP f)
