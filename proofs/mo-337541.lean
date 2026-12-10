import OMAStatements.S_mo_337541
import Mathlib

open MeasureTheory Set

namespace OMA.P_mo_337541

open OMA.S_mo_337541

lemma target_meas : Measurable target := by
  unfold target
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

lemma target_pre : target ⁻¹' {0} = Iio (1 / 2 : ℝ) := by
  ext x
  show (if x < 1 / 2 then (0 : ℝ) else 1) = 0 ↔ x < 1 / 2
  by_cases h : x < 1 / 2
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]; exact ⟨fun h1 => absurd h1 one_ne_zero, fun h1 => absurd h1 h⟩

lemma map_target_zero : (inputLaw.map target {0}).toReal = 1 / 2 := by
  rw [Measure.map_apply target_meas (measurableSet_singleton 0), target_pre, inputLaw,
    Measure.restrict_apply measurableSet_Iio]
  have : Iio (1 / 2 : ℝ) ∩ Icc 0 1 = Ico 0 (1 / 2) := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [this, Real.volume_Ico]
  norm_num

end OMA.P_mo_337541

theorem OMA.solution : type_of% @OMA.S_mo_337541.main := by
  refine ⟨OMA.P_mo_337541.target_meas, ?_, ?_⟩
  · refine ⟨?_⟩
    rw [OMA.S_mo_337541.inputLaw, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Icc]
    norm_num
  · intro p
    refine ⟨{0}, measurableSet_singleton 0, ?_⟩
    rw [OMA.P_mo_337541.map_target_zero]
    have hm : Measurable (fun x : ℝ => p.eval x) := p.continuous.measurable
    rw [Measure.map_apply hm (measurableSet_singleton 0)]
    by_cases hp : p = 0
    · subst hp
      have : (fun x : ℝ => (0 : Polynomial ℝ).eval x) ⁻¹' {0} = univ := by
        ext x; simp
      rw [this, OMA.S_mo_337541.inputLaw, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        Real.volume_Icc]
      norm_num
    · have hfin : ((fun x : ℝ => p.eval x) ⁻¹' {0}).Finite := by
        have := Polynomial.finite_setOfPred_isRoot hp
        convert this using 1
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_setOf_eq, Polynomial.IsRoot.def]
      have h0 : OMA.S_mo_337541.inputLaw ((fun x : ℝ => p.eval x) ⁻¹' {0}) = 0 := by
        apply le_antisymm _ bot_le
        calc OMA.S_mo_337541.inputLaw ((fun x : ℝ => p.eval x) ⁻¹' {0})
            ≤ volume ((fun x : ℝ => p.eval x) ⁻¹' {0}) := Measure.restrict_apply_le _ _
          _ = 0 := hfin.measure_zero volume
      rw [h0]
      norm_num
