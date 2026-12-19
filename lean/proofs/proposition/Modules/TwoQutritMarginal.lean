import Mathlib
import D5.S3.Quantum.Entanglement.Witness.ThreeQutritCompletelySymmetricEntangled

namespace TwoQutritMarginal

open scoped BigOperators

open private state moment counts_three from
  D5.S3.Quantum.Entanglement.Witness.ThreeQutritCompletelySymmetricEntangled

noncomputable section

/-- Trace out the final tensor factor, keeping the first two qutrits. -/
def canonicalMarginal (ρ : Matrix (Fin 3 → Fin 3) (Fin 3 → Fin 3) ℂ) :
    Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℂ :=
  fun u w => ∑ t : Fin 3, ρ ![u 0, u 1, t] ![w 0, w 1, t]

private def rawVector (s : Fin 8) : Fin 3 → ℝ :=
  ![![1, 1, 0], ![1, -1, 0], ![2, 0, 1], ![2, 0, -1],
    ![0, 2, 1], ![0, 2, -1], ![1, 0, 0], ![0, 1, 0]] s

private def lengthSq (s : Fin 8) : ℝ := ![2, 2, 5, 5, 5, 5, 1, 1] s

private def coefficient (s : Fin 8) : ℝ :=
  ![6, 6, 15 / 4, 15 / 4, 15 / 4, 15 / 4, 24, 24] s

def weight (s : Fin 8) : ℝ := coefficient s * lengthSq s ^ 2 / 471

def vector (s : Fin 8) (_ : Fin 2) (j : Fin 3) : ℂ :=
  (rawVector s j / Real.sqrt (lengthSq s) : ℝ)

private theorem lengthSq_pos (s : Fin 8) : 0 < lengthSq s := by
  fin_cases s <;> norm_num [lengthSq]

private theorem rawVector_norm (s : Fin 8) :
    ∑ j : Fin 3, rawVector s j ^ 2 = lengthSq s := by
  fin_cases s <;> norm_num [rawVector, lengthSq, Fin.sum_univ_succ]

theorem vector_unit (s : Fin 8) (k : Fin 2) :
    (∑ j, Complex.normSq (vector s k j)) = 1 := by
  simp only [vector, Complex.normSq_ofReal, ← pow_two, div_pow, ← Finset.sum_div,
    Real.sq_sqrt (lengthSq_pos s).le, rawVector_norm]
  exact div_self (lengthSq_pos s).ne'

theorem weight_pos (s : Fin 8) : 0 < weight s := by
  fin_cases s <;> norm_num [weight, coefficient, lengthSq]

theorem weight_sum : (∑ s, weight s) = 1 := by
  norm_num [weight, coefficient, lengthSq, Fin.sum_univ_succ]

private theorem normalized_term (s : Fin 8) (a b c d : Fin 3) :
    (weight s : ℂ) * ((vector s 0 a * vector s 1 b) *
      star (vector s 0 c * vector s 1 d)) =
      ((coefficient s * (rawVector s a * rawVector s b *
        rawVector s c * rawVector s d) / 471 : ℝ) : ℂ) := by
  simp only [vector, ← Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.ofReal_inj, weight]
  have hsq : Real.sqrt (lengthSq s) ^ 2 = lengthSq s := Real.sq_sqrt (lengthSq_pos s).le
  have hs : Real.sqrt (lengthSq s) ≠ 0 := (Real.sqrt_pos.2 (lengthSq_pos s)).ne'
  have h4 : lengthSq s ^ 2 = Real.sqrt (lengthSq s) ^ 4 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, hsq]
  rw [h4]
  field_simp [hs]

private theorem state_entry (a b c d t : Fin 3) :
    state ![a, b, t] ![c, d, t] =
    ((moment (fun j => ((if a = j then 1 else 0) + (if b = j then 1 else 0) +
        (if t = j then 1 else 0)) + ((if c = j then 1 else 0) +
        (if d = j then 1 else 0) + (if t = j then 1 else 0))) / 471 : ℝ) : ℂ) := by
  simp only [state, counts_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  rfl

private def EntryMatches (a b c d : Fin 3) : Prop :=
  (∑ t : Fin 3, state ![a, b, t] ![c, d, t]) =
    ∑ s : Fin 8, ((coefficient s * (rawVector s a * rawVector s b *
      rawVector s c * rawVector s d) / 471 : ℝ) : ℂ)

private theorem entry_00 (c d : Fin 3) : EntryMatches 0 0 c d := by
  simp only [EntryMatches, state_entry, ← Complex.ofReal_sum, Complex.ofReal_inj]
  fin_cases c <;> fin_cases d <;>
    norm_num [moment, coefficient, rawVector, Fin.sum_univ_succ, funext_iff,
      Fin.forall_fin_succ]

private theorem entry_01 (c d : Fin 3) : EntryMatches 0 1 c d := by
  simp only [EntryMatches, state_entry, ← Complex.ofReal_sum, Complex.ofReal_inj]
  fin_cases c <;> fin_cases d <;>
    norm_num [moment, coefficient, rawVector, Fin.sum_univ_succ, funext_iff,
      Fin.forall_fin_succ]

private theorem entry_02 (c d : Fin 3) : EntryMatches 0 2 c d := by
  simp only [EntryMatches, state_entry, ← Complex.ofReal_sum, Complex.ofReal_inj]
  fin_cases c <;> fin_cases d <;>
    norm_num [moment, coefficient, rawVector, Fin.sum_univ_succ, funext_iff,
      Fin.forall_fin_succ]

private theorem entry_10 (c d : Fin 3) : EntryMatches 1 0 c d := by
  simp only [EntryMatches, state_entry, ← Complex.ofReal_sum, Complex.ofReal_inj]
  fin_cases c <;> fin_cases d <;>
    norm_num [moment, coefficient, rawVector, Fin.sum_univ_succ, funext_iff,
      Fin.forall_fin_succ]

private theorem entry_11 (c d : Fin 3) : EntryMatches 1 1 c d := by
  simp only [EntryMatches, state_entry, ← Complex.ofReal_sum, Complex.ofReal_inj]
  fin_cases c <;> fin_cases d <;>
    norm_num [moment, coefficient, rawVector, Fin.sum_univ_succ, funext_iff,
      Fin.forall_fin_succ]

private theorem entry_12 (c d : Fin 3) : EntryMatches 1 2 c d := by
  simp only [EntryMatches, state_entry, ← Complex.ofReal_sum, Complex.ofReal_inj]
  fin_cases c <;> fin_cases d <;>
    norm_num [moment, coefficient, rawVector, Fin.sum_univ_succ, funext_iff,
      Fin.forall_fin_succ]

private theorem entry_20 (c d : Fin 3) : EntryMatches 2 0 c d := by
  simp only [EntryMatches, state_entry, ← Complex.ofReal_sum, Complex.ofReal_inj]
  fin_cases c <;> fin_cases d <;>
    norm_num [moment, coefficient, rawVector, Fin.sum_univ_succ, funext_iff,
      Fin.forall_fin_succ]

private theorem entry_21 (c d : Fin 3) : EntryMatches 2 1 c d := by
  simp only [EntryMatches, state_entry, ← Complex.ofReal_sum, Complex.ofReal_inj]
  fin_cases c <;> fin_cases d <;>
    norm_num [moment, coefficient, rawVector, Fin.sum_univ_succ, funext_iff,
      Fin.forall_fin_succ]

private theorem entry_22 (c d : Fin 3) : EntryMatches 2 2 c d := by
  simp only [EntryMatches, state_entry, ← Complex.ofReal_sum, Complex.ofReal_inj]
  fin_cases c <;> fin_cases d <;>
    norm_num [moment, coefficient, rawVector, Fin.sum_univ_succ, funext_iff,
      Fin.forall_fin_succ]

private theorem marginal_entry (a b c d : Fin 3) : EntryMatches a b c d := by
  fin_cases a <;> fin_cases b
  · exact entry_00 c d
  · exact entry_01 c d
  · exact entry_02 c d
  · exact entry_10 c d
  · exact entry_11 c d
  · exact entry_12 c d
  · exact entry_20 c d
  · exact entry_21 c d
  · exact entry_22 c d

/-- The two-body marginal, expanded as eight unit pure product projectors. -/
theorem canonicalMarginal_expansion (u w : Fin 2 → Fin 3) :
    canonicalMarginal state u w =
      ∑ s : Fin 8, (weight s : ℂ) *
        ((∏ k, vector s k (u k)) * star (∏ k, vector s k (w k))) := by
  simp only [canonicalMarginal, Fin.prod_univ_two, normalized_term]
  exact marginal_entry (u 0) (u 1) (w 0) (w 1)

/-- The witness with the entrywise format of the frozen target. -/
theorem canonicalMarginal_witness :
    ∃ (m : ℕ) (p : Fin m → ℝ) (v : Fin m → Fin 2 → Fin 3 → ℂ),
      (∀ s, 0 < p s) ∧ (∑ s, p s) = 1 ∧
      (∀ s k, (∑ j, Complex.normSq (v s k j)) = 1) ∧
      ∀ u w, canonicalMarginal state u w = ∑ s, (p s : ℂ) *
        ((∏ k, v s k (u k)) * star (∏ k, v s k (w k))) :=
  ⟨8, weight, vector, weight_pos, weight_sum, vector_unit, canonicalMarginal_expansion⟩

end

end TwoQutritMarginal
