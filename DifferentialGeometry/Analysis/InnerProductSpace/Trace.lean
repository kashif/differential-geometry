import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Algebra.Order.Chebyshev

noncomputable section

open scoped BigOperators

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

theorem LinearMap.IsSymmetric.re_trace_sq_le_finrank_mul_re_trace_comp
    {A : V →ₗ[𝕜] V} (hA : A.IsSymmetric) :
    (RCLike.re (LinearMap.trace 𝕜 V A)) ^ 2 ≤ (Module.finrank 𝕜 V : ℝ) * RCLike.re (LinearMap.trace 𝕜 V (A.comp A)) := by
  let n := Module.finrank 𝕜 V
  have hn : Module.finrank 𝕜 V = n := rfl
  let b := hA.eigenvectorBasis hn
  let d := hA.eigenvalues hn
  have hd := hA.toMatrix_eigenvectorBasis hn
  have hsq : LinearMap.toMatrix b.toBasis b.toBasis (A.comp A) =
      Matrix.diagonal (fun i => RCLike.ofReal (d i) ^ 2) := by
    rw [LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis, hd,
      Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    simp only [Function.comp_apply, pow_two]
    rfl
  have htr : LinearMap.trace 𝕜 V A = ∑ i, RCLike.ofReal (d i) := by
    rw [LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis, hd, Matrix.trace_diagonal]
    rfl
  have htrsq : LinearMap.trace 𝕜 V (A.comp A) = ∑ i, RCLike.ofReal (d i) ^ 2 := by
    rw [LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis, hsq, Matrix.trace_diagonal]
  rw [htr, htrsq]
  simp only [map_sum, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  simpa only [Finset.card_univ, Fintype.card_fin] using sq_sum_le_card_mul_sum_sq
    (s := Finset.univ) (f := d)


theorem LinearMap.IsSymmetric.trace_sq_le_finrank_mul_trace_comp
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {A : V →ₗ[ℝ] V} (hA : A.IsSymmetric) :
    (LinearMap.trace ℝ V A) ^ 2 ≤ (Module.finrank ℝ V : ℝ) * LinearMap.trace ℝ V (A.comp A) := by
  exact hA.re_trace_sq_le_finrank_mul_re_trace_comp
