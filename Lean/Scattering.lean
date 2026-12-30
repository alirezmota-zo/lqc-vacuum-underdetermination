import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic

/-! The constant-γ interval. All mode potentials are divided by a² κ ρ.
The input t is the signed square root of 1−x in the dressed term. -/
namespace PC1786.Scattering

/-- Positive intervals for the four Schrödinger potentials, including either
constant dressed sign. The background need only traverse the indicated range. -/
theorem four_positive (x t : ℝ) (hx : 1/100 ≤ x) (hx' : x ≤ 1/10)
    (ht : t ^ 2 = 1 - x) :
    let γ : ℝ := 1/100
    let d := 1 - γ / 2
    let Ht := (4 - 3 * γ) / 6
    let Dt := 2 / 3 * (1 - x) - γ / 2 * (1 - 2 * x)
    let Hs := Ht - (3/2) * d * γ * x
    let Ds := Dt - d * γ * (6 - (9/2)*x + 6 * t)
    0 < Ht ∧ 0 < Dt ∧ 0 < Hs ∧ 0 < Ds := by
  have h : t ≤ 1 := by nlinarith [sq_nonneg (t - 1)]
  dsimp only
  exact ⟨by norm_num, by linarith, by linarith, by linarith⟩

/-- Simplification of the bracket of the hybrid scalar correction. -/
theorem hybrid_correction (x : ℝ) :
    (3/2) * (1 - 2*x) + (3/2) * (1 - x) + 3 - 6 * (1 - x)
      = 3/2 * x := by
  ring

/-- For a positive covariance (q,c,p) with det ≥ 1/4 in the first vacuum's
frame, a diagonal symplectic squeeze (l,1/l) costs at least
(l + 1/l)/2 - 1 in total number in the two frames. -/
theorem occupation_bound {q c p l : ℝ} (hq : 0 < q) (hl : 0 < l)
    (hd : 1/4 ≤ q * p - c^2) :
    (q + p - 1) / 2 + (l^2 * q + (1/l)^2 * p - 1) / 2 ≥ (l + 1/l)/2 - 1 := by
  have h : l ≤ l^2*q+p := by
    apply le_of_mul_le_mul_left _ hq
    nlinarith [sq_nonneg (l*q - 1/2), sq_nonneg c]
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + l^2 by positivity)
  field_simp
  linarith

end PC1786.Scattering
