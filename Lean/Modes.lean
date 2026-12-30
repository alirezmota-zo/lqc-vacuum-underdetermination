import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Normalized complex modes of a real time-dependent oscillator

The independent variable is real conformal time. At one fixed wavenumber the
coefficient `f` stands for `U - k^2`. The variational result assumes the
inhomogeneous tangent equation, and proves the endpoint identity by integration.
No existence theorem for the family of backgrounds is assumed by the algebra.
-/

namespace PC1786.Modes

open Complex
open scoped ComplexConjugate

/-- Real-time oscillator equations for the complex position and momentum. -/
def Solves (J : Set ℝ) (f : ℝ → ℝ) (q p : ℝ → ℂ) : Prop :=
  ∀ t ∈ J, HasDerivAt q (p t) t ∧ HasDerivAt p ((f t : ℂ) * q t) t

/-- The normalized Wronskian convention is `wr q p = I`. -/
def wr (q p : ℂ) : ℂ := q * conj p - p * conj q

/-- Conjugating the trajectory gives another solution with the same real coefficient. -/
theorem Solves.conjugate {J f q p} (hs : Solves J f q p) :
    Solves J f (fun t => conj (q t)) (fun t => conj (p t)) := by
  intro t ht
  obtain ⟨hq, hp⟩ := hs t ht
  exact ⟨hq.star, by simpa only [Complex.star_def, map_mul, conj_ofReal] using hp.star⟩

/-- The Wronskian has zero derivative pointwise. -/
theorem Solves.wr_derivative {J f q p} (hs : Solves J f q p) (t : ℝ) (ht : t ∈ J) :
    HasDerivAt (fun x => wr (q x) (p x)) 0 t := by
  obtain ⟨hq, hp⟩ := hs t ht
  obtain ⟨hbq, hbp⟩ := hs.conjugate t ht
  have hd := (hq.mul hbp).sub (hp.mul hbq)
  convert hd using 1
  · rfl
  · ring

/-- Normalization at one time propagates throughout a convex time interval. -/
theorem Solves.wr_constant {J f q p} (hs : Solves J f q p) (hJ : Convex ℝ J)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    wr (q b) (p b) = wr (q a) (p a) := by
  have hn := hJ.norm_image_sub_le_of_norm_deriv_le
    (f := fun t => wr (q t) (p t)) (C := 0)
    (fun t ht => (hs.wr_derivative t ht).differentiableAt)
    (fun t ht => by rw [(hs.wr_derivative t ht).deriv, norm_zero]) ha hb
  rw [zero_mul] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))

/-- A normalized solution is nonzero at every point of normalization. -/
theorem position_ne_zero {q p : ℂ} (hw : wr q p = I) : q ≠ 0 := by
  intro h
  have hI : I = 0 := by simpa [wr, h] using hw.symm
  exact I_ne_zero hI

/-- A constant complex linear combination of a solution and its conjugate. -/
def mix (A B z : ℂ) : ℂ := A * z + B * conj z

/-- Mixing commutes with real oscillator evolution, including at a turning point. -/
theorem Solves.mix_solution {J f q p} (hs : Solves J f q p) (A B : ℂ) :
    Solves J f (fun t => mix A B (q t)) (fun t => mix A B (p t)) := by
  intro t ht
  obtain ⟨hq, hp⟩ := hs t ht
  obtain ⟨hbq, hbp⟩ := hs.conjugate t ht
  refine ⟨(hq.const_mul A).add (hbq.const_mul B), ?_⟩
  convert (hp.const_mul A).add (hbp.const_mul B) using 1
  · rfl
  · unfold mix
    ring

/-- Exact transformation of the Wronskian under general Bogoliubov mixing. -/
theorem wr_mix (A B q p : ℂ) :
    wr (mix A B q) (mix A B p) = ((normSq A - normSq B : ℝ) : ℂ) * wr q p := by
  simp only [wr, mix, map_add, map_mul, starRingEnd_self_apply,
    ofReal_sub, ← mul_conj]
  ring

/-- Branch-free phase at the chosen readout. -/
noncomputable def phase (z : ℂ) : ℂ := z / conj z

/-- The phase is unimodular at nonvanishing data. -/
theorem phase_unit {z : ℂ} (hz : z ≠ 0) : normSq (phase z) = 1 := by
  rw [phase, normSq_div, normSq_conj, div_self (normSq_pos.mpr hz).ne']

/-- `z` is held fixed at readout, `x` denotes the position or momentum at any time. -/
noncomputable def squeeze (r : ℝ) (z x : ℂ) : ℂ :=
  mix (Real.cosh r) ((Real.sinh r : ℂ) * phase z) x

/-- Signed rapidity produces the two normalized trajectories with a common phase. -/
theorem wr_squeeze (r : ℝ) {z : ℂ} (hz : z ≠ 0) (q p : ℂ) :
    wr (squeeze r z q) (squeeze r z p) = wr q p := by
  unfold squeeze
  rw [wr_mix, normSq_mul, phase_unit hz, mul_one, normSq_ofReal, normSq_ofReal,
    ← sq, ← sq, Real.cosh_sq_sub_sinh_sq, ofReal_one, one_mul]

/-- Exact readout amplitude, for either sign. -/
theorem squeeze_at_readout (r : ℝ) {z : ℂ} (hz : z ≠ 0) :
    squeeze r z z = (Real.exp r : ℂ) * z := by
  have hb : conj z ≠ 0 := by simpa
  rw [squeeze, mix, phase, mul_assoc (Real.sinh r : ℂ), div_mul_cancel₀ _ hb,
    ← add_mul, ← ofReal_add, Real.cosh_add_sinh]

/-- Full trajectory, normalization and readout conclusion from a single Cauchy
normalization. The reference time `a` and readout time `b` are independent. -/
theorem Solves.normalized_squeeze {J f q p} (hs : Solves J f q p) (hJ : Convex ℝ J)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hw : wr (q a) (p a) = I) (r : ℝ) :
    Solves J f (fun t => squeeze r (q b) (q t)) (fun t => squeeze r (q b) (p t)) ∧
    (∀ t ∈ J, wr (squeeze r (q b) (q t)) (squeeze r (q b) (p t)) = I) ∧
    squeeze r (q b) (q b) = (Real.exp r : ℂ) * q b := by
  have hn := position_ne_zero ((hs.wr_constant hJ ha hb).trans hw)
  refine ⟨hs.mix_solution _ _, ?_, squeeze_at_readout r hn⟩
  intro t ht
  rw [wr_squeeze r hn, hs.wr_constant hJ ha ht, hw]

/-- Any fixed real conversion factor times the positional variance. -/
def power (C : ℝ) (q : ℂ) : ℝ := C * normSq q

/-- Scaling at the chosen event for any signed rapidity. -/
theorem squeeze_power (C r : ℝ) {z : ℂ} (hz : z ≠ 0) :
    power C (squeeze r z z) = Real.exp (2 * r) * power C z := by
  rw [power, squeeze_at_readout r hz, normSq_mul, normSq_ofReal, power,
    two_mul, Real.exp_add]
  ring

/-- Exact observable ratio and strict separation for a positive rapidity and
positive readout factor. All nonvanishing requirements follow from normalization. -/
theorem power_alternatives {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    {q p : ℂ} (hw : wr q p = I) :
    power C (squeeze r q q) / power C (squeeze (-r) q q) = Real.exp (4 * r) ∧
    power C (squeeze (-r) q q) < power C (squeeze r q q) := by
  have hq := position_ne_zero hw
  have hP : 0 < power C q := mul_pos hC (normSq_pos.mpr hq)
  rw [squeeze_power C r hq, squeeze_power C (-r) hq]
  constructor
  · rw [mul_div_mul_right _ _ hP.ne', ← Real.exp_sub]
    congr 1
    ring
  · exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by linarith)) hP

/-- The exact gain in power has a lower bound linear in nonnegative rapidity. -/
theorem power_gap {C r : ℝ} (hC : 0 < C) (hr : 0 ≤ r)
    {q p : ℂ} (hw : wr q p = I) :
    power C (squeeze r q q) - power C (squeeze (-r) q q) =
      2 * Real.sinh (2 * r) * power C q ∧
    4 * r * power C q ≤ power C (squeeze r q q) - power C (squeeze (-r) q q) := by
  have hq := position_ne_zero hw
  have hP : 0 < power C q := mul_pos hC (normSq_pos.mpr hq)
  have he : power C (squeeze r q q) - power C (squeeze (-r) q q) =
      2 * Real.sinh (2 * r) * power C q := by
    rw [squeeze_power C r hq, squeeze_power C (-r) hq, mul_neg, Real.sinh_eq]
    ring
  refine ⟨he, ?_⟩
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (by linarith [Real.self_le_sinh_iff.mpr (show 0 ≤ 2 * r by linarith)]) hP.le

/-- Positive derivative plus gradient energy after removing common factors. -/
def energy (k h : ℝ) (q p : ℂ) : ℝ :=
  normSq (p - (h : ℂ) * q) + k ^ 2 * normSq q

/-- The energy excess is an exact nonnegative square by the Wronskian. -/
theorem energy_square (k h : ℝ) {q p : ℂ} (hw : wr q p = I) :
    energy k h q p - k = normSq (p - ((h : ℂ) - I * k) * q) := by
  have hi := congrArg Complex.im hw
  simp [wr] at hi
  simp [energy, normSq_apply]
  linear_combination k * hi

/-- This ground condition concerns the physical derivative energy at one time. -/
theorem energy_ground {k : ℝ} (hk : 0 < k) (h : ℝ) {q p : ℂ} (hw : wr q p = I) :
    k ≤ energy k h q p ∧
    (energy k h q p = k ↔ normSq q = 1 / (2 * k) ∧ p = ((h : ℂ) - I * k) * q) := by
  have he := energy_square k h hw
  refine ⟨sub_nonneg.mp (he.symm ▸ normSq_nonneg _), ?_⟩
  rw [← sub_eq_zero, he, normSq_eq_zero, sub_eq_zero]
  refine ⟨fun hp => ⟨?_, hp⟩, And.right⟩
  rw [eq_div_iff (mul_ne_zero two_ne_zero hk.ne')]
  have hi := congrArg Complex.im hw
  simp [wr, hp] at hi
  rw [normSq_apply]
  linear_combination hi

/-- The inhomogeneous variational equation along `q`. Here `d` is the
variation of the real coefficient, while `u,v` vary the position and momentum. -/
def Tangent (J : Set ℝ) (f d : ℝ → ℝ) (q u v : ℝ → ℂ) : Prop :=
  ∀ t ∈ J, HasDerivAt u (v t) t ∧
    HasDerivAt v ((f t : ℂ) * u t + (d t : ℂ) * q t) t

/-- Differentiation in real time gives the bilinear source `d · q²`. -/
theorem tangent_derivative {J f d q p u v} (hs : Solves J f q p) (ht : Tangent J f d q u v)
    (t : ℝ) (hm : t ∈ J) :
    HasDerivAt (fun x => q x * v x - p x * u x) ((d t : ℂ) * q t ^ 2) t := by
  obtain ⟨hq, hp⟩ := hs t hm
  obtain ⟨hu, hv⟩ := ht t hm
  convert (hq.mul hv).sub (hp.mul hu) using 1
  ring

/-- The transfer variation is the integral of the mode square against the
coefficient variation. Continuity of `d` suffices for integrability. -/
theorem tangent_integral {a b : ℝ} {f d q p u v}
    (hs : Solves (Set.uIcc a b) f q p) (ht : Tangent (Set.uIcc a b) f d q u v)
    (hd : ContinuousOn d (Set.uIcc a b)) :
    (∫ t in a..b, (d t : ℂ) * q t ^ 2) =
    (q b * v b - p b * u b) - (q a * v a - p a * u a) := by
  have hq : ContinuousOn q (Set.uIcc a b) :=
    fun t hm => (hs t hm).1.continuousAt.continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (tangent_derivative hs ht)
    ((continuous_ofReal.comp_continuousOn hd).mul (hq.pow 2)).intervalIntegrable

/-- Fixed incoming data and infinitesimal scalar multiplication of outgoing
data force the off-diagonal integral to vanish. -/
theorem tangent_obstruction {a b : ℝ} {f d q p u v}
    (hs : Solves (Set.uIcc a b) f q p) (ht : Tangent (Set.uIcc a b) f d q u v)
    (hd : ContinuousOn d (Set.uIcc a b))
    (hi : u a = 0 ∧ v a = 0) (ho : ∃ c : ℂ, u b = c * q b ∧ v b = c * p b) :
    (∫ t in a..b, (d t : ℂ) * q t ^ 2) = 0 := by
  obtain ⟨c, hu, hv⟩ := ho
  rw [tangent_integral hs ht hd, hi.1, hi.2, hu, hv]
  ring

end PC1786.Modes
