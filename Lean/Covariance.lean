import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real one-mode covariances

All matrices here act on the real column (q,p).  In two real dimensions the
symplectic condition is determinant one.  The propagator is an input.  No
existence or regularity theorem for the differential equation is needed here.
-/

noncomputable section

namespace PC1786.Covariance

open Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- Entries of a real symmetric matrix, with no implicit positivity condition. -/
@[ext] structure Cov where
  q : ℝ
  c : ℝ
  p : ℝ

def mat (X : Cov) : Mat := !![X.q, X.c; X.c, X.p]

def det (X : Cov) : ℝ := X.q * X.p - X.c ^ 2

def Positive (X : Cov) : Prop := 0 < X.q ∧ 0 < det X

/-- Pure one-mode covariance in units with Planck's reduced constant one. -/
def Pure (X : Cov) : Prop := 0 < X.q ∧ det X = 1/4

def push (S : Mat) (X : Cov) : Cov :=
  let Z := S * mat X * Sᵀ
  ⟨Z 0 0, Z 0 1, Z 1 1⟩

/-- The entry formula agrees with the matrix determinant. -/
theorem det_mat (X : Cov) : (mat X).det = det X := by
  simp [mat, det, Matrix.det_fin_two, pow_two]

/-- The transported matrix is exactly the congruence of the initial covariance. -/
theorem mat_push (S : Mat) (X : Cov) : mat (push S X) = S * mat X * Sᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, push, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Symplectic propagation preserves the covariance determinant. -/
theorem det_push {S : Mat} (hS : S.det = 1) (X : Cov) : det (push S X) = det X := by
  rw [← det_mat, mat_push, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      hS, det_mat, one_mul, mul_one]

/-- Completing the square in the first row of the propagation matrix. -/
theorem push_square (S : Mat) (X : Cov) :
    X.q * (push S X).q =
      (S 0 0 * X.q + S 0 1 * X.c)^2 + det X * S 0 1 ^ 2 := by
  simp [mat, push, det, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Strict positivity survives propagation, even for an individual mixed mode. -/
theorem positive_push {S : Mat} (hS : S.det = 1) {X : Cov} (hX : Positive X) :
    Positive (push S X) := by
  refine ⟨?_, by rw [det_push hS]; exact hX.2⟩
  apply pos_of_mul_pos_right _ hX.1.le
  rw [push_square]
  by_cases h : S 0 1 = 0
  · have h₀ : S 0 0 ≠ 0 := by
      intro hz
      simp [Matrix.det_fin_two, hz, h] at hS
    simpa [h] using sq_pos_of_ne_zero (mul_ne_zero h₀ hX.1.ne')
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hX.2 (sq_pos_of_ne_zero h))

/-- A pure covariance stays pure at any other regular slice. -/
theorem pure_push {S : Mat} (hS : S.det = 1) {X : Cov} (hX : Pure X) :
    Pure (push S X) := by
  have hp : Positive X := ⟨hX.1, by rw [hX.2]; norm_num⟩
  exact ⟨(positive_push hS hp).1, (det_push hS X).trans hX.2⟩

/-- Half the true matrix trace of the ordered relative product. -/
def halfTrace (X Y : Cov) : ℝ := ((mat X)⁻¹ * mat Y).trace / 2

def separation (X Y : Cov) : ℝ := Real.arcosh (halfTrace X Y)

/-- Both covariance arguments undergo the same canonical congruence. -/
theorem relative_similarity {S : Mat} (hS : S.det = 1) (X Y : Cov) :
    (mat (push S X))⁻¹ * mat (push S Y) = Sᵀ⁻¹ * ((mat X)⁻¹ * mat Y) * Sᵀ := by
  have hu : IsUnit S.det := by rw [hS]; exact isUnit_one
  rw [mat_push, mat_push, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ S⁻¹ S, Matrix.nonsing_inv_mul S hu, mul_one]

/-- The relative half-trace is exactly independent of the common propagator. -/
theorem halfTrace_push {S : Mat} (hS : S.det = 1) (X Y : Cov) :
    halfTrace (push S X) (push S Y) = halfTrace X Y := by
  have hu : IsUnit Sᵀ.det := by rw [Matrix.det_transpose, hS]; exact isUnit_one
  unfold halfTrace
  rw [relative_similarity hS, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv Sᵀ hu, one_mul]

/-- Exact conservation of the arcosh separation. -/
theorem separation_push {S : Mat} (hS : S.det = 1) (X Y : Cov) :
    separation (push S X) (push S Y) = separation X Y := by
  rw [separation, halfTrace_push hS, separation]

/-- Explicit relative trace for a pure first argument. -/
theorem halfTrace_entries {X : Cov} (hX : Pure X) (Y : Cov) :
    halfTrace X Y = 2 * (X.p * Y.q + X.q * Y.p - 2 * X.c * Y.c) := by
  rw [halfTrace, Matrix.inv_def, det_mat, hX.2, Ring.inverse_eq_inv,
      Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  simp [mat, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The trace excess is a sum of squares divided by a strictly positive factor. -/
theorem halfTrace_squares {X Y : Cov} (hX : Pure X) (hY : Pure Y) :
    2 * X.q * Y.q * (halfTrace X Y - 1) =
      4 * (Y.q * X.c - X.q * Y.c)^2 + (X.q - Y.q)^2 := by
  rw [halfTrace_entries hX]
  have hx := hX.2
  have hy := hY.2
  unfold det at hx hy
  linear_combination 4 * Y.q^2 * hx + 4 * X.q^2 * hy

/-- The arcosh argument lies in its real increasing branch. -/
theorem one_le_halfTrace {X Y : Cov} (hX : Pure X) (hY : Pure Y) :
    1 ≤ halfTrace X Y := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (mul_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) hX.1) hY.1)
  rw [halfTrace_squares hX hY]
  positivity

/-- For pure modes the minimum relative half-trace characterises equal data. -/
theorem halfTrace_eq_one_iff {X Y : Cov} (hX : Pure X) (hY : Pure Y) :
    halfTrace X Y = 1 ↔ X = Y := by
  have hs := halfTrace_squares hX hY
  constructor
  · intro h
    rw [h, sub_self, mul_zero] at hs
    have hq : X.q = Y.q := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith only [hs, sq_nonneg (Y.q * X.c - X.q * Y.c), sq_nonneg (X.q - Y.q)]))
    have hc' : Y.q * X.c = X.q * Y.c := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith only [hs, sq_nonneg (Y.q * X.c - X.q * Y.c), sq_nonneg (X.q - Y.q)]))
    rw [hq] at hc'
    have hc := mul_left_cancel₀ hY.1.ne' hc'
    have hd := hX.2.trans hY.2.symm
    unfold det at hd
    rw [hq, hc] at hd
    exact Cov.ext hq hc (mul_left_cancel₀ hY.1.ne' (sub_left_inj.mp hd))
  · rintro rfl
    rw [halfTrace_entries hX]
    have hx := hX.2
    unfold det at hx
    linear_combination 4 * hx

/-- The invariant is nonnegative for pure pairs. -/
theorem separation_nonneg {X Y : Cov} (hX : Pure X) (hY : Pure Y) :
    0 ≤ separation X Y := Real.arcosh_nonneg (one_le_halfTrace hX hY)

/-- Distinct pure data have strictly positive separation on every common slice. -/
theorem separation_eq_zero_iff {X Y : Cov} (hX : Pure X) (hY : Pure Y) :
    separation X Y = 0 ↔ X = Y := by
  rw [separation, Real.arcosh_eq_zero_iff (one_le_halfTrace hX hY), halfTrace_eq_one_iff hX hY]

/-- Divide a positive covariance by twice its symplectic eigenvalue. -/
def normalized (X : Cov) : Cov :=
  let t := 2 * Real.sqrt (det X)
  ⟨X.q / t, X.c / t, X.p / t⟩

/-- The resulting covariance is pure, including when the original one is mixed. -/
theorem normalized_pure {X : Cov} (hp : Positive X) : Pure (normalized X) := by
  have hpos := Real.sqrt_pos.mpr hp.2
  refine ⟨div_pos hp.1 (mul_pos (by norm_num) hpos), ?_⟩
  change X.q / (2 * √(det X)) * (X.p / (2 * √(det X))) -
    (X.c / (2 * √(det X))) ^ 2 = 1 / 4
  field_simp
  rw [Real.sq_sqrt hp.2.le]
  unfold det
  ring

/-- The stabilizer of the original covariance fixes the associated pure matrix. -/
theorem normalized_fixed {X : Cov} {S : Mat} (h : push S X = X) :
    S * mat (normalized X) * Sᵀ = mat (normalized X) := by
  have hm : mat (normalized X) = (2 * √(det X))⁻¹ • mat X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat, normalized, div_eq_mul_inv, mul_comm]
  rw [hm, Matrix.mul_smul, Matrix.smul_mul, ← mat_push, h]

/-- Explicit existence of a determinant-one adapted frame for each pure mode. -/
theorem pure_frame {X : Cov} (hX : Pure X) :
    ∃ B : Mat, B.det = 1 ∧ B * Bᵀ = (2 : ℝ) • mat X := by
  let t := √(2 * X.q)
  have ht : 0 < t := Real.sqrt_pos.mpr (mul_pos (by norm_num) hX.1)
  have ht2 : t^2 = 2 * X.q := Real.sq_sqrt (mul_pos (by norm_num) hX.1).le
  have hd := hX.2
  unfold det at hd
  refine ⟨!![t, 0; 2 * X.c / t, 1/t], ?_, ?_⟩
  · simp [Matrix.det_fin_two, ht.ne']
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mat]
    · simpa [pow_two] using ht2
    · field_simp
    · field_simp
    · field_simp
      rw [ht2]
      linarith only [hd]

/-- In an adapted frame a symplectic stabilizer is a rotation. -/
theorem frame_rotation {X : Cov} {B S : Mat} (hB : B.det = 1)
    (hF : B * Bᵀ = (2 : ℝ) • mat X) (hS : S.det = 1)
    (hfix : S * mat X * Sᵀ = mat X) :
    let R := B⁻¹ * S * B
    R 0 0 = R 1 1 ∧ R 0 1 = -R 1 0 := by
  let R := B⁻¹ * S * B
  have hU : IsUnit B.det := by rw [hB]; exact isUnit_one
  have hT : IsUnit Bᵀ.det := by rw [Matrix.det_transpose]; exact hU
  have hR : R.det = 1 := by
    simp [R, Matrix.det_mul, Matrix.det_nonsing_inv, hS, hB, Ring.inverse_eq_inv]
  have hO : R * Rᵀ = 1 := by
    change B⁻¹ * S * B * (B⁻¹ * S * B)ᵀ = 1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ B Bᵀ, hF, Matrix.mul_smul, Matrix.mul_assoc,
        Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.mul_assoc B⁻¹ (S * mat X), hfix]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hF, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hU,
        one_mul, Matrix.transpose_nonsing_inv, Matrix.mul_nonsing_inv Bᵀ hT]
  have hRU : IsUnit R.det := by rw [hR]; exact isUnit_one
  have hinv : Rᵀ = R.adjugate := by
    calc
      Rᵀ = R⁻¹ * (R * Rᵀ) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul R hRU, one_mul]
      _ = R.adjugate := by rw [hO, mul_one, Matrix.inv_def, hR, Ring.inverse_eq_inv, inv_one, one_smul]
  rw [Matrix.adjugate_fin_two] at hinv
  exact ⟨congrArg (fun M : Mat => M 0 0) hinv, congrArg (fun M : Mat => M 1 0) hinv⟩

/-- Coefficient of the conjugate column in the image of (1, -i) in an adapted frame. -/
def beta (R : Mat) : ℂ :=
  ((R 0 0 : ℂ) - R 1 1 - Complex.I * ((R 0 1 : ℂ) + R 1 0)) / 2

/-- A single frame kills the mixing coefficient for the entire stabilizer,
including for mixed positive covariance. -/
theorem common_frame {X : Cov} (hp : Positive X) :
    ∃ B : Mat, B.det = 1 ∧ B * Bᵀ = (2 : ℝ) • mat (normalized X) ∧
      ∀ S : Mat, S.det = 1 → push S X = X → beta (B⁻¹ * S * B) = 0 := by
  obtain ⟨B, hB, hF⟩ := pure_frame (normalized_pure hp)
  refine ⟨B, hB, hF, ?_⟩
  intro S hS hs
  obtain ⟨hd, ha⟩ := frame_rotation hB hF hS (normalized_fixed hs)
  simp [beta, hd, ha]

/-- Read out the conjugate coefficient from the image of (1,-i). -/
theorem beta_column (R : Mat) :
    let x : ℂ := R 0 0 - Complex.I * R 0 1
    let y : ℂ := R 1 0 - Complex.I * R 1 1
    beta R = (x - Complex.I * y) / 2 := by
  dsimp [beta]
  linear_combination -((R 1 1 : ℂ) / 2) * Complex.I_sq

/-- Covariances compose in the same order as the transfer matrices. -/
theorem push_comp (S T : Mat) (X : Cov) :
    push (S * T) X = push S (push T X) := by
  have hm : mat (push (S * T) X) = mat (push S (push T X)) := by
    rw [mat_push, mat_push, mat_push, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  exact Cov.ext (congrArg (fun M : Mat => M 0 0) hm)
    (congrArg (fun M : Mat => M 0 1) hm) (congrArg (fun M : Mat => M 1 1) hm)

/-- The same covariance at the two exterior slices forces the relative
transfer to be a symplectic stabilizer of the incoming covariance. -/
theorem relative_fixed {A T : Mat} {X : Cov} (hA : A.det = 1) (hT : T.det = 1)
    (hm : push T X = push A X) : (A⁻¹ * T).det = 1 ∧ push (A⁻¹ * T) X = X := by
  have hu : IsUnit A.det := by rw [hA]; exact isUnit_one
  refine ⟨by simp [Matrix.det_mul, Matrix.det_nonsing_inv, hT, hA, Ring.inverse_eq_inv], ?_⟩
  rw [push_comp, hm, ← push_comp, Matrix.nonsing_inv_mul A hu]
  ext <;> simp [push, mat]

open Filter Topology in
/-- One incoming covariance determines a common adapted frame for all
two-sided comparisons. Agreement along any sequence tending to zero through
nonzero parameters suffices to kill the derivative of the mixing coefficient.
Existence and evaluation of this derivative are separate analytic inputs. -/
theorem matched_first_variation {X : Cov} (hp : Positive X) :
    ∃ B : Mat, B.det = 1 ∧ B * Bᵀ = (2 : ℝ) • mat (normalized X) ∧
      ∀ (A : Mat) (T : ℝ → Mat) (e : ℕ → ℝ) (d : ℂ),
        A.det = 1 → T 0 = A → Tendsto e atTop (𝓝[≠] 0) →
        (∀ n, (T (e n)).det = 1 ∧ push (T (e n)) X = push A X) →
        HasDerivAt (fun t => beta (B⁻¹ * (A⁻¹ * T t) * B)) d 0 → d = 0 := by
  obtain ⟨B, hB, hF, hk⟩ := common_frame hp
  refine ⟨B, hB, hF, ?_⟩
  intro A T e d hA hT he hm hd
  let f := fun t => beta (B⁻¹ * (A⁻¹ * T t) * B)
  have hf0 : f 0 = 0 := by
    obtain ⟨hu, hv⟩ := relative_fixed (X := X) hA hA rfl
    dsimp only [f]
    rw [hT]
    exact hk _ hu hv
  have hfe (n : ℕ) : f (e n) = 0 := by
    obtain ⟨hu, hv⟩ := relative_fixed hA (hm n).1 (hm n).2
    exact hk _ hu hv
  have heq : slope f 0 ∘ e = fun _ => (0 : ℂ) := by
    funext n
    rw [Function.comp_apply, slope_def_module, hfe, hf0, sub_self, smul_zero]
  have hlim : Tendsto (slope f 0 ∘ e) atTop (𝓝 d) := hd.tendsto_slope.comp he
  rw [heq] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

open Complex
open scoped ComplexConjugate

/-- A real linear transfer evaluated on a complex column. -/
def act (A : Mat) (i : Fin 2) (x y : ℂ) : ℂ := A i 0 * x + A i 1 * y

/-- Positive-frequency Cauchy column belonging to a symplectic frame. -/
def column (A : Mat) (i : Fin 2) : ℂ := act A i 1 (-I) / (√2 : ℝ)

/-- The alternating pairing of complex columns is multiplied by the real determinant. -/
theorem act_wedge (A : Mat) (x y u v : ℂ) :
    act A 0 x y * act A 1 u v - act A 1 x y * act A 0 u v =
      (A.det : ℂ) * (x * v - y * u) := by
  simp [act, Matrix.det_fin_two]
  ring

/-- Product of transfers acts on the normalized Cauchy column by composition. -/
theorem column_mul (A B : Mat) (i : Fin 2) :
    column (A * B) i = act A i (act B 0 1 (-I)) (act B 1 1 (-I)) / (√2 : ℝ) := by
  simp [column, act, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- A unit-determinant frame gives exactly the paper's normalized Wronskian. -/
theorem column_wr {A : Mat} (hA : A.det = 1) :
    column A 0 * conj (column A 1) - column A 1 * conj (column A 0) = I := by
  have hc (i : Fin 2) : conj (column A i) = act A i 1 I / (√2 : ℝ) := by
    simp [column, act]
  rw [hc, hc, column, column, div_mul_div_comm, div_mul_div_comm, ← sub_div, act_wedge,
      hA, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num)]
  simp

/-- Its real covariance is exactly half the frame Gram matrix. -/
theorem column_covariance (A : Mat) (i j : Fin 2) :
    2 * (column A i * conj (column A j)).re = (A * Aᵀ) i j := by
  rw [column, column, map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← Complex.ofReal_mul,
      ← pow_two, Real.sq_sqrt (by norm_num)]
  simp [act, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The wedge of a normalized outgoing column and its altered counterpart is
the mixing coefficient times i. No constraint on the altered matrix is needed. -/
theorem column_wedge {A : Mat} (hA : A.det = 1) (R : Mat) :
    column A 0 * column (A * R) 1 - column A 1 * column (A * R) 0 = I * beta R := by
  rw [column_mul, column_mul A R, column, column, div_mul_div_comm, div_mul_div_comm,
      ← sub_div, act_wedge, hA, ← Complex.ofReal_mul, ← pow_two,
      Real.sq_sqrt (by norm_num), beta_column]
  simp [act]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Read the relative mixing coefficient as an outgoing endpoint pairing. -/
theorem beta_endpoint {A B : Mat} (hA : A.det = 1) (hB : B.det = 1) (T : Mat) :
    beta (B⁻¹ * (A⁻¹ * T) * B) =
      -I * (column (A * B) 0 * column (T * B) 1 - column (A * B) 1 * column (T * B) 0) := by
  have ha : IsUnit A.det := by rw [hA]; exact isUnit_one
  have hb : IsUnit B.det := by rw [hB]; exact isUnit_one
  have hh : (A * B).det = 1 := by rw [Matrix.det_mul, hA, hB, one_mul]
  have hf : A * B * (B⁻¹ * (A⁻¹ * T) * B) = T * B := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc A B B⁻¹, Matrix.mul_nonsing_inv B hb, mul_one,
        Matrix.mul_nonsing_inv A ha, one_mul]
  have hw := column_wedge hh (B⁻¹ * (A⁻¹ * T) * B)
  rw [hf] at hw
  rw [hw, ← mul_assoc (-I) I, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

open Filter Topology in
/-- For every sequence of matched exterior comparisons the first variation
of the outgoing mode is a complex multiple of the unperturbed mode. This is
the outgoing hypothesis in the variational integral identity. -/
theorem matched_endpoint {X : Cov} (hp : Positive X) :
    ∃ B : Mat, B.det = 1 ∧ B * Bᵀ = (2 : ℝ) • mat (normalized X) ∧
      ∀ (A : Mat) (T : ℝ → Mat) (e : ℕ → ℝ) (u v : ℂ),
        A.det = 1 → T 0 = A → Tendsto e atTop (𝓝[≠] 0) →
        (∀ n, (T (e n)).det = 1 ∧ push (T (e n)) X = push A X) →
        HasDerivAt (fun t => column (T t * B) 0) u 0 →
        HasDerivAt (fun t => column (T t * B) 1) v 0 →
        ∃ c : ℂ, u = c * column (A * B) 0 ∧ v = c * column (A * B) 1 := by
  obtain ⟨B, hB, hF, hk⟩ := matched_first_variation hp
  refine ⟨B, hB, hF, ?_⟩
  intro A T e u v hA hT he hm hu hv
  have hw := ((hv.const_mul (column (A * B) 0)).sub
    (hu.const_mul (column (A * B) 1))).const_mul (-I)
  have hb := hk A T e _ hA hT he hm (hw.congr_of_eventuallyEq
    (Eventually.of_forall fun t => beta_endpoint hA hB (T t)))
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left (neg_ne_zero.mpr I_ne_zero))
  have hq : column (A * B) 0 ≠ 0 := by
    have hn := column_wr (A := A * B) (by rw [Matrix.det_mul, hA, hB, one_mul])
    intro hz
    simp [hz, I_ne_zero.symm] at hn
  refine ⟨u / column (A * B) 0, (div_mul_cancel₀ _ hq).symm, ?_⟩
  field_simp
  linear_combination heq

/-- Momentum reversal on the reflection slice. -/
def reversal : Mat := !![1, 0; 0, -1]

/-- A covariance is even under reversal exactly when its off-diagonal entry vanishes. -/
theorem reflection_iff (X : Cov) : push reversal X = X ↔ X.c = 0 := by
  constructor
  · intro h
    have hc := congrArg Cov.c h
    simp [push, reversal, mat, Matrix.mul_apply, Fin.sum_univ_two] at hc
    linarith
  · intro hc
    ext <;> simp [push, reversal, mat, hc, Matrix.mul_apply, Fin.sum_univ_two]

/-- Real squeeze on the reflection slice, with positive r amplifying q. -/
def squeeze (r : ℝ) (X : Cov) : Cov :=
  ⟨Real.exp (2*r) * X.q, X.c, Real.exp (-(2*r)) * X.p⟩

/-- A real squeeze preserves purity. -/
theorem squeeze_pure {X : Cov} (hX : Pure X) (r : ℝ) : Pure (squeeze r X) := by
  refine ⟨mul_pos (Real.exp_pos _) hX.1, ?_⟩
  rw [← hX.2]
  simp only [det, squeeze, Real.exp_neg]
  field_simp

/-- It also preserves momentum-reversal symmetry where present. -/
theorem squeeze_reflection {X : Cov} (h : push reversal X = X) (r : ℝ) :
    push reversal (squeeze r X) = squeeze r X :=
  (reflection_iff _).mpr ((reflection_iff X).mp h)

/-- For even data the separation from the original is exactly twice the squeeze. -/
theorem squeeze_separation {X : Cov} (hX : Pure X) (h : push reversal X = X)
    {r : ℝ} (hr : 0 ≤ r) :
    separation X (squeeze r X) = 2 * r := by
  have hc := (reflection_iff _).mp h
  have hqp : X.q * X.p = 1/4 := by simpa [det, hc] using hX.2
  rw [separation, halfTrace_entries hX, ← Real.arcosh_cosh (show 0 ≤ 2*r by positivity)]
  congr 1
  simp only [squeeze, hc, Real.cosh_eq]
  linear_combination 2 * (Real.exp (2*r) + Real.exp (-(2*r))) * hqp

/-- After arbitrary common propagation, the mean of the two squeezed positional
variances is the original variance times cosh(2r). -/
theorem reflection_average {X : Cov} (h : push reversal X = X) (r : ℝ) (S : Mat) :
    ((push S (squeeze r X)).q + (push S (squeeze (-r) X)).q) / 2 =
      Real.cosh (2*r) * (push S X).q := by
  have hc := (reflection_iff _).mp h
  simp only [push, mat, squeeze, Matrix.mul_apply, Fin.sum_univ_two, hc, Real.cosh_eq,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_neg, neg_neg]
  ring

/-- At every altered mode at least one of the even alternatives increases
the positional variance at the common readout. -/
theorem reflection_gain {X : Cov} (hX : Pure X) (h : push reversal X = X)
    {r : ℝ} (hr : r ≠ 0) {S : Mat} (hS : S.det = 1) :
    (push S X).q < (push S (squeeze r X)).q ∨
    (push S X).q < (push S (squeeze (-r) X)).q := by
  have ht := Real.one_lt_cosh.mpr (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hr)
  have hg := mul_lt_mul_of_pos_right ht (pure_push hS hX).1
  rw [one_mul, ← reflection_average h] at hg
  by_contra! hn
  linarith only [hg, hn.1, hn.2]

/-- For any positive covariance, including a mixed one, the excess of
kinetic-plus-gradient energy above k splits into three nonnegative terms
once the uncertainty relation det X ≥ 1/4 is imposed. -/
theorem mixed_energy_square (X : Cov) (hX : Positive X) (h k : ℝ) :
    X.p - 2*h*X.c + (h^2 + k^2)*X.q - k =
    (det X - 1/4 + (X.c-h*X.q)^2 + (k*X.q-1/2)^2) / X.q := by
  rw [eq_div_iff hX.1.ne']
  unfold det
  ring

/-- Attaining the minimum forces purity of the one-mode covariance. -/
theorem mixed_energy_ground (X : Cov) (hX : Positive X) (hu : 1/4 ≤ det X)
    (h k : ℝ) :
    k ≤ X.p - 2*h*X.c + (h^2+k^2)*X.q ∧
    (X.p - 2*h*X.c + (h^2+k^2)*X.q = k ↔
      det X = 1/4 ∧ X.c = h*X.q ∧ k*X.q = 1/2) := by
  rw [← sub_nonneg, ← sub_eq_zero, mixed_energy_square X hX]
  have ht := sq_nonneg (X.c - h * X.q)
  have hw := sq_nonneg (k * X.q - 1/2)
  refine ⟨div_nonneg (by linarith) hX.1.le, ?_⟩
  rw [div_eq_zero_iff, or_iff_left hX.1.ne']
  constructor
  · intro hz
    exact ⟨by linarith, sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩
  · rintro ⟨h₁,h₂,h₃⟩
    rw [h₁,h₂,h₃]
    ring

end PC1786.Covariance
