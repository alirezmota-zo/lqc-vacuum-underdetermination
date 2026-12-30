import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two oscillatory components on a compact interval

Use `r = -i k`. The calculation applies to complex potentials, including the real
ones of interest. Instead of assuming Duhamel's formula, apply the mean-value
bound to each of the two integrating factors. This gives explicit constants
uniform on the closed interval and independent of the reflected amplitude.
-/

noncomputable section
namespace PC1786.Waves
open Complex Set

/-- The first-order oscillator, with coefficient r² + U. -/
def Osc (T : ℝ) (r : ℂ) (U w p : ℝ → ℂ) : Prop :=
  ∀ x ∈ Icc 0 T, HasDerivAt w (p x) x ∧
    HasDerivAt p ((r ^ 2 + U x) * w x) x

/-- The two unperturbed waves for a fixed complex amplitude B. -/
def plus (r B : ℂ) (x : ℝ) : ℂ := exp (r * x) + B * exp (-r * x)

/-- The unperturbed derivative divided by r. -/
def minus (r B : ℂ) (x : ℝ) : ℂ := exp (r * x) - B * exp (-r * x)

/-- Specialization to positive wavenumber k. -/
theorem frequency {k : ℝ} (hk : 0 < k) :
    (-I * (k : ℂ)).re = 0 ∧ ‖-I * (k : ℂ)‖ = k ∧ (-I * (k : ℂ)) ^ 2 = -(k : ℂ) ^ 2 := by
  simp [hk.le, mul_pow, I_sq]

/-- The two oscillatory factors are unimodular. -/
theorem unit_exp {r : ℂ} (hr : r.re = 0) (x : ℝ) : ‖exp (r * x)‖ = 1 := by
  simp [norm_exp, hr]

theorem free_bounds {r B : ℂ} (hr : r.re = 0) (hB : ‖B‖ ≤ 1) (x : ℝ) :
    ‖plus r B x‖ ≤ 2 ∧ ‖minus r B x‖ ≤ 2 := by
  have h : ‖exp (r * x)‖ + ‖B * exp (-r * x)‖ ≤ 2 := by
    rw [unit_exp hr, norm_mul, unit_exp (r := -r) (by simp [hr])]
    linarith
  exact ⟨(norm_add_le _ _).trans h, (norm_sub_le _ _).trans h⟩

/-- A first-order integrating factor eliminates the entire free evolution. -/
theorem traveling_derivative {T : ℝ} {r : ℂ} {U w p : ℝ → ℂ}
    (hs : Osc T r U w p) (hr : r ≠ 0) (x : ℝ) (hx : x ∈ Icc 0 T) :
    HasDerivAt (fun t : ℝ => exp (-r * t) * (w t + p t / r))
      (exp (-r * x) * (U x * w x / r)) x := by
  obtain ⟨hw, hp⟩ := hs x hx
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa only [ofReal_one] using (hasDerivAt_id' x).ofReal_comp
  convert (hc.const_mul (-r)).cexp.fun_mul (hw.fun_add (hp.div_const r)) using 1
  field_simp
  ring

/-- Mean-value estimate for one traveling component before sup-norm absorption. -/
theorem traveling_bound {T k M S : ℝ} {r : ℂ} {U w p : ℝ → ℂ}
    (hs : Osc T r U w p) (hr : r.re = 0) (hk : 0 < k) (hkr : ‖r‖ = k)
    (hM : 0 ≤ M) (hS : 0 ≤ S)
    (hU : ∀ t ∈ Icc 0 T, ‖U t‖ ≤ M) (hw : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ S)
    (x : ℝ) (hx : x ∈ Icc 0 T) :
    ‖(w x + p x / r) - exp (r * x) * (w 0 + p 0 / r)‖ ≤ M * S * T / k := by
  have hn : r ≠ 0 := norm_pos_iff.mp (hkr.symm ▸ hk)
  have hm : (-r).re = 0 := by simp [hr]
  have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_deriv_le
    (f := fun t : ℝ => exp (-r * t) * (w t + p t / r)) (C := M * S / k)
    (fun t ht => (traveling_derivative hs hn t ht).differentiableAt)
    (fun t ht => by
      rw [(traveling_derivative hs hn t ht).deriv, norm_mul, unit_exp hm, one_mul,
        norm_div, norm_mul, hkr]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (hU t ht) (hw t ht) (norm_nonneg _) hM) hk.le)
    (left_mem_Icc.mpr (hx.1.trans hx.2)) hx
  rw [ofReal_zero, mul_zero, exp_zero, one_mul, sub_zero, Real.norm_of_nonneg hx.1] at h
  have he : exp (-r * x) * exp (r * x) = 1 := by
    rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  calc
    _ = ‖exp (-r * x) * ((w x + p x / r) - exp (r * x) * (w 0 + p 0 / r))‖ := by
      rw [norm_mul, unit_exp hm, one_mul]
    _ ≤ M * S / k * x := by rwa [mul_sub, ← mul_assoc _ (exp _), he, one_mul]
    _ ≤ M * S / k * T := mul_le_mul_of_nonneg_left hx.2 (by positivity)
    _ = _ := by ring

/-- The even and odd combinations have the same error estimate. -/
theorem combine_bounds {a b c d : ℂ} {E : ℝ}
    (hl : ‖(a + b) - 2 * c‖ ≤ E) (hr : ‖(a - b) - 2 * d‖ ≤ E) :
    ‖a - (c + d)‖ ≤ E ∧ ‖b - (c - d)‖ ≤ E := by
  constructor
  · have h := (norm_add_le _ _).trans (add_le_add hl hr)
    rw [show (a + b - 2 * c) + (a - b - 2 * d) = 2 * (a - (c + d)) by ring,
      norm_mul, Complex.norm_ofNat] at h
    linarith
  · have h := (norm_sub_le _ _).trans (add_le_add hl hr)
    rw [show (a + b - 2 * c) - (a - b - 2 * d) = 2 * (b - (c - d)) by ring,
      norm_mul, Complex.norm_ofNat] at h
    linarith

/-- Uniform bounds for both scaled Cauchy components. No assumptions on
the dependence of B on frequency or a high-frequency subsequence are used. -/
theorem cauchy_bounds {T k M : ℝ} {r B : ℂ} {U w p : ℝ → ℂ}
    (hs : Osc T r U w p) (hr : r.re = 0) (hk : 0 < k) (hkr : ‖r‖ = k)
    (hM : 0 ≤ M) (hU : ∀ t ∈ Icc 0 T, ‖U t‖ ≤ M) (hl : 2 * M * T ≤ k)
    (hB : ‖B‖ ≤ 1) (hw : w 0 = 1 + B) (hp : p 0 = r * (1 - B))
    (x : ℝ) (hx : x ∈ Icc 0 T) :
    ‖w x‖ ≤ 4 ∧ ‖p x / r‖ ≤ 4 ∧
    ‖w x - plus r B x‖ ≤ 4 * M * T / k ∧
    ‖p x / r - minus r B x‖ ≤ 4 * M * T / k := by
  have hT := hx.1.trans hx.2
  have hn : r ≠ 0 := norm_pos_iff.mp (hkr.symm ▸ hk)
  have hs' : Osc T (-r) U w p := by simpa [Osc] using hs
  have hc : ContinuousOn w (Icc 0 T) := fun t ht => (hs t ht).1.continuousAt.continuousWithinAt
  obtain ⟨y, hy, hymax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hc.norm
  have hmax : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ ‖w y‖ := fun _ ht => hymax ht
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖w t - plus r B t‖ ≤ M * ‖w y‖ * T / k ∧
      ‖p t / r - minus r B t‖ ≤ M * ‖w y‖ * T / k := by
    have h₁ := traveling_bound hs hr hk hkr hM (norm_nonneg _) hU hmax t ht
    have h₂ := traveling_bound hs' (by simp [hr]) hk (by rw [norm_neg, hkr])
      hM (norm_nonneg _) hU hmax t ht
    rw [hw, hp, mul_div_cancel_left₀ _ hn, show 1 + B + (1 - B) = 2 by ring,
      mul_comm _ (2 : ℂ)] at h₁
    rw [hw, hp, div_neg, div_neg, ← sub_eq_add_neg, mul_div_cancel_left₀ _ hn,
      show 1 + B + -(1 - B) = 2 * B by ring, show exp (-r * t) * (2 * B) =
        2 * (B * exp (-r * t)) by ring] at h₂
    exact combine_bounds h₁ h₂
  have hy4 : ‖w y‖ ≤ 4 := by
    have h1 := (norm_le_norm_sub_add (w y) (plus r B y)).trans
      (add_le_add (hb y hy).1 (free_bounds hr hB y).1)
    have h2 : M * ‖w y‖ * T / k ≤ ‖w y‖ / 2 := by
      rw [div_le_iff₀ hk]
      linarith [mul_le_mul_of_nonneg_right hl (norm_nonneg (w y))]
    linarith
  have he : M * ‖w y‖ * T / k ≤ 4 * M * T / k := by
    rw [mul_comm M]
    gcongr
  have h2 : 4 * M * T / k ≤ 2 := by rw [div_le_iff₀ hk]; linarith
  have h3 := (hb x hx).2.trans he
  refine ⟨(hmax x hx).trans hy4, ?_, (hb x hx).1.trans he, h3⟩
  have h4 := (norm_le_norm_sub_add (p x / r) (minus r B x)).trans
    (add_le_add (h3.trans h2) (free_bounds hr hB x).2)
  linarith

/-- First through fourth derivatives of the square, expressed in Cauchy data.
The inputs u, v and z stand for the potential and its first two derivatives. -/
def J1 (w p : ℂ) : ℂ := 2 * w * p
def J2 (r u w p : ℂ) : ℂ := 2 * (p ^ 2 + (r ^ 2 + u) * w ^ 2)
def J3 (r u v w p : ℂ) : ℂ := 8 * (r ^ 2 + u) * w * p + 2 * v * w ^ 2
def J4 (r u v z w p : ℂ) : ℂ :=
  4 * (r ^ 2 + u) * J2 r u w p + 12 * v * w * p + 2 * z * w ^ 2

/-- Real-time differentiation gives all four jet formulas, including the
contributions from the derivatives of the potential. -/
theorem square_jet {T : ℝ} {r : ℂ} {U V Z w p : ℝ → ℂ}
    (hs : Osc T r U w p)
    (hU : ∀ t ∈ Icc 0 T, HasDerivAt U (V t) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt V (Z t) t)
    (x : ℝ) (hx : x ∈ Icc 0 T) :
    HasDerivAt (fun t => w t ^ 2) (J1 (w x) (p x)) x ∧
    HasDerivAt (fun t => J1 (w t) (p t)) (J2 r (U x) (w x) (p x)) x ∧
    HasDerivAt (fun t => J2 r (U t) (w t) (p t))
      (J3 r (U x) (V x) (w x) (p x)) x ∧
    HasDerivAt (fun t => J3 r (U t) (V t) (w t) (p t))
      (J4 r (U x) (V x) (Z x) (w x) (p x)) x := by
  obtain ⟨hw, hp⟩ := hs x hx
  have hf := (hU x hx).const_add (r ^ 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [J1] using hw.fun_pow 2
  · unfold J1 J2
    convert (hw.const_mul 2).fun_mul hp using 1
    ring
  · unfold J2 J3
    convert ((hp.fun_pow 2).fun_add (hf.fun_mul (hw.fun_pow 2))).const_mul 2 using 1
    norm_num
    ring
  · unfold J3 J4 J2
    convert (((hf.const_mul 8).fun_mul hw).fun_mul hp).fun_add
      (((hV x hx).const_mul 2).fun_mul (hw.fun_pow 2)) using 1
    norm_num
    ring

/-- Scaled second derivative as a polynomial in scaled jets. -/
def D2 (u w d : ℂ) : ℂ := (d ^ 2 + w ^ 2 + u * w ^ 2) / 2

/-- Scaled third derivative used to estimate lower-order terms. -/
def D3 (u v w d : ℂ) : ℂ := (1 + u) * w * d + v * w ^ 2 / 4

/-- Scaled fourth derivative, with the leading second-order term isolated. -/
def D4 (u v z w d : ℂ) : ℂ :=
  D2 u w d + (u * D2 u w d + 3 * v * w * d / 4 + z * w ^ 2 / 8)

/-- Exact rescaling by powers of twice the free frequency. -/
theorem rescale {r : ℂ} (hr : r ≠ 0) (u v z w p : ℂ) :
    J1 w p / (2 * r) = w * (p / r) ∧
    J2 r u w p / (2 * r) ^ 2 = D2 (u / r ^ 2) w (p / r) ∧
    J3 r u v w p / (2 * r) ^ 3 = D3 (u / r ^ 2) (v / r ^ 3) w (p / r) ∧
    J4 r u v z w p / (2 * r) ^ 4 =
      D4 (u / r ^ 2) (v / r ^ 3) (z / r ^ 4) w (p / r) := by
  simp only [J1, J2, J3, J4, D4, D3, D2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The mixed free term cancels from both leading even derivatives. -/
theorem leading_identity (r B : ℂ) (x : ℝ) :
    (minus r B x ^ 2 + plus r B x ^ 2) / 2 =
      exp (2 * r * x) + B ^ 2 * exp (-(2 * r) * x) := by
  unfold minus plus
  rw [show 2 * r * (x : ℂ) = r * x + r * x by ring, exp_add,
    show -(2 * r) * (x : ℂ) = -r * x + -r * x by ring, exp_add]
  ring

/-- A uniform Lipschitz estimate for the square on the two bounded sets. -/
theorem square_error {w a : ℂ} {E : ℝ} (hw : ‖w‖ ≤ 4) (ha : ‖a‖ ≤ 2)
    (he : ‖w - a‖ ≤ E) : ‖w ^ 2 - a ^ 2‖ ≤ 6 * E := by
  rw [sq_sub_sq, norm_mul]
  exact mul_le_mul ((norm_add_le _ _).trans (by linarith)) he (norm_nonneg _) (by norm_num)

/-- Uniform algebraic estimate for the second derivative. -/
theorem second_error {w d a b u : ℂ} {E F : ℝ}
    (hw : ‖w‖ ≤ 4) (hd : ‖d‖ ≤ 4) (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2)
    (hew : ‖w - a‖ ≤ E) (hed : ‖d - b‖ ≤ E) (hu : ‖u‖ ≤ F) :
    ‖D2 u w d - (b ^ 2 + a ^ 2) / 2‖ ≤ 6 * E + 8 * F := by
  have h₁ := square_error hd hb hed
  have h₂ := square_error hw ha hew
  have h₃ : ‖u * w ^ 2‖ ≤ F * 4 ^ 2 := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul hu (pow_le_pow_left₀ (norm_nonneg _) hw _) (sq_nonneg _)
      ((norm_nonneg _).trans hu)
  rw [D2, ← sub_div, show d ^ 2 + w ^ 2 + u * w ^ 2 - (b ^ 2 + a ^ 2) =
    (d ^ 2 - b ^ 2) + (w ^ 2 - a ^ 2) + u * w ^ 2 by ring,
    norm_div, Complex.norm_ofNat]
  have ht := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
  linarith

/-- Uniform size bounds for the first three scaled derivatives. -/
theorem lower_bounds {w d u v : ℂ} (hw : ‖w‖ ≤ 4) (hd : ‖d‖ ≤ 4)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖w ^ 2‖ ≤ 16 ∧ ‖w * d‖ ≤ 16 ∧ ‖D2 u w d‖ ≤ 24 ∧ ‖D3 u v w d‖ ≤ 36 := by
  have hw2 : ‖w ^ 2‖ ≤ 16 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans (by norm_num)
  have hd2 : ‖d ^ 2‖ ≤ 16 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans (by norm_num)
  have hwd : ‖w * d‖ ≤ 16 := by
    rw [norm_mul]
    exact (mul_le_mul hw hd (norm_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨hw2, hwd, ?_, ?_⟩
  · rw [D2, norm_div, Complex.norm_ofNat]
    have h : ‖u * w ^ 2‖ ≤ 16 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans hw2
    have hsum := (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hd2 hw2)) h)
    linarith
  · have h1 : ‖(1 + u) * (w * d)‖ ≤ 32 := by
      rw [norm_mul]
      have hh : ‖1 + u‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      exact (mul_le_mul hh hwd (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have h2 : ‖v * w ^ 2 / 4‖ ≤ 4 := by
      rw [norm_div, norm_mul, Complex.norm_ofNat]
      linarith [(mul_le_of_le_one_left (norm_nonneg _) hv).trans hw2]
    rw [D3, mul_assoc]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (by norm_num))

/-- The fourth-order correction to the scaled second derivative is small. -/
theorem fourth_correction {w d u v z : ℂ} {F : ℝ} (hw : ‖w‖ ≤ 4) (hd : ‖d‖ ≤ 4)
    (hu : ‖u‖ ≤ F) (hv : ‖v‖ ≤ F) (hz : ‖z‖ ≤ F) (hf : F ≤ 1) :
    ‖D4 u v z w d - D2 u w d‖ ≤ 38 * F := by
  obtain ⟨hw2, hwd, h2, _⟩ := lower_bounds hw hd (hu.trans hf) (hv.trans hf)
  have h0 := (norm_nonneg _).trans hu
  have h1 : ‖u * D2 u w d‖ ≤ F * 24 := by
    rw [norm_mul]; exact mul_le_mul hu h2 (norm_nonneg _) h0
  have h3 : ‖3 * v * w * d / 4‖ ≤ 12 * F := by
    rw [mul_assoc (3 * v), norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat]
    linarith [mul_le_mul hv hwd (norm_nonneg _) h0]
  have h4 : ‖z * w ^ 2 / 8‖ ≤ 2 * F := by
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    linarith [mul_le_mul hz hw2 (norm_nonneg _) h0]
  rw [D4, add_sub_cancel_left]
  have ht := (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h3)) h4)
  linarith

/-- Every positive power of the large denominator supplies at least one factor k. -/
theorem jet_scale {k M : ℝ} {r u : ℂ} (hk : 1 ≤ k) (hkr : ‖r‖ = k)
    (hu : ‖u‖ ≤ M) (n : ℕ) (hn : n ≠ 0) : ‖u / r ^ n‖ ≤ M / k := by
  have hk0 : 0 < k := by linarith
  rw [norm_div, norm_pow, hkr]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) hk0 (le_self_pow₀ hk hn)).trans
    (div_le_div_of_nonneg_right hu hk0.le)

/-- The opposite doubled phases. -/
def leading (r B : ℂ) (x : ℝ) :=
  exp (2 * r * x) + B ^ 2 * exp (-(2 * r) * x)

/-- Uniform large-frequency estimates. The inputs V and Z are the first and
second derivatives of U in the application. For this estimate, their pointwise
bounds suffice. The separate theorem `square_jet` gives the derivative meaning
of each polynomial when they are the actual derivatives. -/
theorem two_wave_expansion {T k M : ℝ} {r B : ℂ} {U V Z w p : ℝ → ℂ}
    (hs : Osc T r U w p) (hr : r.re = 0) (hk : 1 ≤ k) (hkr : ‖r‖ = k)
    (hM : 0 ≤ M) (hmk : M ≤ k) (hl : 2 * M * T ≤ k)
    (hU : ∀ t ∈ Icc 0 T, ‖U t‖ ≤ M)
    (hV : ∀ t ∈ Icc 0 T, ‖V t‖ ≤ M)
    (hZ : ∀ t ∈ Icc 0 T, ‖Z t‖ ≤ M)
    (hB : ‖B‖ ≤ 1) (hw : w 0 = 1 + B) (hp : p 0 = r * (1 - B))
    (x : ℝ) (hx : x ∈ Icc 0 T) :
    ‖w x ^ 2‖ ≤ 16 ∧ ‖J1 (w x) (p x) / (2 * r)‖ ≤ 16 ∧
    ‖J2 r (U x) (w x) (p x) / (2 * r) ^ 2‖ ≤ 24 ∧
    ‖J3 r (U x) (V x) (w x) (p x) / (2 * r) ^ 3‖ ≤ 36 ∧
    ‖J2 r (U x) (w x) (p x) / (2 * r) ^ 2 - leading r B x‖ ≤
      (24 * M * T + 8 * M) / k ∧
    ‖J4 r (U x) (V x) (Z x) (w x) (p x) / (2 * r) ^ 4 - leading r B x‖ ≤
      (24 * M * T + 46 * M) / k := by
  have hk0 : 0 < k := by linarith
  have hn : r ≠ 0 := norm_pos_iff.mp (hkr.symm ▸ hk0)
  obtain ⟨hw4, hd4, ew, ed⟩ := cauchy_bounds hs hr hk0 hkr hM hU hl hB hw hp x hx
  obtain ⟨ha, hb⟩ := free_bounds hr hB x
  have hu := jet_scale hk hkr (hU x hx) 2 (by decide)
  have hv := jet_scale hk hkr (hV x hx) 3 (by decide)
  have hz := jet_scale hk hkr (hZ x hx) 4 (by decide)
  have hF : M / k ≤ 1 := (div_le_one hk0).mpr hmk
  obtain ⟨h0, h1, h2, h3⟩ := lower_bounds hw4 hd4 (hu.trans hF) (hv.trans hF)
  have he := second_error hw4 hd4 ha hb ew ed hu
  rw [leading_identity, show 6 * (4 * M * T / k) + 8 * (M / k) =
    (24 * M * T + 8 * M) / k by ring] at he
  obtain ⟨s1, s2, s3, s4⟩ := rescale hn (U x) (V x) (Z x) (w x) (p x)
  rw [s1, s2, s3, s4]
  refine ⟨h0, h1, h2, h3, he, ?_⟩
  have h4 := fourth_correction hw4 hd4 hu hv hz hF
  have ht := (norm_add_le _ _).trans (add_le_add h4 he)
  rw [sub_add_sub_cancel, show 38 * (M / k) + (24 * M * T + 8 * M) / k =
    (24 * M * T + 46 * M) / k by ring] at ht
  exact ht

/-- Square jets through order four, indexed for finite sums. Higher indices
are unused. -/
def jet (r u v z w p : ℂ) : ℕ → ℂ
  | 0 => w ^ 2
  | 1 => J1 w p
  | 2 => J2 r u w p
  | 3 => J3 r u v w p
  | 4 => J4 r u v z w p
  | _ => 0

/-- Evaluation of a differential operator after expanding all products and
dividing by the order-m power of twice the free frequency. -/
def weighted (m : ℕ) (r : ℂ) (c j : ℕ → ℂ) : ℂ :=
  ∑ i ∈ Finset.range (m + 1), c i * (j i / (2 * r) ^ m)

/-- An estimate for a general finite differential expression. It separates
the top jet from the lower ones and uses the spare denominator in each. -/
theorem weighted_error {m : ℕ} {r L : ℂ} {c j : ℕ → ℂ} {K k E : ℝ}
    (hk : 1 ≤ k) (hkr : ‖r‖ = k) (hK : 0 ≤ K) (hc : ∀ i ≤ m, ‖c i‖ ≤ K)
    (hlo : ∀ i < m, ‖j i / (2 * r) ^ i‖ ≤ 36)
    (htop : ‖j m / (2 * r) ^ m - L‖ ≤ E / k) :
    ‖weighted m r c j - c m * L‖ ≤ K * (36 * m + E) / k := by
  have hk0 : 0 < k := by linarith
  have hb : ∀ i ∈ Finset.range m, ‖c i * (j i / (2 * r) ^ m)‖ ≤ K * (36 / k) := by
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [norm_mul]
    apply mul_le_mul (hc i h.le) _ (norm_nonneg _) hK
    have hr : 1 ≤ ‖2 * r‖ := by rw [norm_mul, Complex.norm_ofNat, hkr]; linarith
    have h₁ : k ≤ ‖2 * r‖ := by rw [norm_mul, Complex.norm_ofNat, hkr]; linarith
    have h₂ : k ≤ ‖2 * r‖ ^ (m - i) :=
      h₁.trans (le_self_pow₀ hr (Nat.sub_ne_zero_of_lt h))
    rw [show (2 * r) ^ m = (2 * r) ^ i * (2 * r) ^ (m - i) by
      rw [← pow_add, Nat.add_sub_of_le h.le], ← div_div, norm_div, norm_pow]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) hk0 h₂).trans
      (div_le_div_of_nonneg_right (hlo i h) hk0.le)
  have hsum := (norm_sum_le (Finset.range m) (fun i => c i * (j i / (2 * r) ^ m))).trans
    (Finset.sum_le_card_nsmul _ _ _ hb)
  rw [Finset.card_range, nsmul_eq_mul] at hsum
  have ht : ‖c m * (j m / (2 * r) ^ m - L)‖ ≤ K * (E / k) := by
    rw [norm_mul]
    exact mul_le_mul (hc m le_rfl) htop (norm_nonneg _) hK
  rw [weighted, Finset.sum_range_succ, add_sub_assoc, ← mul_sub]
  apply (norm_add_le _ _).trans
  apply (add_le_add hsum ht).trans
  exact le_of_eq (by ring)

/-- Quantitative expansion of an arbitrary order-2 or order-4 adjoint in
nondivergence form, including all lower-order coefficient terms. -/
theorem weighted_expansion {m : ℕ} {T k M K : ℝ} {r B : ℂ} {U V Z w p : ℝ → ℂ}
    (hm : m = 2 ∨ m = 4)
    (hs : Osc T r U w p) (hr : r.re = 0) (hk : 1 ≤ k) (hkr : ‖r‖ = k)
    (hM : 0 ≤ M) (hmk : M ≤ k) (hl : 2 * M * T ≤ k)
    (hU : ∀ t ∈ Icc 0 T, ‖U t‖ ≤ M)
    (hV : ∀ t ∈ Icc 0 T, ‖V t‖ ≤ M)
    (hZ : ∀ t ∈ Icc 0 T, ‖Z t‖ ≤ M)
    (hB : ‖B‖ ≤ 1) (hw : w 0 = 1 + B) (hp : p 0 = r * (1 - B))
    (x : ℝ) (hx : x ∈ Icc 0 T) {c : ℕ → ℂ} (hK : 0 ≤ K) (hc : ∀ i ≤ m, ‖c i‖ ≤ K) :
    ‖weighted m r c (jet r (U x) (V x) (Z x) (w x) (p x)) - c m * leading r B x‖ ≤
      K * (36 * m + (24 * M * T + 46 * M)) / k := by
  obtain ⟨h0, h1, h2, h3, e2, e4⟩ :=
    two_wave_expansion hs hr hk hkr hM hmk hl hU hV hZ hB hw hp x hx
  apply weighted_error hk hkr hK hc
  · intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi' with rfl | rfl | rfl | rfl
    · simp only [jet, pow_zero, div_one]; linarith
    · simp only [jet, pow_one]; linarith
    · exact h2.trans (by norm_num)
    · exact h3
  · rcases hm with rfl | rfl
    · exact e2.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))
    · exact e4

open Filter MeasureTheory
open scoped Topology Real FourierTransform

/-- The line is equipped with Lebesgue measure. -/
abbrev Wave := Lp ℂ 2 (volume : Measure ℝ)

/-- A uniform estimate on a compact interval gives norm convergence of
the zero-extended errors in L². -/
theorem interval_l2_zero {T C : ℝ} (f : ℕ → Wave) (k : ℕ → ℝ)
    (hk : Tendsto k atTop atTop)
    (he : ∀ᶠ n in atTop, ∀ᵐ t : ℝ,
      (t ∈ Icc 0 T → ‖f n t‖ ≤ C / k n) ∧ (t ∉ Icc 0 T → f n t = 0)) :
    Tendsto (fun n => ‖f n‖) atTop (𝓝 0) := by
  have hT : volume (Icc 0 T) ≠ ⊤ := measure_Icc_lt_top.ne
  let g : Wave := indicatorConstLp 2 measurableSet_Icc hT (1 : ℂ)
  have hg : (g : ℝ → ℂ) =ᵐ[volume] (Icc 0 T).indicator (fun _ => (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hlim : Tendsto (fun n => ‖(C / k n) • g‖) atTop (𝓝 0) := by
    have hu : Tendsto (fun n => C / k n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hk
    simpa only [zero_smul, norm_zero] using (hu.smul (tendsto_const_nhds (x := g))).norm
  apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) _ hlim
  filter_upwards [he] with n hn
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hn, hg, Lp.coeFn_smul (C / k n) g] with t ht hgt hst
  rw [hst, Pi.smul_apply, hgt]
  by_cases hm : t ∈ Icc 0 T
  · rw [Set.indicator_of_mem hm, norm_smul, norm_one, mul_one, Real.norm_eq_abs]
    exact (ht.1 hm).trans (le_abs_self _)
  · rw [ht.2 hm, norm_zero]
    exact norm_nonneg _

/-- Identification of the doubled exponentials with the Fourier convention
in the finite-dimensional obstruction. -/
theorem fourier_leading (a B : ℂ) (t k : ℝ) :
    𝐞 (-(t * (k / π))) • a + B ^ 2 * (𝐞 (t * (k / π)) • a) =
      a * leading (-I * (k : ℂ)) B t := by
  have h₁ : 2 * π * (-(t * (k / π))) = -(2 * k * t) := by
    field_simp [Real.pi_ne_zero]
  have h₂ : 2 * π * (t * (k / π)) = 2 * k * t := by
    field_simp [Real.pi_ne_zero]
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, h₁, h₂, leading]
  push_cast
  rw [show -(2 * (k : ℂ) * t) * I = 2 * (-I * k) * t by ring,
    show 2 * (k : ℂ) * t * I = -(2 * (-I * k)) * t by ring]
  ring

/-- Large-frequency L² error in precisely the two-wave form used in the
obstruction. The L² representatives and product-expanded adjoint coefficients
are data. Their uniform approximation is a conclusion of the oscillator ODE. -/
theorem weighted_l2_error {m : ℕ} {T M K : ℝ} {U V Z : ℝ → ℂ}
    {c : ℝ → ℕ → ℂ} {w p : ℕ → ℝ → ℂ} {B : ℕ → ℂ} {k : ℕ → ℝ}
    (hm : m = 2 ∨ m = 4) (hk : Tendsto k atTop atTop)
    (hs : ∀ n, Osc T (-I * (k n : ℂ)) U (w n) (p n))
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hc : ∀ t ∈ Icc 0 T, ∀ i ≤ m, ‖c t i‖ ≤ K)
    (hU : ∀ t ∈ Icc 0 T, ‖U t‖ ≤ M)
    (hV : ∀ t ∈ Icc 0 T, ‖V t‖ ≤ M)
    (hZ : ∀ t ∈ Icc 0 T, ‖Z t‖ ≤ M)
    (hB : ∀ n, ‖B n‖ ≤ 1) (hw : ∀ n, w n 0 = 1 + B n)
    (hp : ∀ n, p n 0 = (-I * (k n : ℂ)) * (1 - B n))
    (a : Wave) (x y d : ℕ → Wave)
    (ha : ∀ᵐ t : ℝ, a t = (Icc 0 T).indicator (fun s => c s m) t)
    (hx : ∀ n, ∀ᵐ t : ℝ, x n t = 𝐞 (-(t * (k n / π))) • a t)
    (hy : ∀ n, ∀ᵐ t : ℝ, y n t = 𝐞 (t * (k n / π)) • a t)
    (hd : ∀ n, ∀ᵐ t : ℝ, d n t = (Icc 0 T).indicator (fun s =>
      weighted m (-I * (k n : ℂ)) (c s)
        (jet (-I * (k n : ℂ)) (U s) (V s) (Z s) (w n s) (p n s))) t) :
    Tendsto (fun n => ‖d n - (x n + B n ^ 2 • y n)‖) atTop (𝓝 0) := by
  apply interval_l2_zero (T := T) (C := K * (36 * m + (24 * M * T + 46 * M)))
    (fun n => d n - (x n + B n ^ 2 • y n)) k hk
  filter_upwards [hk.eventually (eventually_ge_atTop 1), hk.eventually (eventually_ge_atTop M),
    hk.eventually (eventually_ge_atTop (2 * M * T))] with n h1 h2 h3
  have hf := frequency (show 0 < k n by linarith)
  filter_upwards [ha, hx n, hy n, hd n, Lp.coeFn_sub (d n) (x n + B n ^ 2 • y n),
    Lp.coeFn_add (x n) (B n ^ 2 • y n), Lp.coeFn_smul (B n ^ 2) (y n)]
    with t hat hxt hyt hdt hsub hadd hsmul
  simp only [hsub, Pi.sub_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul,
    hxt, hyt, hdt, fourier_leading, hat]
  constructor
  · intro ht
    rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
    exact weighted_expansion hm (hs n) hf.1 h1 hf.2.1 hM h2 h3 hU hV hZ
      (hB n) (hw n) (hp n) t ht hK (hc t ht)
  · intro ht
    rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul, sub_zero]

end PC1786.Waves
