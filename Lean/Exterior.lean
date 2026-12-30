import Covariance
import Modes
import Waves
import Obstruction

/-!
# The conditional exterior obstruction

This module joins the matrix, variational and Fourier results. The analytic
hypotheses below describe the transfer family, the linearized equation and
the normalized square jets. They make no assumption that a response
is nonzero or that any transfer fails to preserve a given covariance.
-/

noncomputable section
namespace PC1786.Exterior
open Filter Topology Covariance Modes Obstruction
open scoped FourierTransform Real

/-- Decompose any positive-Wronskian datum into both travelling waves.
Positivity ensures the first amplitude is invertible even for arbitrarily
squeezed initial data. No asymptotic hypothesis on the datum is used. -/
theorem normalized_free_data {q p : ℂ} {k : ℝ} (hk : 0 < k)
    (hw : wr q p = Complex.I) :
    ∃ ren β : ℂ, ‖β‖ < 1 ∧ ren * q = 1 + β ∧
      ren * p = (-Complex.I * (k : ℂ)) * (1 - β) := by
  let A := (k : ℂ) * q + Complex.I * p
  let B := (k : ℂ) * q - Complex.I * p
  have hi := congrArg Complex.im hw
  simp [wr] at hi
  have hAB : Complex.normSq A - Complex.normSq B = 2*k := by
    simp [A, B, Complex.normSq_apply]
    linear_combination 2*k * hi
  have hlt : ‖B‖ < ‖A‖ := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hAB
    nlinarith [norm_nonneg A, norm_nonneg B]
  have hn : 0 < ‖A‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  have hA := norm_pos_iff.mp hn
  refine ⟨2 * k / A, B / A, ?_, ?_, ?_⟩
  · rw [norm_div, div_lt_one hn]
    exact hlt
  · field_simp
    unfold A B
    ring
  · field_simp
    unfold A B
    ring_nf
    simp [Complex.I_sq]

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]

/-- Analytic data for a given choice of determinant-one frames. The parameter
n indexes unbounded frequencies. T is the perturbed endpoint transfer, A the
base transfer, K the infinitesimal change in the coefficient of the ODE.
All frequency-independent matching functionals are collected in F. -/
structure Response (b : ℝ) (A B : ℕ → Mat) (T : ℕ → V → ℝ → Mat)
    (F : ι → V →ₗ[ℝ] ℝ) (P : Wave →ₗ[ℂ] (V →ₗ[ℝ] ℂ)) (E : ι → Wave) where
  f : ℕ → ℝ → ℝ
  K : V → ℝ → ℝ
  q : ℕ → ℝ → ℂ
  p : ℕ → ℝ → ℂ
  base : ∀ n, Solves (Set.uIcc 0 b) (f n) (q n) (p n)
  outQ : ∀ n, q n b = column (A n * B n) 0
  outP : ∀ n, p n b = column (A n * B n) 1
  regular : ∀ g, ContinuousOn (K g) (Set.uIcc 0 b)
  linearized : ∀ n g, (∀ i, F i g = 0) →
    ∃ u v : ℝ → ℂ, Tangent (Set.uIcc 0 b) (f n) (K g) (q n) u v ∧
      (u 0 = 0 ∧ v 0 = 0) ∧
      HasDerivAt (fun t => column (T n g t * B n) 0) (u b) 0 ∧
      HasDerivAt (fun t => column (T n g t * B n) 1) (v b) 0
  d : ℕ → Wave
  scale : ℕ → ℂ
  pair : ∀ n g, P (d n) g =
    scale n * ∫ t in 0..b, (K g t : ℂ) * q n t ^ 2
  sep : ∀ n, ∀ z ∈ Submodule.span ℂ (Set.range E), P z = P (d n) → z = d n
  envelope : Wave
  nonzero : envelope ≠ 0
  k : ℕ → ℝ
  high : Tendsto k atTop atTop
  kpos : ∀ n, 0 < k n
  x : ℕ → Wave
  y : ℕ → Wave
  left : ∀ n, ∀ᵐ t : ℝ, x n t = 𝐞 (-(t * (k n / π))) • envelope t
  right : ∀ n, ∀ᵐ t : ℝ, y n t = 𝐞 (t * (k n / π)) • envelope t
  m : ℕ
  order : m = 2 ∨ m = 4
  U : ℝ → ℂ
  U₁ : ℝ → ℂ
  U₂ : ℝ → ℂ
  coeff : ℝ → ℕ → ℂ
  M : ℝ
  bound : ℝ
  hm : 0 ≤ M
  hbound : 0 ≤ bound
  hc : ∀ t ∈ Set.Icc 0 b, ∀ i ≤ m, ‖coeff t i‖ ≤ bound
  hU : ∀ t ∈ Set.Icc 0 b, ‖U t‖ ≤ M
  hV : ∀ t ∈ Set.Icc 0 b, ‖U₁ t‖ ≤ M
  hZ : ∀ t ∈ Set.Icc 0 b, ‖U₂ t‖ ≤ M
  hf : ∀ n t, (f n t : ℂ) = (-Complex.I * (k n : ℂ)) ^ 2 + U t
  β : ℕ → ℂ
  normβ : ∀ n, ‖β n‖ ≤ 1
  ren : ℕ → ℂ
  q0 : ∀ n, ren n * q n 0 = 1 + β n
  p0 : ∀ n, ren n * p n 0 = (-Complex.I * (k n : ℂ)) * (1 - β n)
  top : ∀ᵐ t : ℝ, envelope t = (Set.Icc 0 b).indicator (fun s => coeff s m) t
  adjoint : ∀ n, ∀ᵐ t : ℝ, d n t = (Set.Icc 0 b).indicator (fun s =>
    Waves.weighted m (-Complex.I * (k n : ℂ)) (coeff s)
      (Waves.jet (-Complex.I * (k n : ℂ)) (U s) (U₁ s) (U₂ s)
        (ren n * q n s) (ren n * p n s))) t

/-- Given the analytic data for each choice of frames, there is no sequence
of positive mode covariances invariant under all the matched comparisons.
Equality is required only along a punctured sequence for each tangent.
The sequence can depend on the frequency and on the tangent. -/
theorem no_exterior_assignment (b : ℝ) (A : ℕ → Mat) (T : ℕ → V → ℝ → Mat)
    (F : ι → V →ₗ[ℝ] ℝ) (P : Wave →ₗ[ℂ] (V →ₗ[ℝ] ℂ)) (E : ι → Wave)
    (hE : ∀ i g, P (E i) g = (F i g : ℂ))
    (hA : ∀ n, (A n).det = 1)
    (hT : ∀ n g, (∀ i, F i g = 0) → T n g 0 = A n)
    (data : ∀ B : ℕ → Mat, (∀ n, (B n).det = 1) →
      Nonempty (Response b A B T F P E)) :
    ¬ ∃ X : ℕ → Cov, (∀ n, Positive (X n)) ∧
      ∀ n g, (∀ i, F i g = 0) →
        ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝[≠] 0) ∧ ∀ l, (T n g (e l)).det = 1 ∧
          push (T n g (e l)) (X n) = push (A n) (X n) := by
  rintro ⟨X, hp, hmatch⟩
  choose B hB _ hEnd using fun n => matched_endpoint (hp n)
  obtain ⟨R⟩ := data B hB
  have ho (n : ℕ) : Waves.Osc b (-Complex.I * (R.k n : ℂ)) R.U
      (fun t => R.ren n * R.q n t) (fun t => R.ren n * R.p n t) := by
    intro t ht
    obtain ⟨h1,h2⟩ := R.base n t (Set.Icc_subset_uIcc ht)
    refine ⟨h1.const_mul _, ?_⟩
    rw [← R.hf n t, mul_left_comm]
    exact h2.const_mul _
  have herr := Waves.weighted_l2_error R.order R.high ho R.hm R.hbound R.hc
    R.hU R.hV R.hZ R.normβ R.q0 R.p0 R.envelope R.x R.y R.d R.top R.left R.right R.adjoint
  have hω : Tendsto (fun n => R.k n / π) atTop atTop :=
    R.high.atTop_div_const Real.pi_pos
  have hr (n : ℕ) : ‖R.β n ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (R.normβ n)
  obtain ⟨n, g, hg, hn⟩ := (eventual_nonzero_response P F E hE
    R.envelope R.nonzero R.x R.y R.d _ hω R.left R.right _
    hr herr R.sep).exists
  obtain ⟨e, he, hm⟩ := hmatch n g hg
  obtain ⟨u, v, ht, hi, hu, hv⟩ := R.linearized n g hg
  have ho := hEnd n (A n) (T n g) e (u b) (v b) (hA n) (hT n g hg) he hm hu hv
  rw [← R.outQ n, ← R.outP n] at ho
  apply hn
  rw [R.pair, tangent_obstruction (R.base n) ht (R.regular g) hi ho, mul_zero]

end PC1786.Exterior
