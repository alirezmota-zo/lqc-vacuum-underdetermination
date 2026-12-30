import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Finite matching constraints and rapidly oscillating densities

The test space is a real vector space of arbitrary dimension. Its finite list of real
constraint functionals may have redundancies. The final result uses Lebesgue measure
on the line. In the application one translates the conformal origin, extends by zero
off the variation interval, and takes the ordinary Fourier frequency to be k / π.

The differential calculation giving the leading term and the norm estimate for
its error are inputs here. The Fourier limits and finite-dimensional contradiction
are proved below, using the Riemann–Lebesgue lemma from Mathlib.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology Real FourierTransform InnerProductSpace

namespace PC1786.Obstruction

section Constraints

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]

/-- A real-linear, complex-valued response vanishing on the common kernel
is a complex combination of the finitely many real constraints. -/
theorem factor_response (F : ι → V →ₗ[ℝ] ℝ) (B : V →ₗ[ℝ] ℂ)
    (h : ∀ g, (∀ i, F i g = 0) → B g = 0) :
    ∃ c : ι → ℂ, ∀ g, ∑ i, c i * (F i g : ℂ) = B g := by
  have component (p : ℂ →ₗ[ℝ] ℝ) :
      ∃ a : ι → ℝ, ∀ g, ∑ i, a i * F i g = p (B g) := by
    have hker : ⨅ i, LinearMap.ker (F i) ≤ LinearMap.ker (p.comp B) := by
      intro g hg
      have hg' : ∀ i, F i g = 0 := (Submodule.mem_iInf _).mp hg
      change p (B g) = 0
      rw [h g hg', map_zero]
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (mem_span_of_iInf_ker_le_ker hker)
    refine ⟨a, fun g => ?_⟩
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.comp_apply] using DFunLike.congr_fun ha g
  obtain ⟨a, ha⟩ := component Complex.reLm
  obtain ⟨b, hb⟩ := component Complex.imLm
  refine ⟨fun i => ⟨a i, b i⟩, fun g => Complex.ext ?_ ?_⟩
  · simpa [Complex.re_sum, Complex.mul_re] using ha g
  · simpa [Complex.im_sum, Complex.mul_im] using hb g

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- When the pairing distinguishes the density from all combinations of the
constraint densities, the factorization forces membership in their span.
The separation condition only concerns densities in this comparison. -/
theorem density_mem_span (P : H →ₗ[ℂ] (V →ₗ[ℝ] ℂ))
    (F : ι → V →ₗ[ℝ] ℝ) (E : ι → H) (hE : ∀ i g, P (E i) g = (F i g : ℂ))
    (d : H) (hsep : ∀ z ∈ Submodule.span ℂ (Set.range E), P z = P d → z = d)
    (h : ∀ g, (∀ i, F i g = 0) → P d g = 0) :
    d ∈ Submodule.span ℂ (Set.range E) := by
  obtain ⟨c, hc⟩ := factor_response F (P d) h
  have hz : ∑ i, c i • E i ∈ Submodule.span ℂ (Set.range E) :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c, rfl⟩
  have he : P (∑ i, c i • E i) = P d := by
    ext g : 1
    simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, hE] using hc g
  exact hsep _ hz he ▸ hz

end Constraints

section FiniteDimension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Weak convergence to zero in one finite-dimensional subspace implies
norm convergence, even when the ambient space is infinite-dimensional. -/
theorem strong_zero_of_weak_zero (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (x : ℕ → H) (hx : ∀ n, x n ∈ S)
    (hw : ∀ y : H, Tendsto (fun n => ⟪y, x n⟫_ℂ) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  let b := stdOrthonormalBasis ℂ S
  let v : ℕ → S := fun n => ⟨x n, hx n⟩
  have hc (i : Fin (Module.finrank ℂ S)) :
      Tendsto (fun n => ⟪b i, v n⟫_ℂ • b i) atTop (𝓝 (0 : S)) := by
    have hi : Tendsto (fun n => ⟪b i, v n⟫_ℂ) atTop (𝓝 0) := hw (b i)
    simpa only [zero_smul] using hi.smul (tendsto_const_nhds (x := b i))
  have hv : Tendsto v atTop (𝓝 0) := by
    simpa only [b.sum_repr', Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => hc i)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr ((tendsto_zero_iff_norm_tendsto_zero (f := v)).mp hv)

/-- A varying complex factor of modulus at most one preserves convergence to zero. -/
theorem bounded_factor {r z : ℕ → ℂ} (hr : ∀ n, ‖r n‖ ≤ 1)
    (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun n => r n * z n) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hz)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hr n)

/-- Two weakly null waves with asymptotically vanishing mutual inner product
cannot stay within vanishing norm error of a fixed finite-dimensional space
if the first wave retains a positive norm and the other coefficient is bounded by one. -/
theorem two_wave_obstruction (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (x y d : ℕ → H) (r : ℕ → ℂ) (hr : ∀ n, ‖r n‖ ≤ 1)
    (hd : ∀ n, d n ∈ S)
    (hx : ∀ z : H, Tendsto (fun n => ⟪z, x n⟫_ℂ) atTop (𝓝 0))
    (hy : ∀ z : H, Tendsto (fun n => ⟪z, y n⟫_ℂ) atTop (𝓝 0))
    (hxy : Tendsto (fun n => ⟪x n, y n⟫_ℂ) atTop (𝓝 0))
    (herr : Tendsto (fun n => ‖d n - (x n + r n • y n)‖) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hn : Tendsto (fun n => ‖x n‖) atTop (𝓝 c)) :
    False := by
  let w := fun n => x n + r n • y n
  have he : Tendsto (fun n => d n - w n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr herr
  have hw (z : H) : Tendsto (fun n => ⟪z, w n⟫_ℂ) atTop (𝓝 0) := by
    simpa only [w, inner_add_right, inner_smul_right, add_zero] using
      (hx z).add (bounded_factor hr (hy z))
  have hwd (z : H) : Tendsto (fun n => ⟪z, d n⟫_ℂ) atTop (𝓝 0) := by
    have hz := (tendsto_const_nhds (x := z)).inner (𝕜 := ℂ) he
    simpa only [inner_sub_right, sub_add_cancel, inner_zero_right, add_zero] using hz.add (hw z)
  have hd0 := strong_zero_of_weak_zero S d hd hwd
  have hw0 : Tendsto w atTop (𝓝 0) := by
    simpa only [sub_sub_cancel, sub_zero] using hd0.sub he
  have htest : Tendsto (fun n => ⟪x n, w n⟫_ℂ) atTop (𝓝 0) := by
    have hb := hn.mul (tendsto_zero_iff_norm_tendsto_zero.mp hw0)
    rw [mul_zero] at hb
    exact squeeze_zero_norm (fun n => norm_inner_le_norm (x n) (w n)) hb
  have hxx : Tendsto (fun n => ⟪x n, x n⟫_ℂ) atTop (𝓝 0) := by
    simpa only [w, inner_add_right, inner_smul_right, add_sub_cancel_right, sub_zero]
      using htest.sub (bounded_factor hr hxy)
  have hsq : Tendsto (fun n => ‖x n‖ ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inner_self_eq_norm_sq, map_zero] using
      (RCLike.continuous_re (K := ℂ)).continuousAt.tendsto.comp hxx
  exact (sq_pos_of_pos hc).ne (tendsto_nhds_unique hsq (hn.pow 2))

end FiniteDimension

/-- Complex square-integrable functions of translated conformal time. -/
abbrev Wave := Lp ℂ 2 (volume : Measure ℝ)

/-- A modulated envelope is weakly null as the frequency escapes all compact sets. -/
theorem oscillation_weak_zero (a : Wave) (x : ℕ → Wave) (ω : ℕ → ℝ)
    (hω : Tendsto ω atTop (cocompact ℝ))
    (hx : ∀ n, ∀ᵐ t : ℝ, x n t = 𝐞 (-(t * ω n)) • a t) (z : Wave) :
    Tendsto (fun n => ⟪z, x n⟫_ℂ) atTop (𝓝 0) := by
  have hi := (Real.tendsto_integral_exp_smul_cocompact
    (fun t : ℝ => ⟪z t, a t⟫_ℂ)).comp hω
  refine hi.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx n] with t ht
  simp only [ht, Circle.smul_def, inner_smul_right]
  rfl

/-- Multiplying an envelope by a Fourier character preserves its L² norm. -/
theorem oscillation_norm (a x : Wave) (ω : ℝ)
    (hx : ∀ᵐ t : ℝ, x t = 𝐞 (-(t * ω)) • a t) : ‖x‖ = ‖a‖ := by
  have he : ∀ᵐ t : ℝ, ‖x t‖ = ‖a t‖ := by
    filter_upwards [hx] with t ht
    rw [ht, Circle.norm_smul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.ge))

/-- Opposite Fourier phases give a cross term at twice the frequency,
which tends to zero even for an arbitrary square-integrable envelope. -/
theorem opposite_cross_zero (a : Wave) (x y : ℕ → Wave) (ω : ℕ → ℝ)
    (hω : Tendsto ω atTop atTop)
    (hx : ∀ n, ∀ᵐ t : ℝ, x n t = 𝐞 (-(t * ω n)) • a t)
    (hy : ∀ n, ∀ᵐ t : ℝ, y n t = 𝐞 (t * ω n) • a t) :
    Tendsto (fun n => ⟪x n, y n⟫_ℂ) atTop (𝓝 0) := by
  have hfreq : Tendsto (fun n => -(ω n + ω n)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (hω.atTop_add_atTop hω)).mono_right atBot_le_cocompact
  have hi := (Real.tendsto_integral_exp_smul_cocompact
    (fun t : ℝ => ⟪a t, a t⟫_ℂ)).comp hfreq
  refine hi.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx n, hy n] with t htx hty
  simp only [htx, hty, Circle.smul_def, inner_smul_left, inner_smul_right]
  simp only [smul_eq_mul, mul_neg, neg_neg, mul_add, AddChar.map_add_eq_mul, Circle.coe_mul, ← Circle.coe_inv_eq_conj,
    AddChar.map_neg_eq_inv, inv_inv, mul_assoc]

/-- For all sufficiently large indices there is a real tangent satisfying every
linearized matching constraint with a nonzero complex response. The tangent
can depend on the index. Pairing separation is only needed for the densities
compared here, so that tests can be supported in the variation interval. -/
theorem eventual_nonzero_response
    {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (P : Wave →ₗ[ℂ] (V →ₗ[ℝ] ℂ))
    (F : ι → V →ₗ[ℝ] ℝ) (E : ι → Wave) (hE : ∀ i g, P (E i) g = (F i g : ℂ))
    (a : Wave) (ha : a ≠ 0) (x y d : ℕ → Wave) (ω : ℕ → ℝ)
    (hω : Tendsto ω atTop atTop)
    (hx : ∀ n, ∀ᵐ t : ℝ, x n t = 𝐞 (-(t * ω n)) • a t)
    (hy : ∀ n, ∀ᵐ t : ℝ, y n t = 𝐞 (t * ω n) • a t)
    (r : ℕ → ℂ) (hr : ∀ n, ‖r n‖ ≤ 1)
    (herr : Tendsto (fun n => ‖d n - (x n + r n • y n)‖) atTop (𝓝 0))
    (hsep : ∀ n, ∀ z ∈ Submodule.span ℂ (Set.range E), P z = P (d n) → z = d n) :
    ∀ᶠ n in atTop, ∃ g, (∀ i, F i g = 0) ∧ P (d n) g ≠ 0 := by
  by_contra hfail
  have hf : ∃ᶠ n in atTop, ¬ ∃ g, (∀ i, F i g = 0) ∧ P (d n) g ≠ 0 := by
    simpa only [Filter.Frequently, not_not] using hfail
  obtain ⟨u, hu, hu'⟩ := frequently_iff_seq_forall.mp hf
  let S := Submodule.span ℂ (Set.range E)
  let _ : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range E)
  have hm (n : ℕ) : d (u n) ∈ S := by
    refine density_mem_span P F E hE _ (hsep (u n)) ?_
    intro g hg
    by_contra hne
    exact hu' n ⟨g, hg, hne⟩
  have hneg : Tendsto (fun n => -ω n) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp hω).mono_right atBot_le_cocompact
  have hwx := oscillation_weak_zero a x ω (hω.mono_right atTop_le_cocompact) hx
  have hwy := oscillation_weak_zero a y (fun n => -ω n) hneg
    (by simpa only [mul_neg, neg_neg] using hy)
  refine two_wave_obstruction S (x ∘ u) (y ∘ u) (d ∘ u) (r ∘ u) (fun n => hr (u n)) hm
    (fun z => (hwx z).comp hu) (fun z => (hwy z).comp hu)
    ((opposite_cross_zero a x y ω hω hx hy).comp hu) (herr.comp hu) (norm_pos_iff.mpr ha) ?_
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (oscillation_norm a (x (u n)) (ω (u n)) (hx (u n))).symm)

end PC1786.Obstruction
