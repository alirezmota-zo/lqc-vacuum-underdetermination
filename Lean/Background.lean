import Mathlib

/-! Effective reconstruction on a regular branch. Write h = b' and j = b''. -/
noncomputable section
namespace PC1786.Background
open Real Filter Topology

/-- Inverse Friedmann formula on either branch. -/
theorem friedmann_inverse (κ R H D : ℝ) (hR : R ≠ 0) (hκ : κ ≠ 0)
    (hD : D ^ 2 = 1 - 12 * H ^ 2 / (κ * R)) :
    let ρ := R * (1 - D) / 2
    1 - 2 * ρ / R = D ∧ H ^ 2 = κ / 3 * ρ * (1 - ρ / R) := by
  dsimp only
  constructor
  · field_simp
    ring
  · field_simp at hD ⊢
    linear_combination hD

/-- Conformal derivative of the physical Hubble parameter. -/
theorem hubble_jet {b h : ℝ → ℝ} {x j : ℝ}
    (hb : HasDerivAt b (h x) x) (hh : HasDerivAt h j x) :
    HasDerivAt (fun t => exp (-b t) * h t) (exp (-b x) * (j - h x ^ 2)) x := by
  convert hb.neg.exp.mul hh using 1
  simp only [Pi.neg_apply]
  ring

/-- Squared proper-time scalar speed. -/
def kinetic (κ a h j D : ℝ) := 2 * (h^2 - j) / (κ * a^2 * D)

theorem raychaudhuri (κ a h j D : ℝ) (hk : κ ≠ 0) (ha : a ≠ 0) (hd : D ≠ 0) :
    (j - h ^ 2) / a ^ 2 = -(κ / 2) * kinetic κ a h j D * D := by
  unfold kinetic
  field_simp
  ring

/-- Differentiate Friedmann and insert Raychaudhuri. -/
theorem conservation {H ρ : ℝ → ℝ} {t R κ w dρ : ℝ} (hk : κ ≠ 0) (hr : R ≠ 0)
    (hd : 1 - 2 * ρ t / R ≠ 0)
    (hH : HasDerivAt H (-(κ / 2) * w * (1 - 2 * ρ t / R)) t)
    (hρ : HasDerivAt ρ dρ t)
    (hf : ∀ s, H s ^ 2 = κ / 3 * ρ s * (1 - ρ s / R)) :
    dρ = -3 * H t * w := by
  have he := (hρ.const_mul (κ / 3)).mul
    ((hasDerivAt_const t (1 : ℝ)).sub (hρ.div_const R))
  have he' := he.congr_of_eventuallyEq (show H ^ 2 =ᶠ[𝓝 t] _ from
    Filter.Eventually.of_forall hf)
  have eq := (hH.pow 2).unique he'
  norm_num at eq
  apply mul_left_cancel₀ (mul_ne_zero hk hd)
  field_simp at eq ⊢
  linear_combination -eq

/-- Differentiate the scalar energy to recover Klein–Gordon. -/
theorem klein_gordon {φ v V : ℝ → ℝ} {t H acc force : ℝ}
    (hφ : HasDerivAt φ (v t) t) (hv : HasDerivAt v acc t)
    (hV : HasDerivAt V force (φ t)) (hn : v t ≠ 0)
    (hc : HasDerivAt (fun s => V (φ s) + v s ^ 2 / 2) (-3 * H * v t ^ 2) t) :
    acc + 3 * H * v t + force = 0 := by
  have he := ((hV.comp t hφ).add ((hv.pow 2).div_const 2)).unique hc
  norm_num at he
  apply mul_left_cancel₀ hn
  linear_combination he

/-- Potential along the reconstructed trajectory. -/
def potential (κ a ρ h j D : ℝ) := ρ - kinetic κ a h j D / 2

/-- Derivative in b'' with lower jets fixed. -/
theorem potential_jet (κ a ρ h j D : ℝ) :
    HasDerivAt (fun y => potential κ a ρ h y D) (1 / (κ * a^2 * D)) j := by
  have dh := (hasDerivAt_const j (h ^ 2)).sub (hasDerivAt_id' j)
  convert (hasDerivAt_const j ρ).sub (((dh.const_mul 2).div_const
    (κ * a ^ 2 * D)).div_const 2) using 1
  · rfl
  · simp
    ring

/-- Hybrid tensor slope. -/
theorem hybrid_tensor_jet (κ a ρ h j D : ℝ) (hk : κ ≠ 0) (ha : a ≠ 0) (hd : D ≠ 0) :
    HasDerivAt (fun y => κ * a ^ 2 * (4 * ρ - 3 * kinetic κ a h y D) / 6)
      (1 / D) j := by
  have dh := (hasDerivAt_const j (h ^ 2)).sub (hasDerivAt_id' j)
  have dw := (dh.const_mul 2).div_const (κ * a ^ 2 * D)
  convert (((hasDerivAt_const j (4*ρ)).sub (dw.const_mul 3)).const_mul
    (κ * a ^ 2)).div_const 6 using 1
  <;> simp [kinetic]
  field_simp
  ring

/-- Dressed tensor slope. -/
theorem dressed_tensor_jet (h j : ℝ) :
    HasDerivAt (fun y => y + h ^ 2) 1 j := by
  simpa using (hasDerivAt_id' j).add_const (h ^ 2)

/-- Conversion to field derivatives. Here p is φ', f is V' along the orbit. -/
theorem field_second {f p : ℝ → ℝ} {x df dp : ℝ}
    (hf : HasDerivAt f df x) (hp : HasDerivAt p dp x) (hn : p x ≠ 0) :
    deriv (fun u => f u / p u) x / p x =
      df / (p x)^2 - f x * dp / (p x)^3 := by
  rw [show deriv (fun u => f u / p u) x = _ from (hf.div hp hn).deriv]
  field_simp


/-- Both scalar sectors have the same nonzero fourth-jet coefficient.
The constants lo and other collect terms independent of that jet. -/
theorem scalar_jet (κ a D p lo other x : ℝ)
    (hk : κ ≠ 0) (ha : a ≠ 0) (hd : D ≠ 0) (hp : p ≠ 0) :
    HasDerivAt (fun y => other - a^2 * ((lo + y / (κ * a^2 * D)) / p^2))
      (-1 / (κ * D * p^2)) x ∧ -1 / (κ * D * p^2) ≠ 0 := by
  constructor
  · have dh := (hasDerivAt_const x lo).add ((hasDerivAt_id' x).div_const (κ * a^2 * D))
    convert (hasDerivAt_const x other).sub ((dh.div_const (p^2)).const_mul (a^2)) using 1
    simp
    field_simp
  · exact div_ne_zero (by norm_num) (by positivity)

/-- The field displacement density has strictly negative second derivative
in b''. The square of the density is affine with nonzero slope d. -/
theorem matching_hessian (A d x : ℝ) (hd : d ≠ 0) (hq : 0 < A + d * x) :
    let L := fun y => √(A + d * y)
    HasDerivAt (deriv L) (-(d ^ 2) / (4 * (√(A + d * x))^3)) x ∧
      -(d ^ 2) / (4 * (√(A + d * x))^3) < 0 := by
  have lin (y : ℝ) : HasDerivAt (fun z => A + d * z) d y := by
    simpa using ((hasDerivAt_id' y).const_mul d).const_add A
  have sq := (lin x).sqrt hq.ne'
  have hs : 0 < √(A + d * x) := Real.sqrt_pos.2 hq
  constructor
  · have hh := (hasDerivAt_const x d).div (sq.const_mul 2) (by change 2 * √(A + d*x) ≠ 0; positivity)
    have hh' : HasDerivAt (fun y => d / (2 * √(A + d*y)))
        (-(d ^ 2) / (4 * (√(A + d * x))^3)) x := by
      convert hh using 1
      simp
      field_simp
      ring
    apply hh'.congr_of_eventuallyEq
    filter_upwards [(lin x).continuousAt.eventually (lt_mem_nhds hq)] with y hy
    exact ((lin y).sqrt (ne_of_gt hy)).deriv
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hd)) (by positivity)

end PC1786.Background
