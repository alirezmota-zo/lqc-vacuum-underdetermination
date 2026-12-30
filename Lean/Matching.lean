import Mathlib

/-! Exact realization of tangents. Use a collection of correction bumps dual
to the first variations. In these coordinates the derivative in the correction
variables is the identity, and that in the prescribed tangent direction is zero. -/
noncomputable section
namespace PC1786.Matching
open Filter Topology

/-- If M is the vector of matching defects, find actual nearby zeros with
vanishing first-order correction. The codomain can be any real Banach space. -/
theorem exact_correction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (M : ℝ × E → E) (h0 : M 0 = 0)
    (hM : HasStrictFDerivAt M (ContinuousLinearMap.snd ℝ ℝ E) 0) :
    ∃ c : ℝ → E, c 0 = 0 ∧ HasDerivAt c 0 0 ∧ ∀ᶠ t in 𝓝 0, M (t, c t) = 0 := by
  let F : ℝ × E → ℝ × E := fun z => (z.1, M z)
  let I := ContinuousLinearEquiv.refl ℝ (ℝ × E)
  have hF : HasStrictFDerivAt F (I : (ℝ × E) →L[ℝ] (ℝ × E)) 0 := by
    exact hasStrictFDerivAt_fst.prodMk hM
  have hF0 : F 0 = 0 := Prod.ext rfl h0
  let G := hF.localInverse F I 0
  have hG0 : G 0 = 0 := by
    simpa only [hF0] using hF.localInverse_apply_image
  have hG : HasFDerivAt G (I.symm : (ℝ × E) →L[ℝ] (ℝ × E)) 0 := by
    simpa only [hF0] using hF.to_localInverse.hasFDerivAt
  let path : ℝ → ℝ × E := fun t => (t, 0)
  have hp : HasDerivAt path (1, 0) 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : E))
  refine ⟨fun t => (G (path t)).2, congrArg Prod.snd hG0, ?_, ?_⟩
  · exact hG.snd.comp_hasDerivAt 0 hp
  · have hh : ∀ᶠ z in 𝓝 0, F (G z) = z := by
      simpa only [hF0] using hF.eventually_right_inverse
    filter_upwards [hp.continuousAt.eventually hh] with t ht
    have h1 : (G (path t)).1 = t := congrArg Prod.fst ht
    have h2 : M (G (path t)) = 0 := congrArg Prod.snd ht
    exact (congrArg M (show (t, (G (path t)).2) = G (path t) from Prod.ext h1.symm rfl)).trans h2

end PC1786.Matching
