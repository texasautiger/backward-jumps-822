import TimeScales.Extensions.MaximalSolution
import FixedPointTheorems.brouwer

/-! # Finite-dimensional continuation (Bohner–Peterson, Corollary 8.22)

Brouwer supplies the backward-jump localization in the AFTS window theorem.
The closed ball used below lies strictly inside the open ball of the velocity bound.
-/

open Set Metric Topology

namespace TimeScale.Nonlinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem continuous_state_slice {T : TimeScale} {f : ℝ → E → E}
    (hL : IsLocallyLipschitzFn T f) {s : ℝ} (hs : s ∈ T) : Continuous (f s) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨a, ha, b, hb, L, hL0, H⟩ := hL s hs z
  have hLip : LipschitzOnWith ⟨L, hL0⟩ (f s) (ball z b) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro u hu v hv
    rw [dist_eq_norm, dist_eq_norm]
    exact H s hs (by simpa using ha) u hu v hv
  exact (hLip.continuousOn z (mem_ball_self hb)).continuousAt (ball_mem_nhds z hb)

/-- Localize a predecessor of an injective jump map using a fixed point on an inner ball. -/
theorem finiteDimensional_predecessor_mem_ball {g : E → E} {h M b : ℝ} {x₀ z w : E}
    (hh : 0 ≤ h) (hM : 0 ≤ M) (hg : Continuous g)
    (hinj : Function.Injective fun u ↦ u + h • g u)
    (hbound : ∀ u ∈ ball x₀ b, ‖g u‖ ≤ M)
    (hroom : ‖z - x₀‖ + h * M < b) (hw : w + h • g w = z) : w ∈ ball x₀ b := by
  obtain ⟨R, hR, hRb⟩ := exists_between hroom
  have hR0 : 0 ≤ R := (add_nonneg (norm_nonneg _) (mul_nonneg hh hM)).trans hR.le
  let K := closedBall x₀ R
  have inside : K ⊆ ball x₀ b := closedBall_subset_ball hRb
  have maps (u : K) : z - h • g u ∈ K := by
    change dist (z - h • g u) x₀ ≤ R
    rw [dist_eq_norm, sub_right_comm]
    calc
      ‖z - x₀ - h • g u‖ ≤ ‖z - x₀‖ + ‖h • g u‖ := norm_sub_le _ _
      _ ≤ ‖z - x₀‖ + h * M := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hbound u (inside u.property)) hh) _
      _ ≤ R := hR.le
  let F : C(K, K) :=
    ⟨fun u ↦ ⟨z - h • g u, maps u⟩,
      (continuous_const.sub (continuous_const.smul (hg.comp continuous_subtype_val))).subtype_mk _⟩
  obtain ⟨u, hu⟩ := brouwer_fixed_point K (convex_closedBall _ _) (isCompact_closedBall _ _)
    ⟨x₀, mem_closedBall_self hR0⟩ F
  have heq : z - h • g (u : E) = (u : E) := congrArg Subtype.val hu
  have hpre : (u : E) + h • g (u : E) = z := (sub_eq_iff_eq_add.mp heq).symm
  exact hinj (hpre.trans hw.symm) ▸ inside u.property

/-- Backward half of Corollary 8.22 for finite-dimensional real systems. The hypotheses
are those of the AFTS backward theorem with its jump condition discharged. -/
theorem IsMaximalSolution.backward_window_finiteDimensional {T : TimeScale} {f : ℝ → E → E}
    {x : ℝ → E} {t₀ : ℝ} {x₀ : E} {I : Set ℝ}
    (h : IsMaximalSolution T f t₀ x₀ I x) (hH : IsLocallyRdContinuousFn T f)
    (hB : IsLocallyBoundedFn T f) (hL : IsLocallyLipschitzFn T f)
    (hreg : IsRegressiveFn T f) (ht₀ : t₀ ∈ T) {α b M : ℝ} (hM0 : 0 ≤ M)
    (hαM : α * M < b)
    (hM : ∀ s ∈ T, t₀ - α ≤ s → s ≤ t₀ → ∀ u ∈ ball x₀ b, ‖f s u‖ ≤ M) :
    ∀ t ∈ T, t₀ - α ≤ t → t ≤ t₀ → t ∈ I ∧ ‖x t - x₀‖ ≤ M * (t₀ - t) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  apply h.backward_window hH hB hL hreg ht₀ hM0 hαM hM
  intro s hs hslo hslt hrs z w hz hw
  apply finiteDimensional_predecessor_mem_ball (T.mu_nonneg s) hM0 (continuous_state_slice hL hs)
    (hreg s (T.mem_kappa_of_isRightScattered hrs)).1 (hM s hs hslo hslt.le) _ hw
  calc
    ‖z - x₀‖ + T.μ s * M ≤ M * (t₀ - T.σ s) + T.μ s * M := by linarith [hz]
    _ = M * (t₀ - s) := by unfold TimeScale.μ; ring
    _ ≤ M * α := mul_le_mul_of_nonneg_left (by linarith) hM0
    _ < b := by simpa [mul_comm] using hαM

/-- The full two-sided finite-dimensional window, including the displacement estimate. -/
theorem IsMaximalSolution.window_finiteDimensional {T : TimeScale} {f : ℝ → E → E}
    {x : ℝ → E} {t₀ : ℝ} {x₀ : E} {I : Set ℝ}
    (h : IsMaximalSolution T f t₀ x₀ I x) (hH : IsLocallyRdContinuousFn T f)
    (hB : IsLocallyBoundedFn T f) (hL : IsLocallyLipschitzFn T f)
    (hreg : IsRegressiveFn T f) (ht₀ : t₀ ∈ T) {α b M : ℝ} (hM0 : 0 ≤ M)
    (hαM : α * M < b)
    (hM : ∀ s ∈ T, |s - t₀| ≤ α → ∀ u ∈ ball x₀ b, ‖f s u‖ ≤ M) :
    ∀ t ∈ T, |t - t₀| ≤ α → t ∈ I ∧ ‖x t - x₀‖ ≤ M * |t - t₀| := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  intro t ht hwin
  rcases le_total t t₀ with hleft | hright
  · rw [abs_of_nonpos (sub_nonpos.mpr hleft), neg_sub] at hwin ⊢
    apply h.backward_window_finiteDimensional hH hB hL hreg ht₀ hM0 hαM _ t ht (by linarith) hleft
    intro s hs hlo hhi
    apply hM s hs
    rw [abs_of_nonpos (sub_nonpos.mpr hhi)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hright)] at hwin ⊢
    apply h.forward_window hH hB hL hreg ht₀ hM0 hαM _ t ht hright (by linarith)
    intro s hs hlo hhi
    apply hM s hs
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith

end TimeScale.Nonlinear
