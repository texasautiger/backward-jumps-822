import TimeScales.Extensions.MaximalSolution

/-! # Scalar backward continuation (Bohner–Peterson, Corollary 8.22)

An intermediate-value argument supplies the backward-jump hypothesis in
AFTS's Banach-space theorem when the state space is the real line.
-/

open Set Metric Topology

namespace TimeScale.Nonlinear

/-- At a fixed time, local Lipschitz continuity in the state gives continuity
of the scalar velocity as a function of that state. -/
private theorem continuous_scalar_slice {T : TimeScale} {f : ℝ → ℝ → ℝ}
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

/-- If the displacement bound leaves room inside the ball, the continuous
scalar jump map takes some point of the ball to the target. Injectivity then
puts every predecessor of that target inside the ball. -/
theorem scalar_predecessor_mem_ball {g : ℝ → ℝ} {h M b x₀ z w : ℝ}
    (hh : 0 ≤ h) (hM : 0 ≤ M) (hg : Continuous g)
    (hinj : Function.Injective fun u ↦ u + h * g u)
    (hbound : ∀ u ∈ ball x₀ b, ‖g u‖ ≤ M)
    (hroom : |z - x₀| + h * M < b) (hw : w + h * g w = z) : w ∈ ball x₀ b := by
  obtain ⟨R, hR, hRb⟩ := exists_between hroom
  have hR0 : 0 ≤ R := (add_nonneg (abs_nonneg _) (mul_nonneg hh hM)).trans hR.le
  have inside {u : ℝ} (hu : u ∈ Icc (x₀ - R) (x₀ + R)) : u ∈ ball x₀ b := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  have order : x₀ - R ≤ x₀ + R := by linarith
  have lo := abs_le.mp (hbound _ (inside (left_mem_Icc.mpr order)))
  have hi := abs_le.mp (hbound _ (inside (right_mem_Icc.mpr order)))
  let J := fun u ↦ u + h * g u
  have hJ : Continuous J := continuous_id.add (continuous_const.mul hg)
  have target : z ∈ Icc (J (x₀ - R)) (J (x₀ + R)) := by
    change x₀ - R + h * g (x₀ - R) ≤ z ∧ z ≤ x₀ + R + h * g (x₀ + R)
    constructor
    · linarith [mul_le_mul_of_nonneg_left lo.2 hh, neg_abs_le (z - x₀)]
    · linarith [mul_le_mul_of_nonneg_left hi.1 hh, le_abs_self (z - x₀)]
  obtain ⟨u, hu, huz⟩ := intermediate_value_Icc order hJ.continuousOn target
  have heq : u = w := hinj (huz.trans hw.symm)
  exact heq ▸ inside hu

/-- Backward half of Corollary 8.22 for real scalar equations. The hypotheses
are those of the AFTS backward theorem with its jump condition discharged. -/
theorem IsMaximalSolution.backward_window_real {T : TimeScale} {f : ℝ → ℝ → ℝ}
    {x : ℝ → ℝ} {t₀ x₀ : ℝ} {I : Set ℝ}
    (h : IsMaximalSolution T f t₀ x₀ I x) (hH : IsLocallyRdContinuousFn T f)
    (hB : IsLocallyBoundedFn T f) (hL : IsLocallyLipschitzFn T f)
    (hreg : IsRegressiveFn T f) (ht₀ : t₀ ∈ T) {α b M : ℝ} (hM0 : 0 ≤ M)
    (hαM : α * M < b)
    (hM : ∀ s ∈ T, t₀ - α ≤ s → s ≤ t₀ → ∀ u ∈ ball x₀ b, ‖f s u‖ ≤ M) :
    ∀ t ∈ T, t₀ - α ≤ t → t ≤ t₀ → t ∈ I ∧ ‖x t - x₀‖ ≤ M * (t₀ - t) := by
  apply h.backward_window hH hB hL hreg ht₀ hM0 hαM hM
  intro s hs hslo hslt hrs z w hz hw
  apply scalar_predecessor_mem_ball (T.mu_nonneg s) hM0 (continuous_scalar_slice hL hs)
    (hreg s (T.mem_kappa_of_isRightScattered hrs)).1 (hM s hs hslo hslt.le) _ hw
  calc
    |z - x₀| + T.μ s * M ≤ M * (t₀ - T.σ s) + T.μ s * M := by linarith [show |z - x₀| ≤ M * (t₀ - T.σ s) from hz]
    _ = M * (t₀ - s) := by unfold TimeScale.μ; ring
    _ ≤ M * α := mul_le_mul_of_nonneg_left (by linarith) hM0
    _ < b := by simpa [mul_comm] using hαM

/-- The full two-sided scalar window, including the displacement estimate. -/
theorem IsMaximalSolution.window_real {T : TimeScale} {f : ℝ → ℝ → ℝ}
    {x : ℝ → ℝ} {t₀ x₀ : ℝ} {I : Set ℝ}
    (h : IsMaximalSolution T f t₀ x₀ I x) (hH : IsLocallyRdContinuousFn T f)
    (hB : IsLocallyBoundedFn T f) (hL : IsLocallyLipschitzFn T f)
    (hreg : IsRegressiveFn T f) (ht₀ : t₀ ∈ T) {α b M : ℝ} (hM0 : 0 ≤ M)
    (hαM : α * M < b)
    (hM : ∀ s ∈ T, |s - t₀| ≤ α → ∀ u ∈ ball x₀ b, ‖f s u‖ ≤ M) :
    ∀ t ∈ T, |t - t₀| ≤ α → t ∈ I ∧ ‖x t - x₀‖ ≤ M * |t - t₀| := by
  intro t ht hwin
  rcases le_total t t₀ with hleft | hright
  · rw [abs_of_nonpos (sub_nonpos.mpr hleft), neg_sub] at hwin ⊢
    apply h.backward_window_real hH hB hL hreg ht₀ hM0 hαM _ t ht (by linarith) hleft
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

