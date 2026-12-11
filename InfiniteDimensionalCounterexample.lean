import TimeScales.Extensions.MaximalSolution
import Mathlib.Tactic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # An infinite-dimensional counterexample to the backward estimate of Corollary 8.22

Checked against AFTS 28a1f474 and mathlib v4.36.0. Time is integer-valued.
The independent state coordinate index runs through all integers. We implement the
state as a pair of convergent real sequences, with positive tail limit zero.
The final theorem constructs an AFTS maximal solution through (1,0) and proves
that its displacement at time zero is two despite a velocity bound of 3/4.
-/

noncomputable section
namespace SequenceJump
open Set Filter Metric Topology TimeScale TimeScale.Nonlinear
open scoped OnePoint

/-! ## Scalar map and inverse -/


/-- Odd polygonal map with slopes 2, 1/3, 2 on the positive half-line. -/
def phi (r : ℝ) : ℝ :=
  if r < -1 then 2*r+5/4 else if r < -1/4 then r/3-5/12 else
  if r ≤ 1/4 then 2*r else if r ≤ 1 then r/3+5/12 else 2*r-5/4

def invPhi (r : ℝ) : ℝ :=
  if r < -3/4 then (r-5/4)/2 else if r < -1/2 then 3*(r+5/12) else
  if r ≤ 1/2 then r/2 else if r ≤ 3/4 then 3*(r-5/12) else (r+5/4)/2

theorem phi_inv (r : ℝ) : phi (invPhi r) = r := by
  unfold invPhi
  split_ifs <;> unfold phi <;> split_ifs <;> linarith

theorem inv_phi (r : ℝ) : invPhi (phi r) = r := by
  unfold phi
  split_ifs <;> unfold invPhi <;> split_ifs <;> linarith

theorem phi_slopes {a b : ℝ} (h : a ≤ b) :
    (b-a)/3 ≤ phi b - phi a ∧ phi b - phi a ≤ 2*(b-a) := by
  unfold phi
  split_ifs <;> constructor <;> linarith

theorem phi_lip (a b : ℝ) : |phi a - phi b| ≤ 2*|a-b| := by
  rcases le_total a b with h|h
  · have H := phi_slopes h
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (by linarith [H.1] : phi a - phi b ≤ 0)]
    linarith [H.2]
  · have H := phi_slopes h
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by linarith [H.1] : 0 ≤ phi a - phi b)]
    exact H.2

theorem phi_cont : Continuous phi :=
  (show LipschitzWith 2 phi from lipschitzWith_iff_dist_le_mul.mpr fun a b ↦ phi_lip a b).continuous

theorem phi_mono : Monotone phi := fun a b h ↦ by linarith [(phi_slopes h).1]

theorem phi_small {r : ℝ} (h : |r| ≤ 1/4) : phi r = 2*r := by
  obtain ⟨_,_⟩ := abs_le.mp h
  unfold phi
  split_ifs <;> linarith

theorem phi_bound {r : ℝ} (h : |r| ≤ 1) : |phi r| ≤ 3/4 := by
  obtain ⟨_,_⟩ := abs_le.mp h
  unfold phi
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem inv_bound (v : ℝ) : |invPhi v| ≤ (|v|+5/4)/2 := by
  unfold invPhi
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self v, neg_abs_le v]

/-! ## The tail tending to zero -/


abbrev Conv := C(OnePoint ℕ, ℝ)

def val (f : Conv) (n : ℕ) := f (n : OnePoint ℕ)
def lim (f : Conv) := f ∞
theorem tends (f : Conv) : Tendsto (val f) atTop (𝓝 (lim f)) :=
  (OnePoint.continuous_iff_from_nat _).1 f.continuous

theorem conv_ext {f g : Conv} (h : ∀ n, val f n = val g n) : f = g := by
  ext p
  induction p using OnePoint.rec with
  | infty => exact tendsto_nhds_unique (tends f) (by rw [show val f = val g from funext h]; exact tends g)
  | coe n => exact h n

theorem conv_dist {f g : Conv} {b : ℝ} (hb : 0 ≤ b) (h : ∀ n, |val f n - val g n| ≤ b) :
    dist f g ≤ b := by
  apply (ContinuousMap.dist_le hb).2
  intro p
  induction p using OnePoint.rec with
  | infty => exact le_of_tendsto ((tends f).sub (tends g)).abs (Eventually.of_forall h)
  | coe n => exact h n

theorem coord_dist (f g : Conv) (n : ℕ) : |val f n - val g n| ≤ dist f g :=
  ContinuousMap.dist_apply_le_dist _

/-- Repair a finite prefix by exact backward substitution. -/
private theorem repair (y : ℕ → ℝ) (N : ℕ) (x : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 0))
    (h : ∀ n ≥ N, phi (x n) = x (n+1) - y (n+1)) :
    ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 0) ∧ ∀ n, phi (v n) = v (n+1) - y (n+1) := by
  induction N generalizing x with
  | zero => exact ⟨x,hx,fun n ↦ h n (Nat.zero_le n)⟩
  | succ N ih =>
    let v (n : ℕ) := if n = N then invPhi (x (N+1) - y (N+1)) else x n
    apply ih v
    · apply hx.congr'
      filter_upwards [eventually_gt_atTop N] with n hn
      simp [v,ne_of_gt hn]
    · intro n hn
      rcases eq_or_lt_of_le hn with he|hlt
      · subst n
        simp [v,phi_inv]
      · simpa [v,ne_of_gt hlt,show n+1 ≠ N by omega] using h n (by omega)

theorem right_tail (y : Conv) (hy : lim y = 0) :
    ∃ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) ∧ ∀ n, phi (x n) = x (n+1) - val y (n+1) := by
  let F (x : Conv) := OnePoint.continuousMapMkNat
    (fun n ↦ (val x (n+1) - val y (n+1))/2) ((lim x - lim y)/2)
    (((tendsto_add_atTop_iff_nat 1).2 (tends x) |>.sub ((tendsto_add_atTop_iff_nat 1).2 (tends y))).div_const 2)
  have hc : ContractingWith (1/2 : NNReal) F := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x v
    apply conv_dist (by positivity)
    intro n
    change |(val x (n+1) - val y (n+1))/2 - (val v (n+1) - val y (n+1))/2| ≤ _
    rw [show (val x (n+1) - val y (n+1))/2 - (val v (n+1) - val y (n+1))/2 =
      (val x (n+1)-val v (n+1))/2 by ring,abs_div]
    norm_num
    linarith [coord_dist x v (n+1)]
  let x := ContractingWith.fixedPoint F hc
  have he : F x = x := hc.fixedPoint_isFixedPt
  have hl : (lim x - lim y)/2 = lim x := congrArg lim he
  have hx : Tendsto (val x) atTop (𝓝 0) := by
    have : lim x = 0 := by linarith
    simpa [this] using tends x
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hx.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/4)))
  apply repair (val y) N (val x) hx
  intro n hn
  rw [phi_small (hN n hn).le]
  have H : (val x (n+1) - val y (n+1))/2 = val x n := congrArg (fun v ↦ val v n) he
  linarith

theorem right_unique {x v y : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0))
    (h : ∀ n, phi (x n) = x (n+1) - y (n+1))
    (g : ∀ n, phi (v n) = v (n+1) - y (n+1)) : x = v := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hx.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/4))).and
    (hv.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/4))))
  have mono (k : ℕ) (hk : N ≤ k) : |x k-v k| ≤ |x (k+1)-v (k+1)| := by
    have A := h k
    have B := g k
    rw [phi_small (hN k hk).1.le] at A
    rw [phi_small (hN k hk).2.le] at B
    rw [show x (k+1)-v (k+1) = 2*(x k-v k) by linarith, abs_mul]
    norm_num
    linarith [abs_nonneg (x k-v k)]
  have tail (k : ℕ) (hk : N ≤ k) : x k = v k := by
    have H : ∀ᶠ j in atTop, |x k-v k| ≤ |x j-v j| := by
      apply eventually_atTop.2 ⟨k,?_⟩
      intro j hj
      induction j,hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih => exact ih.trans (mono j (hk.trans hj))
    have := le_of_tendsto_of_tendsto tendsto_const_nhds (hx.sub hv).abs H
    exact sub_eq_zero.mp (by simpa using this)
  funext k
  have back (j : ℕ) (hj : x (j+1) = v (j+1)) : x j = v j := by
    have eq : phi (x j) = phi (v j) := by rw [h,g,hj]
    simpa [inv_phi] using congrArg invPhi eq
  exact Nat.decreasingInduction (motive := fun j _ ↦ x j = v j) (fun j _ ↦ back j) (tail _ (Nat.le_max_right k N)) (Nat.le_max_left k N)

/-! ## The convergent negative tail -/


private theorem avoid_level {a b : ℝ} (hab : a < b) (L : ℝ) :
    ∃ q ∈ Ioo a b, q - phi q ≠ L := by
  classical
  obtain ⟨q,hq,hn⟩ := (Ioo_infinite hab).exists_notMem_finset
    ({-L-5/4, (L-5/12)*3/2, -L, (L+5/12)*3/2, -L+5/4} : Finset ℝ)
  refine ⟨q,hq,fun he ↦ hn ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  unfold phi at he
  split_ifs at he <;> first | (left; linarith) | (right; left; linarith) |
    (right; right; left; linarith) | (right; right; right; left; linarith) |
    (right; right; right; right; linarith)

private theorem trap {P : ℕ → Prop} (hstep : ∀ᶠ n in atTop, P n → P (n+1))
    (hfreq : ∃ᶠ n in atTop, P n) : ∀ᶠ n in atTop, P n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hstep
  obtain ⟨k,hk,hp⟩ := frequently_atTop.1 hfreq N
  apply eventually_atTop.2 ⟨k, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hp
  | succ n hn ih => exact hN n (hk.trans hn) ih

/-- Any initial coordinate has a convergent continuation down the negative tail. -/
theorem left_tail (y : ℕ → ℝ) {L B : ℝ} (hy : Tendsto y atTop (𝓝 L))
    (hB : ∀ n, |y n| ≤ B) (c : ℝ) :
    ∃ x : ℕ → ℝ, x 0 = c ∧ (∀ n, phi (x (n+1)) = x n - y n) ∧
      ∃ l, Tendsto x atTop (𝓝 l) := by
  let x : ℕ → ℝ := Nat.rec c fun n v ↦ invPhi (v - y n)
  have step (n : ℕ) : phi (x (n+1)) = x n - y n := phi_inv _
  refine ⟨x,rfl,step,liminf x atTop,?_⟩
  let K := max |c| (B+5/4)
  have hb (n : ℕ) : |x n| ≤ K := by
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      have h := inv_bound (x n - y n)
      change |invPhi (x n - y n)| ≤ K
      linarith [abs_sub (x n) (y n), hB n, le_max_right |c| (B+5/4)]
  have up : atTop.IsBoundedUnder (· ≤ ·) x := isBoundedUnder_of ⟨K,fun n ↦ (abs_le.mp (hb n)).2⟩
  have dn : atTop.IsBoundedUnder (· ≥ ·) x := isBoundedUnder_of ⟨-K,fun n ↦ (abs_le.mp (hb n)).1⟩
  apply tendsto_of_le_liminf_of_limsup_le le_rfl _ up dn
  by_contra! h
  obtain ⟨q,hq,hne⟩ := avoid_level h L
  have lo := frequently_lt_of_liminf_lt up.isCoboundedUnder_ge hq.1
  have hi := frequently_lt_of_lt_limsup dn.isCoboundedUnder_le hq.2
  rcases lt_or_gt_of_ne hne with h | h
  · have hs : ∀ᶠ n in atTop, x n < q → x (n+1) < q := by
      filter_upwards [hy.eventually (lt_mem_nhds h)] with n hn hx
      by_contra! hh
      linarith [phi_mono hh, step n]
    exact hi ((trap hs lo).mono fun _ hlt ↦ not_lt.mpr hlt.le)
  · have hs : ∀ᶠ n in atTop, q < x n → q < x (n+1) := by
      filter_upwards [hy.eventually (gt_mem_nhds h)] with n hn hx
      by_contra! hh
      linarith [phi_mono hh, step n]
    exact lo ((trap hs hi).mono fun _ hlt ↦ not_lt.mpr hlt.le)


/-! ## Banach space and bijective jump map -/



/-- Embed the one-point compactification as the convergent sequence 1/(n+1) and its limit. -/
instance : SecondCountableTopology (OnePoint ℕ) := by
  let f := OnePoint.continuousMapMkNat (fun n : ℕ ↦ 1/(n+1:ℝ)) 0 tendsto_one_div_add_atTop_nhds_zero_nat
  have hi : Function.Injective f := by
    rintro (_ | n) (_ | m) h
    · rfl
    · exact False.elim ((ne_of_gt (by positivity : 0 < 1/((m:ℝ)+1))) h.symm)
    · exact False.elim ((ne_of_gt (by positivity : 0 < 1/((n:ℝ)+1))) h)
    · change 1/((n:ℝ)+1) = 1/((m:ℝ)+1) at h
      simp only [one_div,inv_inj,add_left_inj,Nat.cast_inj] at h
      rw [h]
  exact (f.continuous.isClosedEmbedding hi).isEmbedding.isInducing.secondCountableTopology
abbrev Pos := (ContinuousMap.evalCLM ℝ (M := ℝ) (∞ : OnePoint ℕ)).ker
/-- Split the integer coordinates at zero, with the negative tail in reverse order. -/
abbrev E := Pos × Conv
instance : CompleteSpace Pos := (ContinuousLinearMap.isClosed_ker _).completeSpace_coe

def pos (u : E) := val u.1.val
def neg (u : E) := val u.2
theorem pos_lim (u : E) : lim u.1.val = 0 := u.1.property

def mkState (p m : ℕ → ℝ) (hp : Tendsto p atTop (𝓝 0)) {l : ℝ} (hm : Tendsto m atTop (𝓝 l)) : E :=
  (⟨OnePoint.continuousMapMkNat p 0 hp,rfl⟩, OnePoint.continuousMapMkNat m l hm)

theorem state_ext {u v : E} (hp : ∀ n, pos u n = pos v n) (hm : ∀ n, neg u n = neg v n) : u = v :=
  Prod.ext (Subtype.ext (conv_ext hp)) (conv_ext hm)

theorem infinite_dimensional : ¬ FiniteDimensional ℝ E := by
  intro hfin
  let spike (k : ℕ) : E := mkState (fun n ↦ if n = k then 1 else 0) (fun _ ↦ 0)
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop k] with n hn
      simp [ne_of_gt hn])) tendsto_const_nhds
  let readPos : E →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := pos, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℝ) spike
  apply LinearIndependent.of_comp readPos
  rw [linearIndependent_iff']
  intro s g h i hi
  have he := congrFun h i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,smul_eq_mul] at he
  change ∑ j ∈ s, g j * (if i = j then 1 else 0) = 0 at he
  simpa [mul_ite,hi,Finset.sum_ite_eq] using he
def psi (r : ℝ) := (r-2)/4

/-- The autonomous field equals minus the shifted scalar map, with one exceptional coordinate. -/
def velocity (u : E) : E := mkState
    (Nat.rec (-psi (neg u 0)) (fun n _ ↦ -phi (pos u n)))
    (fun n ↦ -phi (neg u (n+1)))
    ((tendsto_add_atTop_iff_nat 1).1 (by
      have hp : Tendsto (pos u) atTop (𝓝 0) := (pos_lim u) ▸ tends u.1.val
      change Tendsto (fun n ↦ -phi (pos u n)) atTop (𝓝 0)
      have h0 : -phi 0 = 0 := by norm_num [phi]
      rw [← h0]; exact (phi_cont.continuousAt.tendsto.comp hp).neg))
    ((phi_cont.continuousAt.tendsto.comp ((tendsto_add_atTop_iff_nat 1).2 (tends u.2))).neg)

def jump (u : E) : E := u + velocity u
theorem jump_zero (u : E) : pos (jump u) 0 = pos u 0 - psi (neg u 0) := by rfl
theorem jump_succ (u : E) (n : ℕ) : pos (jump u) (n+1) = pos u (n+1) - phi (pos u n) := by rfl
theorem jump_neg (u : E) (n : ℕ) : neg (jump u) n = neg u n - phi (neg u (n+1)) := by rfl

theorem jump_bijective : Function.Bijective jump := by
  constructor
  · intro u v huv
    have P (a : E) (ha : jump a = jump u) (n : ℕ) :
        phi (pos a n) = pos a (n+1) - pos (jump u) (n+1) := by
      rw [← ha, jump_succ]; ring
    have H := right_unique ((pos_lim u) ▸ tends u.1.val) ((pos_lim v) ▸ tends v.1.val)
      (P u rfl) (P v huv.symm)
    apply state_ext (congrFun H)
    intro n
    induction n with
    | zero =>
      have eq := congrArg (fun a ↦ pos a 0) huv
      change pos (jump u) 0 = pos (jump v) 0 at eq
      rw [jump_zero,jump_zero] at eq
      unfold psi at eq
      linarith [congrFun H 0]
    | succ n ih =>
      have eq := congrArg (fun a ↦ neg a n) huv
      change neg (jump u) n = neg (jump v) n at eq
      rw [jump_neg,jump_neg] at eq
      have eq' : phi (neg u (n+1)) = phi (neg v (n+1)) := by linarith
      simpa [inv_phi] using congrArg invPhi eq'
  · intro y
    obtain ⟨p,hp,hs⟩ := right_tail y.1.val (pos_lim y)
    obtain ⟨m,h0,hm,l,hl⟩ := left_tail (neg y) (tends y.2) (fun n ↦ y.2.norm_coe_le_norm _) (4*(p 0-pos y 0)+2)
    let u := mkState p m hp hl
    refine ⟨u,state_ext ?_ ?_⟩
    · intro n
      cases n with
      | zero =>
        rw [jump_zero]; change p 0 - (m 0-2)/4 = pos y 0
        rw [h0]; ring
      | succ n =>
        rw [jump_succ]; change p (n+1) - phi (p n) = _
        have H : phi (p n) = p (n+1) - pos y (n+1) := hs n
        linarith
    · intro n
      rw [jump_neg]; change m n - phi (m (n+1)) = _
      linarith [hm n]

theorem velocity_lip : LipschitzWith 2 velocity := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro u v
  change max (dist ((velocity u).1.val) ((velocity v).1.val)) (dist (velocity u).2 (velocity v).2) ≤ 2 * dist u v
  have P (n : ℕ) : |pos u n - pos v n| ≤ dist u v :=
    (coord_dist _ _ n).trans (le_max_left _ _)
  have Q (n : ℕ) : |neg u n - neg v n| ≤ dist u v :=
    (coord_dist _ _ n).trans (le_max_right _ _)
  apply max_le
  · apply conv_dist (by positivity)
    intro n
    cases n with
    | zero =>
      change |-((neg u 0-2)/4) - -((neg v 0-2)/4)| ≤ _
      rw [show -((neg u 0-2)/4) - -((neg v 0-2)/4) = -(neg u 0-neg v 0)/4 by ring,abs_div,abs_neg]
      linarith [Q 0,abs_nonneg (neg u 0-neg v 0), show |(4:ℝ)| = 4 by norm_num]
    | succ n =>
      change |-phi (pos u n) - -phi (pos v n)| ≤ _
      rw [neg_sub_neg,abs_sub_comm]
      linarith [phi_lip (pos u n) (pos v n),P n]
  · apply conv_dist (by positivity)
    intro n
    change |-phi (neg u (n+1)) - -phi (neg v (n+1))| ≤ _
    rw [neg_sub_neg,abs_sub_comm]
    linarith [phi_lip (neg u (n+1)) (neg v (n+1)),Q (n+1)]

theorem velocity_bound (u : E) (hu : ‖u‖ ≤ 1) : ‖velocity u‖ ≤ 3/4 := by
  have P (n : ℕ) : |pos u n| ≤ 1 := (u.1.val.norm_coe_le_norm _).trans ((le_max_left _ _).trans hu)
  have Q (n : ℕ) : |neg u n| ≤ 1 := (u.2.norm_coe_le_norm _).trans ((le_max_right _ _).trans hu)
  rw [← dist_zero_right (velocity u)]
  apply max_le
  · apply conv_dist (by norm_num)
    intro n
    cases n with
    | zero =>
      change |-psi (neg u 0) - 0| ≤ _
      simp only [sub_zero,abs_neg,psi,abs_le]
      constructor <;> linarith [(abs_le.mp (Q 0)).1,(abs_le.mp (Q 0)).2]
    | succ n =>
      change |-phi (pos u n) - 0| ≤ _
      simpa using phi_bound (P n)
  · apply conv_dist (by norm_num)
    intro n
    change |-phi (neg u (n+1)) - 0| ≤ _
    simpa using phi_bound (Q (n+1))

/-! ## Failure of the backward window -/


/-- The only preimage of zero has coordinate -1 equal to two and sup norm exactly two. -/
theorem predecessor_norm {w : E} (hw : jump w = 0) : ‖w‖ = 2 := by
  have seq (n : ℕ) : phi (pos w n) = pos w (n+1) - (0 : ℝ) := by
    have h := jump_succ w n
    rw [hw] at h
    change 0 = _ at h
    linarith
  have eq := right_unique (x := pos w) (v := fun _ ↦ 0) (y := fun _ ↦ 0) ((pos_lim w) ▸ tends w.1.val) (tendsto_const_nhds (x := (0:ℝ)))
    seq (fun n ↦ by norm_num [phi])
  have P (n : ℕ) : pos w n = 0 := congrFun eq n
  have Q : neg w 0 = 2 := by
    have h := jump_zero w
    rw [hw,P] at h
    change 0 = 0 - (neg w 0 - 2)/4 at h
    linarith
  have R (n : ℕ) : |neg w n| ≤ 2 := by
    induction n with
    | zero => rw [Q]; norm_num
    | succ n ih =>
      have h := jump_neg w n
      rw [hw] at h
      change 0 = _ at h
      have h' : phi (neg w (n+1)) = neg w n := by linarith
      have h'' := inv_bound (neg w n)
      rw [← h',inv_phi,h'] at h''
      linarith
  apply le_antisymm
  · rw [← dist_zero_right w]
    apply max_le
    · apply conv_dist (by norm_num)
      intro n
      change |pos w n - 0| ≤ _
      rw [P]; norm_num
    · apply conv_dist (by norm_num)
      intro n
      change |neg w n - 0| ≤ 2
      rw [sub_zero]; exact R n
  · have h : |neg w 0| ≤ ‖w‖ := (w.2.norm_coe_le_norm _).trans (le_max_right _ _)
    rw [Q] at h
    norm_num at h ⊢
    exact h

theorem unique_predecessor : ∃! w : E, jump w = 0 := by
  obtain ⟨w,hw⟩ := jump_bijective.2 0
  exact ⟨w,hw,fun v hv ↦ jump_bijective.1 (hv.trans hw.symm)⟩

abbrev field822 : ℝ → E → E := fun _ ↦ velocity

theorem regressive : IsRegressiveFn integers field822 := by
  intro t ht
  rw [kappa_integers] at ht
  obtain ⟨n,rfl⟩ := ht
  unfold IsRegressiveFnAt
  simp only [mu_integers,one_smul]; exact jump_bijective

theorem rd : IsLocallyRdContinuousFn integers field822 :=
  isLocallyRdContinuousFn_of_continuousOn (velocity_lip.continuous.comp continuous_snd).continuousOn

theorem localLip : IsLocallyLipschitzFn integers field822 := by
  intro t ht z
  refine ⟨1,zero_lt_one,1,zero_lt_one,2,by norm_num,?_⟩
  intro s hs hst u hu v hv
  have h := velocity_lip.dist_le_mul u v
  rw [dist_eq_norm,dist_eq_norm] at h
  exact h

theorem localBound : IsLocallyBoundedFn integers field822 := by
  intro t ht z
  refine ⟨1,zero_lt_one,1,zero_lt_one,2+‖velocity z‖,?_⟩
  intro s hs hst u hu
  have h := velocity_lip.dist_le_mul u z
  have h' := dist_triangle (velocity u) (velocity z) 0
  simp only [dist_zero_right] at h'
  change dist u z < 1 at hu
  change ‖velocity u‖ ≤ _
  apply h'.trans
  apply add_le_add_left
  apply h.trans
  change 2 * dist u z ≤ 2
  linarith only [hu]

private theorem tzero : (0:ℝ) ∈ integers := by simpa using intCast_mem_integers 0
private theorem tone : (1:ℝ) ∈ integers := by simpa using intCast_mem_integers 1
private theorem sigma0 : integers.σ 0 = 1 := by simpa using sigma_integers 0
private theorem mu0 : integers.μ 0 = 1 := by simpa using mu_integers 0

theorem window_bound : ∀ s ∈ integers, |s-(1:ℝ)| ≤ 1 → ∀ u ∈ ball (0:E) 1,
    ‖field822 s u‖ ≤ 3/4 := by
  intro s hs h u hu
  exact velocity_bound u (by simpa using hu.le : ‖u‖ ≤ 1)

theorem backward_jump_fails : ¬ (∀ s ∈ integers, (1:ℝ)-1 ≤ s → s < 1 →
    integers.IsRightScattered s → ∀ z w : E,
    ‖z-0‖ ≤ (3/4)*(1-integers.σ s) → w + integers.μ s • field822 s w = z →
    w ∈ ball (0:E) 1) := by
  intro H
  obtain ⟨w,hw⟩ := jump_bijective.2 0
  have hrs : integers.IsRightScattered 0 := by simpa using isRightScattered_integers 0
  have h := H 0 tzero (by norm_num) zero_lt_one hrs 0 w (by rw [sigma0,sub_self,sub_self,mul_zero]; exact (norm_zero : ‖(0:E)‖ = 0).le)
    (by rw [mu0,one_smul]; exact hw)
  have hlt : ‖w‖ < 1 := (dist_zero_right w) ▸ (show dist w 0 < 1 from h)
  linarith [predecessor_norm hw]

/-- A maximal solution through (1,0) exists at time zero and violates the displacement estimate there. -/
theorem maximal_counterexample : ∃ I x, IsMaximalSolution integers field822 1 0 I x ∧
    (0:ℝ) ∈ I ∧ ‖x 0 - 0‖ = 2 ∧ ¬ (‖x 0 - 0‖ ≤ (3/4 : ℝ)*(1-0)) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨I,x,h⟩ := exists_isMaximalSolution localLip regressive tone (0:E)
  have hr : integers.ρ 1 = 0 := by simpa using rho_integers 1
  have hI : (0:ℝ) ∈ I := hr ▸ h.rho_mem rd localLip regressive tone h.2.1
  have hs := (h.sigma_mem rd localLip regressive tzero hI).2
  rw [sigma0,mu0,one_smul,h.2.2.2.1] at hs
  have hn := predecessor_norm (w := x 0) hs.symm
  exact ⟨I,x,h,hI,by simpa using hn,by norm_num [hn]⟩

end SequenceJump
