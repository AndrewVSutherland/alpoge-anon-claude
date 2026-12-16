module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.Box
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ}

private theorem addPos_2 (k : ℝ) (c : ℕ) :
    ∀ᶠ s : Sc in subIff_2, 0 < s.tiImpl (c + 1) ∧ k * s.tiImpl (c + 1) ≤ s.tiImpl c ∧ s.tiImpl c ≤ 1 := by
  filter_upwards [lamBound_4 k 0 c, cLeLam 1, antitoneStrictBound] with s h h1 ⟨_, _, h0, _⟩
  exact ⟨h0 _, (by simpa using h),
    pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ h1)⟩
private theorem primesGtLam {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ) : ∀ᶠ s : Sc in subIff_2,
    ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) →
    EvalGtNcardCondition (s.tiImpl c) fun p : submoduleInProof_12 C₀ s.J => s.lam ^ b * f p.1 ≤ s.tiImpl c ^ 2 := by
  filter_upwards [powBoundInProof_30 h₀, lamBound 2 (b + 3 * c), cBound 1, cLeLam 1, antitoneStrictBound]
    with s hn hJImpl hJ1 hl1Impl ⟨_, _, h0, _⟩ f hf hT
  have := h0 c
  have hx : s.tiImpl c * s.tiImpl c ^ 2 * s.lam ^ (b + 3 * c) = s.lam ^ b := by
    rw [Sc.tiImpl, inv_pow]; field_simp; ring
  refine EvalGtNcardCondition.ofFiniteSubmodule (fun P => s.lam ^ b * f P) (fun P => mul_nonneg (by positivity) (hf P))
    (B := s.lam ^ b * s.J ^ 6) (by positivity) (fun T => ?_) ?_
  · simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hT T) (by positivity)
  have := mul_le_mul_of_nonneg_left (hJImpl.trans (le_self_pow₀ hJ1 (by norm_num : 3 ≠ 0)))
    (by positivity : 0 ≤ s.tiImpl c * s.tiImpl c ^ 2 * s.J ^ 6)
  have := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ s.tiImpl c * s.tiImpl c ^ 2)
  rw [← hx]
  linarith
private theorem coeffLeCard {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {a b c x : X} {e f : ℝ}
    (h : dist a (b ⊞₂ x) ≤ e) (h' : dist b c ≤ f) : dist a (c ⊞₂ x) ≤ e + f := by
  linarith [dist_triangle a (b ⊞₂ x) (c ⊞₂ x), distBound b x c x, dist_self x]
variable (hA : NumberFieldAlgebraMapCondition d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
private theorem powLeIsRat (c : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ x : PartitionPath MixedAlphabetIndex, x.IsFinitelySupportedFiltration →
    radius (A.F x) ^ 2 ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ 1) ∧ dist w (A.F x) ≤ s.tiImpl c := by
  filter_upwards [distBound_23 (c + 1), evalEqDep 400, aevalIdentity_9 1 2, aevalIdentity_9 (2 * C) 1, addPos_2 2 c,
    cLeLam 1] with s hSupIdentity ht hl2Impl hContDiffAtIdentity ⟨hδ, h2, h1⟩ hl1Impl x hx hn
  have hC := hA.nonneg
  have hn0Impl := valueNonneg (A.F x)
  have hn' : radius (A.F x) ≤ s.t := by nlinarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = s.t ^ 2 - 1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have hsq : √s.t ≤ s.t / 20 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have cl := hSupIdentity (A.F x) a (lawGaussianReal hx)
    (by linarith [le_self_pow₀ (n := c + 1) hl1Impl (by omega)])
    (calc 10 * √s.t * radius (A.F x) ≤ 10 * (s.t / 20) * s.t := by gcongr
      _ ≤ a := by nlinarith)
  obtain ⟨fin, hD⟩ := hA.filterLocal x _ 0 hδ a hx
  have hr := L2Filtration.distLeMul (θ := 0) hδ (A.F x)
  rw [subEqOne A, Real.sqrt_one, mul_one] at hr
  set y := (A.F x).discretize _ 0 hδ
  have l := (L2Filtration.lipschitzWithGtLam a).dist_le_mul y (A.F x)
  rw [NNReal.coe_one, one_mul] at l
  have hm := distBound_2 (subEqOne A) (y.truncate a) (A.toGaussianGeometry.normIdentity hx).1
  have hy : dist (y.truncate a) (A.F x) ≤ 2 * s.tiImpl (c + 1) := by
    linarith [dist_triangle (y.truncate a) ((A.F x).truncate a) (A.F x), dist_comm (A.F x) y,
      dist_comm (A.F x) ((A.F x).truncate a)]
  refine ⟨_, (IsRat.isMaximalIffAlgebraMap hA fin (stepCondition_2 a _)).mono (by linarith [hm.2])
    (hD.trans (by nlinarith)), hm.1.trans (by linarith)⟩
theorem isRatBound_2 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ {Γ : Type} (Z : MixedSampleSpace → Γ), Loc Z →
    H Z ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (entropyFiltration A.toGaussianGeometry Z) ≤ s.tiImpl c := by
  exact ⟨1, (powLeIsRat hA c).mono fun s hs _ Z hZImpl hH =>
    hs _ (setoidKer hZImpl) ((radius_sq_entropyFiltration_eq_entropy (W := A.toGaussianGeometry) hZImpl).trans_le hH)⟩
theorem subIffLeIsRat (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ I : Finset MixedAlphabetIndex, H (submoduleSize I) ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (negCoordinateFiltration A.toGaussianGeometry I) ≤ s.tiImpl c := by
  exact ⟨1, (powLeIsRat hA c).mono fun s hs I hI =>
    hs _ (submoduleCondition I) ((powEqSubmoduleSize (W := A.toGaussianGeometry) I).2.trans_le hI)⟩
include h₀
private theorem distBound_84 (c : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ (y z : A.M.F) (R R' B B' : ℝ),
    IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.tiImpl (c + 1) ∧ dist z' z ≤ 2 * s.tiImpl (c + 1) ∧ A.IsFiniteStepGenerated (y' ⊞₂ z') ∧
      StepCondition (y' ⊞₂ z') (R + R' + 4 * s.tiImpl (c + 1)) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      EvalGtNcardCondition (s.tiImpl (c + 1)) fun p : submoduleInProof_12 C₀ s.J =>
        dist (A.reduceFiltration p.1 (y' ⊞₂ z')) (A.reduceFiltration p.1 y' ⊞₂ A.reduceFiltration p.1 z') ≤ s.tiImpl (c + 1) ∧
        dist y' z' ≤ dist (A.reduceFiltration p.1 y') (A.reduceFiltration p.1 z') + s.tiImpl (c + 1) := by
  filter_upwards [primesGtLam h₀ (c + 1) (c + 1), cLeLam (18 * C + 24), lamBound 1 (3 * c + 2),
    cBound 2, addPos_2 1 c] with s hM hl hJImpl hJ2 ⟨hδ, h1, h1Impl⟩ y z R R' B B' hy hz hR hR' hB hB'
  have hC := hA.nonneg
  have hl1Impl : 1 ≤ s.lam := by linarith
  have hL : 1 ≤ s.lam ^ c := one_le_pow₀ hl1Impl
  have hX : (0 : ℝ) ≤ s.lam ^ (3 * c + 1) := by positivity
  obtain ⟨y', z', f, valueEqZero_14, totalDegreeEqElim, fin, mulMemLinearMap, hD, pairIdentity, fs, hf⟩ :=
    distBound_31 hA hy hz hδ (S := 3 * s.lam ^ c) (by linarith) (by linarith)
  have hH : C * (3 * s.lam ^ c) * (2 * (3 * s.lam ^ c) / s.tiImpl (c + 1)) ≤ s.lam ^ (3 * c + 2) := by
    rw [Sc.tiImpl, inv_pow, div_inv_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hl hX, show C * (3 * s.lam ^ c) *
      (2 * (3 * s.lam ^ c) * s.lam ^ (c + 1)) = 18 * C * s.lam ^ (3 * c + 1) by ring,
      show s.lam ^ (3 * c + 2) = s.lam * s.lam ^ (3 * c + 1) by ring]
  have idealCondition : s.J ≤ s.J ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  refine ⟨y', z', valueEqZero_14, totalDegreeEqElim, fin, mulMemLinearMap, hD.trans (by linarith), (hM f pairIdentity fun T => (fs T).trans
    (by nlinarith [pow_le_pow_left₀ (by norm_num) hJ2 3])).mono le_rfl fun p hp => ?_⟩
  obtain ⟨e1, e2⟩ := hf p.1
  have h9Impl := (mul_le_mul_of_nonneg_right (show 8 * (3 * s.lam ^ c) ≤ s.lam ^ (c + 1) by
    rw [pow_succ]; nlinarith) (pairIdentity p.1)).trans hp
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg hδ.le two_ne_zero).1 (e1.trans h9Impl),
    by nlinarith [dist_nonneg (x := y') (y := z'), dist_nonneg (x := A.reduceFiltration p.1 y') (y := A.reduceFiltration
      p.1 z')]⟩
theorem isRatBound (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (y z : A.M.F) (R R' B B' : ℝ),
    IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 →
    ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w (y ⊞₂ z) ≤ s.tiImpl c ∧
      EvalGtNcardCondition (s.tiImpl c) fun p : submoduleInProof_12 C₀ s.J => dist (A.reduceFiltration p.1 w) (A.reduceFiltration p.1 y ⊞₂ A.reduceFiltration p.1 z)
        ≤ s.tiImpl c := by
  refine ⟨3 * c + 2, ?_⟩
  filter_upwards [distBound_84 hA h₀ c, addPos_2 9 c] with s hs ⟨hδ, h9Impl, h1⟩ y z R R' B B' hy hz hR hR'
    hB hB'
  obtain ⟨y', z', valueEqZero_14, totalDegreeEqElim, fin, mulMemLinearMap, hD, hM⟩ := hs y z R R' B B' hy hz hR hR' hB hB'
  have m : |(y' ⊞₂ z').firstMoment| ≤ 4 * s.tiImpl (c + 1) := by
    rw [L2Filtration.addIdentity]
    linarith [abs_add_le y'.firstMoment z'.firstMoment, (distBound_2 (subEqOne A) y' hy.mean).2,
      (distBound_2 (subEqOne A) z' hz.mean).2]
  have sh : dist (y' ⊞₂ z').shiftByNegFirstMoment (y' ⊞₂ z') ≤ 4 * s.tiImpl (c + 1) :=
    ((L2Filtration.distIdentity_14 (subEqOne A) _ _).trans (abs_neg _)).le.trans m
  refine ⟨_, (IsRat.isMaximalIffAlgebraMap hA fin mulMemLinearMap).mono (by linarith) hD, ?_, hM.mono (by linarith) fun p hp => ?_⟩
  · linarith [dist_triangle (y' ⊞₂ z').shiftByNegFirstMoment (y' ⊞₂ z') (y ⊞₂ z), distBound y' z' y z]
  · refine (dist_triangle4 _ (A.reduceFiltration p.1 (y' ⊞₂ z')) (A.reduceFiltration p.1 y' ⊞₂ A.reduceFiltration p.1 z') _).trans ?_
    linarith [hp.1, (distBound_3 p.1 _ _).trans sh, (distBound _ _ _ _).trans
      (add_le_add ((distBound_3 p.1 _ _).trans valueEqZero_14) ((distBound_3 p.1 _ _).trans totalDegreeEqElim))]
private theorem bLeIsRat_4 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧
      dist w (succBoxMem u N) ≤ N * s.tiImpl (2 * c + 1) ∧
      EvalGtNcardCondition (N * s.tiImpl (2 * c + 1)) fun p : submoduleInProof_12 C₀ s.J =>
        dist (A.reduceFiltration p.1 w) (succBoxMem (fun i => A.reduceFiltration p.1 (u i)) N) ≤ N * s.tiImpl (2 * c + 1) := by
  obtain ⟨C', hC'⟩ := isRatBound hA h₀ (2 * c + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', cLeLam 2, lamBound 4 c, lamBound 2 (c + C'), cBound 1] with s hs hl extInProof_18 hJ2 hJ1
    u N R B hu hN hR hB
  have hL : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have idealCondition : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
  induction N with
  | zero =>
    refine ⟨0, (by simpa using IsRat.aevalIff hA), (by simp [succBoxMem]),
      EvalGtNcardCondition.filterCondition (by simp) fun p => ?_⟩
    simp only [succBoxMem, Nat.cast_zero, zero_mul]
    exact ((resIdentity_2 p.1 0).2.trans (dist_self _)).le
  | succ n ih =>
    have hn' : (n : ℝ) + 1 ≤ s.lam ^ c := by exact_mod_cast hN
    obtain ⟨w, hw, mulIdentity_9, toSubmoduleInProof_3⟩ := ih (fun i hi => hu i (by omega)) (by linarith)
    have hu' := hu n (by omega)
    have hR0Impl : 0 ≤ R := hu'.range.sizeLePow (subEqOne A)
    have hB0 : 0 ≤ B := (d.valueNonneg_4 hu'.fin).trans hu'.ht
    obtain ⟨w', hw', hHwHu_2, hHwHu⟩ := hs w (u n) _ R _ B hw hu'
      (by rw [pow_succ, two_mul, pow_add, mul_assoc]; gcongr <;>
        linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ s.lam ^ c)])
      (hR.trans (pow_le_pow_right₀ (by linarith) (by omega)))
      (calc (n : ℝ) * (B + s.lam ^ C')
            ≤ s.lam ^ c * (2 * s.J ^ 2 + s.lam ^ C') := by gcongr; linarith
        _ ≤ s.J ^ 3 := by
          linarith [pow_add s.lam c C', mul_le_mul_of_nonneg_right extInProof_18 (sq_nonneg s.J)])
      (by linarith [mul_le_mul_of_nonneg_right (show 2 ≤ s.J by linarith) (sq_nonneg s.J)])
    refine ⟨w', hw'.mono (by push_cast; linarith) (by push_cast; linarith), ?_,
      (hHwHu.depGt toSubmoduleInProof_3).mono (by push_cast; linarith) fun p hp => ?_⟩ <;>
      simp only [succBoxMem] <;> push_cast
    · linarith [coeffLeCard hHwHu_2 mulIdentity_9]
    · linarith [coeffLeCard hp.1 hp.2]
theorem bLeIsRat_3 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (spanToList u N) ≤ s.tiImpl c ∧
      EvalGtNcardCondition (s.tiImpl c) fun p : submoduleInProof_12 C₀ s.J => dist (A.reduceFiltration p.1 w) (spanToList (fun i => A.reduceFiltration p.1 (u i)) N) ≤
        s.tiImpl c := by
  obtain ⟨C', hC'⟩ := bLeIsRat_4 hA h₀ c
  refine ⟨C', ?_⟩
  filter_upwards [hC', lamBound_4 1 c c, antitoneStrictBound] with s hs hti ⟨_, _, hpos, anti⟩ u N R B hN hu hNl
    hR hB
  obtain ⟨w, hw, mulIdentity_9, toSubmoduleInProof_3⟩ := hs u N R B hu hNl hR hB
  have e : ((N : ℝ≥0)⁻¹ : ℝ≥0) * (N : ℝ) = 1 := by
    push_cast; exact inv_mul_cancel₀ (Nat.cast_pos.2 hN).ne'
  have sc : ∀ x : ℝ, x ≤ N * s.tiImpl (2 * c + 1) → ((N : ℝ≥0)⁻¹ : ℝ≥0) * x ≤ s.tiImpl c := fun x hx =>
    (mul_le_mul_of_nonneg_left hx (by positivity)).trans
      (by rw [← mul_assoc, e, one_mul]; exact anti (by omega))
  refine ⟨_, (hw.smul hA (N : ℝ≥0)⁻¹).mono (by rw [← mul_assoc, e, one_mul])
    (by rw [← mul_assoc, e, one_mul]), (RadialMetricAction.distIdentity _ _ _).trans_le (sc _ mulIdentity_9),
    toSubmoduleInProof_3.mono (by rw [two_mul]; nlinarith [hpos (c + c + 1)]) fun p hp => ?_⟩
  rw [ArithmeticGaussianGeometry.resIdentity]
  exact (RadialMetricAction.distIdentity _ _ _).trans_le (sc _ hp)
theorem bLeDist (c : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ (y z : A.M.F) (R B : ℝ), IsRat d y R B →
    IsRat d z R B →
    R ≤ s.lam ^ c → B ≤ s.J ^ 3 →
    EvalGtNcardCondition (s.tiImpl c) fun p : submoduleInProof_12 C₀ s.J => dist y z ≤ dist (A.reduceFiltration p.1 y) (A.reduceFiltration p.1 z) + s.tiImpl c := by
  filter_upwards [distBound_84 hA h₀ c, addPos_2 9 c] with s hs ⟨hδ, h9Impl, _⟩ y z R B hy hz hR hB
  obtain ⟨y', z', valueEqZero_14, totalDegreeEqElim, -, -, -, hM⟩ := hs y z R R B B hy hz hR hR hB hB
  refine hM.mono (by linarith) fun p hp => ?_
  linarith [hp.2, dist_triangle4 y y' z' z, dist_comm y y', dist_comm z z', distBound_3 p.1 y' y,
    distBound_3 p.1 z z', dist_triangle4 (A.reduceFiltration p.1 y') (A.reduceFiltration p.1 y) (A.reduceFiltration p.1 z) (A.reduceFiltration p.1 z')]
theorem sumLeData (c : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k), (E.sumR : ℝ) ≤ s.lam ^ c →
    Real.log (2 * E.H * E.sumR) ≤ s.lam ^ c → ∑ v, d.D (E.z v) ≤ s.J ^ 4 →
    EvalGtNcardCondition (s.tiImpl c) fun p : submoduleInProof_12 C₀ s.J => ∀ E' : BinaryForms.Data (A.res p.1).M k, E.ResCondition p.1 E' →
      ∀ x : ℤ × ℤ, E'.subalgebraMvPolynomial (x.1, x.2) →
      dist (A.reduceFiltration p.1 (E.ringHomBound (atTopElim x))) (E'.ringHomBound (x.1, x.2)) ≤ s.tiImpl c := by
  filter_upwards [primesGtLam h₀ (c + 1) c, cLeLam 4, lamBound 4 c, lamBound (4 * C) (4 * c), cBound 2,
    antitoneStrictBound] with s hM hl hJImpl hJC hJ2 ⟨_, _, hti, _⟩ k E hR differentiableOnEqExp hD
  obtain ⟨evalInProof_2, e0, mvPolynomialSubring, erImpl⟩ := hA.goodReduction E
  have hC := hA.nonneg
  refine (hM evalInProof_2 e0 fun T => (mvPolynomialSubring T).trans ?_).mono le_rfl fun p hp E' hEImpl x hx =>
    (pow_le_pow_iff_left₀ dist_nonneg (hti c).le two_ne_zero).1
      (((erImpl p.1 E' hEImpl).2 x hx).trans (le_trans ?_ hp))
  · have h1 : C * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) ≤ C * (s.lam ^ c) ^ 2 * s.lam ^ c :=
      (mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)).trans (by gcongr)
    have := mul_le_mul_of_nonneg_left (add_le_add hD h1) (by positivity : 0 ≤ 2 * (E.sumR : ℝ))
    have := mul_le_mul_of_nonneg_right (show 2 * (E.sumR : ℝ) ≤ 2 * s.lam ^ c by linarith)
      (by positivity : 0 ≤ s.J ^ 4 + C * (s.lam ^ c) ^ 2 * s.lam ^ c)
    have := mul_le_mul_of_nonneg_right hJImpl (by positivity : 0 ≤ s.J ^ 4)
    have := mul_le_mul_of_nonneg_left hJ2 (by positivity : 0 ≤ s.J ^ 5)
    have := le_self_pow₀ (n := 5) (by linarith : 1 ≤ s.J) (by norm_num)
    linarith [show C * (s.lam ^ c) ^ 2 * s.lam ^ c * s.lam ^ c = C * s.lam ^ (4 * c) by ring,
      show s.J ^ 6 = s.J ^ 5 * s.J by ring]
  · refine mul_le_mul_of_nonneg_right ?_ (e0 _)
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ s.lam ^ c)]
end ArithmeticProofFramework.ResidueGeometry
