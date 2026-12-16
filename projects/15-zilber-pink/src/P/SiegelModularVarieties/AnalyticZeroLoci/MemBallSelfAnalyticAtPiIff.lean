import P.SiegelModularVarieties.AnalyticZeroLoci.AnalyticAtNormMulLeOfLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.arithmeticInProof_3
open Matrix MvPolynomial Filter Topology Metric
variable {s N i : ℕ} {A : CsImpl s → Fin s → CsImpl s} {p : CsImpl s} {f g : CsImpl s → ℂ}

variable {K r : ℝ} {b c c' : ℕ} {z : CsImpl s → CsImpl N}
variable (A p K) in
def J (i c : ℕ) (f : CsImpl s → ℂ) : Prop := AnalyticAt ℂ f p ∧ FrameValuationCondition A i f p (K ^ c)
theorem J.low (h : J A p K (i + 1) c f) : J A p K i c f := ⟨h.1, fun l e => h.2 l (e.trans i.le_succ)⟩
theorem J.polynomialIdentity_2 (hf : AnalyticAt ℂ f p) (h0 : ‖f p‖ ≤ K ^ c) (h : ∀ a, ∃ g, mulIdentity_9 A [a] f =ᶠ[𝓝 p] g ∧ J A p K i c g) :
    J A p K (i + 1) c f := ⟨hf, addIffMulIdentity.2 ⟨h0, fun a => (h a).elim fun _ e => idealIdentitySelfOfNhds e.1 e.2.2⟩⟩
theorem J.const {a : ℂ} (h : ‖a‖ ≤ 1) : J A p K i 0 fun _ => a := by
  induction i generalizing a with
  | zero => exact ⟨analyticAt_const, normIff_10.2 (h.trans_eq (pow_zero K).symm)⟩
  | succ i ih => exact .polynomialIdentity_2 analyticAt_const (h.trans_eq (pow_zero K).symm) fun _ =>
      ⟨fun _ => 0, .of_forall fun _ => by simp [mulIdentity_9], ih (by simp)⟩
theorem J.aevalEqPolynomial (hA : AnalyticAt ℂ A p) (h : J A p K (i + 1) c f) (a : Fin s) : J A p K i c (mulIdentity_9 A [a] f) :=
  ⟨analyticAtGtPolynomial hA h.1 _, (addIffMulIdentity.1 h.2).2 a⟩
def ofRealEqOne : ℕ → ℕ → ℕ
  | 0, b => b
  | i + 1, b => i + (0 + (i + (b + (i + (ofRealEqOne i b + ofRealEqOne i b)))))
def coeffEqConstantCoeff (N : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | i + 1, b => N + (i + (coeffEqConstantCoeff N i (2 * b + 2) + b))
def contDiffAtEqFderiv (N i c : ℕ) : ℕ := N.factorial + N * (i + c)
def coeffIdentity_3 (N b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => i + (contDiffAtEqFderiv N i (coeffEqConstantCoeff N i (2 * b + 2 + coeffIdentity_3 N b i) + b) + ofRealEqOne i (contDiffAtEqFderiv N i (coeffEqConstantCoeff N i (2 * b + 2 + coeffIdentity_3 N b i)) + b))
section
variable (hK : 2 ≤ K)
include hK
theorem finrankEqSubmodule (h : c ≤ c') : K ^ c ≤ K ^ c' := pow_le_pow_right₀ (one_le_two.trans hK) h
theorem J.mono (h : J A p K i c f) (l : c ≤ c') : J A p K i c' f := ⟨h.1, fun a e => (h.2 a e).trans (finrankEqSubmodule hK l)⟩
theorem rangeBound_2 {F : CsImpl N → ℂ} {v₀ : CsImpl N} (tendstoGtAtTop : 0 < r) (h1 : 1 ≤ r * K ^ b) (hF : AnalyticOnNhd ℂ F (ball v₀ r))
    (h2 : ∀ v ∈ ball v₀ r, ‖F v‖ ≤ K ^ b) (l : 2 * b + 2 ≤ c) (j : Fin N) : 1 ≤ r / 2 * K ^ c ∧
    AnalyticOnNhd ℂ (mulIdentity_9 (hasFDerivAtIdentity N) [j] F) (ball v₀ (r / 2)) ∧ ∀ v ∈ ball v₀ (r / 2), ‖mulIdentity_9 (hasFDerivAtIdentity N) [j] F v‖ ≤ K ^ c := by
  have a : 4 * K ^ b ≤ r * K ^ c := by
    have := finrankEqSubmodule hK l
    rw [pow_add, two_mul, pow_add] at this
    have k : 0 < K ^ b := by positivity
    generalize K ^ b = y, K ^ c = w at *
    nlinarith [mul_le_mul_of_nonneg_left this tendstoGtAtTop.le, mul_le_mul h1 (show 4 ≤ K ^ 2 by nlinarith) (by norm_num) (by positivity)]
  refine ⟨by linarith [finrankEqSubmodule hK b.zero_le, pow_zero K], fun v m => analyticAtGtPolynomial analyticAt_const
    (hF v (ball_subset_ball (half_le_self tendstoGtAtTop.le) m)) _, fun v m => ?_⟩
  have t := ball_half_subset v m
  have := Complex.norm_fderiv_le_div_of_mapsTo_ball (hF.mono t).differentiableOn (R₂ := K ^ b + K ^ b) (fun u e =>
    mem_closedBall_iff_norm.2 (norm_sub_le_of_le (h2 u (t e)) (h2 v (t (mem_ball_self (half_pos tendstoGtAtTop)))))) (half_pos tendstoGtAtTop)
  exact ((fderiv ℂ F v).unit_le_opNorm (Pi.single j 1) (by simp [Pi.norm_single])).trans
    (this.trans ((div_le_iff₀ (half_pos tendstoGtAtTop)).2 (by linarith)))
variable (hA : AnalyticAt ℂ A p)
include hA
theorem J.mul (h : J A p K i c f) (h' : J A p K i c' g) : J A p K i (i + (c + c')) fun w => f w * g w :=
  ⟨h.1.fun_mul h'.1, fun l e => (powGt_26 hA h.1 h'.1 h.2 h'.2 l e).trans (by
    rw [pow_add, pow_add]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two hK i) (by positivity))⟩
theorem J.natDegreeNeEval {ι : Type} (T : Finset ι) {a : ι → ℂ} {f : ι → CsImpl s → ℂ} (h : ∀ j, ‖a j‖ ≤ 1) (hf : ∀ j ∈ T, J A p K i c (f j)) :
    J A p K i (T.card + c) fun w => ∑ j ∈ T, a j * f j w := by
  refine ⟨T.analyticAt_fun_sum fun j m => analyticAt_const.fun_mul (hf j m).1, fun l e => ?_⟩
  rw [(arithmeticInProof_3.natDegreeNeEval T a hA (fun j m => (hf j m).1) l).self_of_nhds, pow_add]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j m => norm_mul_le_of_le (h j) ((hf j m).2 l e)).trans ?_)
  rw [nsmul_eq_mul, one_mul]
  exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hK _))
    (by positivity)
theorem J.inlMemInr {ι : Type} (T : Finset ι) {f : ι → CsImpl s → ℂ} (hf : ∀ j, J A p K i c (f j)) :
    J A p K i (T.card * (i + c)) fun w => ∏ j ∈ T, f j w := by
  induction T using Finset.cons_induction with
  | empty => exact (J.const norm_one.le).mono hK (Nat.zero_le _)
  | cons a T n ih =>
    simp only [Finset.prod_cons, Finset.card_cons]
    exact ((hf a).mul hK hA ih).mono hK (le_of_eq (by ring))
theorem J.det {M : CsImpl s → Matrix (Fin N) (Fin N) ℂ} (h : ∀ j k, J A p K i c fun w => M w j k) :
    J A p K i (contDiffAtEqFderiv N i c) fun w => (M w).det := by
  simp only [det_apply']
  exact (J.natDegreeNeEval hK hA Finset.univ (fun σ : Equiv.Perm (Fin N) => by rcases Int.units_eq_one_or σ.sign with e | e <;> simp [e])
    fun σ _ => J.inlMemInr hK hA Finset.univ fun k => h (σ k) k).mono hK (by simp [contDiffAtEqFderiv, Fintype.card_perm])
theorem J.fderivIdentity (h : J A p K i b f) (h1 : 1 ≤ ‖f p‖ * K ^ b) : J A p K i (ofRealEqOne i b) fun w => (f w)⁻¹ := by
  have n : f p ≠ 0 := fun e => by norm_num [e] at h1
  have k : ‖(f p)⁻¹‖ ≤ K ^ b := (norm_inv _).trans_le ((inv_le_iff_one_le_mul₀' (norm_pos_iff.2 n)).2 h1)
  induction i with
  | zero => exact ⟨h.1.fun_inv n, normIff_10.2 k⟩
  | succ i ih =>
    refine .polynomialIdentity_2 (h.1.fun_inv n) (k.trans (finrankEqSubmodule hK (by simp only [ofRealEqOne]; omega))) fun a => ⟨_, ?_, (J.const (a := -1) (by simp)).mul hK hA
      ((h.aevalEqPolynomial hA a).mul hK hA ((ih h.low).mul hK hA (ih h.low)))⟩
    filter_upwards [mvPolynomialInProof_20 h.1, h.1.continuousAt.eventually_ne n] with x d e
    refine (DFunLike.congr_fun ((hasDerivAt_inv e).comp_hasFDerivAt x d.hasFDerivAt).fderiv (A x a)).trans ?_
    show -(f x ^ 2)⁻¹ * fderiv ℂ f x (A x a) = -1 * (fderiv ℂ f x (A x a) * ((f x)⁻¹ * (f x)⁻¹))
    ring
variable (hz : AnalyticAt ℂ z p)
include hz
theorem valuationEqOne_3 {F : CsImpl N → ℂ} (tendstoGtAtTop : 0 < r) (h1 : 1 ≤ r * K ^ b) (hF : AnalyticOnNhd ℂ F (ball (z p) r))
    (h2 : ∀ v ∈ ball (z p) r, ‖F v‖ ≤ K ^ b) (h : ∀ j, J A p K i b fun w => z w j - z p j) :
    J A p K i (coeffEqConstantCoeff N i b) fun w => F (z w) := by
  induction i generalizing F r b with
  | zero => exact ⟨(hF _ (mem_ball_self tendstoGtAtTop)).comp hz, normIff_10.2 (h2 _ (mem_ball_self tendstoGtAtTop))⟩
  | succ i ih =>
    refine .polynomialIdentity_2 ((hF _ (mem_ball_self tendstoGtAtTop)).comp hz) ((h2 _ (mem_ball_self tendstoGtAtTop)).trans (finrankEqSubmodule hK (by simp only [coeffEqConstantCoeff]; omega)))
      fun a => ⟨_, differentialEqAevalAeval hz (hF _ (mem_ball_self tendstoGtAtTop)) (z p) a, ?_⟩
    have := J.natDegreeNeEval hK hA Finset.univ (fun _ => norm_one.le) fun j _ => let ⟨u, v, w⟩ := rangeBound_2 hK tendstoGtAtTop h1 hF h2 le_rfl j
      (ih (half_pos tendstoGtAtTop) u v w fun j => (h j).low.mono hK (by omega)).mul hK hA ((h j).aevalEqPolynomial hA a)
    simp only [one_mul, Finset.card_fin] at this
    exact this
theorem subInProof_7 {U : CsImpl N → CsImpl N} (tendstoGtAtTop : 0 < r) (h1 : 1 ≤ r * K ^ b) (hU : AnalyticOnNhd ℂ U (ball (z p) r))
    (h2 : ∀ v ∈ ball (z p) r, ‖U v‖ ≤ K ^ b) (h3 : r ≤ ‖(fderiv ℂ U (z p)).det‖) (h : ∀ j, J A p K i b fun w => U (z w) j) :
    ∀ j, J A p K i (coeffIdentity_3 N b i) fun w => z w j - z p j := by
  have a0 : ∀ j, AnalyticAt ℂ (fun w => z w j - z p j) p := fun j => (analyticAt_pi_iff.1 hz j).sub analyticAt_const
  have u0 := hU _ (mem_ball_self tendstoGtAtTop)
  obtain ⟨M, hM⟩ : ∃ M : CsImpl s → Matrix (Fin N) (Fin N) ℂ, ∀ w j k, M w j k = mulIdentity_9 (hasFDerivAtIdentity N) [k] (fun v => U v j) (z w) :=
    ⟨fun w => of _, fun _ _ _ => rfl⟩
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', show LinearMap.toMatrix' _ = M p from Matrix.ext fun j k => by
    rw [hM, LinearMap.toMatrix'_apply]
    exact (DFunLike.congr_fun (fderiv_apply u0.differentiableAt j) _).symm] at h3
  induction i with
  | zero => exact fun j => ⟨a0 j, normIff_10.2 (by simp [coeffIdentity_3])⟩
  | succ i ih =>
    have m : ∀ j k, J A p K i (coeffEqConstantCoeff N i (2 * b + 2 + coeffIdentity_3 N b i)) fun w => M w j k := fun j k => by
      obtain ⟨u, v, w⟩ := rangeBound_2 hK tendstoGtAtTop h1 (fun v m => analyticAt_pi_iff.1 (hU v m) j) (fun v m => (norm_le_pi_norm _ j).trans (h2 v m))
        (Nat.le_add_right _ (coeffIdentity_3 N b i)) k
      simp only [hM]
      exact valuationEqOne_3 hK hA hz (half_pos tendstoGtAtTop) u v w fun j => (ih (fun j => (h j).low) j).mono hK (Nat.le_add_left _ _)
    have d := J.det hK hA m
    refine fun j => .polynomialIdentity_2 (a0 j) (by simp; positivity) fun a => ⟨_, ?_, (J.det hK hA (M := fun w => (M w).updateCol j fun j =>
      mulIdentity_9 A [a] (fun w => U (z w) j) w) fun k l => ?_).mul hK hA ((d.mono hK (Nat.le_add_right _ b)).fderivIdentity hK hA (h1.trans
        (mul_le_mul h3 (finrankEqSubmodule hK (Nat.le_add_left _ _)) (by positivity) (norm_nonneg _))))⟩
    · filter_upwards [eventually_all.2 fun j => differentialEqAevalAeval (A := A) hz (analyticAt_pi_iff.1 u0 j) (z p) a,
        d.1.continuousAt.eventually_ne (norm_pos_iff.1 (tendstoGtAtTop.trans_le h3))] with x e n
      rw [eq_mul_inv_iff_mul_eq₀ n, ← cramer_apply, show (fun j => mulIdentity_9 A [a] (fun w => U (z w) j) x) =
        M x *ᵥ fun j => mulIdentity_9 A [a] (fun w => z w j - z p j) x from funext fun j => (e j).trans (by simp only [← hM]; rfl),
        cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mul_comm]
      rfl
    · simp only [updateCol_apply]
      split_ifs
      exacts [((h k).aevalEqPolynomial hA a).mono hK (Nat.le_add_left _ _), (m k l).mono hK (Nat.le_add_right _ _)]
end

theorem coeffIdentityPowOne : AnalyticAtAnalyticOnNhdCondition := fun i N => ⟨coeffEqConstantCoeff N i 1 + coeffIdentity_3 N 1 i, fun s A p z r B x hA hz tendstoGtAtTop r1 B1Impl x1 => by
  have e : r * (2 * B * x / r) ^ 1 = 2 * B * x := by rw [pow_one, mul_div_cancel₀ _ tendstoGtAtTop.ne']
  have l : 2 * B * x ≤ (2 * B * x / r) ^ 1 := (le_div_self (by positivity) tendstoGtAtTop r1).trans_eq (pow_one _).symm
  have hK : 2 ≤ 2 * B * x / r := le_trans (by nlinarith) (l.trans_eq (pow_one _))
  have a1 := e.ge.trans' (show 1 ≤ _ by nlinarith)
  have a2 := l.trans' (show B ≤ _ by nlinarith)
  have a3 := l.trans' (show x ≤ _ by nlinarith)
  exact ⟨fun F a b c => ((valuationEqOne_3 hK hA hz tendstoGtAtTop a1 a (fun v m => (b v m).trans a2) fun j => ⟨(analyticAt_pi_iff.1 hz j).sub
    analyticAt_const, fun l e => (c j l e).trans a3⟩).mono hK (Nat.le_add_right _ _)).2, fun U a b c d j =>
      ((subInProof_7 hK hA hz tendstoGtAtTop a1 a (fun v m => (b v m).trans a2) c (fun j => ⟨analyticAt_pi_iff.1 ((a _ (mem_ball_self tendstoGtAtTop)).comp hz) j,
        fun l e => (d j l e).trans a3⟩) j).mono hK (Nat.le_add_left _ _)).2⟩⟩

end PureShimura.Z.arithmeticInProof_3
