module
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.LamOneLeSqrt

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (NumberFieldAlgebraMapCondition IsRat powBoundInProof_30 isRatBound sumLeData distBound_3)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.EvalGtNcardCondition
export _root_.ArithmeticProofFramework.ResidueGeometry.EvalGtNcardCondition (mulGt_4 coeffBound)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.EvalGtNcardCondition
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Sc
export _root_.ArithmeticProofFramework.ResidueGeometry.Sc (tiImpl)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Sc
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}

theorem logLePow_8 {C l : ℝ} (hC : 0 ≤ C) (hl : 1 ≤ l) {k R : ℕ} (hk : (k : ℝ) ≤ l)
    (hR : (R : ℝ) ≤ l) : logInProof_7 C k R k ≤ 4 * C * l ^ 6 := by
  have N₁ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
  have N₂ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  have L₁ : Real.log (2 * k) ≤ 2 * l := (Real.log_le_self (by positivity)).trans (by linarith)
  have L₂ : Real.log (2 * k * R) ≤ 2 * l ^ 2 :=
    (Real.log_le_self (by positivity)).trans
      (by nlinarith [mul_le_mul hk hR (by positivity) (by linarith)])
  have T₁ : C * k ^ 3 * R ^ 2 * Real.log (2 * k) ≤ C * l ^ 3 * l ^ 2 * (2 * l) := by gcongr
  have T₂ : C * (k * R) ^ 2 * Real.log (2 * k * R) ≤ C * (l * l) ^ 2 * (2 * l ^ 2) := by gcongr
  unfold logInProof_7
  linarith

theorem dataCast {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (hg : ∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : ℤ); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) : E.subalgebraMvPolynomial (atTopElim (Q, 1)) := by
  have h := dataInProof_3 E.toData (fun v => (E.cast v).trans (congrArg _ (hg v))) (Q := Q)
    fun v => by exact_mod_cast (show Q + (v : ℕ) ≠ 0 by omega)
  simpa [atTopElim] using h

theorem logBound_79 (hA : NumberFieldAlgebraMapCondition d C) {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) {R Q : ℕ} (hQ : 1 ≤ Q)
    (hR : ∀ v, E.R v = R) (hg : ∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : ℤ); 0, 1]) :
    d.D (E.ringHomBound (atTopElim (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (radius (E.ringHomBound (atTopElim (Q, 1))).shiftByNegFirstMoment *
        (∑ v, radius (E.z v).shiftByNegFirstMoment - radius (E.ringHomBound (atTopElim (Q, 1))).shiftByNegFirstMoment)) + (k + 1) * logInProof_7 C k R E.H := by
  have hFinrankIdentity : ht ((Q : ℤ), 1) = Real.log Q := by
    simp only [ht, Int.natAbs_natCast, Int.natAbs_one, max_eq_left hQ]
  have hmax : ∀ v, max (ht ((Q : ℤ), 1) - Real.log |(E.u v ((Q : ℤ), 1) : ℝ)|) 0 = 0 := fun v => by
    refine max_eq_right ?_
    rw [hFinrankIdentity, sub_nonpos]
    exact Real.log_le_log (Nat.cast_pos.2 hQ) (le_abs.2 (Or.inl (by simp [ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData.u, hg])))
  obtain ⟨h₁, h₂, -⟩ := hA.clsInProof_3 E R ((Q : ℤ), 1) (ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv A) hR isCoprime_one_right
    (dataCast E hg hQ) (by simp [ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv])
  simp only [hmax, Finset.sum_const_zero, mul_zero, sub_zero, d.trivIdentity] at h₁
  rw [hFinrankIdentity] at h₁ h₂
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h₂ v
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hs
  simp at hs
  nlinarith [hs, h₁]

theorem logBound_40 (hA : NumberFieldAlgebraMapCondition d C) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2,
    ∀ {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (R Q : ℕ), 1 ≤ Q → (∀ v, E.R v = R) →
    (∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.ringHomBound (atTopElim (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (radius (E.ringHomBound (atTopElim (Q, 1))).shiftByNegFirstMoment *
        (∑ v, radius (E.z v).shiftByNegFirstMoment - radius (E.ringHomBound (atTopElim (Q, 1))).shiftByNegFirstMoment)) + s.lam ^ C' := by
  refine ⟨7 * c + 1, ?_⟩
  filter_upwards [cLeLam (max 1 (8 * C))] with s hs k E R Q hQ hR hg hH hk lastInProof_6
  have hC := hA.nonneg
  have hlc : 1 ≤ s.lam ^ c := one_le_pow₀ ((le_max_left _ _).trans hs)
  have e := logBound_79 hA E hQ hR hg
  rw [hH] at e
  have b := mul_le_mul_of_nonneg_left (logLePow_8 hC hlc hk lastInProof_6) (by positivity : (0 : ℝ) ≤ k + 1)
  have c₁ : ((k : ℝ) + 1) * (4 * C * (s.lam ^ c) ^ 6) ≤ 8 * C * (s.lam ^ c) ^ 7 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) + 1 ≤ 2 * s.lam ^ c)
      (by positivity : (0 : ℝ) ≤ 4 * (s.lam ^ c) ^ 6)
    nlinarith
  have c₂ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hs)
    (pow_nonneg (by linarith) 7 : 0 ≤ (s.lam ^ c) ^ 7)
  linarith [show s.lam ^ (7 * c + 1) = s.lam * (s.lam ^ c) ^ 7 by ring]

def dataExtIff {k : ℕ} (z : Fin k → A.M.F) (R : ℕ) (hf : ∀ v, A.IsFiniteStepGenerated (z v))
    (hz : ∀ v, BinaryForms.IsIntegerStepWithin (z v) R) : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k where
  toData := dataInProof (fun v w h => by simpa [existsIdealMvPolynomial, Fin.ext_iff] using h) z R hz
  existsIsUnitFactorial v := !![1, ((v : ℕ) : ℤ); 0, 1]
  cast _ := rfl
  one v := by simp
  fin := hf
  H := k
  bound v := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := v.2
    fin_cases i <;> fin_cases j <;> simp <;> omega

variable (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include h₀

theorem logLeSubmodule_2 (C₁ : ℝ) : ∀ᶠ s : Sc in subIff_2, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam →
    Real.log Q ≤ C₁ * s.J →
    EvalGtNcardCondition (s.tiImpl 1) fun p : submoduleInProof_12 C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [powBoundInProof_30 h₀, lamBound_2, cBound (2 * (|C₁| + 1))]
    with s hn ⟨ht, htlImpl, hLamEqDivEqMulInv⟩ hJImpl k Q hQ hk differentiableOnEqExp
  have hl : 0 < s.lam := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : 2 * (|C₁| * s.J + s.lam) * s.lam ^ 2 ≤ instProperSpaceMatrix C₀ s.J := by
    have hJ0Impl : 0 ≤ s.J := by linarith
    have h3 : (2 * (|C₁| + 1)) * s.J ^ 3 ≤ s.J * s.J ^ 8 :=
      mul_le_mul hJImpl (pow_le_pow_right₀ (by linarith [abs_nonneg C₁]) (by norm_num))
        (by positivity) hJ0Impl
    have a := mul_le_mul (by linarith : |C₁| * s.J + s.lam ≤ |C₁| * s.J + s.J)
      (pow_le_pow_left₀ hl.le hLamEqDivEqMulInv 2) (by positivity) (by nlinarith [abs_nonneg C₁])
    linarith
  refine (EvalGtNcardCondition.mulGt_4 fun v : Fin k => EvalGtNcardCondition.coeffBound (ε := s.tiImpl 2) (by omega) ?_).mono ?_
    fun _ => id
  · have hvImpl : ((v : ℕ) : ℝ) + 1 ≤ s.lam := le_trans (by exact_mod_cast v.2) hk
    have h1 : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log (Q * ((v : ℕ) + 1)) := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact Real.log_le_log (by positivity) (by nlinarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ _)])
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by positivity)
    rw [Sc.tiImpl, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C₁) (by linarith : 0 ≤ s.J)]
  · rw [Sc.tiImpl, Sc.tiImpl, pow_one]
    calc (k : ℝ) * s.lam⁻¹ ^ 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by gcongr
      _ = s.lam⁻¹ := by field_simp

include hA
theorem dLeLam : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ),
    IsRat d y₁ (s.t + 1) D₁ → IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
      ∃ (z : A.M.F) (R : ℕ), A.IsFiniteStepGenerated z ∧ BinaryForms.IsIntegerStepWithin z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.firstMoment| ≤ 2 ∧ d.D z ≤ lo s.subringMembership s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      EvalGtNcardCondition (s.tiImpl 1) fun p : submoduleInProof_12 C₀ s.J => ∀ a b, dist (A.reduceFiltration p.1 z) (toNNRealSubmodule_2 s.subringMembership s.lam • (a ⊞₂ b)) ≤
        lo s.subringMembership s.lam * (dist (A.reduceFiltration p.1 y₁) a + dist (A.reduceFiltration p.1 y₂) b) + 3 := by
  obtain ⟨C', box⟩ := isRatBound hA h₀ 1
  refine ⟨C', ?_⟩
  filter_upwards [box, arithmeticSubIff_2, aevalIdentity_9 8 1, evalEqDep 2] with s box hw hl ht y₁ y₂ D₁ D₂ h₁ h₂ hPowBound_73 hPowBound_75
  rw [pow_one] at hl
  have hlo : 0 ≤ lo s.subringMembership s.lam := by linarith [hw.mulBoundInProof_2]
  have hSubringMembershipIdentity : ((toNNRealSubmodule_2 s.subringMembership s.lam : ℝ≥0) : ℝ) = lo s.subringMembership s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, hLogLeR, -, algebraMapGt⟩ := box y₁ y₂ _ _ D₁ D₂ h₁ h₂ (by rw [pow_one]; linarith)
    (by rw [pow_one]; linarith) hPowBound_73 hPowBound_75
  have hs := hLogLeR.smul hA (toNNRealSubmodule_2 s.subringMembership s.lam)
  rw [hSubringMembershipIdentity] at hs
  set ρ := ⌈lo s.subringMembership s.lam * (s.t + 1 + (s.t + 1) + 1)⌉₊ + 2 with hρ
  have hOneBound_25 : 0 ≤ lo s.subringMembership s.lam * (s.t + 1 + (s.t + 1) + 1) := by positivity
  obtain ⟨z, fin, cellInProof, hD, isOpenMemTarget, mean⟩ := hs.inlBound hA (R' := ρ) one_pos (by
    rw [hρ]; push_cast; linarith [Nat.le_ceil (lo s.subringMembership s.lam * (s.t + 1 + (s.t + 1) + 1))])
  refine ⟨z, ρ, fin, supportMonomialIff.1 cellInProof, ?_, by linarith, hD,
    algebraMapGt.mono le_rfl fun p hp a b => ?_⟩
  · have hc := Nat.ceil_lt_add_one hOneBound_25
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ s.t + 1 + (s.t + 1) + 1 by linarith)
    rw [hρ]
    push_cast
    nlinarith
  · have e₂ : dist (A.reduceFiltration p.1 (toNNRealSubmodule_2 s.subringMembership s.lam • w)) (toNNRealSubmodule_2 s.subringMembership s.lam • (a ⊞₂ b)) ≤
        lo s.subringMembership s.lam * (s.tiImpl 1 + (dist (A.reduceFiltration p.1 y₁) a + dist (A.reduceFiltration p.1 y₂) b)) := by
      rw [ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, hSubringMembershipIdentity]
      exact mul_le_mul_of_nonneg_left
        ((dist_triangle _ _ _).trans (add_le_add hp (distBound _ _ _ _))) hlo
    have e₃ : lo s.subringMembership s.lam * s.tiImpl 1 ≤ 1 := by
      rw [Sc.tiImpl, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    linarith [distBound_3 p.1 z (toNNRealSubmodule_2 s.subringMembership s.lam • w),
      dist_triangle (A.reduceFiltration p.1 z) (A.reduceFiltration p.1 (toNNRealSubmodule_2 s.subringMembership s.lam • w)) (toNNRealSubmodule_2 s.subringMembership s.lam • (a ⊞₂ b))]

theorem sumLeDist (C₁ : ℝ) : ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) {k : ℕ} (z : Fin k → A.M.F)
    (R Q : ℕ) hf hz, 1 ≤ Q → (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J →
    ∑ v, d.D (z v) ≤ s.J ^ 4 →
    EvalGtNcardCondition (2 * s.tiImpl 1) fun p => ∀ x, dist (A.reduceFiltration p.1 ((dataExtIff z R hf hz).ringHomBound (atTopElim (Q, 1))))
      ((𝒮 p).evalEqZero_2 (hZImpl p.1 (existsIdealMvPolynomial k) x Q)) ≤ ∑ v, dist (A.reduceFiltration p.1 (z v)) ((𝒮 p).evalEqZero_2 (x v)) + 1 := by
  filter_upwards [sumLeData hA h₀ 5, logLeSubmodule_2 h₀ C₁, lamBound_2, antitoneStrictBound] with
    s fib nd ⟨ht, htlImpl, hLamEqDivEqMulInv⟩ ⟨_, _, fibreVars, fibInProof_2⟩ 𝒮 k z R Q hf hz hQ hk hR differentiableOnEqExp hD
  set E := dataExtIff z R hf hz
  have hl : 2 ≤ s.lam := by linarith
  have hCardLeR : (E.sumR : ℝ) = k * R := by simp [E, BinaryForms.Data.sumR, dataExtIff, dataInProof]
  have hH : E.H = k := rfl
  have hValueEqZero_15 : (k : ℝ) * R ≤ s.lam * s.lam ^ 2 := mul_le_mul hk hR (by positivity) (by positivity)
  have hLBound : s.lam * s.lam ^ 2 * (2 * s.lam) ≤ s.lam ^ 5 := by
    nlinarith [pow_pos (by linarith : 0 < s.lam) 4]
  have hFinrankIdentity_3 : Real.log (2 * E.H * E.sumR) ≤ s.lam ^ 5 := by
    rw [hCardLeR, hH]
    refine (Real.log_le_self (by positivity)).trans ?_
    nlinarith
  have t1 : s.tiImpl 1 ≤ 1 := by rw [Sc.tiImpl, pow_one]; exact inv_le_one_of_one_le₀ (by linarith)
  have ltOfLeOfNeSubAddCancel := fibInProof_2 (by norm_num : 1 ≤ 5)
  refine ((fib E (by rw [hCardLeR]; nlinarith) hFinrankIdentity_3 hD).depGt (nd k Q hQ hk differentiableOnEqExp)).mono (by linarith)
    fun p hp x => ?_
  obtain ⟨hp₁, hp₂⟩ := hp
  have hkp : k ≤ p.1.1 := by
    exact_mod_cast hk.trans (hLamEqDivEqMulInv.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1))
  let E' : BinaryForms.Data (A.res p.1).M k :=
    dataInProof (injectiveGtOnePoint _ p.1.1 hkp) (fun v => A.reduceFiltration p.1 (z v)) R
      fun v => ArithmeticGaussianGeometry.supportMonomialRes _ (hz v)
  have off : E'.subalgebraMvPolynomial (((Q : ℤ) : _), ((1 : ℤ) : _)) :=
    dataInProof_3 E' (fun _ => rfl) fun v h => hp₂ v ((CharP.intCast_eq_zero_iff _ p.1.1 _).1 h)
  have d₁ := hp₁ E' ⟨fun _ => rfl, fun _ => rfl, rfl⟩ ((Q : ℤ), 1) off
  dsimp only at d₁
  have d₂ : dist (E'.ringHomBound ((Q : ℤ), (1 : ℤ))) ((𝒮 p).evalEqZero_2 (hZImpl p.1 (existsIdealMvPolynomial k) x Q)) ≤
      ∑ v, dist (A.reduceFiltration p.1 (z v)) ((𝒮 p).evalEqZero_2 (x v)) :=
    distBound_21 (𝒮 p) hkp E' (fun _ => rfl) off x
  linarith [dist_triangle (A.reduceFiltration p.1 (E.ringHomBound (atTopElim ((Q : ℤ), 1)))) (E'.ringHomBound ((Q : ℤ), (1 : ℤ)))
    ((𝒮 p).evalEqZero_2 (hZImpl p.1 (existsIdealMvPolynomial k) x Q))]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
