module
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LamSqLeSq
public import P.ResidueGeometry.ScaleRegimes.SitesLam
public import P.ResidueGeometry.ScaleRegimes.LamNonneg
public import P.ResidueGeometry.ResidueFamilies.SumLeData
public import P.ResidueGeometry.ScaleRegimes.DataExtIff

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
variable [Arithmetic.AbsoluteValueCastCondition.subringInProof]
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.Arithmetic.AbsoluteValueCastCondition.logBound_40 (hA : NumberFieldAlgebraMapCondition d C) (c : ℕ)
    [Arithmetic.AbsoluteValueCastCondition.Bd (C : ℝ)] : ∃ C' : ℕ, C' = 7 * c + 1 ∧ (∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.ringHomBound (atTopElim (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (radius (E.ringHomBound (atTopElim (Q, 1))).shiftByNegFirstMoment * (∑ v, radius (E.z v).shiftByNegFirstMoment - radius (E.ringHomBound (atTopElim (Q, 1))).shiftByNegFirstMoment)) +
      s.lam ^ C') := by
  refine ⟨7 * c + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.cLeLam (8 * C) (Arithmetic.AbsoluteValueCastCondition.mulLeSubring C),
    Arithmetic.AbsoluteValueCastCondition.cLeLam 1 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num))] with s hC h1 k E R Q hQ hR hg hH hk hR'
  refine (logBound_79 hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ logInProof_7 C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold logInProof_7
    positivity
  calc (k + 1) * logInProof_7 C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact logLePow_8 hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring
variable (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.Arithmetic.AbsoluteValueCastCondition.logLeSubmodule_2 (C₁ : ℝ)
    [Arithmetic.AbsoluteValueCastCondition.Bd (C₁ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    EvalGtNcardCondition (s.tiImpl 1) fun p : submoduleInProof_12 C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.powBoundInProof_30 h₀,
    Arithmetic.AbsoluteValueCastCondition.cBound (2 * C₁ + 2) (Arithmetic.AbsoluteValueCastCondition.addLeSubring_6 C₁),
    Arithmetic.AbsoluteValueCastCondition.lamBound 1 2 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.lamBound_2] with s hn hC h2 ⟨ht, htlImpl, hLamEqDivEqMulInv⟩ k Q hQ hk differentiableOnEqExp
  have hl : 0 < s.lam := by linarith
  have hJImpl : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, EvalGtNcardCondition (s.tiImpl 2) fun p : submoduleInProof_12 C₀ s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine EvalGtNcardCondition.coeffBound (by omega) ?_
    have hvImpl : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans hLamEqDivEqMulInv)
    have hv0Impl : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.tiImpl 2 * s.J ^ 9 := by
      rw [Sc.tiImpl, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ hJImpl (by norm_num)
    have h₃ : 0 ≤ s.tiImpl 2 := by unfold Sc.tiImpl; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.tiImpl 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (EvalGtNcardCondition.mulGt_4 one).mono ?_ fun _ h => h
  calc k * s.tiImpl 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.tiImpl; gcongr
    _ = s.tiImpl 1 := by unfold Sc.tiImpl; field_simp
include hA
theorem _root_.Arithmetic.AbsoluteValueCastCondition.supportMonomialLeLam
    [Arithmetic.AbsoluteValueCastCondition.Bd (C : ℝ)] : ∃ C' : ℕ, C' = 5 ∧ (∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ), IsRat d y₁ (s.t + 1) D₁ →
    IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : A.M.F) (R : ℕ), A.IsFiniteStepGenerated z ∧ BinaryForms.IsIntegerStepWithin z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.firstMoment| ≤ 2 ∧ d.D z ≤ lo s.subringMembership s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      EvalGtNcardCondition (s.tiImpl 1) fun p : submoduleInProof_12 C₀ s.J => ∀ a b, dist (A.reduceFiltration p.1 z) (toNNRealSubmodule_2 s.subringMembership s.lam • (a ⊞₂ b)) ≤
        lo s.subringMembership s.lam * (dist (A.reduceFiltration p.1 y₁) a + dist (A.reduceFiltration p.1 y₂) b) + 3) := by
  obtain ⟨C', hArithmetic_2, prodMulDistribHprod⟩ := Arithmetic.AbsoluteValueCastCondition.isRatBound hA h₀ 1 (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [prodMulDistribHprod,
    Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_2,
    Arithmetic.AbsoluteValueCastCondition.aevalIdentity_9 8 1 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.lamBound_2] with s prodMulDistribHprod hw h8Impl ⟨ht, htlImpl, _⟩ y₁ y₂ D₁ D₂ h₁ h₂ hPowBound_73 hPowBound_75
  clear hArithmetic_2
  rw [pow_one] at prodMulDistribHprod h8Impl
  have hlo : 0 ≤ lo s.subringMembership s.lam := by linarith [hw.mulBoundInProof_2]
  have e : (toNNRealSubmodule_2 s.subringMembership s.lam : ℝ) = lo s.subringMembership s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, hw₀, -, hred⟩ := prodMulDistribHprod y₁ y₂ _ _ _ _ h₁ h₂ (by linarith) (by linarith) hPowBound_73 hPowBound_75
  obtain ⟨z, fin, cellInProof, hD, isOpenMemTarget, mean⟩ := (hw₀.smul hA (toNNRealSubmodule_2 s.subringMembership s.lam)).inlBound hA one_pos
    (Nat.le_ceil (toNNRealSubmodule_2 s.subringMembership s.lam * (s.t + 1 + (s.t + 1) + 1) + 2 * 1))
  refine ⟨z, _, fin, supportMonomialIff.1 cellInProof, ?_, by simpa using mean, e ▸ hD, hred.mono le_rfl fun p hp a b => ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [e]
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ s.t + 1 + (s.t + 1) + 1 by linarith)
    nlinarith
  · have hti : lo s.subringMembership s.lam * s.tiImpl 1 ≤ 1 := by
      rw [Sc.tiImpl, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    have h₃ := (distBound_3 p.1 _ _).trans isOpenMemTarget
    rw [ArithmeticGaussianGeometry.resIdentity] at h₃
    have h₄ := (dist_triangle _ _ _).trans (add_le_add hp (distBound _ _ a b))
    have h₅ := dist_triangle (A.reduceFiltration p.1 z) (toNNRealSubmodule_2 s.subringMembership s.lam • A.reduceFiltration p.1 w) (toNNRealSubmodule_2 s.subringMembership s.lam • (a ⊞₂ b))
    rw [RadialMetricAction.distIdentity, e] at h₅
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo]
theorem _root_.Arithmetic.AbsoluteValueCastCondition.sumLeDist (C₁ : ℝ)
    [Arithmetic.AbsoluteValueCastCondition.Bd (C₁ : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) hf hz, 1 ≤ Q →
    (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
    EvalGtNcardCondition (2 * s.tiImpl 1) fun p => ∀ x, dist (A.reduceFiltration p.1 ((dataExtIff z R hf hz).ringHomBound (atTopElim (Q, 1))))
      ((𝒮 p).evalEqZero_2 (hZImpl p.1 (existsIdealMvPolynomial k) x Q)) ≤ ∑ v, dist (A.reduceFiltration p.1 (z v)) ((𝒮 p).evalEqZero_2 (x v)) + 1 := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.sumLeData hA h₀ 5 (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.logLeSubmodule_2 h₀ C₁,
    Arithmetic.AbsoluteValueCastCondition.antitoneStrictBound,
    Arithmetic.AbsoluteValueCastCondition.lamBound_2]
    with s hSLeUniv hdvd ⟨_, _, _, anti⟩ ⟨ht, htlImpl, hLamEqDivEqMulInv⟩ 𝒮 k z R Q hf hz hQ hk hR differentiableOnEqExp hD
  have hl : 2 ≤ s.lam := ht.trans htlImpl
  have dEqAdd : ((dataExtIff z R hf hz).sumR : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (dataExtIff z R hf hz).sumR = k * R := by simp [BinaryForms.Data.sumR, dataExtIff, dataInProof]
    rw [this, Nat.cast_mul]
    gcongr
  have hSLeUniv := hSLeUniv (dataExtIff z R hf hz) (dEqAdd.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (hSLeUniv.depGt (hdvd k Q hQ hk differentiableOnEqExp)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (hLamEqDivEqMulInv.trans (this.trans p.2.1))
    let D := dataInProof (M := (A.res p.1).M) (injectiveGtOnePoint _ p.1 hkp) (fun v => A.reduceFiltration p.1 (z v)) R
      fun v => ArithmeticGaussianGeometry.supportMonomialRes _ (hz v)
    have off : D.subalgebraMvPolynomial ((Q : ℤ), (1 : ℤ)) := dataInProof_3 D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have h₂ := distBound_21 (𝒮 p) hkp D (fun _ => rfl) off x
    have h₃ : s.tiImpl 5 ≤ 1 := by simpa [Sc.tiImpl] using anti (Nat.zero_le 5)
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((dataExtIff z R hf hz).H : ℝ) * (dataExtIff z R hf hz).sumR ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring
end ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
