import P.SpecialClosureComplexity.AlgebraicDependenceBounds.AbsAbsLeAbsSelf
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.MLa

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.H.X
open MvPolynomial W V K
open BaseChangeLmulCharpolyBaseChangeTheory (subringInProof_16)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)
theorem submoduleGtPow_4 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {e c₁ c₂ c₃ diagonalInProof_6 : ℕ} {c₄ : ℝ} (_ : e ≤ submoduleInProof_30) (_ : c₁ ≤ submoduleInProof_30) (_ : c₂ ≤ submoduleInProof_30) (_ : c₃ ≤ submoduleInProof_30) (s : |c₄| ≤ submoduleInProof_30) (_ : diagonalInProof_6 ≤ submoduleInProof_30) :
    PureShimuraBounds.ContainsSpecialLinearCardCondition_7.PbImpl (PureShimuraBounds.A 30 submoduleInProof_30) fun x => b3Impl (b1Impl e ((x + 2) ^ c₁ + x)) (b2Impl c₂ c₃ diagonalInProof_6 ((x + 2) ^ c₁ + x)) |c₄| ((x + 2) ^ c₁ + x) := by
  obtain ⟨Y, hy, e⟩ : ∃ Y, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.PbImpl (PureShimuraBounds.A 3 submoduleInProof_30) Y ∧ ∀ x, (x + 2) ^ c₁ + x = Y x := ⟨_, by
    show PureShimuraBounds.ContainsSpecialLinearCardCondition_7.PbImpl _ fun x => (x + 2) ^ c₁ + x
    repeat' first | (with_reducible first | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.primrecEqAdd factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.pm factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.finrankEqSubmodule factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.toAddSubgroupAddMonoidHom factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationEqOne_3 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.subInProof_7 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.p3Impl factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.existsIsUnitFactorial_2 factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | (apply PureShimuraBounds.ValInvImpTheory.powIdentity_2; assumption) | assumption) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide), fun _ => rfl⟩
  simp only [e, b1Impl, b2Impl, b3Impl]
  repeat' first | (with_reducible first | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.primrecEqAdd factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.pm factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.finrankEqSubmodule factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.toAddSubgroupAddMonoidHom factorialBoundIdentity | exact hy.mono (PureShimuraBounds.ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)) | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.degreeOfEqMinpoly factorialBoundIdentity s | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationEqOne_3 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.subInProof_7 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.p3Impl factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.existsIsUnitFactorial_2 factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | (apply PureShimuraBounds.ValInvImpTheory.powIdentity_2; assumption) | assumption) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)
end PureShimura.AlgebraicCoordinates.H.X
namespace PureShimura.AlgebraicCoordinates.H.X
open MvPolynomial W V K
open BaseChangeLmulCharpolyBaseChangeTheory (subringInProof_16)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)
theorem subalgebraSubringClosedBall {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (adjoinIffDetMatrix : ElimMvPolynomialCondition) (derivationRatFunc_2 : CharZeroIsAlgClosedCondition_14) {n : ℕ} (h0 : n ≤ submoduleInProof_30) (cl : ∀ e ≤ n, ∃ c : ℝ, |c| ≤ submoduleInProof_30 ∧ MvPolynomialSubringCondition e c) (rk : ∃ c ≤ submoduleInProof_30, CardMonoCondition c)
    (rtImpl : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : SubringElimCondition => h n) c) (pt : ∀ e ≤ n, ∃ c ≤ submoduleInProof_30, SubfieldIntermediateFieldCondition e c) (natDegreeEqQ : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : H.FrameCardCondition => h n) c) :
    ∃ c ≤ PureShimuraBounds.A 30 submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : MatrixAckCondition => h n) c := by
  choose! c₃ s₃ pt using pt
  choose! c₄ s₄ cl using cl
  obtain ⟨diagonalInProof_6, s₅, rk⟩ := rk
  obtain ⟨c₁, s₁, natDegreeEqQ⟩ := natDegreeEqQ
  obtain ⟨c₂, s₂, rtImpl⟩ := rtImpl
  replace rk := fun D => rk D
  replace natDegreeEqQ := fun D => natDegreeEqQ D
  replace rtImpl := fun D => rtImpl D
  obtain ⟨c, s₀, hc⟩ : ∃ c ≤ PureShimuraBounds.A 30 submoduleInProof_30, ∀ e ≤ n, c₁ ≤ c ∧ ∀ x : ℝ, x ≥ 0 → |b3Impl (b1Impl e ((x + 2) ^ c₁ + x)) (b2Impl c₂ (c₃ e) diagonalInProof_6 ((x + 2) ^ c₁ + x)) |c₄ e|
      ((x + 2) ^ c₁ + x)| ≤ (x + 2) ^ c := ⟨_, le_rfl, fun e l => ⟨PureShimuraBounds.ValInvImpTheory.powIdentity_2 s₁, submoduleGtPow_4 factorialBoundIdentity (l.trans h0) s₁ s₂ (s₃ e l) (s₄ e l) s₅⟩⟩
  refine ⟨c, s₀, fun D D' r r' M M' w w' z z' Δ β β' lam mvPolynomialInProof_1020 B L ν hn hn' hM hM' constantZeroImpl hLNonneg hValuePos_28 E E' la la' => ?_⟩
  have en : existsFderivContDiff D ≤ n := ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn
  clear s₀ s₁ s₂ s₃ s₄ s₅ h0 factorialBoundIdentity
  obtain ⟨h1, h2⟩ := hc (existsFderivContDiff D) (((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn)
  obtain ⟨Q, A, q, d, l⟩ := natDegreeEqQ D r M w z Δ hn hM E β lam B constantZeroImpl (lamLeExp la (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨Q', A', q', d', l'⟩ := natDegreeEqQ D' r' M' w' z' Δ hn' hM' E' β' mvPolynomialInProof_1020 B constantZeroImpl (lamLeExp la' (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨cd, k⟩ := ex adjoinIffDetMatrix la.1
  obtain ⟨hContDiffOnEqBy, k'⟩ := ex adjoinIffDetMatrix la'.1
  have p0 : 0 ≤ Real.log (L * ν) := by exact_mod_cast Real.log_natCast_nonneg (L * ν)
  have p1 : ((L * ν : ℕ) : ℝ) = Real.exp (Real.log (L * ν)) := by rw [Real.exp_log (by positivity), Nat.cast_mul]
  generalize Real.log (L * ν) = u at *
  have D0Impl : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have p2 : (Δ + B + 2) ^ c₁ ≤ (Δ + B + u + 2) ^ c₁ := pow_le_pow_left₀ (by positivity) (by linarith) _
  have p3Impl : 0 ≤ (Δ + B + 2) ^ c₁ := by positivity
  replace h2 := (le_abs_self _).trans (h2 (Δ + B + u) (by positivity))
  generalize (Δ + B + 2) ^ c₁ = B₁ at *
  obtain ⟨y1Impl, y2, hRLeY⟩ : B₁ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧ Δ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧
    u ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) := ⟨by linarith, by linarith, by linarith⟩
  generalize (Δ + B + u + 2) ^ c₁ + (Δ + B + u) = Y at *
  have maxInProof : ∀ {a : ℕ}, a ≤ Δ → (a : ℝ) ≤ Y := fun h => (Nat.cast_le.2 h).trans y2
  have ofRealInv : ExpCastNonnegCondition Y (L * ν) := ⟨p0.trans hRLeY, p1.trans_le (Real.exp_le_exp.2 hRLeY)⟩
  have hAddEqCastAdd : ((Q + Q' : ℕ) : ℝ) ≤ Y + Y := (Nat.cast_add _ _).trans_le (add_le_add (l.d0.2.2.trans y1Impl) (l'.d0.2.2.trans y1Impl))
  have expSymPowerSeries := maxInProof (le_self_add.trans E.pos.2.2.2.2)
  have hMaxIdentity_22 := maxInProof (le_self_add.trans E'.pos.2.2.2.2)
  have hMulEqCastMul : ∀ a : ℕ, ((a * w : ℕ) : ℝ) ≤ a * Y := fun a => (Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_left expSymPowerSeries a.cast_nonneg)
  have x1 : ExpCastNonnegCondition (b1Impl (existsFderivContDiff D) Y) _ := ((ofRealInv.le (Nat.le_mul_of_pos_left ν hLNonneg)).mul ((ExpCastNonnegCondition.cardEqAlgebraMap hAddEqCastAdd).pow ((Nat.cast_succ r').trans_le
    (add_le_add_left (maxInProof (le_add_self.trans E'.pos.2.2.2.2)) 1)))).pow (hMulEqCastMul _)
  have x2Impl : ExpCastNonnegCondition (b2Impl c₂ (c₃ (existsFderivContDiff D)) diagonalInProof_6 Y) _ := ((ExpCastNonnegCondition.subringLinearMap hAddEqCastAdd).add (((((ExpCastNonnegCondition.subringLinearMap y2).add ((ExpCastNonnegCondition.subringLinearMap (maxInProof hM')).mul ((ExpCastNonnegCondition.subringLinearMap (maxInProof hM)).mul
    (ofRealInv.le (Nat.le_mul_of_pos_right L hValuePos_28))))).add (.subringLinearMap expSymPowerSeries)).starIdentity.pow le_rfl).starIdentity.pow le_rfl)).starIdentity.pow (hMulEqCastMul _)
  have z1Impl := x1.1
  have z2Impl := x2Impl.1
  have powMemAddSubmonoid := ofRealInv.1
  have finCasesExacts := abs_nonneg (c₄ (existsFderivContDiff D))
  refine ⟨_, ?_, ConsInjectiveIffLinearIndependentTheory.mono (ConsInjectiveIffLinearIndependentTheory.mul (ConsInjectiveIffLinearIndependentTheory.pow (ConsInjectiveIffLinearIndependentTheory.mul x1.aevalIdentity_26 l.d0.2.1) w') (ConsInjectiveIffLinearIndependentTheory.pow l'.d0.2.1 w)) (.trans ?_ h2), fun π J T co i =>
    generalPositionDominates (addGtLam_2 derivationRatFunc_2 k k' E E' (pt _ en) (cl _ en) rk l l' (dvd_mul_left _ M') (Nat.pow_pos (Nat.succ_pos _)) (fun a y f v _ e => e ▸
      (rtImpl D' r' M' w' z' Δ hn' hM' E' A' _ w a y l'.lin.1 (Nat.mul_pos E'.pos.2.1 (Nat.mul_pos E.pos.2.1 hLNonneg)) (dvd_mul_right _ _) f v).2.2)
      rfl x1 x2Impl T co i) (.trans ?_ h2)⟩
  · exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.pow_pos (Nat.mul_pos hValuePos_28 (Nat.pow_pos (Nat.factorial_pos _)))).ne')
      l.d0.1)) (pow_ne_zero _ l'.d0.1)
  · exact (add_le_add (mul_le_mul hMaxIdentity_22 (by linarith) (by linarith) powMemAddSubmonoid) (mul_le_mul expSymPowerSeries y1Impl p3Impl powMemAddSubmonoid)).trans
      ((le_add_of_nonneg_right (mul_nonneg finCasesExacts powMemAddSubmonoid)).trans (le_add_of_nonneg_right (mul_nonneg powMemAddSubmonoid powMemAddSubmonoid)))
  · exact add_le_add (add_le_add (add_le_add (mul_le_mul hMaxIdentity_22 (by linarith) (by linarith) powMemAddSubmonoid) (mul_le_mul expSymPowerSeries y1Impl p3Impl powMemAddSubmonoid))
      (mul_le_mul (le_abs_self _) expSymPowerSeries w.cast_nonneg finCasesExacts)) (mul_le_mul expSymPowerSeries y1Impl p3Impl powMemAddSubmonoid)
end PureShimura.AlgebraicCoordinates.H.X
