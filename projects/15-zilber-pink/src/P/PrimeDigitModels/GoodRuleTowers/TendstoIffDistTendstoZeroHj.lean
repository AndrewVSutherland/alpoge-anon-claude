module
public import P.PrimeDigitModels.GoodRuleTowers.GeneralPosition
import P.PrimeDigitModels.GoodRuleTowers.EqvZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant
@[expose] public section
open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.EqvHjTheory
open _root_.ArithmeticProofFramework
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n j j' : ℕ}
structure BaseFamLimHjData (D : PrimeDigitModel W) (γ : ℝ → ℝ≥0) where
  δ : ℕ → ℝ → ℝ≥0
  X : ℕ → ∀ j, PrimePowerFiltrationRule W j
  baseInProof : 7 ≤ p
  coneAckMembershipNe : IsBoundedWeight p γ
  evalEqZero_3 : ∀ k, FamImpl D (δ k) (X k)
  lim : Tendsto (fun k => hasSumGtSum p γ (δ k)) atTop (𝓝 0)
variable {D : PrimeDigitModel W} {γ γ' : ℝ → ℝ≥0}
def BaseFamLimHjData.Z (A : BaseFamLimHjData D γ) (j : ℕ) : PrimePowerFiltrationRule W j := fun E => limUnder atTop fun k => A.X k j E
theorem leAntisymmGeOfTendsto {Ξ a b : W.M.F} {x y : ℕ → W.M.F} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) (h : ∀ k, IsAsymptotic Ξ (x k) (y k)) : IsAsymptotic Ξ a b := by
  have lim : Tendsto (fun k => dist a (x k) + dist (y k) b) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := a)).dist hx).add (hy.dist (tendsto_const_nhds (x := b)))
  simp only [IsAsymptotic] at h ⊢
  refine le_antisymm (ge_of_tendsto' lim fun k => ?_) (distMeasureNonneg _ _ _)
  linarith [h k, distMeasureBound Ξ a (x k) b, distMeasureBound Ξ (x k) (y k) b, distMeasureLeDist Ξ a (x k),
    distMeasureLeDist Ξ (y k) b]
section Cone
variable {Y : Type} [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y] {a b : Y} {x y : ℕ → Y}
omit [IsCompleteCAT0 Y] in
theorem tendstoGtLim (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => conePairing (x k) (y k)) atTop (𝓝 (conePairing a b)) :=
  ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2
theorem tendstoGeDist (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => x k ⊞₂ y k) atTop (𝓝 (a ⊞₂ b)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun _ => distBound _ _ _ _)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy))
end Cone
variable [W.IsDense]
variable (D) in
theorem matrixPosOneDivPosOfNat (hp : 7 ≤ p) (h : IsWindowRangeWeight p γ) : Nonempty (BaseFamLimHjData D γ) := by
  choose δ X F lt using fun k : ℕ => matrixPos D hp h (Nat.one_div_pos_of_nat (n := k))
  refine ⟨⟨δ, X, hp, h.1, F, ?_⟩⟩
  exact squeeze_zero (fun _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    (fun k => (lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat
theorem distEqMul_2 (hp : 7 ≤ p) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) (h : IsBoundedWeight p γ)
    (h' : IsBoundedWeight p γ') (hj : j ≤ n) :
    dist (low D n γ j E) (low D n γ' j E) ^ 2 = j * hasSumGtSum p γ γ' := by
  rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, matrixEqMin_2 hp hE h h hj, matrixEqMin_2 hp hE h' h' hj,
    matrixEqMin_2 hp hE h h' hj, measurePrimeIdentity_3 h h', min_self]
  ring
namespace BaseFamLimHjData
variable (A : BaseFamLimHjData D γ) {E : MixedSampleSpace → ZMod (p ^ n)}
theorem tendstoGtLow (hj : j ≤ n) (hE : IsUniformLocal E) :
    Tendsto (fun k => low D n (A.δ k) j E) atTop (𝓝 (low D n γ j E)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have e : ∀ k, dist (low D n (A.δ k) j E) (low D n γ j E) = Real.sqrt (j * hasSumGtSum p γ (A.δ k)) :=
    fun k => by
      rw [dist_comm, ← distEqMul_2 (D := D) A.baseInProof hE A.coneAckMembershipNe (A.evalEqZero_3 k).coneAckMembershipNe hj, Real.sqrt_sq dist_nonneg]
  simp only [e]
  simpa using (A.lim.const_mul (j : ℝ)).sqrt
theorem tendstoGtAtTop_57 {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    Tendsto (fun k => A.X k j E) atTop (𝓝 (A.Z j E)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
  have d : ∀ k k', dist (A.X k j E) (A.X k' j E) =
      dist (low D j (A.δ k) j E) (low D j (A.δ k') j E) := fun k k' => by
    have e := (A.evalEqZero_3 k).distIdentity_11 A.baseInProof (A.evalEqZero_3 k') le_rfl hE
    rwa [xIdentity_40, xIdentity_40] at e
  have c := (A.tendstoGtLow le_rfl hE).cauchySeq
  rw [Metric.cauchySeq_iff] at c ⊢
  simpa only [d] using c
theorem tendstoGtAtTop_55 (hj : j ≤ n) (hE : IsUniformLocal E) :
    Tendsto (fun k => (A.X k j).up n E) atTop (𝓝 ((A.Z j).up n E)) :=
  A.tendstoGtAtTop_57 (hE.comp (polynomialIdentityZMod hj))
theorem matrixLow (hj : j ≤ n) (hE : IsUniformLocal E) : IsAsymptotic (truncEntropySum W n E) ((A.Z j).up n E) (low D n γ j E) :=
  leAntisymmGeOfTendsto (A.tendstoGtAtTop_55 hj hE) (A.tendstoGtLow hj hE) fun k => (A.evalEqZero_3 k).isOpenMemTarget A.baseInProof hj hE
theorem isOpenMemTarget {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    IsAsymptotic (truncEntropySum W j E) (A.Z j E) (digitFiltration D j (fun _ => γ) E) := by
  have h := A.matrixLow le_rfl hE
  rwa [xIdentity_40, low,
    IsDenseHjTheory.spanIdentityMemRangeEq (γ' := fun _ => γ) (fun i hi => by simp [lowInProof_3, hi]) E] at h
theorem cardEqT (A' : BaseFamLimHjData D γ') (hj : j ≤ n) (hj' : j' ≤ n) (hE : IsUniformLocal E) :
    conePairing ((A.Z j).up n E) ((A'.Z j').up n E) = (min j j' : ℕ) * weightInner p γ γ' := by
  rw [← matrixEqMin_2 (D := D) A.baseInProof hE A.coneAckMembershipNe A'.coneAckMembershipNe hj]
  exact tendsto_nhds_unique (tendstoGtLim (A.tendstoGtAtTop_55 hj hE) (A'.tendstoGtAtTop_55 hj' hE)) <|
    (tendstoGtLim (A.tendstoGtLow hj hE) (A'.tendstoGtLow hj' hE)).congr fun k =>
    ((A.evalEqZero_3 k).lowIdentity A.baseInProof (A'.evalEqZero_3 k) hj hj' hE).symm
theorem eNNRealLeMetric {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) : conePairing (entropyFiltration W E) (A.Z j E) = j * weightMass p γ := by
  rw [← matrixEqMul_22 (D := D) A.baseInProof hE A.coneAckMembershipNe le_rfl]
  refine tendsto_nhds_unique (tendstoGtLim tendsto_const_nhds (A.tendstoGtAtTop_57 hE)) ?_
  refine (tendstoGtLim tendsto_const_nhds (A.tendstoGtLow le_rfl hE)).congr fun k => ?_
  have e := (A.evalEqZero_3 k).eNNRealLeMetric A.baseInProof le_rfl hE
  rw [xIdentity_40] at e
  exact e.symm
theorem aevalIff {E : MixedSampleSpace → ZMod (p ^ 0)} (hE : IsUniformLocal E) : A.Z 0 E = 0 := by
  have h := A.cardEqT A (j := 0) (j' := 0) le_rfl le_rfl hE
  rw [xIdentity_40, matrixEqPow] at h
  simpa [radius] using h
theorem eqvRefl (j : ℕ) : IsCenteredEquivariant (A.Z j) where
  eqv g E hE := tendsto_nhds_unique
    (((isometry_smul W.M.F g).continuous.tendsto _).comp (A.tendstoGtAtTop_57 hE))
    ((A.tendstoGtAtTop_57 (hE.locInProof g)).congr fun k => ((A.evalEqZero_3 k).eqv j g E hE).symm)
  isCentered _ hE := matrixCondition_20 A.baseInProof hE (fun _ => A.coneAckMembershipNe) (A.isOpenMemTarget hE)
omit [W.IsDense] in
theorem mvPolynomialIdentity (β : (ZMod (p ^ j))ˣ) {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    A.Z j (fun ω => β * E ω) = A.Z j E :=
  congrArg (limUnder atTop) (funext fun k => (A.evalEqZero_3 k).unit j β E hE)
theorem mvPolynomialPolynomial_2 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    IsDenseHjTheory.LeShift ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((A.Z j).up n) ((A.Z j').up n) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hE
  have h₃ := (indepIff.1 (IsDenseHjTheory.addGt_4 hE ((p : ZMod (p ^ n)) ^ (i : ℕ)))).1
  exact tendsto_nhds_unique (tendstoGeDist (A.tendstoGtAtTop_55 hj h₃) (A.tendstoGtAtTop_55 hj' h₂))
    ((tendstoGeDist (A.tendstoGtAtTop_55 hj h₁) (A.tendstoGtAtTop_55 hj' h₂)).congr fun k =>
      ((A.evalEqZero_3 k).sh n j j' i hj hj' hi E E' hE).symm)
theorem tendstoNhdsUniqueLeRflEq {X : ∀ j, PrimePowerFiltrationRule W j} (F : FamImpl D γ X) {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    A.Z j E = X j E := by
  refine tendsto_nhds_unique (A.tendstoGtAtTop_57 hE) <| tendsto_iff_dist_tendsto_zero.2 <|
    (tendsto_iff_dist_tendsto_zero.1 (A.tendstoGtLow le_rfl hE)).congr fun k => ?_
  have e := (A.evalEqZero_3 k).distIdentity_11 A.baseInProof F le_rfl hE
  rw [xIdentity_40, xIdentity_40] at e
  exact e.symm
end BaseFamLimHjData
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.EqvHjTheory
