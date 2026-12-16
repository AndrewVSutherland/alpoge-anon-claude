module
public import P.PrimeDigitModels.StableGLModPrimePower.ZModOnePoint
import all P.PrimeDigitModels.StableGLModPrimePower.Shift
import all P.PrimeDigitModels.StableGLModPrimePower.ValuationMvPolynomialCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.InftyIsDenseTheory
open _root_.ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 ResidueGeometry OnePointIcoTheory
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}
  [W.IsDense] {O : LiftingModel D η l G} (h : ResidueGeometry.IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {c : ℝ≥0}
  {γ : ℝ → ℝ≥0} {q : PrimePowerFiltrationRule W (j + 1)}

abbrev eXImpl (p j : ℕ) : MixedSampleSpace → ZMod (p ^ (j + 1)) := evenForm (column (1 : stableGLModPow p j) 0)
abbrev mvPolynomialInProof_12 (p j : ℕ) : MixedSampleSpace → ZMod (p ^ (j + 1)) := evenForm (column (1 : stableGLModPow p j) 1)

theorem zModEqX_3 (X Y : MixedSampleSpace → ZMod (p ^ (j + 1))) :
    onePointZMod X Y ((0 : ZMod p) : OnePoint (ZMod p)) = X := by
  funext; simp [onePointZMod]

theorem zModEqAdd_4 (X Y : MixedSampleSpace → ZMod (p ^ (j + 1))) :
    onePointZMod X Y ((1 : ZMod p) : OnePoint (ZMod p)) = fun ω => X ω + Y ω := by
  funext; simp [onePointZMod, ZMod.val_one]

theorem zModIdentity_50 : contDiffAtInProof j ((0 : ZMod p) : OnePoint (ZMod p)) = reduceModP (column (1 : stableGLModPow p j) 0) := by
  show reduceModP (column (1 : stableGLModPow p j) 0) + (0 : ZMod p) • reduceModP (column (1 : stableGLModPow p j) 1) = _
  rw [zero_smul, add_zero]

include h hG
theorem mvPolynomialMid (hq : O.Lift c γ q) {s : OnePoint (PrimeFieldClosure p)} (hs : s ∉ onePointZMod_3 p ∨ ∃ t, onePointEmbedding p t = s) :
    let z := onePointZMod_8 (q (eXImpl p j)) (q (fun ω => eXImpl p j ω + mvPolynomialInProof_12 p j ω) ⊞₂ c • G.up (j + 1) (mvPolynomialInProof_12 p j))
      (q (mvPolynomialInProof_12 p j))
    frobeniusLimit p (onePointZMod_3 p) z s ∈ subInProof_15 G 1 ∧
      O.embed (frobeniusLimit p (onePointZMod_3 p) z s) = zModOnePoint_2 O γ s ⊞₂ (c + c) • V' O 1 := by
  have hP : ComputableIrreducibleCondition (1 : stableGLModPow p j) := rfl
  have h₀ := zModFinrankIdentity h hG hq 1
  rw [← zModIdentity_50] at h₀
  have h₁ := addGt_18 h hG hq hP ((1 : ZMod p) : OnePoint (ZMod p))
  simp only [onePointZMod_11, lab, zModEqAdd_4] at h₁
  exact aevalEqAlgebraMap h hG hq.isBoundedWeight hP h₀ h₁ (zModFinrankIdentity_2 h hG hq 1) (add_zero _) (by rw [zero_add]) hs

theorem mvPolynomialSubgroupZMod (hq : O.Lift c γ q) {s : OnePoint (PrimeFieldClosure p)} (hs : s ∉ onePointZMod_3 p ∨ ∃ t, onePointEmbedding p t = s) :
    let z := onePointZMod_8 (q (eXImpl p j) ⊞₂ c • G.up (j + 1) (mvPolynomialInProof_12 p j)) (q fun ω => eXImpl p j ω + mvPolynomialInProof_12 p j ω)
      (q (mvPolynomialInProof_12 p j))
    frobeniusLimit p (onePointZMod_3 p) z s ∈ subInProof_15 G 1 ∧
      O.embed (frobeniusLimit p (onePointZMod_3 p) z s) = zModOnePoint_2 O γ s ⊞₂ (c + c) • V' O 1 := by
  obtain ⟨g, e₀, e₁, b₀, b₁, hP⟩ := fieldIdentityEqCoord (1 : stableGLModPow p j) ((1 : ZMod p) : OnePoint (ZMod p))
  have h₀ := addGt_18 h hG hq hP ((0 : ZMod p) : OnePoint (ZMod p))
  simp only [onePointZMod_11, lab, zModEqX_3] at h₀
  have h₁ := zModFinrankIdentity h hG hq g
  rw [b₀, e₀, zModEqAdd_4] at h₁
  have h₂ := zModFinrankIdentity_2 h hG hq g
  rw [b₁, e₁] at h₂
  exact aevalEqAlgebraMap h hG hq.isBoundedWeight hP h₀ h₁ h₂ (add_zero _) (by rw [add_zero]) hs

theorem mvPolynomialOnePoint (hq : O.Lift c γ q) (s : ZMod p) :
    let u := (q (eXImpl p j) ⊞₂ q (mvPolynomialInProof_12 p j)) ⊞₂ onePointZMod_11 q (fun E => c • G.up (j + 1) E) 1 s
    u ∈ subInProof_15 G 1 ∧
      O.embed u = O.Z.F (γ + γ) (contDiffAtInProof j s) ⊞₂ O.Z.F γ (contDiffAtInProof j OnePoint.infty) ⊞₂ (c + c) • V' O 1 := by
  intro u
  obtain ⟨affineInProof, setoidInProof_20, ind⟩ := indepIff.1 (zModInfty (submoduleZModFinrankIdentity_4 (1 : stableGLModPow p j))
    (s : OnePoint (ZMod p))).1
  have rangeConst := O.liftGtAdd h hG c
  have hqqImpl := hq.box h hG hq
  have shift := Le.valuationLeSize hq.isCenteredEquivariant.eqv hq.isCenteredEquivariant.eqv (hq.mono h hG hq le_rfl fun _ _ => le_rfl) s.val
    (submoduleZModFinrankIdentity_4 1)
  simp only [nsmul_eq_mul] at shift
  have swap := (distIdentity_2 ind (hq.isCenteredEquivariant.isCentered _ affineInProof) (hq.isCenteredEquivariant.isCentered _ affineInProof) (hqqImpl.isCenteredEquivariant.isCentered _ affineInProof)
    (hq.isCenteredEquivariant.eqv.aevalEqU affineInProof) (hq.isCenteredEquivariant.eqv.aevalEqU affineInProof) (hq.isCenteredEquivariant.eqv.aevalEqU setoidInProof_20) (rangeConst.isCenteredEquivariant.eqv.aevalEqU setoidInProof_20)).2.2
  have e : u = onePointZMod_11 (fun E => q E ⊞₂ q E) (fun E => q E ⊞₂ c • G.up (j + 1) E) 1 s := by
    show (q (eXImpl p j) ⊞₂ q (mvPolynomialInProof_12 p j)) ⊞₂ _ = _
    rw [← shift]
    exact swap
  obtain ⟨hu, hgr⟩ := finsuppSingleEqMatrixIdentity h hG hqqImpl (hq.box h hG rangeConst) 1 s
  rw [e, hgr, add_zero]
  exact ⟨LevelLift.xMembership_3 hu, rfl⟩

theorem distLeCard_10 (s : ZMod p) :
    let γ := (lo η l).toNNReal • windowIndicator η l
    dist (aevalIdentity_3 O γ 1 (onePointZMod_26 p) s) (O.Z.F (γ + γ) (contDiffAtInProof j s) ⊞₂ O.Z.F γ (contDiffAtInProof j OnePoint.infty)) ^ 2 ≤
      2 * (η * l) ^ 2 * windowMass η := by
  intro γ
  have hValuePos_3 := h.eta_pos
  have hLtInProof := h.eta_lt
  have l2Impl := h.expLeY
  have hγ : IsBoundedWeight p γ := (indicatorBase_2 η l).smul _
  have ratio : 1 ≤ (1 + η / 2) / (1 - η / 4) := by rw [le_div_iff₀ (by linarith)]; linarith
  have finsuppStrictBound : 0 ≤ windowMass η := Real.log_nonneg ratio
  have hk : 2 * Real.exp (windowMass η) ≤ ((onePointZMod_26 p).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
    rw [cardIdentity_21, windowMass, Real.exp_log (by linarith), NNReal.coe_one, mul_one, ← mul_div_assoc,
      div_le_iff₀ (by linarith)]
    push_cast
    linarith
  have e : ∀ μ, (γ μ : ℝ) = lo η l * (1 : ℝ≥0) * windowIndicator η l μ := fun μ => by
    simp [γ, Real.coe_toNNReal _ (valuePos_9 h).le]
  have pa := fun μ => mulIdentity_113 h le_rfl hk e μ
  have bound : ∀ {a a' d}, d ≠ 0 → IsBoundedWeight p a → IsBoundedWeight p a' →
      (∀ μ, |(a μ : ℝ) - a' μ| = |(μ - lo η l) * (windowIndicator η l μ : ℝ)|) →
      dist (O.Z.F a d) (O.Z.F a' d) ^ 2 ≤ (η * l) ^ 2 * windowMass η := fun hd ha ha' eq => by
    have b := distLeReal O.Z (O.castGtNeSec h hG) h hd ha ha' (c := η * l)
      (mul_pos hValuePos_3 (by linarith)).le fun μ _ => (eq μ).trans_le <| by
      by_cases hw : μ ∈ window η l
      · rw [indicatorBaseEqOne hw, NNReal.coe_one, mul_one, mul_one, abs_of_nonneg (by linarith [hw.1])]
        linarith [hw.2, mul_pos hValuePos_3 (by linarith : (0 : ℝ) < l),
          show hiEnd η l - lo η l = 3 * η * l / 4 by simp only [hiEnd, lo]; ring]
      · simp [indicatorBaseEqZero hw]
    simpa [mul_pow, Real.sq_sqrt finsuppStrictBound] using pow_le_pow_left₀ dist_nonneg b 2
  have hd := linearIndependentZMod_4 (linearIndependentZMod (1 : stableGLModPow p j)) (s : OnePoint (ZMod p))
  rw [aevalIdentityEqCard (O := O) hγ 1 (onePointZMod_26 p) (fun μ _ => (pa μ).1) (s : OnePoint (ZMod p))]
  have finsuppEqAdd := distIdentity_33 O.Z hd (smulMeasurableRealToNNReal hγ (onePointZMod_26 p).card) (indicatorMeasurableSetSingleton hγ)
    (hγ.add hγ) hγ
  refine (le_of_eq finsuppEqAdd).trans
    ((add_le_add (bound (hd.ne_zero 0) (smulMeasurableRealToNNReal hγ _) (hγ.add hγ) fun μ => ?_)
      (bound (hd.ne_zero 1) (indicatorMeasurableSetSingleton hγ) hγ fun μ => ?_)).trans (le_of_eq (by ring)))
  · rw [(pa μ).2.1, Pi.add_apply, NNReal.coe_add, e μ, cardIdentity_21, ← abs_neg]
    congr 1
    push_cast
    ring
  · rw [(pa μ).2.2, e μ]
    congr 1
    push_cast
    ring

theorem toNNRealDist_2 (hq : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • windowIndicator η l) q) (s : ZMod p) :
    let y : PrimePowerFiltrationRule W (j + 1) := fun E => (lo η l).toNNReal • G.up (j + 1) E
    dist (frobeniusLimit p (onePointZMod_3 p)
        (onePointZMod_8 (q (eXImpl p j)) (q (fun ω => eXImpl p j ω + mvPolynomialInProof_12 p j ω) ⊞₂ y (mvPolynomialInProof_12 p j)) (q (mvPolynomialInProof_12 p j))) (onePointEmbedding p s))
      ((q (eXImpl p j) ⊞₂ q (mvPolynomialInProof_12 p j)) ⊞₂ onePointZMod_11 q y 1 s) ^ 2 ≤ 2 * (η * l) ^ 2 * windowMass η := by
  intro y
  have hγ : IsBoundedWeight p ((lo η l).toNNReal • windowIndicator η l) := (indicatorBase_2 η l).smul _
  obtain ⟨m₁, g₁⟩ := mvPolynomialMid h hG hq (s := onePointEmbedding p (s : OnePoint (ZMod p))) (Or.inr ⟨_, rfl⟩)
  obtain ⟨m₂, g₂⟩ := mvPolynomialOnePoint h hG hq s
  rw [← O.distIdentity_38 h hG m₁ m₂, g₁, g₂, aevalIdentityIdentity_23]
  have T := OnePointIcoTheory.starIdentity O h hG 1
  rw [T.distBound (aevalIdentity_75 (O := O) h hG hγ 1 (onePointZMod_26 p) s) (T.boxOnePoint
    (memInProof O h hG 1 (hγ.add hγ) (matrixIdentityNeZero 1 (s : OnePoint (ZMod p))))
    (memInProof O h hG 1 hγ (matrixIdentityNeZero 1 OnePoint.infty)))]
  exact distLeCard_10 h hG s

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.InftyIsDenseTheory
