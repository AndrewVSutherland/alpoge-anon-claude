import P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion

section

open scoped NNReal
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace ArithmeticCondition_77

section Cone
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem matrixIdentity_15 (x y : X) : conePairing x (x ⊞₂ y) = radius x ^ 2 + conePairing x y := by
  rw [conePairing, powEqMatrix, distIdentity_4, conePairing]; ring

theorem distIdentity_90 (x y : X) : dist (x ⊞₂ y) ((2 : ℝ≥0) • x) ^ 2 = dist x y ^ 2 := by
  rw [integrableOnEqIoi, integrableOnEqIoi x y, powEqMatrix, valuationIdentity_3, matrixIdentity_2, matrixIdentity (x ⊞₂ y) x,
      matrixIdentity_15]
  push_cast; ring
end Cone

section Span
variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {Γ Δ : Type}

theorem distIdentity_65 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {a b : W.M.F} (ha : IsPolarToInvariants a)
    (hb : IsPolarToInvariants b)
    (hab : IsPolarToInvariants (a ⊞₂ b)) (fa : IsFixedByStabilizer Z a) (fb : IsFixedByStabilizer Z b) {x x' y y' : W.M.F}
    (hx : x ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hx' : x' ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hy : IsFixedByStabilizer Z' y) (hy' : IsFixedByStabilizer Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧ conePairing (x ⊞₂ y) (x' ⊞₂ y') =
        conePairing x x' + conePairing y y' := by
  obtain ⟨B, hB, hB'⟩ := h.rangeIdentity
  have flat := smulBoxIdentityGe a b
  refine (distIdentity_23 (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ hx hx' (hy.existsMvPolynomialAeval hB')
      (hy'.existsMvPolynomialAeval hB')).imp_right And.left
  rintro _ ⟨c, d, rfl⟩
  exact ⟨isClosedMatrixCondition ha hb hab (fun q hq =>
      ⟨ha.matrixEqZero_10 (fa.monoSubsetUnionLeft h.1) hq, hb.matrixEqZero_10 (fb.monoSubsetUnionLeft h.1) hq⟩) c d,
    (subringIsClosed B).1.box _ ((subringIsClosed B).1.smul c _ (fa.on hB)) _ ((subringIsClosed B).1.smul d _ (fb.on hB))⟩
end Span

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n j : ℕ} {η l : ℝ}

omit [Fact p.Prime] in
theorem submoduleIndepToFunGt_2 {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables E₁ E₂)) :
    IsUniformLocal (pairVariables (fun ω => -E₂ ω) (isHomogeneousMemAlgebraMap E₁ E₂ 0)) := by
  have := ExportDependsOnTheory.submoduleIndep h
    { toFun := fun q => (-q.2, q.1), invFun := fun q => (q.2, -q.1),
      left_inv := fun q => by simp, right_inv := fun q => by simp }
  convert this using 1
  funext ω
  simp [isHomogeneousMemAlgebraMap, pairVariables]

theorem lamSubmoduleInd {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables E₁ E₂)) :
    IsUniformLocal (pairVariables E₂ (isHomogeneousMemAlgebraMap E₁ E₂ (-1))) ∧ IsUniformLocal (pairVariables (isHomogeneousMemAlgebraMap E₁ E₂ 0) (isHomogeneousMemAlgebraMap E₁ E₂ (-1))) := by
  obtain ⟨hComapEqHB, lamSubmodule, ind⟩ := indepIff.1 (SrcSubMembershipConstSrcData.shiftZMod h (-1))
  obtain ⟨powMemMem, indA⟩ := DependsOnIndATheory.shift lamSubmodule ind.symm fun c => c
  have e : (fun ω => E₂ ω + isHomogeneousMemAlgebraMap E₁ E₂ (-1) ω) = isHomogeneousMemAlgebraMap E₁ E₂ 0 := funext fun ω => by simp [isHomogeneousMemAlgebraMap]
  rw [e] at powMemMem indA
  exact ⟨indepIff.2 ⟨lamSubmodule, hComapEqHB, ind.symm⟩, indepIff.2 ⟨powMemMem, hComapEqHB, indA⟩⟩

variable (T : TowerConstantsImpl W n l η)

theorem addIdentity_357 (hj : j < n) (hle : Le (T.G j) (T.G (j + 1)))
    (hU : IsCenteredEquivariant fun E => T.G (j + 1) E ⊞₂ T.G j E)
    (hAddGt : Le (fun E => T.G (j + 1) E ⊞₂ T.G j E) fun E => T.G (j + 1) E ⊞₂ T.G j E)
    {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂)) (σ : ℤ) :
    aevalNeIdeal T j E₁ E₂ 0 ⊞₂ aevalNeIdeal T j E₁ E₂ (-1) =
      toNNRealSubmodule_2 η l • ((T.G (j + 1) (isHomogeneousMemAlgebraMap E₁ E₂ σ) ⊞₂ T.G j (isHomogeneousMemAlgebraMap E₁ E₂ σ)) ⊞₂
              (T.G (j + 1) E₂ ⊞₂ T.G j E₂)) := by
  set U : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F := fun E => T.G (j + 1) E ⊞₂ T.G j E
  set A := isHomogeneousMemAlgebraMap E₁ E₂ 0
  set B := isHomogeneousMemAlgebraMap E₁ E₂ (-1)
  obtain ⟨algebraMapInProof_155, hAB⟩ := lamSubmoduleInd hE
  obtain ⟨u₁, lamSubmodule, -⟩ := indepIff.1 hE
  obtain ⟨powMemMem, hComapEqHB, hHBIdentity⟩ := indepIff.1 hAB
  have h₀ : T.G (j + 1) A ⊞₂ T.G j E₂ = T.G (j + 1) A ⊞₂ T.G j B := by
    have := hle _ _ (submoduleIndepToFunGt_2 hE)
    rw [T.hLe_22 j hj.le E₂ lamSubmodule] at this
    rw [boxMidIdentityEq, ← this, boxMidIdentityEq]
    congr 2
    funext ω
    simp [B, isHomogeneousMemAlgebraMap]; ring
  have h₁ : T.G (j + 1) B ⊞₂ T.G j E₂ = T.G (j + 1) B ⊞₂ T.G j A := by
    have := hle _ _ algebraMapInProof_155
    rw [boxMidIdentityEq, ← this, boxMidIdentityEq]
    congr 2
    funext ω
    simp [A, isHomogeneousMemAlgebraMap]
  have h₂ := (distIdentity_2 hHBIdentity ((T.eqvReflSubmoduleMatrix (j + 1) hj).isCentered A powMemMem) ((T.eqvReflSubmoduleMatrix j hj.le).isCentered A powMemMem)
      (hU.isCentered A powMemMem)
    ((T.eqvReflSubmoduleMatrix (j + 1) hj).eqv.aevalEqU powMemMem) ((T.eqvReflSubmoduleMatrix j hj.le).eqv.aevalEqU powMemMem) ((T.eqvReflSubmoduleMatrix j hj.le).eqv.aevalEqU hComapEqHB)
    ((T.eqvReflSubmoduleMatrix (j + 1) hj).eqv.aevalEqU hComapEqHB)).2.2
  have h₃ : U A ⊞₂ U B = U E₂ ⊞₂ U B := by
    rw [← hAddGt _ _ algebraMapInProof_155]
    congr 2
    funext ω
    simp [A, isHomogeneousMemAlgebraMap]
  have step : ∀ t : ℤ, U (isHomogeneousMemAlgebraMap E₁ E₂ (t + 1)) ⊞₂ U E₂ = U (isHomogeneousMemAlgebraMap E₁ E₂ t) ⊞₂ U E₂ := fun t => by
    rw [← hAddGt _ _ (SrcSubMembershipConstSrcData.shiftZMod hE t)]
    congr 2
    funext ω
    simp [isHomogeneousMemAlgebraMap]; ring
  have shift : ∀ m : ℤ, U (isHomogeneousMemAlgebraMap E₁ E₂ (σ + m)) ⊞₂ U E₂ = U (isHomogeneousMemAlgebraMap E₁ E₂ σ) ⊞₂ U E₂ := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [← add_assoc, step, ih]
    | pred m ih => rw [← ih, ← step, show σ + (-(m : ℤ) - 1) + 1 = σ + -(m : ℤ) by ring]
  have hσ := shift (-1 - σ)
  rw [add_sub_cancel] at hσ
  simp only [aevalNeIdeal, TranscendentalAevalCondition.lab, TranscendentalAevalCondition.addIdentity_35]
  rw [← boxIdentity, h₀, h₁, boxMidIdentityEq (T.G (j + 1) B), h₂, boxMidIdentityEq (T.G j B)]
  change toNNRealSubmodule_2 η l • (U A ⊞₂ U B) = toNNRealSubmodule_2 η l • (U (isHomogeneousMemAlgebraMap E₁ E₂ σ) ⊞₂ U E₂)
  rw [h₃, boxMidIdentityEq, hσ]
end Tower

end ArithmeticCondition_77

theorem unfoldCons : ArithmeticCondition_77 := by
  unfold ArithmeticCondition_77 PrimeNeZeroCondition_38
  intro cons p _ _ submoduleInProof_29 n j η l S E₁ E₂ σ hparImpl hToAIdentity hj hE
  obtain ⟨hle, hU, hAddGt⟩ := cons S hparImpl hToAIdentity hj
  obtain ⟨affineInProof, lamSubmodule, iL⟩ := indepIff.1 (SrcSubMembershipConstSrcData.shiftZMod hE σ)
  rw [ArithmeticCondition_77.addIdentity_357 S.T hj hle hU hAddGt hE σ]
  simp only [aevalNeIdeal, TranscendentalAevalCondition.lab, TranscendentalAevalCondition.addIdentity_35]
  have hlo : 0 ≤ lo η l := by
    rw [lo]; nlinarith [hparImpl.eta_lt, hparImpl.two_le_l, hparImpl.eta_pos]
  have hw : 0 ≤ windowMass η := by linarith [hparImpl.expBound_2.1, hparImpl.eta_pos]
  have hN : ((toNNRealSubmodule_2 η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ hlo
  have sumLeMul := (S.T.hPowEqMul (j + 1) hj _ affineInProof).1
  have nb := (S.T.hPowEqMul j hj.le _ affineInProof).1
  have n₀ := (S.T.hPowEqMul j hj.le _ lamSubmodule).1
  have n₁ := (S.T.hPowEqMul (j + 1) hj _ lamSubmodule).1
  have hDistIdentity_8 : dist (S.T.G j (isHomogeneousMemAlgebraMap E₁ E₂ σ)) (S.T.G (j + 1) (isHomogeneousMemAlgebraMap E₁ E₂ σ)) ^ 2 = windowMass η := by
    simpa [toNNRealInProof_10] using (S.T.toNNRealEqPow j hj 0 ⟨le_rfl, zero_le_one⟩ _ affineInProof).2.2
  have d₀ : dist (S.T.G j E₂) (S.T.G (j + 1) E₂) ^ 2 = windowMass η := by
    simpa [toNNRealInProof_10] using (S.T.toNNRealEqPow j hj 0 ⟨le_rfl, zero_le_one⟩ _ lamSubmodule).2.2
  have span := fun x x' y y' : S.W.M.F => ArithmeticCondition_77.distIdentity_65 (x := x) (x' := x') (y := y)
      (y' := y') iL ((S.T.eqvReflSubmoduleMatrix (j + 1) hj).isCentered _ affineInProof) ((S.T.eqvReflSubmoduleMatrix j hj.le).isCentered _ affineInProof)
    (hU.isCentered _ affineInProof) ((S.T.eqvReflSubmoduleMatrix (j + 1) hj).eqv.aevalEqU affineInProof) ((S.T.eqvReflSubmoduleMatrix j hj.le).eqv.aevalEqU affineInProof)
  have f₀ := (S.T.eqvReflSubmoduleMatrix j hj.le).eqv.aevalEqU lamSubmodule
  have fU := hU.eqv.aevalEqU lamSubmodule
  have hq : sumIdentity_16 η l j ^ 2 = lo η l ^ 2 * ((2 * j + 1) * windowMass η) := by
    rw [sumIdentity_16, mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · rw [matrixIdentity_9, (span _ _ _ _ ⟨1, 0, by simp⟩ ⟨1, 1, by simp⟩ f₀ fU).2, ArithmeticCondition_77.matrixIdentity_15,
      boxMidIdentityEq (S.T.G (j + 1) E₂), ArithmeticCondition_77.matrixIdentity_15, conePairing, conePairing, hN, hq, sumLeMul, nb, n₀, n₁, dist_comm,
          hDistIdentity_8, d₀]
    push_cast
    ring
  · rw [smul_smul (2 : ℝ≥0) (toNNRealSubmodule_2 η l), mul_comm (2 : ℝ≥0), ← smul_smul, RadialMetricAction.distIdentity, boxIdentity,
        mul_pow,
      (span _ _ _ _ ⟨1, 1, by simp⟩ ⟨2, 0, by simp⟩ fU ((submoduleMatrixIsClosed E₂).1.smul 2 _ f₀)).1,
          ArithmeticCondition_77.distIdentity_90,
      boxMidIdentityEq (S.T.G (j + 1) E₂), ArithmeticCondition_77.distIdentity_90, hN, dist_comm, hDistIdentity_8, d₀]
    ring
end Arithmetic.E.WidthExponentTheory

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition (existsIdealMvPolynomial)

namespace ArithmeticCondition_101

section Cone
variable {X : Type*} [MetricSpace X] [RadialMetricAction X]

theorem distBound_15 (x y : X) : radius x ≤ radius y + dist x y := by
  unfold radius
  linarith [dist_triangle x y 0]

variable [IsCompleteCAT0 X]

theorem distBound_78 (h q V : X) (W : ℝ≥0) :
    dist h (W • q ⊞₂ V) ^ 2 ≤ dist h V ^ 2 - 2 * W * conePairing h q + W ^ 2 * radius q ^ 2 + 2 * W * conePairing
        q V := by
  have h₁ := matrixBound h (W • q) V
  rw [matrixIdentity_2] at h₁
  have h₂ := powEqMatrix (W • q) V
  rw [valuationIdentity_3, matrixIdentity_4, mul_pow] at h₂
  rw [integrableOnEqIoi, integrableOnEqIoi, h₂]
  linarith

theorem spanLeCard (x y : X) {ν : ℝ} (hν : 0 ≤ ν) (hx : radius x = ν) (hy : radius y = ν) : radius (x ⊞₂ y) ≤
    2 * ν := by
  have h₁ := powEqMatrix x y
  have h₂ := (le_abs_self _).trans (matrixLeMul x y)
  rw [hx, hy] at h₁ h₂
  nlinarith [valueNonneg (x ⊞₂ y)]

end Cone

theorem xLeSqrt {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem sqrtBound {t u L K : ℝ} (ht : 10 ^ 6 ≤ t) (htu : t * u = 1) (hK : t ^ 7 ≤ K)
    (hK' : K ≤ t ^ 7 + 1)
    (hL : t ^ 20 / 2 ≤ L) : 0 < u ∧ u ≤ 1 ∧ 1 ≤ K * u ^ 7 ∧ 10 ^ 6 ≤ K ∧ 44 * K ≤ L * u ^ 3 ∧
        44 * K ≤ L * u := by
  have ht1Impl : (1 : ℝ) ≤ t := by linarith
  have hu0 : 0 < u := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have h7 : t ≤ t ^ 7 := by simpa using pow_le_pow_right₀ ht1Impl (show 1 ≤ 7 by norm_num)
  have h10Impl : t ≤ t ^ 10 := by simpa using pow_le_pow_right₀ ht1Impl (show 1 ≤ 10 by norm_num)
  have hKu : 1 ≤ K * u ^ 7 := by
    have := mul_le_mul_of_nonneg_right hK (pow_nonneg hu0.le 7)
    rwa [← mul_pow, htu, one_pow] at this
  have hL3 : 44 * K ≤ L * u ^ 3 := by
    have e : t ^ 20 * u ^ 3 = t ^ 7 * t ^ 10 := by
      rw [show t ^ 20 = t ^ 7 * t ^ 10 * t ^ 3 by ring, mul_assoc, ← mul_pow, htu, one_pow, mul_one]
    have := mul_le_mul_of_nonneg_right hL (pow_nonneg hu0.le 3)
    have depInProof_132 : 88 * t ^ 7 ≤ t ^ 7 * t ^ 10 / 2 := by nlinarith
    nlinarith
  have hu3 : u ^ 3 ≤ u := by nlinarith [pow_pos hu0 2]
  have hL0Impl : 0 ≤ L := by nlinarith [pow_pos hu0 3]
  exact ⟨hu0, hu1, hKu, by linarith, hL3, hL3.trans (mul_le_mul_of_nonneg_left hu3 hL0Impl)⟩

theorem powLeSubmonoid_2 {u L K ν D μ S submonoidInProof_37 submonoidInProof_10 closedBallMembership : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hK : 10 ^ 6 ≤ K)
    (hM3 : 44 * K ≤ L * u ^ 3) (hM : 44 * K ≤ L * u) (hMulBound_55 : L * u / 2 ≤ ν) (hLBound_5 : ν ≤ L)
    (hD0 : 0 ≤ D)
    (hD : D ≤ 2 * (L * u) ^ 2) (hμ : ν - 3 * u ≤ μ) (hS : (2 + K / 2) * ν - (K + 2) * (6 * u) ≤ S)
    (hγ : μ * (S - D / (ν - 1)) ≤ submonoidInProof_37) (hq : submonoidInProof_37 - submonoidInProof_10 ≤ closedBallMembership * (3 * u)) (hAddBound_20 : closedBallMembership ≤ (2 + K / 2) * ν) :
    (2 + K / 2) * ν ^ 2 - D - L ^ 2 * u ^ 4 ≤ submonoidInProof_10 := by
  set M := L * u with hMdefImpl
  set δ := D / (ν - 1) with hδ
  have onePoint_34 : 2 ≤ ν := by nlinarith
  have hMulEqAdd_9 : ν * δ = D + δ := by
    rw [hδ]
    field_simp [show ν - 1 ≠ 0 by linarith]
    ring
  have hValueNonneg : 0 ≤ δ := div_nonneg hD0 (by linarith)
  have hDistEqBy_3 : δ ≤ 8 * M := by
    rw [hδ, div_le_iff₀ (by linarith)]
    nlinarith
  set k := 2 + K / 2 with hk
  set B := k * ν - (K + 2) * (6 * u) - δ with hB
  have hB0 : 0 ≤ B := by
    have h1 : K * M / 4 ≤ k * ν := by nlinarith
    have h2 : (K + 2) * (6 * u) ≤ 18 * K := by nlinarith
    nlinarith
  have topInProof_63 : B ≤ k * ν := by nlinarith
  have hμ0 : 0 ≤ μ := by nlinarith
  have e1 : μ * B ≤ submonoidInProof_37 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hμ0) hγ
  have e2 : (ν - 3 * u) * B ≤ μ * B := mul_le_mul_of_nonneg_right hμ hB0
  have e3Impl : 3 * u * B ≤ 3 * u * (k * ν) := mul_le_mul_of_nonneg_left topInProof_63 (by linarith)
  have e4 : closedBallMembership * (3 * u) ≤ k * ν * (3 * u) := mul_le_mul_of_nonneg_right hAddBound_20 (by linarith)
  have e5 : (K + 2) * (6 * u) * ν ≤ (K + 2) * (6 * u) * L :=
      mul_le_mul_of_nonneg_left hLBound_5 (by positivity)
  have e6 : 6 * u * k * ν ≤ 6 * u * k * L := mul_le_mul_of_nonneg_left hLBound_5 (by positivity)
  have e7Impl : 44 * K * M ≤ L * u ^ 3 * M := mul_le_mul_of_nonneg_right hM3 (by linarith)
  have e8 : L * u ^ 3 * M = L ^ 2 * u ^ 4 := by rw [hMdefImpl]; ring
  have intermediateFieldIndepConditionMap : (K + 2) * (6 * u) * L + 8 * M + 6 * u * k * L ≤ 44 * K * M := by
    rw [hk, hMdefImpl]
    nlinarith [mul_pos hu0 (show 0 < L by nlinarith)]
  have expand : (ν - 3 * u) * B = k * ν ^ 2 - (K + 2) * (6 * u) * ν - (D + δ) - 3 * u * B := by
    rw [← hMulEqAdd_9, hB]; ring
  nlinarith

theorem expBound_8 {t u L K A B : ℝ} (ht : 0 < t) (hu : u = t⁻¹) (hKu : 1 ≤ K * u ^ 7) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hA : A ^ 2 ≤ 2 * (K / 2) * (2 * L ^ 2 * u ^ 4)) 
    (hB : B ^ 2 ≤ 2 * L ^ 2 * u ^ 2) :
    (2 + K / 2)⁻¹ * (A + B) ≤ 3 * L * (u ^ 5 / √t + u ^ 8) := by
  have hu0 : 0 < u := hu ▸ inv_pos.2 ht
  have hs : (u ^ 5 / √t) ^ 2 = u ^ 11 := by
    rw [div_pow, Real.sq_sqrt ht.le, div_eq_mul_inv, ← hu]; ring
  have hs0 : 0 ≤ u ^ 5 / √t := by positivity
  set W := K / 2 with hW
  have hIsUnitEqBy : 1 / 2 ≤ W * u ^ 7 := by rw [hW]; linarith
  have hPolynomialGtAlgebraMap : 0 ≤ W := by positivity
  have hA' : A ≤ (2 + W) * (3 * L * (u ^ 5 / √t)) := by
    refine xLeSqrt (by positivity) (hA.trans ?_)
    rw [mul_pow, mul_pow, hs]
    have h1 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h2 : 2 * W * (2 * L ^ 2 * u ^ 4) ≤ 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) := by
      have := mul_le_mul_of_nonneg_left hIsUnitEqBy (show 0 ≤ 9 * L ^ 2 * u ^ 4 * W by positivity)
      nlinarith [sq_nonneg L, pow_pos hu0 4]
    have h3 : 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) = W ^ 2 * (3 * L) ^ 2 * u ^ 11 := by ring
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (3 * L) ^ 2 * u ^ 11 by positivity)
    nlinarith
  have hB' : B ≤ (2 + W) * (3 * L * u ^ 8) := by
    refine xLeSqrt (by positivity) (hB.trans ?_)
    have h1 : 1 / 4 ≤ (W * u ^ 7) ^ 2 := by nlinarith
    have h2 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 9 * L ^ 2 * u ^ 2 by positivity)
    have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 9 * L ^ 2 * u ^ 16 by positivity)
    nlinarith [sq_nonneg L, pow_pos hu0 2]
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

theorem evalIff {p n j : ℕ} {t η l : ℝ} (hR : ParWidthFactorialBoundTestData p n t η l) (hj : j < n) :
    0 < t⁻¹ ∧ t⁻¹ ≤ 1 / 2 ∧ 1 ≤ (sumIdentity_11 t : ℝ) * t⁻¹ ^ 7 ∧ 10 ^ 6 ≤ (sumIdentity_11 t : ℝ) ∧
    44 * (sumIdentity_11 t : ℝ) ≤ lo η l * t⁻¹ ^ 3 ∧ 44 * (sumIdentity_11 t : ℝ) ≤ lo η l * t⁻¹ ∧ 0 ≤ lo η l ∧
    lo η l * t⁻¹ / 2 ≤ sumIdentity_16 η l j ∧ sumIdentity_16 η l j ≤ lo η l ∧ 0 ≤ sumIdentity_22 η l ∧
    sumIdentity_22 η l ≤ lo η l ^ 2 * windowMass η + lo η l ^ 2 * t⁻¹ ^ 4 ∧ sumIdentity_22 η l ≤
        2 * (lo η l * t⁻¹) ^ 2 ∧
    windowMass η ≤ t⁻¹ ^ 2 ∧ sumIdentity_11 t + 2 ≤ p := by
  have subInProof : TranscendentalAevalCondition.AddMonoidAlgebraCondition η l := TranscendentalAevalCondition.subInProof hR.par.eta_pos hR.par.eta_lt (by linarith [hR.par.two_le_l])
  have htposImpl : (0 : ℝ) < t := by linarith [hR.factorialBound]
  have htu : t * t⁻¹ = 1 := mul_inv_cancel₀ htposImpl.ne'
  have hSumIdentityEqLeCeil : t ^ 7 ≤ (sumIdentity_11 t : ℝ) := Nat.le_ceil _
  have hSumIdentityEqCeilLtAddOne : (sumIdentity_11 t : ℝ) ≤ t ^ 7 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hLLeLam : t ^ 20 / 2 ≤ lo η l := le_trans (by linarith [hR.pow]) subInProof.mulBoundInProof_2
  obtain ⟨hu0, hu1, hKu, hK, hM3, hM⟩ := sqrtBound hR.factorialBound htu hSumIdentityEqLeCeil hSumIdentityEqCeilLtAddOne hLLeLam
  have hu2 : t⁻¹ ≤ 1 / 2 := by nlinarith [hR.factorialBound]
  have hw0 : t⁻¹ ^ 2 / 2 ≤ windowMass η := by
    calc t⁻¹ ^ 2 / 2 = η / 2 := by rw [hR.width]
      _ ≤ windowMass η := subInProof.hLe_7
  have hw1 : windowMass η ≤ t⁻¹ ^ 2 := by
    calc windowMass η ≤ η := subInProof.expBound_2
      _ = t⁻¹ ^ 2 := hR.width
  have hL0Impl : 0 ≤ lo η l := by nlinarith [pow_pos hu0 3]
  have hAddEqLeSqrtOfSqLe : t⁻¹ / 2 ≤ √((2 * j + 1) * windowMass η) :=
      Real.le_sqrt_of_sq_le (by nlinarith [pow_pos hu0 2])
  have hAddEqBy_90 : √((2 * j + 1) * windowMass η) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hjtImpl : 2 * (j : ℝ) + 1 ≤ 2 * t := by linarith [hR.order]
    have := mul_le_mul hjtImpl hw1 (by linarith) (by linarith)
    nlinarith
  have hMulBound_55 : lo η l * t⁻¹ / 2 ≤ sumIdentity_16 η l j := by
    have := mul_le_mul_of_nonneg_left hAddEqLeSqrtOfSqLe hL0Impl
    rw [sumIdentity_16]
    linarith
  have hLBound_5 : sumIdentity_16 η l j ≤ lo η l := by
    have := mul_le_mul_of_nonneg_left hAddEqBy_90 hL0Impl
    rw [sumIdentity_16]
    linarith
  have hD0 : 0 ≤ sumIdentity_22 η l := by
    have : 0 ≤ hiEnd η l - lo η l := by unfold hiEnd lo; nlinarith [hR.par.eta_pos, hR.par.two_le_l]
    exact mul_nonneg hL0Impl this
  have hDw : sumIdentity_22 η l ≤ lo η l ^ 2 * windowMass η + lo η l ^ 2 * t⁻¹ ^ 4 := by
    have h₁ := mul_le_mul_of_nonneg_left subInProof.len hL0Impl
    have h₂ : η * windowMass η ≤ t⁻¹ ^ 4 := by
      have e : η * windowMass η = t⁻¹ ^ 2 * windowMass η := congrArg (· * windowMass η) hR.width
      rw [e]
      nlinarith [pow_pos hu0 2]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (lo η l))
    rw [sumIdentity_22]
    nlinarith
  have hD : sumIdentity_22 η l ≤ 2 * (lo η l * t⁻¹) ^ 2 := by
    have : lo η l ^ 2 * windowMass η ≤ lo η l ^ 2 * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hw1 (sq_nonneg _)
    have : lo η l ^ 2 * t⁻¹ ^ 4 ≤ lo η l ^ 2 * t⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hu0 2]) (sq_nonneg _)
    nlinarith
  have hKpImpl : sumIdentity_11 t + 2 ≤ p := by
    have memComplSingletonIff : t ^ 7 ≤ t ^ 20 := pow_le_pow_right₀ (by linarith [hR.factorialBound]) (by norm_num)
    have h3 : (3 : ℝ) ≤ t ^ 7 := by linarith
    have : (sumIdentity_11 t : ℝ) + 2 ≤ p := by linarith [hR.pow, hR.par.lp]
    exact_mod_cast this
  exact ⟨hu0, hu2, hKu, hK, hM3, hM, hL0Impl, hMulBound_55, hLBound_5, hD0, hDw, hD, hw1, hKpImpl⟩

end ArithmeticCondition_101

open ArithmeticCondition_101 in
theorem submoduleEvalIff : ArithmeticCondition_101 := by
  intro hT hH factorialInProof_9 factorialSubmodule sigmaInProof_5 p _ _ submoduleInProof_29 n j t η l S E₁ E₂ σ hR hF hj hE
  obtain ⟨hu0, hu2, hKu, hK, hM3, hM, hL0Impl, hMulBound_55, hLBound_5, hD0, hDw, hD, hw1, hKpImpl⟩ := evalIff hR hj
  have htposImpl : (0 : ℝ) < t := by linarith [hR.factorialBound]
  have hu1 : t⁻¹ ≤ 1 := by linarith
  set ν := sumIdentity_16 η l j with hν
  have onePoint_34 : 2 ≤ ν := by nlinarith
  set q := aevalNeIdeal S.T j E₁ E₂ with hq
  have evalEqZero_3 := (factorialSubmodule S hR hj hE).1
  obtain ⟨γ, μ, hγ⟩ := hT hR onePoint_34 evalEqZero_3
  have hDivEqMulInvIdentity : 3 / t = 3 * t⁻¹ := div_eq_mul_inv _ _
  have hμ : ν - 3 * t⁻¹ ≤ μ := by
    have := distBound_15 (q σ) (γ σ)
    rw [(evalEqZero_3 σ).1, (hγ σ).1, dist_comm] at this
    linarith [(hγ σ).2.1]
  set a : Fin (sumIdentity_11 t + 2) → S.W.M.F := fun v => ncardCard v • q (existsIdealMvPolynomial _ v) with ha
  have spanUniv_33 : ∀ v, (a v).firstMoment = 0 := fun v => by
    simp only [ha]
    rw [L2Filtration.mulIdentity_2, (evalEqZero_3 _).2.1, mul_zero]
  have htermImpl : ∀ v : Fin (sumIdentity_11 t + 2),
      (if (v : ℕ) < 2 then ν - 6 * t⁻¹ else ν / 2 - 6 * t⁻¹) ≤ μ - dist (a v) (γ (existsIdealMvPolynomial _ v)) := by
    intro v
    have hDetIdentityEqNormIdentity := hγ (existsIdealMvPolynomial _ v)
    have hqv := (evalEqZero_3 (existsIdealMvPolynomial _ v)).1
    simp only [ha, ncardCard]
    split_ifs with hvImpl
    · rw [one_smul, dist_comm]
      linarith [hDetIdentityEqNormIdentity.2.1]
    · have hh := hH (γ (existsIdealMvPolynomial _ v)) (q (existsIdealMvPolynomial _ v)) (3 / t) ν (by rw [dist_comm]; exact hDetIdentityEqNormIdentity.2.1)
          (by linarith)
        (by rw [hDetIdentityEqNormIdentity.1]; linarith)
      rw [hqv, hDetIdentityEqNormIdentity.1] at hh
      have : (3 / t) ^ 2 / ν ≤ 6 * t⁻¹ := by
        rw [div_le_iff₀ (by linarith), hDivEqMulInvIdentity]
        nlinarith
      linarith
  have hsum : (2 + (sumIdentity_11 t : ℝ) / 2) * ν - ((sumIdentity_11 t : ℝ) + 2) * (6 * t⁻¹) ≤
      ∑ v, (μ - dist (a v) (γ (existsIdealMvPolynomial _ v))) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun v _ => htermImpl v)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have two := factorialInProof_9 a (ν / 2) σ hKpImpl fun v hvImpl => by
    simp only [ha, ncardCard, show ¬ (v : ℕ) < 2 by omega, ite_false]
    rw [valuationIdentity_3, (evalEqZero_3 _).1]
    norm_num
    linarith
  have hV : a 0 ⊞₂ a 1 = q 0 ⊞₂ q (-1) := by simp [ha, ncardCard, existsIdealMvPolynomial]
  rw [hV] at two
  set V := q 0 ⊞₂ q (-1) with hVdef
  obtain ⟨hIntermediateFieldIdentity, hCombEqSubMem⟩ := sigmaInProof_5 S σ hR.par hF hj hE
  have hSupportIdentity_3 : radius V ≤ 2 * ν := spanLeCard _ _ (by linarith) (evalEqZero_3 0).1 (evalEqZero_3 (-1)).1
  obtain ⟨h, hh⟩ : ∃ h, h = hZImpl p (existsIdealMvPolynomial (sumIdentity_11 t + 2)) a σ := ⟨_, rfl⟩
  rw [← hh] at two
  rw [← hh]
  have hAddBound_20 : radius h ≤ (2 + (sumIdentity_11 t : ℝ) / 2) * ν := by
    have := distBound_15 h V
    linarith
  have hIq : conePairing h (γ σ) - conePairing h (q σ) ≤ radius h * (3 * t⁻¹) :=
    (matrixLeDist h (γ σ) (q σ)).trans (mul_le_mul_of_nonneg_left (hDivEqMulInvIdentity ▸ (hγ σ).2.1) (valueNonneg h))
  have hAevalNeZero_3 := (hγ σ).2.2 a spanUniv_33
  rw [← hh] at hAevalNeZero_3
  have hip := powLeSubmonoid_2 hu0 hu1 hK hM3 hM hMulBound_55 hLBound_5 hD0 hD hμ hsum hAevalNeZero_3 hIq hAddBound_20
  obtain ⟨W, hW⟩ : ∃ W : ℝ≥0, W = (sumIdentity_11 t : ℝ≥0) / 2 := ⟨_, rfl⟩
  have hWr : (W : ℝ) = (sumIdentity_11 t : ℝ) / 2 := by rw [hW]; push_cast; ring
  have hTSubsetIcc : disjointUnionImpl t = W + 2 := by rw [hW, disjointUnionImpl, add_comm]
  have hA := distBound_78 h (q σ) V W
  rw [(evalEqZero_3 σ).1, hIntermediateFieldIdentity, hWr] at hA
  have hA' : dist h (W • q σ ⊞₂ V) ^ 2 ≤ 2 * ((sumIdentity_11 t : ℝ) / 2) * (2 * lo η l ^ 2 * t⁻¹ ^ 4) := by
    have e1 := mul_le_mul_of_nonneg_left hip (show 0 ≤ (sumIdentity_11 t : ℝ) / 2 by positivity)
    have e2 : dist h V ^ 2 ≤ ((sumIdentity_11 t : ℝ) / 2 * ν) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (by linarith) 2
    have e3Impl := mul_le_mul_of_nonneg_left hDw (show 0 ≤ (sumIdentity_11 t : ℝ) / 2 by positivity)
    linarith
  have hB : dist V ((2 : ℝ≥0) • q σ) ^ 2 ≤ 2 * lo η l ^ 2 * t⁻¹ ^ 2 := by
    rw [hCombEqSubMem]
    linarith [mul_le_mul_of_nonneg_left hw1 (sq_nonneg (lo η l))]
  have hT0Impl : (0 : ℝ) < disjointUnionImpl t := by rw [hTSubsetIcc]; push_cast; positivity
  have isPreconnectedInProof_12 : ((disjointUnionImpl t : ℝ≥0) : ℝ) = 2 + (sumIdentity_11 t : ℝ) / 2 := by
    rw [hTSubsetIcc]; push_cast; rw [hWr]; ring
  have hdist : dist h (disjointUnionImpl t • q σ) ≤ dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ) := by
    rw [hTSubsetIcc, ← addIdentity_5]
    refine (dist_triangle _ (W • q σ ⊞₂ V) _).trans (add_le_add le_rfl ?_)
    simpa using distBound (W • q σ) V (W • q σ) ((2 : ℝ≥0) • q σ)
  calc dist ((disjointUnionImpl t)⁻¹ • h) (q σ) = ((disjointUnionImpl t)⁻¹ : ℝ≥0) * dist h (disjointUnionImpl t • q σ) := by
        conv_lhs => rw [← inv_smul_smul₀ (NNReal.coe_pos.1 hT0Impl).ne' (q σ)]
        rw [RadialMetricAction.distIdentity]
    _ ≤ ((disjointUnionImpl t)⁻¹ : ℝ≥0) * (dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ)) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
    _ ≤ 3 * lo η l * (arithmeticInProof_22 t + t⁻¹ ^ 8) := by
        rw [NNReal.coe_inv, isPreconnectedInProof_12, arithmeticInProof_22]
        exact expBound_8 htposImpl rfl hKu (by positivity) hL0Impl hA' hB

end Arithmetic.E.WidthExponentTheory

end

end
