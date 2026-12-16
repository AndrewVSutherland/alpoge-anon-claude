import P.DiophantineApplications.TwoAdicOcticApproximation.ForallSpeed

namespace Arithmetic.TwoAdicEighthPowers
open Arithmetic.FourTermSeventhPowers

namespace submoduleCompletion
variable {κ : Type} [Field κ] {G : submoduleCompletion κ} {t : κ}

theorem logLeMul {X y y' : κ} (hX : G.H t 4 X) (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : t ^ 3 * X = t ^ 7 * y + y') :
    ∃ n1 ∈ G.C, ∃ n2Impl ∈ G.C, X = n1 * t ^ 4 + n2Impl := by
  have e1 : y' = t ^ 3 * (X + t ^ 4 * y) := by linear_combination -e - t ^ 7 * y * G.two
  have g1 : G.H t 7 (X + t ^ 4 * y) := (hX.add (H.sumIffAeval.pow 4 |>.mul hy)).mono (by norm_num)
  have h0 : G.H t 0 (X + t ^ 4 * y) := equivEqZero (n := 3) (j := 0) (topInProof_8 3) g1 hy' e1
  have e3Impl : X + (X + t ^ 4 * y) = t ^ 4 * y := by linear_combination X * G.two
  have hy0 : G.H t 0 y := equivEqZero (n := 4) (j := 0) (topInProof_8 4) hy ((hX.add h0).mono (by norm_num)) e3Impl
  exact ⟨y, hy0.toC, X + t ^ 4 * y, h0.toC, by linear_combination -(t ^ 4 * y) * G.two⟩

theorem powIdentity_334 {r1 r2 μ y y' : κ} (hr1 : G.H t 2 r1) (hr2Impl : G.H t 2 r2) (twoInProof : μ ∈ G.C) (hy : G.H t 3 y)
    (hy' : G.H t 3 y') (e : t ^ 3 * (μ * t ^ 2 + r1 + t ^ 2 * r2) = t ^ 7 * y + y') :
    ∃ j ∈ G.C, ∃ n1 ∈ G.C, ∃ n2Impl ∈ G.C, r1 = j * t ^ 2 + n2Impl ∧ r2 = n1 * t ^ 2 + (j + μ) := by
  have mvPolynomialInl : G.H t 4 (μ * t ^ 2 + r1 + t ^ 2 * r2) :=
    ((((H.comapIdentity twoInProof).mul (H.sumIffAeval.pow 2)).add hr1).add ((H.sumIffAeval.pow 2).mul hr2Impl)).mono (by norm_num)
  obtain ⟨n1, d1, n2Impl, d2, eXImpl⟩ := logLeMul mvPolynomialInl hy hy' e
  have e1 : r1 + n2Impl = t ^ 2 * (n1 * t ^ 2 + r2 + μ) := by
    linear_combination eXImpl + (n2Impl - t ^ 2 * r2 - μ * t ^ 2) * G.two
  have g2 : G.H t 4 (n1 * t ^ 2 + r2 + μ) := ((((H.comapIdentity d1).mul (H.sumIffAeval.pow 2)).add hr2Impl).add (H.comapIdentity twoInProof)).mono (by norm_num)
  have hj := (equivEqZero (n := 2) (j := 0) (topInProof_8 2) g2 ((hr1.add (H.comapIdentity d2)).mono (by norm_num)) e1).toC
  exact ⟨_, hj, n1, d1, n2Impl, d2, by linear_combination e1 - n2Impl * G.two,
    by linear_combination -(n1 * t ^ 2 + μ) * G.two⟩
end submoduleCompletion

theorem addLeMax_19 (p q : ℝ) : mvPolynomialInProof_3 p * mvPolynomialInProof_3 q = mvPolynomialInProof_3 (p + q) := by
  unfold mvPolynomialInProof_3; rw [← Real.rpow_add two_pos]; congr 1; ring

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
local notation "A" => subringInProof_32 K t
local notation "T" => sumIffAeval K t

namespace RealDepData
variable (C : RealDepData K t)
include C

theorem subgroupEquivEqPow_3 {k₀ k k' : A} (c0 : addSubgroupLam k₀) (matrixInProof_23 : addSubgroupLam k) (computableInProof_146 : addSubgroupLam k') :
    ∃ y y', subgroupEquiv 3 y ∧ subgroupEquiv 3 y' ∧ k₀ * C.x * C.z ^ 9 - (T ^ 7 * y + y') =
      -((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z)) := by
  have mvPolynomialInProof_10 := C.mvPolynomialInProof_10
  have existsIsUnitFactorial := C.existsIsUnitFactorial
  have gp := C.gp
  have subgroupEquiv_8 := C.subgroupEquiv_8
  have subgroupEquiv_12 := C.subgroupEquiv_12
  refine ⟨-(C.z * (T * C.x' - C.x * C.t')) - k * T * (C.p - k₀ * C.x * C.z),
    C.x * C.z' + C.p - k' * (C.p - k₀ * C.x * C.z), by gg, by gg, ?_⟩
  linear_combination C.eighthPowerDifference

theorem subgroupEquivEqPow_4 {k₀ k k' : A} (c0 : addSubgroupLam k₀) (matrixInProof_23 : addSubgroupLam k) (computableInProof_146 : addSubgroupLam k') :
    ∃ y y', subgroupEquiv 3 y ∧ subgroupEquiv 3 y' ∧ k₀ * C.x ^ 9 * C.z - (T ^ 7 * y + y') =
      -((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z)) := by
  have mvPolynomialInProof_10 := C.mvPolynomialInProof_10
  have existsIsUnitFactorial := C.existsIsUnitFactorial
  have gp := C.gp
  have subgroupEquiv_8 := C.subgroupEquiv_8
  have subgroupEquiv_12 := C.subgroupEquiv_12
  refine ⟨-(C.z * (T * C.x' - C.x * C.t')) + T * C.p - (k + 1) * T * (C.p - k₀ * C.x * C.z),
    C.x * C.z' - (k' - 1) * (C.p - k₀ * C.x * C.z), by gg, by gg, ?_⟩
  linear_combination C.eighthPowerDifference + k₀ * C.x * C.z * C.eq

theorem oneInProof (k₀ k k' : A) (h1 : pairedWronskianRatio (C.z ^ 8 - k * T ^ 8 - k') ≤ mvPolynomialInProof_3 (7 / 4)) (h2 : pairedWronskianRatio (C.p - k₀ * C.x * C.z) ≤ mvPolynomialInProof_3 (3 / 2)) :
    pairedWronskianRatio (-((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z))) ≤ mvPolynomialInProof_3 (13 / 4) := by
  rw [nonnegativeIdentity]
  calc _ ≤ _ := primrecSuccNonneg_3 _ _
    _ ≤ mvPolynomialInProof_3 (7 / 4) * mvPolynomialInProof_3 (3 / 2) := mul_le_mul h1 h2 (isOfFinOrderLeSpan _) (mPos_2 _).le
    _ = mvPolynomialInProof_3 (13 / 4) := by rw [addLeMax_19]; norm_num

theorem mulLeAck_3 {k₀ k k' : A} (c0 : addSubgroupLam k₀) (matrixInProof_23 : addSubgroupLam k) (computableInProof_146 : addSubgroupLam k')
    (h1 : pairedWronskianRatio (C.z ^ 8 - k * T ^ 8 - k') ≤ mvPolynomialInProof_3 (7 / 4)) (h2 : pairedWronskianRatio (C.p - k₀ * C.x * C.z) ≤ mvPolynomialInProof_3 (3 / 2)) :
    (∃ y y', subgroupEquiv 3 y ∧ subgroupEquiv 3 y' ∧ pairedWronskianRatio (k₀ * C.x * C.z ^ 9 - (T ^ 7 * y + y')) ≤ mvPolynomialInProof_3 (13 / 4)) ∧
    ∃ y y', subgroupEquiv 3 y ∧ subgroupEquiv 3 y' ∧ pairedWronskianRatio (k₀ * C.x ^ 9 * C.z - (T ^ 7 * y + y')) ≤ mvPolynomialInProof_3 (13 / 4) := by
  obtain ⟨y, y', g, g', e⟩ := C.subgroupEquivEqPow_3 c0 matrixInProof_23 computableInProof_146
  obtain ⟨u, u', f, f', e'⟩ := C.subgroupEquivEqPow_4 c0 matrixInProof_23 computableInProof_146
  exact ⟨⟨y, y', g, g', by rw [e]; exact C.oneInProof k₀ k k' h1 h2⟩, u, u', f, f', by rw [e']; exact C.oneInProof k₀ k k' h1 h2⟩
end RealDepData

end Arithmetic.TwoAdicEighthPowers
