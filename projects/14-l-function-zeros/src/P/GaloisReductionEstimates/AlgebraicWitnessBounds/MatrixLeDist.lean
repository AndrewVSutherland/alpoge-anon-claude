module
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field.OrderLinearOrderCondition
open ArithmeticProofFramework RadialMetricAction

variable {L : Type*} [CompleteRankLattice L]

theorem distLeAdd_33 (g : L2Filtration L → L2Filtration L) (hg : Isometry g) (prodMulDistribHprod : ∀ x x', g (x ⊞₂ x') = g x ⊞₂ g x')
    (h0 : g 0 = 0) {y u F subringInProof_4 : L2Filtration L} {o finiteIndexInProof_14 : ℝ} (ihInProof_2 : L2Filtration.IsOpposite F subringInProof_4) (hy : L2Filtration.PairingsCancelOnSteps F subringInProof_4 y)
    (hu : L2Filtration.PairingsCancelOnSteps F subringInProof_4 u) (constantHImpl : g F = F) (nonnegativeGt : conePairing y F = 0) (huF : conePairing u F = 0)
    (hdy : dist (g (y ⊞₂ F)) (y ⊞₂ F) ≤ o) (hdu : dist (g (u ⊞₂ F)) (u ⊞₂ F) ≤ o)
    (hyuImpl : conePairing y u ≤ conePairing u (g y) + finiteIndexInProof_14) :
    dist ((y ⊞₂ u) ⊞₂ F) (g ((y ⊞₂ u) ⊞₂ F)) ^ 2 ≤ 2 * finiteIndexInProof_14 + 2 * o * (radius ((y ⊞₂ u) ⊞₂ F) + radius u) := by
  obtain ⟨p, hp⟩ : ∃ p : L2Filtration L, p = (y ⊞₂ u) ⊞₂ F := ⟨_, rfl⟩
  rw [← hp]
  have sqrtLog_7 : ∀ x, radius (g x) = radius x := fun x => by
    unfold radius
    rw [← hg.dist_eq x 0, h0]
  have e1 : p = (y ⊞₂ F) ⊞₂ u := by
    rw [hp, boxMidIdentityEq y u, ihInProof_2.elimShiftEq hu hy, boxMidIdentityEq u]
  have e2 : p = y ⊞₂ (u ⊞₂ F) := by rw [hp, ihInProof_2.elimShiftEq hy hu]
  have hIsometry : g p = g y ⊞₂ g (u ⊞₂ F) := by rw [e2, prodMulDistribHprod]
  have hMatrixIdentity_214 : conePairing F (y ⊞₂ u) = 0 := by
    rw [ihInProof_2.matrixIdentity_15 hy hu, matrixIdentity F y, matrixIdentity F u, nonnegativeGt, huF]; ring
  have hp2 : radius p ^ 2 = radius y ^ 2 + radius u ^ 2 + radius F ^ 2 + 2 * conePairing y u := by
    rw [hp, powEqMatrix (y ⊞₂ u) F, matrixIdentity (y ⊞₂ u) F, hMatrixIdentity_214, powEqMatrix y u]; ring
  have hA : conePairing (y ⊞₂ F) p = radius y ^ 2 + radius F ^ 2 + conePairing y u := by
    rw [e1, ZeroSmulMetricSpaceTheory.matrixIdentity_31, powEqMatrix, matrixIdentity (y ⊞₂ F) u, ihInProof_2.matrixBound hy hu, nonnegativeGt, huF,
      matrixIdentity u y]; ring
  have hB : conePairing (g p) (g (y ⊞₂ F)) = conePairing (y ⊞₂ F) p := by rw [matrixIdentity, matrixIdentity_120 hg h0]
  have hC : conePairing (g p) (g (y ⊞₂ F)) - conePairing (g p) (y ⊞₂ F) ≤ radius p * o := by
    have h := matrixLeDist (g p) (g (y ⊞₂ F)) (y ⊞₂ F)
    rw [sqrtLog_7] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdy (valueNonneg _))
  have hD : conePairing (g p) (y ⊞₂ F) + conePairing (g p) u ≤ conePairing (g p) p := by
    have h := matrixBound (g p) (y ⊞₂ F) u
    rwa [← e1] at h
  have hE : conePairing u (g y) + conePairing u (g (u ⊞₂ F)) ≤ conePairing u (g p) := by
    rw [hIsometry]; exact matrixBound _ _ _
  have hF : conePairing u (u ⊞₂ F) - conePairing u (g (u ⊞₂ F)) ≤ radius u * o := by
    have h := matrixLeDist u (u ⊞₂ F) (g (u ⊞₂ F))
    rw [dist_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdu (valueNonneg _))
  have hG : conePairing u (u ⊞₂ F) = radius u ^ 2 := by rw [ZeroSmulMetricSpaceTheory.matrixIdentity_31, huF]; ring
  have hd : dist p (g p) ^ 2 = 2 * radius p ^ 2 - 2 * conePairing (g p) p := by
    rw [integrableOnEqIoi, sqrtLog_7, matrixIdentity]; ring
  have hcu : conePairing (g p) u = conePairing u (g p) := matrixIdentity _ _
  rw [hd]
  nlinarith [hp2, hA, hB, hC, hD, hE, hF, hG, hcu, hyuImpl]

theorem matrixLeDist_7 (g : L2Filtration L → L2Filtration L) (hg : Isometry g) (prodMulDistribHprod : ∀ x x', g (x ⊞₂ x') = g x ⊞₂ g x')
    (h0 : g 0 = 0) {y u F subringInProof_4 a artinLSeriesCutOutInWeight_3 C submoduleInProof_109 subringSubmodule_5 hBaseVarIdentity subringSubmodule_6 : L2Filtration L} {hVariableChangeA κ H υ : ℝ} (ihInProof_2 : L2Filtration.IsOpposite F subringInProof_4)
    (hy : L2Filtration.PairingsCancelOnSteps F subringInProof_4 y) (hu : L2Filtration.PairingsCancelOnSteps F subringInProof_4 u) (constantHImpl : g F = F)
    (isometryInProof_8 : L2Filtration.IsOpposite hBaseVarIdentity subringSubmodule_6) (isometryInProof_9 : L2Filtration.PairingsCancelOnSteps hBaseVarIdentity subringSubmodule_6 ((y ⊞₂ u) ⊞₂ F)) (isometryInProof_10 : L2Filtration.PairingsCancelOnSteps hBaseVarIdentity subringSubmodule_6 artinLSeriesCutOutInWeight_3)
    (distInProof_14 : dist (g a ⊞₂ hBaseVarIdentity) (artinLSeriesCutOutInWeight_3 ⊞₂ hBaseVarIdentity) ≤ hVariableChangeA) (hC : artinLSeriesCutOutInWeight_3 ⊞₂ C = submoduleInProof_109 ⊞₂ F) (hFV : L2Filtration.PairingsCancelOnSteps F subringInProof_4 submoduleInProof_109)
    (submoduleInProof_687 : L2Filtration.IsOpposite submoduleInProof_109 subringSubmodule_5) (h1 : 0 ≤ conePairing F a) (h2 : 0 ≤ conePairing y C) (h3 : 0 ≤ conePairing u C) (h4 : 0 ≤ conePairing u subringSubmodule_5)
    (h5 : 0 ≤ conePairing F subringSubmodule_5) (nonnegativeGt : conePairing y F ≤ 0) (huF : conePairing u F ≤ 0) (hκ : radius F ^ 2 - κ ≤ conePairing F C) (hH : -H ≤ conePairing y subringSubmodule_5) (hArithmeticIdentity : υ ≤ conePairing u a) :
    conePairing y a ≤ κ - υ + H + dist ((y ⊞₂ u) ⊞₂ F) (g ((y ⊞₂ u) ⊞₂ F)) * radius a +
      hVariableChangeA * radius ((y ⊞₂ u) ⊞₂ F) := by
  obtain ⟨p, hp⟩ : ∃ p : L2Filtration L, p = (y ⊞₂ u) ⊞₂ F := ⟨_, rfl⟩
  rw [← hp] at isometryInProof_9 ⊢
  have sqrtLog_7 : ∀ x, radius (g x) = radius x := fun x => by
    unfold radius
    rw [← hg.dist_eq x 0, h0]
  have hpk : L2Filtration.PairingsCancelOnSteps F subringInProof_4 p := by rw [hp]; exact ihInProof_2.stepInProof (ihInProof_2.stepInProof hy hu) ihInProof_2.constSmul
  have s1 : conePairing a y + conePairing a u ≤ conePairing a p := by
    have h := matrixBound a y u
    have h' := matrixBound a (y ⊞₂ u) F
    rw [← hp] at h'
    have hF : 0 ≤ conePairing a F := by rw [matrixIdentity]; exact h1
    linarith
  have s2 : conePairing a p = conePairing (g a) (g p) := (matrixIdentity_120 hg h0 a p).symm
  have s3Impl : conePairing (g a) (g p) - conePairing (g a) p ≤ dist p (g p) * radius a := by
    have h := matrixLeDist (g a) (g p) p
    rw [sqrtLog_7, dist_comm] at h
    linarith [mul_comm (radius a) (dist p (g p))]
  have s4Impl : conePairing p (g a) ≤ conePairing p artinLSeriesCutOutInWeight_3 + hVariableChangeA * radius p := by
    have h := matrixBound p (g a) hBaseVarIdentity
    have h' := matrixLeDist p (g a ⊞₂ hBaseVarIdentity) (artinLSeriesCutOutInWeight_3 ⊞₂ hBaseVarIdentity)
    have h'' := isometryInProof_8.matrixBound isometryInProof_10 isometryInProof_9
    have h4Impl := mul_le_mul_of_nonneg_left distInProof_14 (valueNonneg p)
    linarith [mul_comm (radius p) hVariableChangeA]
  have cardGt : conePairing p artinLSeriesCutOutInWeight_3 + conePairing p C ≤ conePairing p submoduleInProof_109 + conePairing p F := by
    have h := matrixBound p artinLSeriesCutOutInWeight_3 C
    rw [hC, ihInProof_2.matrixBound hFV hpk] at h
    exact h
  have synthInstanceCheckSynthOrder := submoduleInProof_687.matrixNonpos p
  have valuationSubringMembership : conePairing p F ≤ radius F ^ 2 := by
    have h : conePairing F p = radius F ^ 2 + conePairing F (y ⊞₂ u) := by
      rw [hp, boxMidIdentityEq (y ⊞₂ u) F, ZeroSmulMetricSpaceTheory.matrixIdentity_31]
    rw [ihInProof_2.matrixIdentity_15 hy hu, matrixIdentity F y, matrixIdentity F u] at h
    rw [matrixIdentity]; linarith
  have hLamIdentity_5 : radius F ^ 2 - κ ≤ conePairing p C := by
    have h := matrixBound C (y ⊞₂ u) F
    have h' := matrixBound C y u
    rw [← hp] at h
    linarith [matrixIdentity C y, matrixIdentity C u, matrixIdentity C F, matrixIdentity C p]
  have hMulLeMulOfNonnegRightIdentity : -H ≤ conePairing p subringSubmodule_5 := by
    have h := matrixBound subringSubmodule_5 (y ⊞₂ u) F
    have h' := matrixBound subringSubmodule_5 y u
    rw [← hp] at h
    linarith [matrixIdentity subringSubmodule_5 y, matrixIdentity subringSubmodule_5 u, matrixIdentity subringSubmodule_5 F, matrixIdentity subringSubmodule_5 p]
  have c1 : conePairing a y = conePairing y a := matrixIdentity _ _
  have c2 : conePairing a u = conePairing u a := matrixIdentity _ _
  have c3Impl : conePairing (g a) p = conePairing p (g a) := matrixIdentity _ _
  linarith

end ZeroFreeHalfPlane.Field.OrderLinearOrderCondition
