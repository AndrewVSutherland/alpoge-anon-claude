import Mathlib

set_option autoImplicit false
namespace MixedShimuraBounds.OfNotNotOfModuleFiniteTheory

theorem subMembershipLeAck {h h' R β U P : ℝ} (hValuePos_27 : 0 ≤ β) (U0Impl : 0 ≤ U) (colIdentityMemValuationSubring : 1 ≤ P) (e : 14 * P ^ 4 * β = h + h' + R)
    (e1 : R ≤ P * β + U) (e2 : h' ≤ P * (R + β + U)) (e3Impl : h ≤ P * (R + P * β + U + P * h')) : h + h' ≤ 14 * P ^ 4 * U := by
  have P0 : 0 ≤ P := by linarith
  have up : ∀ x, 0 ≤ x → x ≤ P * x := fun x u => le_mul_of_one_le_left u colIdentityMemValuationSubring
  have matrixIdentity_5 : ∀ {x y}, x ≤ y → P * x ≤ P * y := fun u => mul_le_mul_of_nonneg_left u P0
  have s0 := up (β + U) (by linarith)
  have a0 : P * β + U ≤ P * (β + U) := by linarith [up U U0Impl]
  have a2 : h' ≤ P * (2 * (P * (β + U))) := e2.trans (matrixIdentity_5 (by linarith))
  have a3 := e3Impl.trans (matrixIdentity_5 (show _ ≤ 4 * (P * (P * (P * (β + U)))) by linarith [matrixIdentity_5 a2, matrixIdentity_5 s0, matrixIdentity_5 (matrixIdentity_5 s0)]))
  linarith [matrixIdentity_5 s0, matrixIdentity_5 (matrixIdentity_5 s0), matrixIdentity_5 (matrixIdentity_5 (matrixIdentity_5 s0))]

theorem ackBound {h h' hM L s σ δ U W Y lL continuousGtFderiv caImpl H X β : ℝ} {c Q : ℕ} (h0 : 0 ≤ h) (h1 : 0 ≤ h') (hLNonneg : 0 ≤ L) (U1Impl : 1 ≤ U) (submoduleInProof_24 : 0 ≤ W)
    (H0 : 0 ≤ H) (s0 : 0 ≤ s) (hSBound_13 : s ≤ δ) (naturalInProof_38 : 1 ≤ δ) (hMulBound_68 : δ ≤ U * X) (submoduleZModIdentity : H + 2 ≤ X) (l1 : lL ≤ U) (c2 : continuousGtFderiv ≤ 2) (cH : caImpl ≤ H)
    (hY : Y = W * δ ^ (2 * c)) (hβ : β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4) (hσ : σ ≤ (1 + 4 * U) / β)
    (q1Impl : 2 * U * β * (6 + U ^ 3 * (1 + W)) ≤ Q) (q2Impl : 2 * c + 2 + 1 ≤ Q) (q3Impl : U + 1 ≤ Q)
    (e1 : L ≤ continuousGtFderiv * δ ^ 2 + (s * (3 * (H + U) + 1) + U ^ 3 * ((h + h' + L) * σ + s * (lL + Y))))
    (e2 : h' ≤ U * (L + ((h + h' + L) / β + Y) + δ ^ 2)) (e4 : hM ≤ U * (h' + 1))
    (e3Impl : h ≤ U * (L + U * ((h + h' + L) / β + Y) + δ + (caImpl + hM))) : h ≤ (Q * X) ^ Q ∧ hM ≤ (Q * X) ^ Q := by
  have U0Impl : 0 ≤ U := by linarith
  have injectiveNeSubmatrix : 1 ≤ X := by linarith
  have submonoidInProof_8 : U ≤ U ^ 3 := le_self_pow₀ U1Impl three_ne_zero
  have ContainsSpecialLinearPtsCondition : 0 ≤ Y := by rw [hY]; positivity
  have d1 : H + 2 * U ≤ U * X := by nlinarith [mul_le_mul_of_nonneg_left submoduleZModIdentity U0Impl, le_mul_of_one_le_left H0 U1Impl]
  have d2 : U * X ≤ Q * X := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have d3 : (Q : ℝ) ≤ Q * X := le_mul_of_one_le_right (Nat.cast_nonneg _) injectiveNeSubmatrix
  generalize U * X = D at hMulBound_68 d1 d2
  have D1 : 1 ≤ D := naturalInProof_38.trans hMulBound_68
  have g0Impl : Q * D ^ (2 * c + 2) ≤ (Q * X) ^ Q := (mul_le_mul d3 (pow_le_pow_left₀ (by linarith) d2 _) (by positivity)
    (by linarith)).trans ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ (D1.trans d2) q2Impl))
  have g1 : D ^ 2 ≤ D ^ (2 * c + 2) := pow_le_pow_right₀ D1 le_add_self
  have g2 : δ * Y ≤ W * D ^ (2 * c + 2) := by
    rw [hY, mul_left_comm, ← pow_succ']
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by linarith) hMulBound_68 _).trans (pow_le_pow_right₀ D1 (by omega))) submoduleInProof_24
  have continuousLinearMapInProof : D ≤ D ^ 2 := le_self_pow₀ D1 two_ne_zero
  have subgroupInProof_2 : δ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hMulBound_68 2
  generalize D ^ (2 * c + 2) = G at g0Impl g1 g2
  generalize (Q * X : ℝ) ^ Q = T at g0Impl
  have submonoidInProof : 1 ≤ G := by linarith
  have y1Impl : Y ≤ W * G := (le_mul_of_one_le_left ContainsSpecialLinearPtsCondition naturalInProof_38).trans g2
  have finsuppStrictBound : 0 ≤ W * G := ContainsSpecialLinearPtsCondition.trans y1Impl
  have sD : ∀ x, x ≤ D → s * x ≤ G := fun x u => (mul_le_mul_of_nonneg_left u s0).trans
    ((mul_le_mul_of_nonneg_right (hSBound_13.trans hMulBound_68) (by linarith)).trans ((sq D).symm.trans_le g1))
  have z0 : 0 ≤ U ^ 3 * G := by positivity
  have z1Impl := mul_le_mul_of_nonneg_left (add_le_add (sD lL (by linarith)) ((mul_le_mul_of_nonneg_right hSBound_13 ContainsSpecialLinearPtsCondition).trans g2)) (U0Impl.trans submonoidInProof_8)
  have z2Impl := sD ((3 * (H + U) + 1) / 4) (by linarith)
  have powMemAddSubmonoid := mul_le_mul_of_nonneg_right c2 (sq_nonneg δ)
  have finCasesExacts := mul_le_mul submonoidInProof_8 y1Impl ContainsSpecialLinearPtsCondition (U0Impl.trans submonoidInProof_8)
  have connInProof := le_mul_of_one_le_left ContainsSpecialLinearPtsCondition U1Impl
  obtain ⟨Z, hZImpl⟩ : ∃ Z, Z = (6 + U ^ 3 * (1 + W)) * G := ⟨_, rfl⟩
  have k1Impl : continuousGtFderiv * δ ^ 2 + s * (3 * (H + U) + 1) + U ^ 3 * (s * (lL + Y)) ≤ Z := by rw [hZImpl]; linarith
  have k2Impl : Y + δ ^ 2 ≤ Z := by rw [hZImpl]; linarith
  have k3 : U * Y + δ + caImpl + U ≤ Z := by rw [hZImpl]; linarith
  have k4 : 2 * U * β * Z ≤ T := by
    rw [hZImpl, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right q1Impl (by linarith)).trans g0Impl
  have SubmoduleMatrixCondition_2 : 1 ≤ Z := by linarith [one_le_pow₀ naturalInProof_38 (n := 2)]
  have p0 : 0 ≤ U ^ 3 * (1 + 4 * U) := by positivity
  obtain ⟨P, hP⟩ : ∃ P, 1 + U + U ^ 3 * (1 + 4 * U) = P := ⟨_, rfl⟩
  rw [hP] at hβ
  have colIdentityMemValuationSubring : 1 ≤ P := by linarith
  have LieFinrankCondition : U ≤ P := by linarith
  have hAevalEqDFunLike : 1 ≤ β := by linarith [one_le_pow₀ colIdentityMemValuationSubring (n := 4)]
  have powerSeries : 0 ≤ h + h' + L := by linarith
  have b0Impl : 0 ≤ (h + h' + L) / β := by positivity
  have b1Impl : U ^ 3 * ((h + h' + L) * σ) ≤ P * ((h + h' + L) / β) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ powerSeries) (U0Impl.trans submonoidInProof_8)).trans
      ((show _ = U ^ 3 * (1 + 4 * U) * ((h + h' + L) / β) by ring).trans_le (mul_le_mul_of_nonneg_right (by linarith) b0Impl))
  have b2Impl : β * ((h + h' + L) / β) = h + h' + L := mul_div_cancel₀ _ (by linarith)
  generalize (h + h' + L) / β = b at e2 e3Impl b0Impl b1Impl b2Impl
  have b3Impl := mul_le_mul_of_nonneg_right LieFinrankCondition b0Impl
  have b4Impl := mul_le_mul_of_nonneg_right LieFinrankCondition h1
  have pointSubmoduleLePow := mul_nonneg U0Impl b0Impl
  have phiInProof := mul_nonneg U0Impl h1
  have r := subMembershipLeAck (U := Z) b0Impl (by linarith) colIdentityMemValuationSubring (hβ ▸ b2Impl) (by linarith)
    (e2.trans ((mul_le_mul_of_nonneg_left (by linarith) U0Impl).trans (mul_le_mul_of_nonneg_right LieFinrankCondition (by linarith))))
    (e3Impl.trans ((mul_le_mul_of_nonneg_left (by linarith) U0Impl).trans (mul_le_mul_of_nonneg_right LieFinrankCondition (by linarith))))
  rw [← hβ] at r
  have r1 := one_le_mul_of_one_le_of_one_le hAevalEqDFunLike SubmoduleMatrixCondition_2
  have r2 := le_mul_of_one_le_left (zero_le_one.trans r1) U1Impl
  have addBound := mul_le_mul_of_nonneg_left (show h' + 1 ≤ 2 * (β * Z) by linarith) U0Impl
  exact ⟨by linarith, by linarith⟩
end MixedShimuraBounds.OfNotNotOfModuleFiniteTheory
