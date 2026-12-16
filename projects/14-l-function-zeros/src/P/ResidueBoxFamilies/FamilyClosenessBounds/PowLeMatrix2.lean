module
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeries
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import P.Framework.PrimePowerFiltrations.EquivariantRules.Subgroup
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.PowLtPowLeftOneLeRpowTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem zModGt_58 (q q' : ℕ) [NeZero q] [NeZero q'] :
    SubmoduleCondition_3 (fun a : ZMod q × ZMod q' => a.1 - ((a.2.val : ℕ) : ZMod q)) := by
  intro c
  let e : {a : ZMod q × ZMod q' // a.1 - ((a.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, hp⟩
        subst hp
        exact Subtype.ext (Prod.ext (by simp) rfl)
      right_inv := fun x => rfl }
  rw [(Nat.card_congr e).trans Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem addBound_293 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {dA d D' : ℝ} (hdA : dA ≤ 2 * ResidueFamilyEstimates.oneInProof sc 2) (hd0Impl : 0 ≤ d)
    (hValueNonneg_52 : 0 ≤ D') (hD' : D' ≤ sc.T ^ (1 / 100 : ℝ))
    (hd : d ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) * ResidueFamilyEstimates.oneInProof sc 2 +
      4 * ResidueFamilyEstimates.oneInProof sc 3 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ResidueFamilyEstimates.oneInProof sc 2) + 4 * ResidueFamilyEstimates.oneInProof sc 3 ^ 2) :
    dA + d ≤ ResidueFamilyEstimates.oneInProof sc 4 := by
  have hT0Impl : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) hT0Impl
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT0Impl
  set u : ℝ := sc.T ^ (1 / 8100 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hu0 : 0 < u := by linarith
  have hpowImpl : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 8100) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hLtOfLtOfLeIdentity.le]
    congr 1
    ring
  have h2 : ResidueFamilyEstimates.oneInProof sc 2 = (u ^ 900)⁻¹ := by
    rw [← hpowImpl, ← Real.rpow_neg hLtOfLtOfLeIdentity.le]
    unfold ResidueFamilyEstimates.oneInProof
    norm_num
  have h3 : ResidueFamilyEstimates.oneInProof sc 3 = (u ^ 300)⁻¹ := by
    rw [← hpowImpl, ← Real.rpow_neg hLtOfLtOfLeIdentity.le]
    unfold ResidueFamilyEstimates.oneInProof
    norm_num
  have h4 : ResidueFamilyEstimates.oneInProof sc 4 = (u ^ 100)⁻¹ := by
    rw [← hpowImpl, ← Real.rpow_neg hLtOfLtOfLeIdentity.le]
    unfold ResidueFamilyEstimates.oneInProof
    norm_num
  have hmarkedImpl : sc.T ^ (1 / 100 : ℝ) = u ^ 81 := by
    rw [← hpowImpl]
    norm_num
  have hTuImpl : sc.T = u ^ 8100 := by
    rw [← hpowImpl]
    norm_num
  have h6Impl : (6 : ℝ) ≤ u ^ 9 := by
    by_contra hlt
    push_neg at hlt
    have e1 : (u ^ 9) ^ 900 ≤ 6 ^ 900 := pow_le_pow_left₀ (by positivity) hlt.le 900
    have e3Impl : (6 : ℝ) ^ 900 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have hTT : sc.T < sc.T :=
      calc sc.T = u ^ 8100 := hTuImpl
        _ = (u ^ 9) ^ 900 := by rw [← pow_mul]
        _ ≤ 6 ^ 900 := e1
        _ < 10 ^ 5000 := e3Impl
        _ ≤ sc.T := hT0Impl
    exact lt_irrefl _ hTT
  set a : ℝ := (u ^ 109)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have ha2Impl : a ^ 2 = (u ^ 218)⁻¹ := by rw [ha, inv_pow, ← pow_mul]
  have hinv : ∀ m n : ℕ, n ≤ m → (u ^ m)⁻¹ ≤ (u ^ n)⁻¹ := fun m n hnm =>
    inv_anti₀ (pow_pos hu0 n) (pow_le_pow_right₀ hu1 hnm)
  have hsq : √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ResidueFamilyEstimates.oneInProof sc 2) ≤ 2 * u ^ 81 := by
    have hD2Impl : D' ^ 2 ≤ (u ^ 81) ^ 2 := pow_le_pow_left₀ hValueNonneg_52 (by rwa [hmarkedImpl] at hD') 2
    have hs1 : sc.T ^ (1 / 100 : ℝ) * ResidueFamilyEstimates.oneInProof sc 2 ≤ 1 := by
      rw [hmarkedImpl, h2, show u ^ 900 = u ^ 81 * u ^ 819 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
    have hPowEqOneLePow_68 : 1 ≤ u ^ 81 := one_le_pow₀ hu1
    calc √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ResidueFamilyEstimates.oneInProof sc 2) ≤ √((2 * u ^ 81) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith
      _ = 2 * u ^ 81 := Real.sqrt_sq (by positivity)
  have t1 : sc.T ^ (1 / 100 : ℝ) * ResidueFamilyEstimates.oneInProof sc 2 ≤ a ^ 2 := by
    rw [hmarkedImpl, h2, ha2Impl, show u ^ 900 = u ^ 81 * u ^ 819 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
    exact hinv 819 218 (by norm_num)
  have t2 : 4 * ResidueFamilyEstimates.oneInProof sc 3 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ResidueFamilyEstimates.oneInProof sc 2) ≤ 8 * a ^ 2 := by
    have e1 : ResidueFamilyEstimates.oneInProof sc 3 * (2 * u ^ 81) = 2 * (u ^ 219)⁻¹ := by
      rw [h3, show u ^ 300 = u ^ 219 * u ^ 81 by ring, mul_inv]
      field_simp
    have e2 : (u ^ 219)⁻¹ ≤ a ^ 2 := by
      rw [ha2Impl]
      exact hinv 219 218 (by norm_num)
    have e3Impl : 0 ≤ ResidueFamilyEstimates.oneInProof sc 3 := by rw [h3]; positivity
    have := mul_le_mul_of_nonneg_left hsq e3Impl
    nlinarith
  have t3Impl : 4 * ResidueFamilyEstimates.oneInProof sc 3 ^ 2 ≤ 4 * a ^ 2 := by
    have e2 : ResidueFamilyEstimates.oneInProof sc 3 ≤ a := by rw [h3, ha]; exact hinv 300 109 (by norm_num)
    have e3Impl : 0 ≤ ResidueFamilyEstimates.oneInProof sc 3 := by rw [h3]; positivity
    nlinarith
  have distInProof_14 : d ≤ 4 * a := by
    have : d ^ 2 ≤ (4 * a) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ hd0Impl (by positivity) two_ne_zero).mp this
  have hLiftKaehlerDifferentialIdentity : dA ≤ 2 * a := by
    have : ResidueFamilyEstimates.oneInProof sc 2 ≤ a := by rw [h2, ha]; exact hinv 900 109 (by norm_num)
    linarith
  have mvPowerSeries_50 : 6 * a ≤ ResidueFamilyEstimates.oneInProof sc 4 := by
    rw [h4, ha, show u ^ 109 = u ^ 100 * u ^ 9 by ring, mul_inv]
    have hb0Impl : 0 < (u ^ 9)⁻¹ := by positivity
    have hb : 6 * (u ^ 9)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact h6Impl
    have hc0 : 0 < (u ^ 100)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb hc0.le]
  linarith

theorem dBound_10 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {D N : ℝ} (hD0 : 0 ≤ D)
    (hN : N ≤ 10 * sc.T ^ (1 / 2000 : ℝ) + D)
    (hD : D ^ 2 ≤ (2 * ResidueFamilyEstimates.oneInProof sc 4 + ResidueFamilyEstimates.oneInProof sc 2) * N + ResidueFamilyEstimates.oneInProof sc 3) :
    D ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
  have hT0Impl : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) hT0Impl
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT0Impl
  set u : ℝ := sc.T ^ (1 / 486000 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hu0 : 0 < u := by linarith
  have hpowImpl : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 486000) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hLtOfLtOfLeIdentity.le]
    congr 1
    ring
  have h2 : ResidueFamilyEstimates.oneInProof sc 2 = (u ^ 54000)⁻¹ := by
    rw [← hpowImpl, ← Real.rpow_neg hLtOfLtOfLeIdentity.le]
    unfold ResidueFamilyEstimates.oneInProof
    norm_num
  have h3 : ResidueFamilyEstimates.oneInProof sc 3 = (u ^ 18000)⁻¹ := by
    rw [← hpowImpl, ← Real.rpow_neg hLtOfLtOfLeIdentity.le]
    unfold ResidueFamilyEstimates.oneInProof
    norm_num
  have h4 : ResidueFamilyEstimates.oneInProof sc 4 = (u ^ 6000)⁻¹ := by
    rw [← hpowImpl, ← Real.rpow_neg hLtOfLtOfLeIdentity.le]
    unfold ResidueFamilyEstimates.oneInProof
    norm_num
  have h5 : ResidueFamilyEstimates.oneInProof sc 5 = (u ^ 2000)⁻¹ := by
    rw [← hpowImpl, ← Real.rpow_neg hLtOfLtOfLeIdentity.le]
    unfold ResidueFamilyEstimates.oneInProof
    norm_num
  have hMaxEqLeMaxRight_7 : sc.T ^ (1 / 2000 : ℝ) = u ^ 243 := by
    rw [← hpowImpl]
    norm_num
  have hTuImpl : sc.T = u ^ 486000 := by
    rw [← hpowImpl]
    norm_num
  have hLogIdentity_14 : (62 : ℝ) ≤ u ^ 1757 := by
    by_contra hlt
    push_neg at hlt
    have e1 : (u ^ 1757) ^ 277 ≤ 62 ^ 277 := pow_le_pow_left₀ (by positivity) hlt.le 277
    have e2 : u ^ 486000 ≤ (u ^ 1757) ^ 277 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    have e3Impl : (62 : ℝ) ^ 277 < 10 ^ 5000 :=
      calc (62 : ℝ) ^ 277 < 100 ^ 277 := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num)
        _ = 10 ^ 554 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hTT : sc.T < sc.T :=
      calc sc.T = u ^ 486000 := hTuImpl
        _ ≤ (u ^ 1757) ^ 277 := e2
        _ ≤ 62 ^ 277 := e1
        _ < 10 ^ 5000 := e3Impl
        _ ≤ sc.T := hT0Impl
    exact lt_irrefl _ hTT
  have hinv : ∀ m n : ℕ, n ≤ m → (u ^ m)⁻¹ ≤ (u ^ n)⁻¹ := fun m n hnm =>
    inv_anti₀ (pow_pos hu0 n) (pow_le_pow_right₀ hu1 hnm)
  set e : ℝ := (u ^ 2000)⁻¹ with he
  set f : ℝ := (u ^ 5757)⁻¹ with hf
  have he0 : 0 < e := by positivity
  have rEqZero : 0 < f := by positivity
  have hef : e ^ 2 = u ^ 1757 * f := by
    rw [he, hf, inv_pow, ← pow_mul]
    field_simp
  have hPowIdentity_561 : 62 * f ≤ e ^ 2 := by rw [hef]; nlinarith
  have ha1Impl : 2 * ResidueFamilyEstimates.oneInProof sc 4 + ResidueFamilyEstimates.oneInProof sc 2 ≤ 3 * (u ^ 6000)⁻¹ := by
    rw [h4, h2]
    linarith [hinv 54000 6000 (by norm_num)]
  have hPowEqBy_684 : 6 * (u ^ 6000)⁻¹ ≤ e := by
    rw [he, show u ^ 6000 = u ^ 2000 * u ^ 4000 by ring, mul_inv]
    have hPowEqLeTrans_33 : (6 : ℝ) ≤ u ^ 4000 := le_trans (by norm_num) (le_trans hLogIdentity_14 (pow_le_pow_right₀ hu1 (by norm_num)))
    have hb : 6 * (u ^ 4000)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact hPowEqLeTrans_33
    have hc0 : 0 < (u ^ 2000)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb hc0.le]
  have hPowIdentity_407 : (u ^ 6000)⁻¹ * u ^ 243 = f := by
    rw [hf, show u ^ 6000 = u ^ 5757 * u ^ 243 by ring, mul_inv]
    field_simp
  have h3f : ResidueFamilyEstimates.oneInProof sc 3 ≤ f := by rw [h3, hf]; exact hinv 18000 5757 (by norm_num)
  have ha0 : 0 ≤ 2 * ResidueFamilyEstimates.oneInProof sc 4 + ResidueFamilyEstimates.oneInProof sc 2 := by
    rw [h4, h2]; positivity
  have hPowIdentity_726 : 0 ≤ u ^ 243 := by positivity
  by_contra hlt
  push_neg at hlt
  have hN' : (2 * ResidueFamilyEstimates.oneInProof sc 4 + ResidueFamilyEstimates.oneInProof sc 2) * N ≤ e / 2 * D + 30 * f := by
    have k1Impl : (2 * ResidueFamilyEstimates.oneInProof sc 4 + ResidueFamilyEstimates.oneInProof sc 2) * N ≤
        (2 * ResidueFamilyEstimates.oneInProof sc 4 + ResidueFamilyEstimates.oneInProof sc 2) * (10 * u ^ 243) + (2 * ResidueFamilyEstimates.oneInProof sc 4 + ResidueFamilyEstimates.oneInProof sc 2) * D := by
      rw [← hMaxEqLeMaxRight_7, ← mul_add]
      exact mul_le_mul_of_nonneg_left hN ha0
    have k2Impl : (2 * ResidueFamilyEstimates.oneInProof sc 4 + ResidueFamilyEstimates.oneInProof sc 2) * (10 * u ^ 243) ≤ 30 * f := by
      rw [← hPowIdentity_407]
      nlinarith [mul_le_mul_of_nonneg_right ha1Impl hPowIdentity_726]
    have k3 : (2 * ResidueFamilyEstimates.oneInProof sc 4 + ResidueFamilyEstimates.oneInProof sc 2) * D ≤ e / 2 * D := by
      apply mul_le_mul_of_nonneg_right _ hD0
      linarith
    linarith
  have key : D * (D - e / 2) ≤ 31 * f := by nlinarith
  have low : e * (e / 2) < D * (D - e / 2) := by
    have : e / 2 < D - e / 2 := by linarith
    calc e * (e / 2) < D * (e / 2) := by nlinarith
      _ ≤ D * (D - e / 2) := by nlinarith
  nlinarith

theorem projIdentitySmulEq_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} (X : MixedSampleSpace → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    projFixedByStabilizer X (K • z) = K • projFixedByStabilizer X z := by
  have hc := submoduleMatrixIsClosed (X := w.A.M.F) X
  have hp := projIdentity hc.1 hc.2 z
  refine DependsOnIndATheory.projEqU hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [matrixIdentity_4, matrixIdentity_4]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [valuationIdentity_3, matrixIdentity_9, show projFixedByStabilizer X z = IsCompleteCAT0.proj {y | IsFixedByStabilizer X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

theorem matrixBound_175 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (c : ℝ≥0) (A B L v : w.A.M.F) (e : ℝ)
    (h : conePairing (A ⊞₂ B) v ≤ conePairing L v + e * radius v) : conePairing (c • A ⊞₂ c • B) v ≤ conePairing (c • L) v + (c : ℝ) * e * radius v := by
  rw [← RadialMetricAction.boxIdentity, RadialMetricAction.matrixIdentity_4, RadialMetricAction.matrixIdentity_4]
  have := mul_le_mul_of_nonneg_left h c.2
  calc (c : ℝ) * conePairing (A ⊞₂ B) v ≤ (c : ℝ) * (conePairing L v + e * radius v) := this
    _ = (c : ℝ) * conePairing L v + (c : ℝ) * e * radius v := by ring

theorem powLeMatrix_17 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (c : ℝ≥0) (Q L : w.A.M.F) (d : ℝ)
    (h : radius L ^ 2 - d ≤ conePairing Q L) : radius (c • L) ^ 2 - (c : ℝ) ^ 2 * d ≤ conePairing (c • Q) (c • L) := by
  rw [RadialMetricAction.valuationIdentity_3, RadialMetricAction.matrixIdentity_9]
  have := mul_le_mul_of_nonneg_left h (sq_nonneg (c : ℝ))
  calc ((c : ℝ) * radius L) ^ 2 - (c : ℝ) ^ 2 * d = (c : ℝ) ^ 2 * (radius L ^ 2 - d) := by ring
    _ ≤ (c : ℝ) ^ 2 * conePairing Q L := this
    _ = (c : ℝ) * (c : ℝ) * conePairing Q L := by ring

end ArtinLSeries.CoefficientNets.PowLtPowLeftOneLeRpowTheory
