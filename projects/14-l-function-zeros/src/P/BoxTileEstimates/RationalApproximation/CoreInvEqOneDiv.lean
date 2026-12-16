module

public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
import P.BoxTileEstimates.RationalApproximation.ZModBound
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeDist
import P.GaloisPrimeEstimates.ScaleParameters.DistHS
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FullImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

private theorem logGtDist (ω : TotalDegreeRegularCondition) {a b : w.A.M.F} {S R B o : ℝ} (hS : 100 ≤ S) (hR : R ≤ S)
    (hB : B ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) (ha : w.IsHomogeneousSubalgebraCondition a R B o) (hb : w.IsHomogeneousSubalgebraCondition b R B o) :
    w.IsHomogeneousSubalgebraCondition (a ⊞₂ b) (R + R + 1 / S) (B + B + 10 ^ 4 * (R + R + 1) * Real.log S) (2 * o + 1 / S) ∧
      ω.EvalGtNcardCondition (1 / S) fun P => dist (w.A.reduceFiltration P (a ⊞₂ b)) (w.A.reduceFiltration P a ⊞₂ w.A.reduceFiltration P b) ≤ 4 * o + 2 / S := by
  obtain ⟨u, hu, hua⟩ := ha
  obtain ⟨v, hvImpl, hvb⟩ := hb
  have hS0 : 0 < S := by linarith
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  obtain ⟨z, hz, distMvPolynomial, hzmImpl⟩ := isRatLeDist w.bGt ω hS le_rfl hδ1 hR hR hB hB hΛ hu hvImpl
  have prodMulDistribHprod : dist (u ⊞₂ v) (a ⊞₂ b) ≤ o + o := (distBound u v a b).trans (add_le_add hua hvb)
  have hd : dist z (a ⊞₂ b) ≤ 2 * o + 1 / S := by
    have := dist_triangle z (u ⊞₂ v) (a ⊞₂ b)
    linarith
  refine ⟨⟨z, hz, hd⟩, TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hzmImpl le_rfl fun P _ hP => ?_⟩
  have h1 : dist (w.A.reduceFiltration P (a ⊞₂ b)) (w.A.reduceFiltration P z) ≤ 2 * o + 1 / S := by
    rw [dist_comm]; exact (w.distBound_9 P z (a ⊞₂ b)).trans hd
  have h2 : dist (w.A.reduceFiltration P u ⊞₂ w.A.reduceFiltration P v) (w.A.reduceFiltration P a ⊞₂ w.A.reduceFiltration P b) ≤ o + o :=
    (distBound _ _ _ _).trans (add_le_add ((w.distBound_9 P u a).trans hua) ((w.distBound_9 P v b).trans hvb))
  have h3 := dist_triangle4 (w.A.reduceFiltration P (a ⊞₂ b)) (w.A.reduceFiltration P z) (w.A.reduceFiltration P u ⊞₂ w.A.reduceFiltration P v)
    (w.A.reduceFiltration P a ⊞₂ w.A.reduceFiltration P b)
  have e2 : 2 / S = 2 * (1 / S) := by ring
  linarith [hP.1]

private theorem powLtOne_5 {G Λ ε B : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 1000 ≤ Λ) (hε : ε ≤ 1 / 10)
    (hB : B ≤ 3 * G ^ 30) :
    1 / 4 + ε + ε + ε + 1 / G ^ 30 + 1 / G ^ 30 +
      (B + B + 2000 * G ^ 5 * (2 * G ^ 5 / (1 / G))) / (1 / (8 * G ^ 7) * Λ) < 1 := by
  have hG0Impl : 0 < G := by linarith
  have hG1Impl : 1 ≤ G := by linarith
  have hG2Impl : (10000 : ℝ) ≤ G ^ 2 := by nlinarith
  have memComplSingletonIff_6 : (4000 : ℝ) ≤ G ^ 19 :=
    le_trans (by linarith) (hG2Impl.trans (pow_le_pow_right₀ hG1Impl (by norm_num)))
  have h11Impl : 4000 * G ^ 11 ≤ G ^ 30 := by
    have : G ^ 30 = G ^ 11 * G ^ 19 := by ring
    rw [this]
    nlinarith [pow_pos hG0Impl 11]
  have e1 : 2000 * G ^ 5 * (2 * G ^ 5 / (1 / G)) = 4000 * G ^ 11 := by
    rw [one_div, div_inv_eq_mul]
    ring
  have hnum : B + B + 2000 * G ^ 5 * (2 * G ^ 5 / (1 / G)) ≤ 7 * G ^ 30 := by
    rw [e1]
    linarith
  have hPowEqBy_148 : 5600 * G ^ 37 ≤ G ^ 1000 := by
    have h2 : (5600 : ℝ) ≤ G ^ 963 :=
      le_trans (by linarith) (hG2Impl.trans (pow_le_pow_right₀ hG1Impl (by norm_num)))
    have : G ^ 1000 = G ^ 37 * G ^ 963 := by ring
    rw [this]
    nlinarith [pow_pos hG0Impl 37]
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < 1 / (8 * G ^ 7) * Λ := by positivity
  have hValuationIdentity : (B + B + 2000 * G ^ 5 * (2 * G ^ 5 / (1 / G))) / (1 / (8 * G ^ 7) * Λ) ≤ 1 / 100 := by
    rw [div_le_iff₀ hden]
    have h1 : 1 / 100 * (1 / (8 * G ^ 7) * Λ) = Λ / (800 * G ^ 7) := by ring
    rw [h1, le_div_iff₀ (by positivity)]
    have h2 : 7 * G ^ 30 * (800 * G ^ 7) = 5600 * G ^ 37 := by ring
    linarith [mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 800 * G ^ 7)]
  have hLe_48 : 1 / G ^ 30 ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [hG2Impl.trans (pow_le_pow_right₀ hG1Impl (by norm_num) : G ^ 2 ≤ G ^ 30)]
  linarith

private theorem addLePow_28 {T G o : ℝ} (hT : (10 : ℝ) ^ 12 ≤ T) (hIndepGt : T ≤ G) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    12 * o + 17 / G ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hs : (100 : ℝ) ≤ T ^ (1 / 6 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hT (show (0 : ℝ) ≤ 1 / 6 by norm_num)
    have e : ((10 : ℝ) ^ 12) ^ (1 / 6 : ℝ) = 100 := by
      rw [show ((10 : ℝ) ^ 12) = (100 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  set t := T ^ (-(1 / 3 : ℝ)) with ht
  have ht0Impl : 0 < t := Real.rpow_pos_of_pos hT0Impl _
  have h12 : T ^ (-(1 / 2 : ℝ)) = t * (T ^ (1 / 6 : ℝ))⁻¹ := by
    rw [ht, ← Real.rpow_neg hT0Impl.le, ← Real.rpow_add hT0Impl]; norm_num
  have h1 : (T ^ (1 / 6 : ℝ))⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hG : 1 / G ≤ t * (1 / 100) := by
    have hTi : T⁻¹ = t * (T ^ (2 / 3 : ℝ))⁻¹ := by
      rw [ht, ← Real.rpow_neg hT0Impl.le, ← Real.rpow_add hT0Impl, ← Real.rpow_neg_one]; norm_num
    have h23 : (100 : ℝ) ≤ T ^ (2 / 3 : ℝ) := by
      have : T ^ (2 / 3 : ℝ) = (T ^ (1 / 6 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
      rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num) hs 4]
    have : 1 / G ≤ T⁻¹ := by
      rw [one_div]; exact inv_anti₀ hT0Impl hIndepGt
    rw [hTi] at this
    have h2 : (T ^ (2 / 3 : ℝ))⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have ho' : o ≤ t * (1 / 100) := ho.trans (by rw [h12]; exact mul_le_mul_of_nonneg_left h1 ht0Impl.le)
  rw [pow_one]
  have : 17 / G = 17 * (1 / G) := by ring
  rw [this]; nlinarith

theorem monoInProof_17 {τ₁ τ₂ e : ℝ} {y : FamImpl w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : ArithmeticSearchHeightsCondition sc τ₁ y yp e) (hτ : τ₂ ≤ τ₁) : ArithmeticSearchHeightsCondition sc τ₂ y yp e := by
  intro X hX
  exact TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (h X hX) le_rfl fun P _ hP E hE hEImpl => hP E hE fun α => (hEImpl α).trans hτ

theorem zMod_166 (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {τ' : ℝ} (hτ : 0 < τ') (tendstoAtTop_25 : τ' ≤ sc.τ)
    (cardInProof_127 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (logInProof_156 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hΛ : sc.G ^ 1000 ≤ sc.ω.Λ)
    {ξ : FamImpl w (∀ α, ZMod (Q α))} {y : FamImpl w (∀ α, ZMod (q α))} {δ ε : ℝ} (hε : ε ≤ 1 / 10)
    {o : ℝ} (hONonneg_3 : 0 ≤ o) (ho : o ≤ 1) (rationalPoint_11 : FamilyOperations.RationalPointInProof ξ (sc.G ^ 4) (sc.G ^ 30) o)
    (hyR : FamilyOperations.RationalPointInProof y (sc.G ^ 4) (sc.G ^ 30) o)
    {primesSubmodule_3 yp : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (eqvInProof_54 : ∀ P, Eqv (primesSubmodule_3 P)) (isAlgebraicInProof_148 : ∀ P, Eqv (yp P)) (hξ : ArithmeticSearchHeightsCondition sc τ' ξ primesSubmodule_3 ε) (hy : ArithmeticSearchHeightsCondition sc τ' y yp ε)
    (hD : sc.ω.EvalGtNcardCondition (1 / 4) fun P => DistSubmoduleCondition δ (primesSubmodule_3 P) (yp P)) :
    Le zMod_2 ξ y (δ + 4 * ε + 20 * o + ResidueFamilyEstimates.oneInProof sc 1) := by
  have hG : 100 ≤ sc.G := sc.tEqLeSelfPowLe.trans sc.maxBound
  have hG0Impl : 0 < sc.G := by linarith
  have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
  have hScEqLeTrans_2 : (10 : ℝ) ^ 12 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have he1 : sc.e ≤ 1 := sc.addLeLog.trans (by rw [div_le_one (by linarith [sc.tEqLeSelfPowLe])]; linarith [sc.tEqLeSelfPowLe])
  have hS : (100 : ℝ) ≤ sc.G ^ 30 := hG.trans (le_self_pow₀ hG1Impl (by norm_num))
  have hPowEqBy_282 : (sc.G ^ 30) ^ 10 ≤ sc.ω.Λ := by
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ hG1Impl (by norm_num)) hΛ
  have matroidInProof_2 : sc.G ^ 4 ≤ sc.G ^ 30 := pow_le_pow_right₀ hG1Impl (by norm_num)
  have hτ1 : τ' ≤ 1 := by
    refine tendstoAtTop_25.trans (le_trans sc.hPowBound_2 (pow_le_one₀ (div_nonneg sc.valuePos.le (by linarith [sc.tEqLeSelfPowLe])) ?_))
    rw [div_le_one (by linarith [sc.tEqLeSelfPowLe])]; linarith [sc.tEqLeSelfPowLe]
  have hB₂ : sc.G ^ 30 + sc.G ^ 30 + 10 ^ 4 * (sc.G ^ 4 + sc.G ^ 4 + 1) * Real.log (sc.G ^ 30) ≤
      3 * sc.G ^ 30 := by
    have differentiableOnEqExp : Real.log (sc.G ^ 30) ≤ 30 * sc.G := by
      rw [Real.log_pow]
      push_cast
      have := Real.log_le_sub_one_of_pos hG0Impl
      linarith
    have hAlgebraMapNeZero : 0 ≤ Real.log (sc.G ^ 30) := Real.log_nonneg (one_le_pow₀ hG1Impl)
    have h4 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hG1Impl
    have hA : 10 ^ 4 * (sc.G ^ 4 + sc.G ^ 4 + 1) * Real.log (sc.G ^ 30) ≤
        10 ^ 4 * (3 * sc.G ^ 4) * (30 * sc.G) :=
      mul_le_mul (by linarith) differentiableOnEqExp hAlgebraMapNeZero (by positivity)
    have h3 : (100 : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) hG 3
    have memComplSingletonIff_5 : (9 * 10 ^ 5 : ℝ) ≤ sc.G ^ 25 :=
      le_trans (by linarith [h3]) (pow_le_pow_right₀ hG1Impl (by norm_num : 3 ≤ 25))
    have hPowBound_74 : 9 * 10 ^ 5 * sc.G ^ 5 ≤ sc.G ^ 30 := by
      have : sc.G ^ 30 = sc.G ^ 5 * sc.G ^ 25 := by ring
      rw [this]
      nlinarith [pow_pos hG0Impl 5]
    nlinarith
  refine ⟨fun d => ?_, fun A X modInProof => ?_⟩
  · have : (fun a : ∀ α, ZMod (Q α) => zMod_2 a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) := by
      funext a; rfl
    rw [this]
    exact (Equiv.addRight _).bijective
  ·
    let sh : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (zMod_2 p.1 p.2, p.2)
        invFun := fun p => (p.1 - fun α => ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => Prod.ext (funext fun α => by simp [zMod_2]) rfl
        right_inv := fun p => Prod.ext (funext fun α => by simp [zMod_2]) rfl }
    have hActIdentity_3 : IsUniformLocal (pairVariables (fun o => zMod_2 (A o) (X o)) X) := ExportDependsOnTheory.submoduleIndep modInProof sh
    have hA : IsUniformLocal A := ExportDependsOnTheory.submoduleSubmoduleHA modInProof
    have hX : IsUniformLocal X := ExportDependsOnTheory.submoduleHASubmodule modInProof
    have hAs : IsUniformLocal fun o => zMod_2 (A o) (X o) := ExportDependsOnTheory.submoduleSubmoduleHA hActIdentity_3
    obtain ⟨hx, hmxImpl⟩ := logGtDist sc.ω hS matroidInProof_2 le_rfl hPowEqBy_282 (rationalPoint_11 A hA) (hyR X hX)
    obtain ⟨hx', hLeMaxLeftIdentity_6⟩ := logGtDist sc.ω hS matroidInProof_2 le_rfl hPowEqBy_282 (rationalPoint_11 _ hAs) (hyR X hX)
    have h1 := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hD (hξ A hA)
    have h2 := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω h1 (hξ _ hAs)
    have h3 := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω h2 (hy X hX)
    have h4 := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω h3 hmxImpl
    have hallImpl := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω h4 hLeMaxLeftIdentity_6
    have hred : sc.ω.EvalGtNcardCondition (1 / 4 + ε + ε + ε + 1 / sc.G ^ 30 + 1 / sc.G ^ 30) fun P =>
        dist (w.A.reduceFiltration P (ξ.Y A ⊞₂ y.Y X)) (w.A.reduceFiltration P (ξ.Y (fun o => zMod_2 (A o) (X o)) ⊞₂ y.Y X)) ≤
          δ + 4 * ε + 8 * o + 4 / sc.G ^ 30 := by
      refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hallImpl le_rfl fun P hP h => ?_
      obtain ⟨⟨⟨⟨⟨hLe, hsA⟩, hCore_34⟩, hSumMemSupport⟩, hr0⟩, hr1⟩ := h
      have hPY : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.existsComputableEffectiveCase P hP).2 _
      have hm : ∀ α, 10 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ τ' * q α := fun α => by
        push_cast; linarith [hq α]
      obtain ⟨E, E', hEE, hEAImpl, hEX, hESImpl⟩ := FilterCongrDecidableSumProductTheory.zModBound_20 modInProof hτ1 hm hQ
      have squarefreeInProof_10 : IsUniformLocal E := ExportDependsOnTheory.submoduleSubmoduleHA hEE
      have hInfinitePlaceIdentity : IsUniformLocal E' := ExportDependsOnTheory.submoduleHASubmodule hEE
      let pl : (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) ≃
          (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) :=
        { toFun := fun p => (p.1 + p.2, p.2)
          invFun := fun p => (p.1 - p.2, p.2)
          left_inv := fun p => Prod.ext (by simp) rfl
          right_inv := fun p => Prod.ext (by simp) rfl }
      have hSu2 : IsUniformLocal (pairVariables (fun o => E o + E' o) E') := ExportDependsOnTheory.submoduleIndep hEE pl
      have factInProof_2 : IsUniformLocal fun o => E o + E' o := ExportDependsOnTheory.submoduleSubmoduleHA hSu2
      have d1 := hsA E squarefreeInProof_10 hEAImpl
      have d2 := hSumMemSupport E' hInfinitePlaceIdentity hEX
      have d3 := hCore_34 (fun o => E o + E' o) factInProof_2 hESImpl
      have mulLePow := hLe E E' hEE
      have uniformPointsSucc : dist (w.A.reduceFiltration P (ξ.Y A) ⊞₂ w.A.reduceFiltration P (y.Y X))
          ((w.core P).evalEqZero_2 (primesSubmodule_3 P E ⊞₂ yp P E')) ≤ ε + ε := by
        rw [(w.core P).coneIdentityMatrixEq]; exact (distBound _ _ _ _).trans (add_le_add d1 d2)
      have dbImpl : dist (w.A.reduceFiltration P (ξ.Y (fun o => zMod_2 (A o) (X o))) ⊞₂ w.A.reduceFiltration P (y.Y X))
          ((w.core P).evalEqZero_2 (primesSubmodule_3 P (fun o => E o + E' o) ⊞₂ yp P E')) ≤ ε + ε := by
        rw [(w.core P).coneIdentityMatrixEq]; exact (distBound _ _ _ _).trans (add_le_add d3 d2)
      have supportEqUpdate : dist ((w.core P).evalEqZero_2 (primesSubmodule_3 P E ⊞₂ yp P E'))
          ((w.core P).evalEqZero_2 (primesSubmodule_3 P (fun o => E o + E' o) ⊞₂ yp P E')) ≤ δ := by
        rw [(w.core P).isometryInProof.dist_eq, dist_comm]; exact mulLePow
      have t1 := dist_triangle4 (w.A.reduceFiltration P (ξ.Y A ⊞₂ y.Y X)) (w.A.reduceFiltration P (ξ.Y A) ⊞₂ w.A.reduceFiltration P (y.Y X))
        ((w.core P).evalEqZero_2 (primesSubmodule_3 P E ⊞₂ yp P E')) ((w.core P).evalEqZero_2 (primesSubmodule_3 P (fun o => E o + E' o) ⊞₂ yp P E'))
      have hDistCommIdentity := (dist_comm _ _).le.trans dbImpl
      have hFinrankIdentity_2 := (dist_comm _ _).le.trans hr1
      have t2 := dist_triangle ((w.core P).evalEqZero_2 (primesSubmodule_3 P (fun o => E o + E' o) ⊞₂ yp P E'))
        (w.A.reduceFiltration P (ξ.Y (fun o => zMod_2 (A o) (X o))) ⊞₂ w.A.reduceFiltration P (y.Y X))
        (w.A.reduceFiltration P (ξ.Y (fun o => zMod_2 (A o) (X o)) ⊞₂ y.Y X))
      have t3Impl := dist_triangle (w.A.reduceFiltration P (ξ.Y A ⊞₂ y.Y X))
        ((w.core P).evalEqZero_2 (primesSubmodule_3 P (fun o => E o + E' o) ⊞₂ yp P E'))
        (w.A.reduceFiltration P (ξ.Y (fun o => zMod_2 (A o) (X o)) ⊞₂ y.Y X))
      have e2 : 2 / sc.G ^ 30 = 2 * (1 / sc.G ^ 30) := by ring
      have e4 : 4 / sc.G ^ 30 = 4 * (1 / sc.G ^ 30) := by ring
      linarith
    have frameInProof_12 : sc.G ^ 4 + sc.G ^ 4 + 1 / sc.G ^ 30 + 2 * (1 / sc.G) ≤ sc.G ^ 5 := by
      have h1 : 1 / sc.G ^ 30 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ hG1Impl
      have h2 : 1 / sc.G ≤ 1 := by rw [div_le_one hG0Impl]; linarith
      have h3 : sc.G ^ 5 = sc.G ^ 4 * sc.G := by ring
      have h4 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hG1Impl
      rw [h3]
      nlinarith
    have key := w.distLeSqrt (δ := 1 / sc.G) (S := sc.G ^ 5) (K := 1 / (8 * sc.G ^ 7)) hx hx'
      (by positivity) frameInProof_12 frameInProof_12 (by positivity) sc.ω hred (powLtOne_5 hG hΛ hε hB₂)
    have hsq : Real.sqrt (8 * sc.G ^ 5 * (1 / (8 * sc.G ^ 7))) = 1 / sc.G := by
      rw [show 8 * sc.G ^ 5 * (1 / (8 * sc.G ^ 7)) = (1 / sc.G) ^ 2 by field_simp <;> ring]
      exact Real.sqrt_sq (by positivity)
    have hErrBound := addLePow_28 hScEqLeTrans_2 sc.maxBound (o := 0) (Real.rpow_nonneg (by linarith) _)
    have : ResidueFamilyEstimates.oneInProof sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
    rw [hsq] at key
    rw [this]
    have hBallMembership_3 : 1 / sc.G ^ 30 ≤ 1 / sc.G := one_div_le_one_div_of_le hG0Impl (le_self_pow₀ hG1Impl (by norm_num))
    have e4 : 4 / sc.G ^ 30 = 4 * (1 / sc.G ^ 30) := by ring
    have hCardEqAddMem : 17 / sc.G = 17 * (1 / sc.G) := by ring
    linarith

end ArtinLSeries.FullImpl
