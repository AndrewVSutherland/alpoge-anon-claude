module
public import P.LogMeasureWeights.WeightFamilyBounds.SubmonoidEndLeLam
public import P.LogMeasureWeights.WeightFamilyBounds.OnePointZMod
public import P.LogMeasureWeights.WeightFamilyBounds.LamBound2
public import P.LogMeasureWeights.WeightFamilyBounds.RangeToNNReal
public import P.LogMeasureWeights.WeightFamilyBounds.MeasurePrimeIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {IsSymmSubCondition : PrimePowerFiltrationSystem D} {n : ℕ}
  {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset MixedAlphabetIndex}
  {G : Subgroup mixedRenamingGroup} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → MixedSampleSpace → ℤ} {ε₁ δ' δ M η specCommRingCat_9 ζ ρ : ℝ}

private theorem logBound_368 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ i μ, (a i μ : ℝ) ≤ B) :
    cardEqT p n a a ≤ n * (B ^ 2 * Real.log p) := by
  unfold cardEqT
  calc ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a i)) (ZeroFreeHalfPlane.aevalEqRange p (a i))
      = ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a i * a i)) (ZeroFreeHalfPlane.aevalEqRange p (fun _ => 1)) :=
        Finset.sum_congr rfl fun i _ => CoeNnrealRealOfBoundTheory.measurePrimeIdentity_7 fun μ _ => by simp
    _ ≤ ∑ _i ∈ Finset.range n, B ^ 2 * Real.log p :=
        Finset.sum_le_sum fun i _ => CoeNnrealRealOfBoundTheory.measurePrimeBound (by positivity)
          (fun μ _ => by
            have h1 := ha i μ
            have h2 := (a i μ).2
            simp only [Pi.mul_apply, NNReal.coe_mul]
            nlinarith) (fun μ _ => by simp)
    _ = n * (B ^ 2 * Real.log p) := by simp

private theorem subLeAdd_8 {ι : Type} [Fintype ι] [Nonempty ι] (P : ι → Prop) [DecidablePred P]
    (a b c : ι → ℝ) (B C X Z : ℝ) (hC : 0 ≤ C)
    (hptImpl : ∀ x, P x → b x ≤ a x / 2 + (1 / 2) * (B + c x + C))
    (hR : (𝔼 x, if P x then a x else 0) ≤ (𝔼 x, if P x then b x else 0) + X)
    (hE : (𝔼 x, if P x then c x else 0) ≤ Z) :
    (𝔼 x, if P x then a x - B else 0) ≤ 2 * X + Z + C := by
  have h1 : ∀ x ∈ (Finset.univ : Finset ι), (if P x then a x - B else 0) ≤
      2 * (if P x then a x else 0) - 2 * (if P x then b x else 0) + (if P x then c x else 0) + C := by
    intro x _
    split_ifs with h
    · have := hptImpl x h
      linarith
    · linarith
  calc (𝔼 x, if P x then a x - B else 0)
      ≤ 𝔼 x, (2 * (if P x then a x else 0) - 2 * (if P x then b x else 0) + (if P x then c x else 0) + C) :=
        Finset.expect_le_expect h1
    _ = 2 * (𝔼 x, if P x then a x else 0) - 2 * (𝔼 x, if P x then b x else 0) +
          (𝔼 x, if P x then c x else 0) + C := by
        rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Finset.expect_sub_distrib,
          ← Finset.mul_expect, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
    _ ≤ 2 * X + Z + C := by linarith

private theorem lamBound_55 {k t lam M δ ζ ε₁ ρ L : ℝ} (hk : 3 ≤ k) (ht : 1 ≤ t) (hlam : lam = k * t)
    (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ) (hε0 : 0 ≤ ε₁) (hε : ε₁ ≤ δ) (hL : L ≤ M) (hρ : 0 ≤ ρ) :
    2 * (k * (10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 + 8 * t * M ^ 2 * (13 * t * M ^ 2))) +
        1 / 2 * L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * lam ^ 2 * ρ) + 10 * lam ^ 2 * (32 * M ^ 3) * ε₁ ≤
      10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + k ^ 3 * ρ) := by
  subst hlam
  have hk0Impl : 0 < k := by linarith
  have ht0Impl : 0 < t := by linarith
  have hM0Impl : 0 < M := by linarith
  have varsX_2 : M ≤ M ^ 4 := le_self_pow₀ hM (by norm_num)
  have hPowEqPowLePowRight_47 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have hCardEqBy_27 : 0 ≤ M ^ 4 := by positivity
  have hA : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 := by positivity
  have topInProof_63 : 0 ≤ k * t ^ 2 * M ^ 4 := by positivity
  have hCt : 0 ≤ k ^ 2 * t * M ^ 4 := by positivity
  have hD : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by positivity
  have hR : 10 ^ 5 * (k * t) ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + k ^ 3 * ρ) =
      10 ^ 5 * (k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ)) + 10 ^ 5 * (k * t ^ 2 * M ^ 4) + 10 ^ 5 * (k ^ 2 * t * M ^ 4) +
        10 ^ 5 * (k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ) := by
    first | (field_simp; ring) | field_simp
  have coefficientNormInProof : 2 * (k * (10 ^ 4 * t * (k * t) * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 +
      8 * t * M ^ 2 * (13 * t * M ^ 2))) = 2 * 10 ^ 4 * (k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ)) +
        336 * (k * t ^ 2 * M ^ 4) := by ring
  have hClosedBallMembership : 0 ≤ t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ := by positivity
  have h3a : L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) ≤
      M * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) := mul_le_mul_of_nonneg_right hL hClosedBallMembership
  have hX : M * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) =
      M * t ^ 2 + M * k ^ 2 + M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) := by ring
  have h3bImpl : M * t ^ 2 ≤ k * t ^ 2 * M ^ 4 := by
    calc M * t ^ 2 ≤ M ^ 4 * t ^ 2 := mul_le_mul_of_nonneg_right varsX_2 (sq_nonneg t)
      _ = 1 * (t ^ 2 * M ^ 4) := by ring
      _ ≤ k * (t ^ 2 * M ^ 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = k * t ^ 2 * M ^ 4 := by ring
  have lamInProof_81 : M * k ^ 2 ≤ k ^ 2 * t * M ^ 4 := by
    calc M * k ^ 2 ≤ M ^ 4 * k ^ 2 := mul_le_mul_of_nonneg_right varsX_2 (sq_nonneg k)
      _ = 1 * (k ^ 2 * M ^ 4) := by ring
      _ ≤ t * (k ^ 2 * M ^ 4) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = k ^ 2 * t * M ^ 4 := by ring
  have lamInProof_82 : M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) ≤ k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by
    have hk3 : k ^ 2 + 2 ≤ k ^ 3 := by nlinarith
    have h1 : M * (k ^ 2 + 2) ≤ M ^ 4 * k ^ 3 :=
      mul_le_mul varsX_2 hk3 (by positivity) hCardEqBy_27
    calc M * ((k ^ 2 + 2) * (k * t) ^ 2 * ρ) = M * (k ^ 2 + 2) * ((k * t) ^ 2 * ρ) := by ring
      _ ≤ M ^ 4 * k ^ 3 * ((k * t) ^ 2 * ρ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k ^ 2 * t ^ 2 * M ^ 4 * k ^ 3 * ρ := by ring
  have hcoordEach_2 : 10 * (k * t) ^ 2 * (32 * M ^ 3) * ε₁ ≤ 320 * (k ^ 2 * t ^ 2 * M ^ 4 * δ) := by
    have h1 : M ^ 3 * ε₁ ≤ M ^ 4 * δ := mul_le_mul hPowEqPowLePowRight_47 hε hε0 hCardEqBy_27
    calc 10 * (k * t) ^ 2 * (32 * M ^ 3) * ε₁ = 320 * ((k * t) ^ 2 * (M ^ 3 * ε₁)) := by ring
      _ ≤ 320 * ((k * t) ^ 2 * (M ^ 4 * δ)) := by gcongr
      _ = 320 * (k ^ 2 * t ^ 2 * M ^ 4 * δ) := by ring
  rw [hR, coefficientNormInProof]
  have hFinrankEqMulLeMulOfNonnegLeft : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * δ := by positivity
  have hAddIdentity_24 : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * (δ + ζ) := by positivity
  have logInProof_160 : 1 / 2 * L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ) =
      1 / 2 * (L * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * (k * t) ^ 2 * ρ)) := by ring
  rw [logInProof_160]
  have hPowIdentity_104 : 0 ≤ k ^ 2 * t ^ 2 * M ^ 4 * ζ := by positivity
  linarith
open Classical in
theorem lamBound_27 (F : SubmoduleZModLamOnePointData IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η specCommRingCat_9 ζ ρ) :
    (𝔼 x : Fin k → Θ × G, if InjectiveClsCondition (onePointSubfield_3 p (sl ∘ ν) G) (onePointSubfield_4 p N') x then
        radius (submoduleUniv p (onePointSubfield_3 p (sl ∘ ν) G) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e I₀ G (Lv ∘ ν)) x) ^ 2 -
          lam ^ 2 * (cardEqT p n (toNNRealLam t lam e om) (toNNRealLam t lam e om) + cardEqT p n (toNNRealInProof_7 e om) (toNNRealInProof_7 e om)) else 0) ≤
      10 ^ 5 * lam ^ 2 * M ^ 4 * (δ + ζ + 1 / k + 1 / t + (k : ℝ) ^ 3 * ρ) := by
  haveI : Nonempty Θ := F.lifts.zMod_36
  have hy := F.hyps
  have ht1Impl : 1 ≤ t := F.ht
  have hM1 : 1 ≤ M := F.hM
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast F.hk3
  have hSqrtEqSqrtNonneg_3 : 0 ≤ ε₁ := F.hValueNonneg_5.trans F.hLe_2
  have hPowIdentity_117 : ε₁ ≤ δ ^ 2 := by linarith [F.hAddLePow, F.hη, F.hValueNonneg_4]
  have hδ1 : δ ≤ 1 := by nlinarith [F.hδ1, F.hValueNonneg]
  have hSqrtIdentity_8 : ε₁ ≤ 1 := hPowIdentity_117.trans F.hδ1
  have hLam_5 : ε₁ ≤ δ := hPowIdentity_117.trans (by nlinarith [F.hValueNonneg])
  have hLamNonneg_2 : 0 ≤ lam := by rw [hy.univIdentity]; positivity
  have hρ : 0 ≤ ρ := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (F.lifts.atom 0)
  have hAckIdentity : ∀ (a : ℕ → ℝ → ℝ≥0), (∀ i μ, (a i μ : ℝ) ≤ S + n + 2) → ∀ i μ, (a i μ : ℝ) ≤ 4 * M := by
    intro a ha i μ
    have := ha i μ
    linarith [F.hSM, F.hn]
  have transvectionInProof_6 : ∀ (a : ℕ → ℝ → ℝ≥0), (∀ i μ, (a i μ : ℝ) ≤ S + n + 2) → cardEqT p n a a ≤ 16 * M ^ 3 := by
    intro a ha
    refine (logBound_368 (by linarith) (hAckIdentity a ha)).trans ?_
    have := F.hnp
    nlinarith [sq_nonneg M]
  have lamInProof_93 : cardEqT p n (pS t lam e om n) (pS t lam e om n) + cardEqT p n (lamInProof_6 t lam e om n) (lamInProof_6 t lam e om n) ≤
      32 * M ^ 3 := by
    have h1 := transvectionInProof_6 _ fun i μ => (lamBound_9 hy i μ).1
    have h2 := transvectionInProof_6 _ fun i μ => (lamBound_9 hy i μ).2.1
    linarith
  have hCardEqCardPosIff : 1 ≤ 32 * M ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hM1]
  have hptImpl : ∀ x : Fin k → Θ × G, InjectiveClsCondition (onePointSubfield_3 p (sl ∘ ν) G) (onePointSubfield_4 p N') x →
      (∑ j, submonoidEndToNNReal IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e om F.T.β.η (onePointSubfield_3 p (sl ∘ ν) G (x j))
          (submoduleUniv p (onePointSubfield_3 p (sl ∘ ν) G) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e I₀ G (Lv ∘ ν)) x)) -
          (submoduleUniv p (onePointSubfield_3 p (sl ∘ ν) G) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e I₀ G (Lv ∘ ν)) x).ringHomEqSupport ≤
        radius (submoduleUniv p (onePointSubfield_3 p (sl ∘ ν) G) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e I₀ G (Lv ∘ ν)) x) ^ 2 / 2 +
          (1 / 2) * (lam ^ 2 * (cardEqT p n (toNNRealLam t lam e om) (toNNRealLam t lam e om) + cardEqT p n (toNNRealInProof_7 e om) (toNNRealInProof_7 e om)) +
            rangeToNNReal_2 (onePointZMod_24 p (sl ∘ ν) G x) t lam e om n + 10 * lam ^ 2 * (32 * M ^ 3) * ε₁) := by
    intro x hx
    set w := submoduleUniv p (onePointSubfield_3 p (sl ∘ ν) G) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e I₀ G (Lv ∘ ν)) x with hw
    let v : Fin k → OnePoint (ZMod p) := fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))
    have hAevalIdentity_7 : ∀ j, onePointSubfield_3 p (sl ∘ ν) G (x j) = onePointEmbedding (K := PrimeFieldClosure p) p (v j) := fun j => rfl
    have hInjectiveIdentity_5 : Function.Injective v := fun i j hij => hx.1 (by simp only [Function.comp_apply, hAevalIdentity_7, hij])
    have hsum : ∑ j, submonoidEndToNNReal IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e om F.T.β.η (onePointSubfield_3 p (sl ∘ ν) G (x j)) w =
        ∑ u ∈ onePointZMod_24 p (sl ∘ ν) G x, (submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p u)
          (t.toNNReal • labSpanRange IsSymmSubCondition n (lamInProof_8 t lam e om n) (lamInProof_7 t lam e om n) submoduleZMod_135 submoduleZMod_136 u) w - t * conePairing F.T.β.η w) := by
      rw [onePointZMod_24, Finset.sum_image (fun i _ j _ h => hInjectiveIdentity_5 h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [submonoidEndToNNReal, hAevalIdentity_7, Function.leftInverse_invFun (onePointEmbedding (K := PrimeFieldClosure p) p).injective (v j)]
    have hN : (onePointZMod_24 p (sl ∘ ν) G x).card = k := by
      rw [onePointZMod_24, Finset.card_image_of_injective _ hInjectiveIdentity_5]
      simp
    have hNN : Disjoint (onePointZMod_24 p (sl ∘ ν) G x) (onePointZMod_12 N') := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨c, hc, hcb, -⟩ := hx.2 j
      have hvc : v j = (c : OnePoint (ZMod p)) := (onePointEmbedding (K := PrimeFieldClosure p) p).injective hc
      obtain ⟨c', hc', matInProof_19⟩ := Finset.mem_image.1 hu'
      have : c' = c := OnePoint.coe_injective (matInProof_19.trans hvc)
      exact hcb (this ▸ hc')
    have hinf : (OnePoint.infty : OnePoint (ZMod p)) ∉ onePointZMod_24 p (sl ∘ ν) G x := by
      simp [onePointZMod_24]
    have hRangeEqRangeStep : w.MatrixSubmonoidEndCondition := (submoduleInProof_52 p _ _).fin
    have hE := submoduleBound_8 IsSymmSubCondition F.hw hy F.valuationIdentity_2 F.T hN hNN hinf hCardEqCardPosIff lamInProof_93 hSqrtEqSqrtNonneg_3 hSqrtIdentity_8 w hRangeEqRangeStep
    rw [hsum]
    exact hE
  have hR := clsSubmoduleUniv (onePointSubfield_3 p (sl ∘ ν) G) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e I₀ G (Lv ∘ ν)) (onePointSubfield_4 p N') k
    (submonoidEndToNNReal IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e om F.T.β.η) (ℓ := 8 * t * M ^ 2) (hMap_8 := 13 * t * M ^ 2)
    (ε := 10 ^ 4 * t * lam * M ^ 4 * (δ + ζ)) (powBoundInProof_70 F) (lamLeDist_2 F) (by positivity)
    (by have := F.hValueNonneg; have := F.hValueNonneg_2; positivity) (fun w hw A' hA' => submonoidEndLeLam F w hw A' hA')
  have hE := lamLeLog F
  have key := subLeAdd_8 (fun x => InjectiveClsCondition (onePointSubfield_3 p (sl ∘ ν) G) (onePointSubfield_4 p N') x)
    (fun x => radius (submoduleUniv p (onePointSubfield_3 p (sl ∘ ν) G) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e I₀ G (Lv ∘ ν)) x) ^ 2)
    (fun x => (∑ j, submonoidEndToNNReal IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e om F.T.β.η (onePointSubfield_3 p (sl ∘ ν) G (x j))
          (submoduleUniv p (onePointSubfield_3 p (sl ∘ ν) G) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e I₀ G (Lv ∘ ν)) x)) -
          (submoduleUniv p (onePointSubfield_3 p (sl ∘ ν) G) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e I₀ G (Lv ∘ ν)) x).ringHomEqSupport)
    (fun x => rangeToNNReal_2 (onePointZMod_24 p (sl ∘ ν) G x) t lam e om n)
    (lam ^ 2 * (cardEqT p n (toNNRealLam t lam e om) (toNNRealLam t lam e om) + cardEqT p n (toNNRealInProof_7 e om) (toNNRealInProof_7 e om)))
    (10 * lam ^ 2 * (32 * M ^ 3) * ε₁) _ _ (by positivity) hptImpl hR hE
  refine key.trans ?_
  have := lamBound_55 hk3 ht1Impl hy.univIdentity hM1 F.hValueNonneg F.hValueNonneg_2 hSqrtEqSqrtNonneg_3 hLam_5 F.hnp hρ
  calc _ = 2 * (k * (10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) + (8 * t * M ^ 2) ^ 2 +
        8 * t * M ^ 2 * (13 * t * M ^ 2))) + 1 / 2 * (n * Real.log p) * (t ^ 2 + k ^ 2 + (k ^ 2 + 2) * lam ^ 2 * ρ) +
        10 * lam ^ 2 * (32 * M ^ 3) * ε₁ := by ring
    _ ≤ _ := this

end ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl
