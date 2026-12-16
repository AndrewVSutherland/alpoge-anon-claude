module
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZModFinrankIdentity
public import P.BoxTileEstimates.ShearedBoxEstimates.LocEqMeasure
public import P.BoxTileEstimates.ShearedBoxEstimates.ZModLeRangeIoi
public import P.BoxTileEstimates.TiledBoxFamilies.InjectiveLePow2
public import P.BoxTileEstimates.ShearedBoxEstimates.InjectiveBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxNeZeroTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxDepthTheory

variable {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ]

theorem sumEqInr_2 (e : InjectiveElimCondition Pl rInProof_4 σ) (f : σ → ℝ) :
    ∑ α, f α = ∑ π, ∑ i : Fin 2, f (inlInProof_15 e π i) + ∑ i, f (e (Sum.inr i)) := by
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

theorem inrIdentity_55 (e : InjectiveElimCondition Pl rInProof_4 σ) (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) :
    rangeIoi_4 n st = ∑ π, rangeIoi_4 n (fun i => st (inlInProof_15 e π i)) + ∑ i, rangeIoi n (st (e (Sum.inr i))) (st (e (Sum.inr i))) := by
  unfold rangeIoi_4
  exact sumEqInr_2 e _

theorem emptyIdentity_14 (e : InjectiveElimCondition Pl rInProof_4 σ) (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) :
    rangeIoi_10 e n st = ∑ π, rangeIoi_10 emptyInProof n (fun i => st (inlInProof_15 e π i)) := by
  unfold rangeIoi_10
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [Fintype.sum_unique]
  rfl

theorem powLeAdd_30 {x h P K ε : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hK : 1 ≤ K) (hε : 0 ≤ ε) (hSubMemPow : ε ≤ 21)
    (hxh : x ≤ h + ε) (hP : h ^ 2 ≤ P) (h3 : h ^ 2 ≤ 3 * K) : x ^ 2 ≤ P + 30 * K * ε := by
  have h1 : h ≤ 4 * K := by nlinarith
  have h2 : x ^ 2 ≤ (h + ε) ^ 2 := pow_le_pow_left₀ hx hxh 2
  nlinarith

theorem powBoundInProof_1289 {x A0Impl S δ u M K T c : ℝ} (hT : 100 ≤ T) (hValueNonneg : 0 ≤ δ) (hδ1 : δ ≤ 1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hM0Impl : 0 ≤ M) (hMulEqOne_2 : M ≤ M ^ 2) (hLogLePow_14 : M ≤ T) (hK1 : 1 ≤ K) (lieInProof_141 : M * K ≤ 2 * T ^ 2)
    (hc : 100000 ≤ c) (hx0 : 0 ≤ x) (hA0Impl : 0 ≤ A0Impl) (hx : x ≤ √A0Impl + δ + 60 * M * u)
    (hA : A0Impl ≤ S + 30 * M * K * (δ + 20 * u) + M * δ) (hS : S ≤ 2 * M * K) :
    x ^ 2 ≤ S + T ^ 10 * δ + c * (M ^ 2 * K + 1) * u := by
  have hK0 : 0 ≤ K := by linarith
  have hP0 : 0 ≤ M * K := mul_nonneg hM0Impl hK0
  have hPowEqLeTrans_102 : M ≤ M ^ 2 * K := le_trans hMulEqOne_2 (le_mul_of_one_le_right (sq_nonneg M) hK1)
  have hPK : M * K ≤ M ^ 2 * K := mul_le_mul_of_nonneg_right hMulEqOne_2 hK0
  have hMLeP : M ≤ M * K := le_mul_of_one_le_right hM0Impl hK1
  have hMulEqMulLeOfLeOneRight_3 : M * K * u ≤ M * K := mul_le_of_le_one_right hP0 hu1
  have hMulEqMulLeOfLeOneRight_2 : M * δ ≤ M := mul_le_of_le_one_right hM0Impl hδ1
  have hNatDegreeIdentity_4 : M * K * δ ≤ M * K := mul_le_of_le_one_right hP0 hδ1
  have hA' : A0Impl ≤ S + 30 * (M * K * δ) + 600 * (M * K * u) + M * δ := by
    have : 30 * M * K * (δ + 20 * u) = 30 * (M * K * δ) + 600 * (M * K * u) := by ring
    linarith
  have hA1 : A0Impl ≤ 700 * (M * K) := by linarith
  have hsq : √A0Impl ≤ 700 * (M * K) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hs0 : 0 ≤ √A0Impl := Real.sqrt_nonneg _
  have hx2 : x ^ 2 ≤ (√A0Impl + (δ + 60 * M * u)) ^ 2 := pow_le_pow_left₀ hx0 (by linarith) 2
  have hexpImpl : (√A0Impl + (δ + 60 * M * u)) ^ 2 =
      A0Impl + 2 * (δ * √A0Impl) + 120 * (M * u * √A0Impl) + (δ + 60 * M * u) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hA0Impl]; ring
  have hc1 : δ * √A0Impl ≤ 700 * (M * K * δ) + δ := by
    have := mul_le_mul_of_nonneg_left hsq hValueNonneg
    linarith [show δ * (700 * (M * K) + 1) = 700 * (M * K * δ) + δ by ring]
  have hMulEqMulNonneg_78 : 0 ≤ M * u := mul_nonneg hM0Impl hu0
  have hc2Impl : M * u * √A0Impl ≤ 700 * (M ^ 2 * K * u) + M * u := by
    have := mul_le_mul_of_nonneg_left hsq hMulEqMulNonneg_78
    linarith [show M * u * (700 * (M * K) + 1) = 700 * (M ^ 2 * K * u) + M * u by ring]
  have hPowEqMulLeMulOfNonnegRight_9 : M * u ≤ M ^ 2 * K * u := mul_le_mul_of_nonneg_right hPowEqLeTrans_102 hu0
  have hMvPolynomialIdentity_62 : M * K * u ≤ M ^ 2 * K * u := mul_le_mul_of_nonneg_right hPK hu0
  have hE : (δ + 60 * M * u) ^ 2 ≤ δ + 120 * (M * δ) + 3600 * (M ^ 2 * K * u) := by
    have h1 : δ ^ 2 ≤ δ := by nlinarith
    have h2 : δ * (M * u) ≤ M * δ := by
      have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hM0Impl hu1) hValueNonneg
      linarith [show δ * M = M * δ by ring]
    have h3 : M ^ 2 * u ^ 2 ≤ M ^ 2 * K * u := by
      have hu2 : u ^ 2 ≤ u := by nlinarith
      have := mul_le_mul_of_nonneg_left hu2 (sq_nonneg M)
      have h4 : M ^ 2 * u ≤ M ^ 2 * K * u :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg M) hK1) hu0
      linarith
    have : (δ + 60 * M * u) ^ 2 = δ ^ 2 + 120 * (δ * (M * u)) + 3600 * (M ^ 2 * u ^ 2) := by ring
    linarith
  have hExpBound_10 : 4000 * T ^ 2 ≤ T ^ 10 := by
    have : T ^ 10 = T ^ 2 * T ^ 8 := by ring
    have h8Impl : (4000 : ℝ) ≤ T ^ 8 := by
      calc (4000 : ℝ) ≤ 100 ^ 8 := by norm_num
        _ ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
    rw [this]; nlinarith [sq_nonneg T]
  have hPowIdentity_530 : M ≤ T ^ 2 := by nlinarith
  have hPowEqBy_624 : 1430 * (M * K * δ) + 121 * (M * δ) + 3 * δ ≤ T ^ 10 * δ := by
    have h1 : 1430 * (M * K) + 121 * M + 3 ≤ T ^ 10 := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 hValueNonneg
    linarith [show (1430 * (M * K) + 121 * M + 3) * δ = 1430 * (M * K * δ) + 121 * (M * δ) + 3 * δ by ring]
  have hPolynomialGtAlgebraMap : 0 ≤ M ^ 2 * K * u := by positivity
  have hcu : 100000 * (M ^ 2 * K * u) ≤ c * (M ^ 2 * K + 1) * u := by
    have h1 : c * (M ^ 2 * K + 1) * u = c * (M ^ 2 * K * u) + c * u := by ring
    have h2 := mul_le_mul_of_nonneg_right hc hPolynomialGtAlgebraMap
    have h3 : 0 ≤ c * u := mul_nonneg (by linarith) hu0
    linarith
  linarith

theorem logLeM_5 {m hi t : ℝ} (hm : 0 ≤ m) (hhi : 0 < hi) (h4 : 4 * hi ≤ t) :
    2 * m * hi ^ 2 * Real.log 2 / t ^ 2 ≤ m := by
  have ht : 0 < t := by linarith
  have hl : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hAlgebraMapNeZero : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have expInProof_148 : 16 * hi ^ 2 ≤ t ^ 2 := by nlinarith
  nlinarith [mul_nonneg hm (sq_nonneg hi), mul_nonneg (mul_nonneg hm (sq_nonneg hi)) hAlgebraMapNeZero.le]

theorem evalAddMonoidHomZModGt {Q : σ → ℕ} [∀ α, NeZero (Q α)] (X : MixedSampleSpace → Box Q) (hX : IsUniformLocal X) (α : σ) :
    IsUniformLocal fun o => X o α := by
  let φ : Box Q →+ ZMod (Q α) := Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α
  have hφ : Function.Surjective φ := fun y => ⟨Pi.single α y, by simp [φ]⟩
  exact FamilyOperations.comapGt (kerToFun φ hφ) X hX

theorem boxZModGt (e : InjectiveElimCondition Pl rInProof_4 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (X : MixedSampleSpace → Box Q) (hX : IsUniformLocal X)
    (π : Pl) : IsUniformLocal fun o (i : Fin 2) => X o (inlInProof_15 e π i) := by
  let φ : Box Q →+ ∀ i : Fin 2, ZMod (Q (inlInProof_15 e π i)) :=
    { toFun := fun x i => x (inlInProof_15 e π i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact FamilyOperations.comapGt (kerToFun φ (surjectiveGt e π)) X hX

end ArtinLSeries.BoxNeZeroTheory_2

namespace ArtinLSeries.BoxTileEstimates.RevMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates
open ArtinLSeries.BoxTileEstimates.BoxDepthTheory ArtinLSeries.BoxNeZeroTheory_2

theorem existsNeZeroInjective_4 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, FamilyOperations.GcdCondition ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) →
      radius ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y
              (fun o => zMod_2 (B' o) (Z o))) ^ 2 ≤
        rangeIoi_4 sc.n st - 2 * rangeIoi_10 e sc.n st / (k * σ') +
          2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 + (sc.T ^ c₁)⁻¹ +
          c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' ∧
      radius ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y
              (fun o => zMod_2 (B' o) (Z o))) ^ 2 ≤ rangeIoi_4 sc.n st + Fintype.card Pl * m + (sc.T ^ c₁)⁻¹ +
              c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' := by
  obtain ⟨isAdicCompleteIdeal_2, hA⟩ := injectiveLePow_3 hS (c₁ + 10)
  obtain ⟨cBImpl, hB⟩ := injectiveBound_4 hS (c₁ + 10)
  obtain ⟨mvPolynomialBound, hC⟩ := zModLeRangeIoi (c₁ + 10)
  refine ⟨max (max isAdicCompleteIdeal_2 cBImpl) (max mvPolynomialBound 100000), ?_⟩
  intro c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hs hhi hlh J k ν hν hk3 hkT realInProof_57
    σ' hAddEqBy_94 realInProof_65 hMulLeCard hΛ R hR1 hR2Impl s hs' realInProof_43 B' Z hBZ
  have hCNotMemAdjoin : isAdicCompleteIdeal_2 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hCBound_2 : cBImpl ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hcCImpl : mvPolynomialBound ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc0 : 100000 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  set X : MixedSampleSpace → Box Q := fun o => zMod_2 (B' o) (Z o) with hDerivativeIdentity_3
  have hX : IsUniformLocal X := FamilyOperations.comapGt boxGtZMod (pairVariables B' Z) hBZ
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hσ1 : (1 : ℝ) ≤ σ' := by exact_mod_cast hAddEqBy_94
  have hOneLeLo : 1 ≤ lo := le_trans hσ1 realInProof_65
  have hHiNonneg : 0 < hi := by linarith
  have hk0Impl : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hMulIdentity_212 : (0 : ℝ) < k * σ' := by positivity
  obtain ⟨hMBound_13, hMulEqDivNonneg, hBox_35, hLogLePow_12⟩ := rangeIoiLeCard (by omega : 1 ≤ c) hCS hs hOneLeLo hhi
  have hPowEqBy_113 : ∀ π, rangeIoi_4 sc.n (fun i => st (inlInProof_15 e π i)) ≤ 2 * m ∧
      0 ≤ rangeIoi_10 emptyInProof sc.n (fun i => st (inlInProof_15 e π i)) := fun π => by
    obtain ⟨h1, h2, -, -⟩ := rangeIoiLeCard (by omega : 1 ≤ c) (emptyGtInl e hCS π)
      (fun i j μ h => hs _ j μ h) hOneLeLo hhi
    refine ⟨?_, h2⟩
    simpa using h1
  set δ : ℝ := (sc.T ^ (c₁ + 10))⁻¹ with hMulEqLeMulOfOneLeRight
  have hValueNonneg : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
  have hu0 : (0 : ℝ) ≤ 1 / (σ' : ℝ) := by positivity
  have hu1 : 1 / (σ' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hσ1
  have hMvPolynomialGt : 2 * (m : ℝ) * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ m := logLeM_5 (by positivity) hHiNonneg hMulLeCard
  have hAlgebraMapIdentity_100 : ∀ π, radius ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v =>
        famBox emptyInProof (fun i => (J (inlInProof_15 e π i)).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y (fun o i => X o (inlInProof_15 e π i))) ^ 2 ≤
      (rangeIoi_4 sc.n (fun i => st (inlInProof_15 e π i)) - 2 * rangeIoi_10 emptyInProof sc.n (fun i => st (inlInProof_15 e π i)) / (k * σ') +
        2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) + 30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) := fun π => by
    obtain ⟨h, h0, hP, hx⟩ := hA c hCNotMemAdjoin w sc g hR hG emptyInProof (fun i => st (inlInProof_15 e π i)) m l L q₀ (fun i => N (inlInProof_15 e π i))
      (fun i => Q (inlInProof_15 e π i)) H (emptyGtInl e hCS π) lo hi (fun i j μ h => hs _ j μ h) hhi hlh
      (fun i => J (inlInProof_15 e π i)) ν hν hk3 hkT realInProof_57 σ' hAddEqBy_94 realInProof_65 hMulLeCard hΛ R hR1 hR2Impl s hs' realInProof_43 _ (boxZModGt e X hX π)
    obtain ⟨hp1, hp2⟩ := hPowEqBy_113 π
    have hdivImpl : 0 ≤ 2 * rangeIoi_10 emptyInProof sc.n (fun i => st (inlInProof_15 e π i)) / (k * σ') := by positivity
    refine powLeAdd_30 (RadialMetricAction.valueNonneg _) h0 (by linarith) (by positivity) ?_ ?_ hP ?_
    · have : 20 * (1 / (σ' : ℝ)) ≤ 20 := by linarith
      linarith
    · have : (20 : ℝ) / σ' = 20 * (1 / σ') := by ring
      linarith
    · linarith
  have hyi : ∀ i, radius ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 ≤
      rangeIoi sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) + δ := fun i =>
    hC c hcCImpl w sc g hR (J _) _ (evalAddMonoidHomZModGt X hX _)
  have hsplit := hB c hCBound_2 w sc g hR hG e st m l L q₀ N Q H hCS lo hi hs hhi hlh J ν hν hk3 hkT realInProof_57 σ' hAddEqBy_94 realInProof_65
    hMulLeCard hΛ R hR1 hR2Impl s hs' realInProof_43 X hX
  have hCardEqBy_175 : (Fintype.card rInProof_4 : ℝ) ≤ Fintype.card σ := by
    have hinj : Function.Injective fun i : rInProof_4 => e (Sum.inr i) := fun a b h => by
      simpa using e.injective h
    exact_mod_cast Fintype.card_le_of_injective _ hinj
  set M : ℝ := (Fintype.card σ : ℝ) with hMdImpl
  have hM0Impl : 0 ≤ M := by positivity
  have hK1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hε0 : 0 ≤ δ + 20 * (1 / (σ' : ℝ)) := by positivity
  have hSumLeSumIdentity_3 := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => hAlgebraMapIdentity_100 π
  have hSumLeSumIdentity_9 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hyi i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hSumLeSumIdentity_3 hSumLeSumIdentity_9
  have hSeq : (∑ π, (rangeIoi_4 sc.n (fun i => st (inlInProof_15 e π i)) -
        2 * rangeIoi_10 emptyInProof sc.n (fun i => st (inlInProof_15 e π i)) / (k * σ') +
        2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2)) +
      ∑ i, rangeIoi sc.n (st (e (Sum.inr i))) (st (e (Sum.inr i))) =
      rangeIoi_4 sc.n st - 2 * rangeIoi_10 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 := by
    rw [inrIdentity_55 e, emptyIdentity_14 e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have hLogLePow_14 : M ≤ sc.T := by
    have h1 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
        _ = sc.T := Real.rpow_one _
    exact le_trans hCS.card_le h1
  have lieInProof_141 : M * ((m : ℝ) + 1) ≤ 2 * sc.T ^ 2 := by
    rcases isEmpty_or_nonempty σ with valuationCondition_93 | ⟨⟨α⟩⟩
    · have : M = 0 := by rw [hMdImpl, Fintype.card_eq_zero]; simp
      rw [this, zero_mul]; positivity
    · have h1 := hLogLePow_12 α
      have h2 := hCS.hLogBound_3 α
      have hl : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h3 : (m : ℝ) * 0.69 ≤ m * Real.log 2 := mul_le_mul_of_nonneg_left hl.le hm0
      have hMulLeT : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
      calc M * ((m : ℝ) + 1) ≤ sc.T * (2 * sc.T) := mul_le_mul hLogLePow_14 hMulLeT (by positivity) (by positivity)
        _ = 2 * sc.T ^ 2 := by ring
  have hMulEqOne_2 : M ≤ M ^ 2 := by
    have := Nat.le_self_pow (two_ne_zero) (Fintype.card σ)
    rw [hMdImpl]; exact_mod_cast this
  have hPlNonneg : (0 : ℝ) ≤ Fintype.card Pl := by positivity
  have hCardEqBy_184 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ M * m := by
    have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 =
        (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) := by ring
    rw [h1]
    calc (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) ≤ (Fintype.card Pl : ℝ) * m :=
          mul_le_mul_of_nonneg_left hMvPolynomialGt hPlNonneg
      _ ≤ M * m := mul_le_mul_of_nonneg_right hBox_35 (by positivity)
  have hMulIdentity_519 : 0 ≤ 2 * rangeIoi_10 e sc.n st / (k * σ') := by positivity
  have hS2 : rangeIoi_4 sc.n st - 2 * rangeIoi_10 e sc.n st / (k * σ') +
      2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ 2 * M * ((m : ℝ) + 1) := by
    nlinarith
  have hAb : (∑ π, radius ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v =>
        famBox emptyInProof (fun i => (J (inlInProof_15 e π i)).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y (fun o i => X o (inlInProof_15 e π i))) ^ 2 +
      ∑ i, radius ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) ≤
      (rangeIoi_4 sc.n st - 2 * rangeIoi_10 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) +
        30 * M * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) + M * δ := by
    have h1 : (Fintype.card Pl : ℝ) * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) ≤
        M * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) :=
      mul_le_mul_of_nonneg_right hBox_35 (by positivity)
    have h2 : (Fintype.card rInProof_4 : ℝ) * δ ≤ M * δ := mul_le_mul_of_nonneg_right hCardEqBy_175 hValueNonneg
    have h3 : M * (30 * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ)))) =
        30 * M * ((m : ℝ) + 1) * (δ + 20 * (1 / (σ' : ℝ))) := by ring
    linarith
  have hA0Impl : (0 : ℝ) ≤ ∑ π, radius ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v =>
        famBox emptyInProof (fun i => (J (inlInProof_15 e π i)).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y (fun o i => X o (inlInProof_15 e π i))) ^ 2 +
      ∑ i, radius ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2 := by positivity
  have hx' : radius ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y X) ≤
      √(∑ π, radius ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v =>
        famBox emptyInProof (fun i => (J (inlInProof_15 e π i)).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y (fun o i => X o (inlInProof_15 e π i))) ^ 2 +
      ∑ i, radius ((J (e (Sum.inr i))).Y (fun o => X o (e (Sum.inr i)))) ^ 2) + δ + 60 * M * (1 / (σ' : ℝ)) := by
    have : 60 * M * (1 / (σ' : ℝ)) = 60 * (Fintype.card σ : ℝ) / σ' := by rw [hMdImpl]; ring
    rw [this]; exact hsplit
  have key := powBoundInProof_1289 hT hValueNonneg hδ1 hu0 hu1 hM0Impl hMulEqOne_2 hLogLePow_14 hK1 lieInProof_141 (c := (c : ℝ)) (by exact_mod_cast hc0)
    (RadialMetricAction.valueNonneg _) hA0Impl hx' hAb hS2
  have hPowEqFieldSimp_2 : sc.T ^ 10 * δ = (sc.T ^ c₁)⁻¹ := by
    rw [hMulEqLeMulOfOneLeRight, pow_add]
    have : sc.T ^ 10 ≠ 0 := by positivity
    field_simp
  have hcu : (c : ℝ) * (M ^ 2 * ((m : ℝ) + 1) + 1) * (1 / (σ' : ℝ)) =
      c * ((Fintype.card σ : ℝ) ^ 2 * (m + 1) + 1) / σ' := by rw [hMdImpl]; ring
  rw [hPowEqFieldSimp_2, hcu] at key
  refine ⟨key, ?_⟩
  have h3 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ Fintype.card Pl * m := by
    have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 =
        (Fintype.card Pl : ℝ) * (2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2) := by ring
    rw [h1]; exact mul_le_mul_of_nonneg_left hMvPolynomialGt hPlNonneg
  linarith


end ArtinLSeries.BoxTileEstimates.RevMeasureTheoryTheory
