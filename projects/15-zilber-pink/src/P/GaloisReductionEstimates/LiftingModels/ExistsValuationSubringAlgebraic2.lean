module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition
public import P.GaloisReductionEstimates.LiftingModels.ExistsValuationSubringAlgebraic8
public import P.GaloisReductionEstimates.LiftingModels.TopHy
public import P.GaloisPrimeEstimates.ResidueVariableParts.IcoIndicatorLog
public import P.GaloisGeometryBaseChange.ResidueStepBounds.ResIdentity
public import P.GaloisPrimeEstimates.TelescopingSums.MatrixBound
public import P.GaloisPrimeEstimates.DepthProfiles.IoiLeMvPolynomial
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ExtendDefSideTheory

theorem indicatorIndicatorOfMem (g : TendstoFinsetSumCondition) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.LamCondition (g.icoIndicator i₀ i₁) := by
  classical
  have hind : ∀ {i : ℕ} {μ : ℝ}, μ ∈ g.tendstoGtElimDistinct i →
      ∀ i', (g.tendstoGtElimDistinct i').indicator (1 : ℝ → ℝ≥0) μ = if i' = i then 1 else 0 := by
    intro i μ hμ i'
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · simp only [hi, ↓reduceIte]
      exact Set.indicator_of_notMem (fun h' => Set.disjoint_left.mp (g.disjointInProof_2 hi) h' hμ) _
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold TendstoFinsetSumCondition.icoIndicator
    split_ifs
    · rw [Finset.sum_congr rfl (fun i' _ => hind hμ i'), Finset.sum_congr rfl (fun i' _ => hind hμ' i')]
    · rfl
  · unfold TendstoFinsetSumCondition.icoIndicator
    split_ifs
    · apply Finset.sum_eq_zero
      intro i hi
      exact Set.indicator_of_notMem (hμ i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 h)) _
    · rfl

theorem posGt_3 {D ν κ : Type} [Fintype D] [DecidableEq D] [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {X : ∀ γ, MixedSampleSpace → expIdentity D (AlgebraicNumbersImpl γ)} (hX : IsUniformLocal fun o γ => X γ o)
    {pos : κ → ν} (hinj : Function.Injective pos) : IsUniformLocal fun o α => X (pos α) o := by
  classical
  let f : (∀ γ, expIdentity D (AlgebraicNumbersImpl γ)) →+ (∀ α, expIdentity D (AlgebraicNumbersImpl (pos α))) :=
    { toFun := fun x α => x (pos α), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨fun γ => if h : ∃ α, pos α = γ then cast (congrArg (fun γ => expIdentity D (AlgebraicNumbersImpl γ)) h.choose_spec)
      (y h.choose) else 0, ?_⟩
    funext α
    have h : ∃ α', pos α' = pos α := ⟨α, rfl⟩
    show (if h : ∃ α', pos α' = pos α then cast (congrArg (fun γ => expIdentity D (AlgebraicNumbersImpl γ)) h.choose_spec)
      (y h.choose) else 0) = y α
    rw [dif_pos h]
    have key : ∀ (α' : κ) (e : pos α' = pos α), cast (congrArg (fun γ => expIdentity D (AlgebraicNumbersImpl γ)) e) (y α') = y α := by
      intro α' e
      obtain rfl := hinj e
      rfl
    exact key _ h.choose_spec
  exact IsUniformLocal.comp hX (cardEqFintypeCardCardSubtype f hsurj)

end ExtendDefSideTheory

open ExtendDefSideTheory in
theorem existsValuationSubringAlgebraic_4 (hH : NeZeroMeasurableConditionCondition L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof)
      (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → MixedSampleSpace → expIdentity w.D ω),
      ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W →
    ∀ (k : mixedRenamingGroup) (TrdegSubmoduleCondition BallEvalCondition : FamElimInrDepNilData), (∀ γ, moveVar k (X γ) = submoduleExpIdentity w X pos W γ) → (∀ α, moveVar k (W α) = W α) →
      TrdegSubmoduleCondition.Is (fun o α => X (pos α) o) → BallEvalCondition.Is (fun o α => W α o) → BallEvalCondition.LocSetoidCondition (fun o γ => X γ o) →
      TrdegSubmoduleCondition.LocSetoidCondition (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
    ∀ (hpos : K.U.IntegralIdentityLogCondition fun α => AlgebraicNumbersImpl (pos α)) (u : (w.A.res p.1.P).M.F),
      (u = 0 ∨ u = w.resInProof p (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) hpos fun α => X (pos α))) →
      L2Filtration.PairingsCancelOnSteps (BallEvalCondition.top (w.A.res p.1.P)) (BallEvalCondition.existsCharZeroIsAlgClosed (w.A.res p.1.P)) u ∧ conePairing u (BallEvalCondition.top (w.A.res p.1.P)) = 0 ∧
        dist (k • (u ⊞₂ BallEvalCondition.top (w.A.res p.1.P))) (u ⊞₂ BallEvalCondition.top (w.A.res p.1.P)) ≤ 50 * sc.e ∧
        L2Filtration.PairingsCancelOnSteps (TrdegSubmoduleCondition.top (w.A.res p.1.P)) (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed (w.A.res p.1.P)) u ∧ (∀ C, ExpIdentitySpanCondition w p W C → 0 ≤ conePairing u C) ∧
        radius u ≤ realInProof ^ 3 := by
  obtain ⟨c₀, hc₀⟩ := existsValuationSubringAlgebraic_3 hH
  refine ⟨c₀, ?_⟩
  intro c hc cF hcF w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ X pos ω _ W hG k TrdegSubmoduleCondition BallEvalCondition realInProof_48 hAddIdentity_12 hBX hBMemW realAlgebraicNumbers_3 realAlgebraicNumbers_5
    hpos u hu
  have hTBound_2 := K.hRealBound
  rcases hu with rfl | rfl
  · have hT : k • BallEvalCondition.top (w.A.res p.1.P) = BallEvalCondition.top (w.A.res p.1.P) := by
      rw [FamElimInrDepNilData.Is.top hBMemW, locIdentity k hBMemW.detLog]
      congr 1
      funext o α
      exact congrFun (hAddIdentity_12 α) o
    refine ⟨(L2Filtration.IsOpposite.sEqStep (topInProof_15 _ BallEvalCondition) 0).2 (by simp), by simp, ?_,
      (L2Filtration.IsOpposite.sEqStep (topInProof_15 _ TrdegSubmoduleCondition) 0).2 (by simp), fun C _ => by simp, ?_⟩
    · rw [xIdentity, hT, dist_self]
      exact mul_nonneg (by norm_num) sc.valuePos.le
    · rw [valueEqZero_8]
      positivity
  · have hXPos : IsUniformLocal fun o α => X (pos α) o := posGt_3 hG.hGt_2 hG.inj
    have hPosIdentity_6 : ∀ α, IsUniformLocal (X (pos α)) := fun α => (iffCardSubmoduleIndep.1 hXPos).1 α
    obtain ⟨Λ₁, hBounds, -⟩ := K.good κ (fun α => AlgebraicNumbersImpl (pos α)) id Function.injective_id hpos
    have e₁ : Λ₁.mvPolynomialEqAeval (fun α => X (pos α)) = K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) hpos (fun α => X (pos α)) :=
      hBounds _ hXPos
    have hP2 : 2 ≤ quantitativeInProof p := (p.1.P).2.two_le
    have hd : (Fintype.card w.D : ℝ) ≤ realInProof := by
      have h2 : (2 : ℝ) ≤ quantitativeInProof p := by exact_mod_cast hP2
      have hlt : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
      calc (Fintype.card w.D : ℝ) ≤ 2 ^ Fintype.card w.D := hlt.le
        _ ≤ (quantitativeInProof p : ℝ) ^ Fintype.card w.D := pow_le_pow_left₀ (by norm_num) h2 _
        _ ≤ realInProof := K.primrecSuccNonneg
    have nonnegativeLeMax : ∀ α, radius (Λ₁.part α (X (pos α))) ≤ realInProof ^ 2 := by
      intro α
      have hs := Λ₁.powEqFinrank α (X (pos α)) (hPosIdentity_6 α)
      have hn := K.hLogBound_26
      have hx := valueNonneg (Λ₁.part α (X (pos α)))
      have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      have hdd : (Fintype.card w.D : ℝ) ^ 2 ≤ realInProof ^ 2 := pow_le_pow_left₀ hd0Impl hd 2
      have h1 : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y ≤ 2 * realInProof ^ 2 * realInProof := by
        have hm := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2)
        calc 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y
            = 2 * (Fintype.card w.D : ℝ) ^ 2 * (sc.n * Real.log sc.Y) := by ring
          _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * realInProof := hm
          _ ≤ 2 * realInProof ^ 2 * realInProof := by nlinarith
      have h4 : radius (Λ₁.part α (X (pos α))) ^ 2 ≤ (realInProof ^ 2) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero).1 h4
    have sqrtLog_7 : radius (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) hpos (fun α => X (pos α))) ≤ realInProof ^ 3 := by
      rw [← e₁]
      calc radius (Λ₁.mvPolynomialEqAeval (fun α => X (pos α))) ≤ ∑ α, radius (Λ₁.part α (X (pos α))) := by
            unfold PairMemDomUpperData.FamImpl.mvPolynomialEqAeval
            exact SumMapToListSqrtMulTheory.spanLeCard_3 w _ _
        _ ≤ ∑ _α : κ, realInProof ^ 2 := Finset.sum_le_sum fun α _ => nonnegativeLeMax α
        _ = Fintype.card κ * realInProof ^ 2 := by simp
        _ ≤ realInProof * realInProof ^ 2 := mul_le_mul_of_nonneg_right K.card (by positivity)
        _ = realInProof ^ 3 := by ring
    obtain ⟨Λ', hpt', -⟩ := K.good ν AlgebraicNumbersImpl pos hG.inj hpos
    have e' : Λ'.mvPolynomialEqAeval X = K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) hpos (fun α => X (pos α)) := hpt' X hXPos
    have honeImpl : (1 : ℝ) ≤ quantitativeInProof_2 p := one_le_pow₀ (by exact_mod_cast (le_trans one_le_two hP2))
    have hUs : ∀ α, MeasurableCondition sc.n (icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p)) ∧ g.LamCondition (icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p)) ∧
        ∀ m μ, icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p) m μ ≤ 1 := fun α => by
      obtain ⟨-, h1, h2, -⟩ := expStrictBound g (K.iA α) honeImpl
      exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, fun m hm => h1.2.2.2 m (le_trans sc.nBound hm)⟩,
        indicatorIndicatorOfMem g (K.hLogBound_12 α), h2⟩
    have h0 : MeasurableCondition sc.n (0 : ℕ → ℝ → ℝ≥0) ∧ g.LamCondition (0 : ℕ → ℝ → ℝ≥0) ∧
        ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
      ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
        ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
    have hPrimesGt_3 : ∀ i, MeasurableCondition sc.n (PairMemDomUpperData.extendPos pos σ (fun α => icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p)) i) ∧
        g.LamCondition (PairMemDomUpperData.extendPos pos σ (fun α => icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p)) i) ∧
        ∀ m μ, PairMemDomUpperData.extendPos pos σ (fun α => icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p)) i m μ ≤ 1 := by
      intro i
      unfold PairMemDomUpperData.extendPos
      split_ifs
      · rw [Function.extend_def]
        split_ifs
        · exact hUs _
        · exact h0
      · exact h0
    have hG' : ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl (PairMemDomUpperData.extendPos pos σ fun α => icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p)) Λ' X pos ω W :=
      { hBindLePow := le_rfl
        hCtxIdentity := ⟨hPrimesGt_3, hG.hCtxIdentity.2⟩
        card := hG.card
        hGt_2 := hG.hGt_2
        lamEqMatrixZMod := by
          rw [e']
          have h3 := valueNonneg (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) hpos (fun α => X (pos α)))
          calc radius (K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) hpos (fun α => X (pos α))) ^ 2 ≤ (realInProof ^ 3) ^ 2 :=
                pow_le_pow_left₀ h3 sqrtLog_7 2
            _ = realInProof ^ 6 := by ring
        inj := hG.inj
        hGt := hG.hGt
        dvd := hG.dvd
        side := hG.side }
    obtain ⟨h1, h2, h3, -, h5, h6Impl⟩ :=
      hc₀ c hc cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl _ _ Λ' X pos ω W hG' k TrdegSubmoduleCondition BallEvalCondition realInProof_48 hAddIdentity_12 hBX hBMemW realAlgebraicNumbers_3 realAlgebraicNumbers_5
    rw [← e']
    refine ⟨h1, h2, h3, h5, h6Impl, ?_⟩
    rw [(DistLeMulRedTheory.resIdentity_2 w.toSubmoduleMaskElimMaskData p _).2, e']
    exact sqrtLog_7

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition
