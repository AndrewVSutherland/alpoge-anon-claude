module

public import P.GaloisReductionEstimates.LiftingModels.PosBound
public import P.GaloisPrimeEstimates.WitnessUpdates.NumberFieldDistinct2
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResIsGaloisTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem distBound_94 {K : Type} [Field K] {W : GaussianGeometry K} {ι : Type} (l : List ι)
    (u v : ι → W.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

private theorem distBound_44 {K : Type} [Field K] {W : GaussianGeometry K} {ι : Type} (s : Finset ι)
    (u v : ι → W.M.F) : dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  exact distBound_94 _ _ _

private theorem rangeBound_36 {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L}
    {p : valuationSubringInProof L} {κ : Type} [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) :
    Finite p.1.ι.range ∧ (Nat.card p.1.ι.range : ℝ) ≤ sc.T := by
  obtain ⟨C, _, _, _, _, _, hcard, h2, hT, _⟩ := TEqDecEqTheory.numberFieldDistinct K
  have he : Nat.card p.1.ι.range = Fintype.card C := by
    rw [← hcard]
    exact (Nat.card_congr (RingHom.quotientKerEquivRange p.1.ι).toEquiv).symm
  refine ⟨Nat.finite_of_card_ne_zero (by omega), ?_⟩
  rw [he]
  exact hT

theorem distLeSum_4 {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ}
    {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof} {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → MixedSampleSpace → expIdentity w.D ω} (hG : ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W) (t : κ → ℝ≥0) :
    dist (normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α => submoduleInProof_48 p (submoduleExpIdentity w X pos W (pos α))) t)
      (normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α o => submoduleInProof_48 p (X (pos α)) o + submoduleInProof_48 p (W α) o) t) ≤
        ∑ α, (t α : ℝ) * (2 * binEntropyBound (sc.τ / 4) sc.T) := by
  obtain ⟨hfin, hcardTImpl⟩ := rangeBound_36 K
  letI : Fintype p.1.ι.range := Fintype.ofFinite _
  have differentiableOnEqExp : Real.log (Fintype.card p.1.ι.range) ≤ sc.T := by
    rw [Fintype.card_eq_nat_card]
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans hcardTImpl
  have hT0Impl : (0 : ℝ) < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hEBound : sc.e / sc.T ≤ 1 := by
    rw [div_le_one hT0Impl]
    have h1 : 1 / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; linarith [sc.tEqLeSelfPowLe]
    linarith [sc.addLeLog, sc.tEqLeSelfPowLe]
  have hτ1 : sc.τ ≤ 1 := sc.hPowBound_2.trans (pow_le_one₀ (div_nonneg sc.valuePos.le hT0Impl.le) hEBound)
  have hτ2 : sc.τ / 4 ≤ 1 / 2 := by linarith
  have hV : Loc (fun o => ((fun γ => X γ o), (fun α => W α o))) := hG.hGt.1
  have hfunImpl : ∀ {Δ : Type} (Z : MixedSampleSpace → Δ), (∀ o o', (∀ γ, X γ o = X γ o') → (∀ α, W α o = W α o') → Z o = Z o') →
      Loc Z := fun Z hZImpl => hV.rootSharpMordellConjecture fun o o' h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact hZImpl o o' (fun γ => congrFun h₁ γ) (fun α => congrFun h₂ α)
  unfold normLeBoundedContinuousFunction
  refine (distBound_44 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [RadialMetricAction.distIdentity]
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  let Z₁ : MixedSampleSpace → p.1.ι.range := fun o => ⟨submoduleInProof_48 p (submoduleExpIdentity w X pos W (pos α)) o, ⟨_, rfl⟩⟩
  let Z₂ : MixedSampleSpace → p.1.ι.range := fun o => ⟨submoduleInProof_48 p (X (pos α)) o + submoduleInProof_48 p (W α) o,
    ⟨w.submoduleInProof_5 1 (X (pos α)) o + w.submoduleInProof_5 1 (W α) o, map_add _ _ _⟩⟩
  have e₁ : entropyFiltration (w.A.res p.1.P) (submoduleInProof_48 p (submoduleExpIdentity w X pos W (pos α))) = entropyFiltration (w.A.res p.1.P) Z₁ :=
    leAntisymmSetoidBoundEq (fun o o' h => congrArg Subtype.val h) (fun o o' h => Subtype.ext h)
  have e₂ : entropyFiltration (w.A.res p.1.P) (fun o => submoduleInProof_48 p (X (pos α)) o + submoduleInProof_48 p (W α) o) = entropyFiltration (w.A.res p.1.P) Z₂ :=
    leAntisymmSetoidBoundEq (fun o o' h => congrArg Subtype.val h) (fun o o' h => Subtype.ext h)
  rw [e₁, e₂]
  have hpr : eventProbability (fun o => Z₁ o ≠ Z₂ o) ≤ sc.τ / 4 := by
    have e : (fun o => Z₁ o ≠ Z₂ o) =
        fun o => submoduleInProof_48 p (submoduleExpIdentity w X pos W (pos α)) o ≠ submoduleInProof_48 p (X (pos α)) o + submoduleInProof_48 p (W α) o :=
      funext fun o => propext (not_congr Subtype.ext_iff)
    rw [e]
    exact posBound_5 hG α
  refine distLeMul_3 _ (hfunImpl Z₁ fun o o' hX hW => ?_) (hfunImpl Z₂ fun o o' hX hW => ?_) hpr hτ2 differentiableOnEqExp
  · have hs : submoduleExpIdentity w X pos W (pos α) o = submoduleExpIdentity w X pos W (pos α) o' := by
      unfold submoduleExpIdentity
      split
      · simp only [PairMemDomUpperData.submoduleSubfieldZMod, PairMemDomUpperData.submoduleInProof_5, hX, hW]
      · exact hX _
    apply Subtype.ext
    simp only [Z₁, submoduleInProof_48, PairMemDomUpperData.submoduleInProof_5, hs]
  · apply Subtype.ext
    simp only [Z₂, submoduleInProof_48, PairMemDomUpperData.submoduleInProof_5, hX, hW]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResIsGaloisTheory_2
