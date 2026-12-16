module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.PowLeMatrix
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.WitnessContexts.SpanUniv

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

def rangeIoi_11 (sc : UltrafilterTendstoAtTopRepData) {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (γ : ν) : ℝ :=
  ∑ τ' : L ≃ₐ[ℚ] L, rangeIoi_2 sc.n (a (γ, τ'))

def rangeIoi_15 (sc : UltrafilterTendstoAtTopRepData) {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (γ : ν) : ℝ :=
  ∑ τ' : L ≃ₐ[ℚ] L, rangeIoi sc.n (a (γ, τ')) (a (γ, τ'))

structure FamImpl (sc : UltrafilterTendstoAtTopRepData) (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (o : ℝ) where
  part : ∀ γ, (MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) → w.W.M.F
  eqv : ∀ γ, Eqv (part γ)
  topInProof_2 : ∀ γ (X : MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)), IsUniformLocal X → IsPolarToInvariants (part γ X)
  fix : ∀ γ (X : MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)), IsUniformLocal X → ResidueGeometry.IsFixedByStabilizer X (part γ X)
  submoduleZMod_16 : ∀ X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ), (∀ γ, IsUniformLocal (X γ)) →
    w.SubmoduleZModCondition sc a (fun γ => w.submoduleInProof_5 1 (X γ)) (boxSum Finset.univ fun γ => part γ (X γ))
  hMatrixLeO : ∀ γ (X : MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)), IsUniformLocal X → |conePairing (part γ X) (entropyFiltration w.W X) - rangeIoi_11 sc a γ| ≤ o
  neg_le : ∀ γ (X : MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)), IsUniformLocal X → ∀ B : FamElimInrDepNilData, radius (B.top w.W) ^ 2 ≤ sc.T ^ 2 →
    -rangeIoi_11 sc a γ - o ≤ conePairing (part γ X) (B.existsCharZeroIsAlgClosed w.W)
  gram : ∀ γ (X : MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)), IsUniformLocal X → |radius (part γ X) ^ 2 - rangeIoi_15 sc a γ| ≤ o
  powEqFinrank : ∀ γ (X : MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)), IsUniformLocal X →
    radius (part γ X) ^ 2 ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1

private theorem rangeIoiEqZero (n : ℕ) (b : ℕ → ℝ → ℝ≥0) : rangeIoi n 0 b = 0 := by
  simp [rangeIoi]

private theorem rangeIoiEqZero_3 (n : ℕ) (b : ℕ → ℝ → ℝ≥0) : rangeIoi n b 0 = 0 := by
  simp [rangeIoi]

private theorem rangeIoiEqZero_2 (n : ℕ) : rangeIoi_2 n 0 = 0 := by
  simp [rangeIoi_2]

private theorem rangeIoiIdentity_9 (n : ℕ) (b : ℕ → ℝ → ℝ≥0) (h : ∀ m μ, b m μ = 0 ∨ b m μ = 1) :
    rangeIoi n b b = rangeIoi_2 n b := by
  unfold rangeIoi rangeIoi_2
  refine Finset.sum_congr rfl fun m _ => ?_
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  rcases h m μ with h | h <;> simp [h]

private theorem rangeIoiIdentity_6 (sc : UltrafilterTendstoAtTopRepData) {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (β : L ≃ₐ[ℚ] L) (hβ : ∀ γ τ', τ' ≠ β → a (γ, τ') = 0)
    (h01Impl : ∀ γ m μ, a (γ, β) m μ = 0 ∨ a (γ, β) m μ = 1) (γ : ν) : rangeIoi_15 sc a γ = rangeIoi_11 sc a γ := by
  classical
  have hg : ∀ τ' τ'', rangeIoi sc.n (a (γ, τ')) (a (γ, τ'')) =
      if τ'' = β then (if τ' = β then rangeIoi_2 sc.n (a (γ, β)) else 0) else 0 := by
    intro τ' τ''
    split_ifs with h h'
    · rw [h, h', rangeIoiIdentity_9 _ _ (h01Impl γ)]
    · rw [hβ γ τ' h', rangeIoiEqZero]
    · rw [hβ γ τ'' h, rangeIoiEqZero_3]
  unfold rangeIoi_15 rangeIoi_11
  simp_rw [hg]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single β (fun b _ hb =>  by rw [hβ γ b hb, rangeIoiEqZero_2])
    (fun h => absurd (Finset.mem_univ _) h)]

variable {w} {sc : UltrafilterTendstoAtTopRepData} {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
  {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}

def FamImpl.mvPolynomialEqAeval (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a o) (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) : w.W.M.F :=
  boxSum Finset.univ fun γ => Λ.part γ (X γ)

theorem FamImpl.submoduleGt_14 (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a o) {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} (hX : ∀ γ, IsUniformLocal (X γ)) :
    w.SubmoduleZModCondition sc a (fun γ => w.submoduleInProof_5 1 (X γ)) (Λ.mvPolynomialEqAeval X) :=
  Λ.submoduleZMod_16 X hX

theorem FamImpl.rangeIoiCard (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a o) (β : L ≃ₐ[ℚ] L) (hβ : ∀ γ τ', τ' ≠ β → a (γ, τ') = 0)
    (h01Impl : ∀ γ m μ, a (γ, β) m μ = 0 ∨ a (γ, β) m μ = 1) {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)}
    (hX : IsUniformLocal (fun t γ => X γ t)) :
    |radius (Λ.mvPolynomialEqAeval X) ^ 2 - ∑ γ, rangeIoi_11 sc a γ| ≤ Fintype.card ν * o := by
  obtain ⟨hU, hI⟩ := iffCardSubmoduleIndep.mp hX
  have hx : ∀ γ, IsPolarToInvariants (Λ.part γ (X γ)) ∧ ResidueGeometry.IsFixedByStabilizer (X γ) (Λ.part γ (X γ)) :=
    fun γ => ⟨Λ.topInProof_2 γ (X γ) (hU γ), Λ.fix γ (X γ) (hU γ)⟩
  have hn : radius (Λ.mvPolynomialEqAeval X) ^ 2 = ∑ γ, radius (Λ.part γ (X γ)) ^ 2 :=
    (zMod_8 (h := w.toSubmoduleMaskElimMaskData) hI hx hx).2.1
  have hg : ∀ γ, rangeIoi_15 sc a γ = rangeIoi_11 sc a γ := rangeIoiIdentity_6 sc β hβ h01Impl
  rw [hn, ← Finset.sum_sub_distrib]
  calc |∑ γ, (radius (Λ.part γ (X γ)) ^ 2 - rangeIoi_11 sc a γ)|
      ≤ ∑ γ, |radius (Λ.part γ (X γ)) ^ 2 - rangeIoi_11 sc a γ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ antidiagonalTupleInProof_6 : ν, o := Finset.sum_le_sum fun γ _ => by rw [← hg γ]; exact Λ.gram γ (X γ) (hU γ)
    _ = Fintype.card ν * o := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable (w)

structure NeZeroCardLogPartData (tEq : UltrafilterTendstoAtTopRepData) (σ : L ≃ₐ[ℚ] L) (κ : Type) (SubmoduleMemPtsCondition : κ → ℕ → ℝ → ℝ≥0) (β c : ℝ) where
  idealUpdateMembership : ∀ (α : κ) (N : ℕ) [NeZero N], tEq.Y ^ tEq.n * (β * tEq.T) ^ c ≤ N →
    (Fintype.card w.D : ℝ) * Real.log N ≤ tEq.T → w.AtTopMeasureCondition tEq σ N (SubmoduleMemPtsCondition α)

variable {w}

def NeZeroCardLogPartData.IntegralIdentityLogCondition {tEq : UltrafilterTendstoAtTopRepData} {σ : L ≃ₐ[ℚ] L} {κ : Type} {SubmoduleMemPtsCondition : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (_U : w.NeZeroCardLogPartData tEq σ κ SubmoduleMemPtsCondition β c) (N : κ → ℕ) : Prop :=
  ∀ α, N α ≠ 0 ∧ tEq.Y ^ tEq.n * (β * tEq.T) ^ c ≤ N α ∧ (Fintype.card w.D : ℝ) * Real.log (N α) ≤ tEq.T

def NeZeroCardLogPartData.rationalPointEqOne {tEq : UltrafilterTendstoAtTopRepData} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {SubmoduleMemPtsCondition : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.NeZeroCardLogPartData tEq σ κ SubmoduleMemPtsCondition β c) (N : κ → ℕ) (hN : U.IntegralIdentityLogCondition N) (X : ∀ α, MixedSampleSpace → expIdentity w.D (N α)) : w.W.M.F :=
  boxSum Finset.univ fun α =>
    haveI : NeZero (N α) := ⟨(hN α).1⟩
    (U.idealUpdateMembership α (N α) (hN α).2.1 (hN α).2.2).Y (X α)

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
