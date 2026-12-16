module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.NormLeBoundedContinuousFunction

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.REqIsGaloisTheory_3
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : LocalResolutionData L}

abbrev Spec (k r : ℕ) : Type := Fin k ⊕ Fin (r - k - 1)

def aIdentity (k r : ℕ) : Option (Spec k r ⊕ Unit) → ℕ
  | none => k
  | some (.inr _) => k + 1
  | some (.inl (.inl i)) => i
  | some (.inl (.inr i)) => k + (i + 2)

def eisensteinSeriesUpperHalfPlane (F : E.LocalLogConditionRLeTopLeData) (k j : ℕ) : MixedSampleSpace → expIdentity E.w.D (F.S.N j) :=
  if j < k then F.X.X' j else F.X.X j

abbrev ExpIdentityCarrier (F : E.LocalLogConditionRLeTopLeData) (k : ℕ) : Type :=
  ((i : Fin k) → expIdentity E.w.D (F.S.N i)) × ((i : Fin (F.S.r - k - 1)) → expIdentity E.w.D (F.S.N (k + (i + 2))))

def T₀ (F : E.LocalLogConditionRLeTopLeData) (k : ℕ) : MixedSampleSpace → ExpIdentityCarrier F k :=
  fun ω => ((fun i => F.X.X' i ω), fun i => F.X.X (k + (i + 2)) ω)

def AlgebraicNumbersImpl (F : E.LocalLogConditionRLeTopLeData) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : ℕ := F.S.N (aIdentity k F.S.r (some γ))

instance instNeZeroAlgebraicNumbers_3 (F : E.LocalLogConditionRLeTopLeData) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : NeZero (AlgebraicNumbersImpl F k γ) := by
  unfold AlgebraicNumbersImpl; infer_instance

def sizeInProof_5 (F : E.LocalLogConditionRLeTopLeData) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) : MixedSampleSpace → expIdentity E.w.D (AlgebraicNumbersImpl F k γ) :=
  eisensteinSeriesUpperHalfPlane F k (aIdentity k F.S.r (some γ))

def mulEqDiagonal (F : E.LocalLogConditionRLeTopLeData) (k : ℕ) : Option (Spec k F.S.r ⊕ Unit) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun p => F.e (aIdentity k F.S.r p.1) p.2

def expInProof_70 (E : LocalResolutionData L) (i : ℕ) : ℝ := E.g.β * Real.exp ((((i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η)

theorem aIdentityLeCard (F : E.LocalLogConditionRLeTopLeData) {k : ℕ} (hk : k < F.r) (α : Option (Spec k F.S.r ⊕ Unit)) :
    aIdentity k F.S.r α ≤ F.r := by
  have hr := F.r_eq
  rcases α with _ | ((i | i) | u)
  · exact hk.le
  · have := i.isLt; simp only [aIdentity]; omega
  · have := i.isLt; simp only [aIdentity]; omega
  · simp only [aIdentity]; omega

theorem artinLSeriesLocalResolutionDataEq (F : E.LocalLogConditionRLeTopLeData) (k : ℕ) : eisensteinSeriesUpperHalfPlane F k k = F.X.X k := by
  simp [eisensteinSeriesUpperHalfPlane]

theorem addIdentity_412 (F : E.LocalLogConditionRLeTopLeData) (k : ℕ) : eisensteinSeriesUpperHalfPlane F (k + 1) k = F.X.X' k := by
  simp [eisensteinSeriesUpperHalfPlane]

theorem aIdentityIdentity_3 (F : E.LocalLogConditionRLeTopLeData) (k : ℕ) (γ : Spec k F.S.r ⊕ Unit) :
    eisensteinSeriesUpperHalfPlane F (k + 1) (aIdentity k F.S.r (some γ)) = eisensteinSeriesUpperHalfPlane F k (aIdentity k F.S.r (some γ)) := by
  rcases γ with (i | i) | u
  · have h1 : (i : ℕ) < k := i.isLt
    have h2 : (i : ℕ) < k + 1 := by omega
    simp only [aIdentity, eisensteinSeriesUpperHalfPlane, h1, h2, if_true]
  · have h1 : ¬ k + ((i : ℕ) + 2) < k := by omega
    have h2 : ¬ k + ((i : ℕ) + 2) < k + 1 := by omega
    simp only [aIdentity, eisensteinSeriesUpperHalfPlane, h1, h2, if_false]
  · have h1 : ¬ k + 1 < k := by omega
    have h2 : ¬ k + 1 < k + 1 := by omega
    simp only [aIdentity, eisensteinSeriesUpperHalfPlane, h1, h2, if_false]

theorem sizeEqAdd (F : E.LocalLogConditionRLeTopLeData) (k : ℕ) : sizeInProof_5 F k (.inr ()) = F.X.X (k + 1) := by
  have h1 : ¬ k + 1 < k := by omega
  simp only [sizeInProof_5, aIdentity, eisensteinSeriesUpperHalfPlane, h1, if_false] <;> rfl

theorem sizeIdentity_10 (F : E.LocalLogConditionRLeTopLeData) (k : ℕ) (i : Fin k) : sizeInProof_5 F k (.inl (.inl i)) = F.X.X' i := by
  have h1 : (i : ℕ) < k := i.isLt
  simp only [sizeInProof_5, aIdentity, eisensteinSeriesUpperHalfPlane, h1, if_true] <;> rfl

theorem sizeEqAdd_2 (F : E.LocalLogConditionRLeTopLeData) (k : ℕ) (i : Fin (F.S.r - k - 1)) :
    sizeInProof_5 F k (.inl (.inr i)) = F.X.X (k + ((i : ℕ) + 2)) := by
  have h1 : ¬ k + ((i : ℕ) + 2) < k := by omega
  simp only [sizeInProof_5, aIdentity, eisensteinSeriesUpperHalfPlane, h1, if_false] <;> rfl

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.REqIsGaloisTheory_3

end
