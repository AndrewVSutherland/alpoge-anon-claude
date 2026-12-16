module
public import P.GaloisReductionEstimates.RationalPointHeights.ToNNRealIdeal
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.IdealQuotient
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.CastEqZeroIffHltTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {adjoinMembership : κ → ℕ} [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership]

theorem setoidExtIffGt {K : Type} [Field K] (W : GaussianGeometry K) {Γ Δ Δ' : Type} (Y : MixedSampleSpace → Γ) {f : Γ → Δ}
    {g : Γ → Δ'} (h : Setoid.ker f = Setoid.ker g) :
    entropyFiltration W (fun o => f (Y o)) = entropyFiltration W (fun o => g (Y o)) := by
  apply leAntisymmSetoidBoundEq
  · intro ω ω' he
    exact (Setoid.ext_iff.mp h (Y ω) (Y ω')).mpr he
  · intro ω ω' he
    exact (Setoid.ext_iff.mp h (Y ω) (Y ω')).mp he

variable (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership) {X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership}

theorem adjoinMembershipEqMul (α : κ) : adjoinMembership α = w.m0 * D.M α * D.v₁ := by
  rw [D.hAdjoinMembershipEqProd α]
  simp only [AdjoinMembershipNeZeroScData.M, AdjoinMembershipNeZeroScData.N₀]
  ring

theorem adjoinMembershipNeZeroNe (α : κ) : w.m0 ≠ 0 ∧ D.M α ≠ 0 ∧ D.v₁ ≠ 0 ∧ D.v' α ≠ 0 := by
  have h1 : adjoinMembership α ≠ 0 := NeZero.ne _
  have h2 : powIdentityMembership ≠ 0 := NeZero.ne _
  rw [adjoinMembershipEqMul D α] at h1
  rw [D.hAdjoinMembershipIdentity α] at h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; apply h1; simp [h]
  · intro h; apply h1; simp [h]
  · intro h; apply h1; simp [h]
  · intro h; apply h2; simp [h]

open Classical in
theorem spanIdentity_72 (hX : IsUniformLocal fun o i => X i o) {p : valuationSubringInProof L} (hp : p ∈ D.Ps ∪ D.P₂) :
    boxSum Finset.univ (fun i : κ × Fin D.N => (D.toNNRealInProof i.1 p).toNNReal • entropyFiltration w.W (fun o =>
      (Ideal.Quotient.mk (D.idealInProof_5 p) (w.submoduleInProof_5 1 (fun o => zModQ (adjoinMembership i.1) (X i o)) o),
        elimInProof_10 (D.Ω i.1) (zModQ (adjoinMembership i.1) (X i o)), zMod_18 (adjoinMembership i.1) (D.v' i.1) (X i o)))) = D.submoduleToNNReal X p := by
  haveI : NeZero w.m0 := ⟨w.algebraMapInProof_5.hM0Pos.ne'⟩
  have evalInProof_31 := iffCardSubmoduleIndep.1 hX
  have hfunImpl : ∀ i : κ × Fin D.N, IsDeterminedBy (D.expIdentity_18 X i) (X i) := by
    intro i ω ω' h
    simp only [AdjoinMembershipNeZeroScData.expIdentity_18, AdjoinMembershipNeZeroScData.submoduleInProof_144, AdjoinMembershipNeZeroScData.toNNRealInProof_11, PairMemDomUpperData.submoduleInProof_5, h]
  unfold AdjoinMembershipNeZeroScData.submoduleToNNReal
  by_cases hPs : p ∈ D.Ps
  · rw [if_pos hPs]
    unfold normLeBoundedContinuousFunction
    refine congrArg (boxSum Finset.univ) (funext fun i => ?_)
    beta_reduce
    haveI : NeZero (D.M i.1) := ⟨(adjoinMembershipNeZeroNe D i.1).2.1⟩
    haveI : NeZero D.v₁ := ⟨(adjoinMembershipNeZeroNe D i.1).2.2.1⟩
    haveI : NeZero (D.v' i.1) := ⟨(adjoinMembershipNeZeroNe D i.1).2.2.2⟩
    have insertInProof_7 : D.toNNRealInProof i.1 p = D.s i.1 p := by simp only [AdjoinMembershipNeZeroScData.toNNRealInProof, if_pos hPs]
    rw [insertInProof_7]
    congr 1
    have hι : p.1.ι ((w.m0 : ℕ) : 𝓞 L) ≠ 0 := by
      rw [map_natCast]
      intro h0
      rw [CharP.cast_eq_zero_iff (AlgebraicClosureZMod p.1.P) (p.1.P : ℕ)] at h0
      have hlt : (w.m0 : ℝ) < ((p.1.P : ℕ) : ℝ) := lt_of_le_of_lt w.algebraMapInProof_5.hAlgebraMapBound_2 (D.hAlgebraMapStrictBound p hPs).2.1
      have hlt' : w.m0 < (p.1.P : ℕ) := by exact_mod_cast hlt
      exact absurd (Nat.le_of_dvd w.algebraMapInProof_5.hM0Pos h0) (not_le.mpr hlt')
    have hn : D.idealInProof_5 p = RingHom.ker p.1.ι * Ideal.span {((w.m0 : ℕ) : 𝓞 L)} := by
      simp only [AdjoinMembershipNeZeroScData.idealInProof_5, if_pos hPs]
    exact setoidExtIffGt w.W (X i)
      (setoidIdentity_18 (adjoinMembershipEqMul D i.1) (D.hAdjoinMembershipIdentity i.1) (w.linearIndependentMemSubmodule 1) p.1.ι hι hn)
  · have hP2 : p ∈ D.P₂ := by
      rcases Finset.mem_union.1 hp with h | h
      · exact absurd h hPs
      · exact h
    rw [if_neg hPs]
    have hI : MutuallyIndependent (D.expIdentity_18 X) := ZeroFreeHalfPlane.LocSubmoduleCondition.locLoc evalInProof_31.2 hfunImpl
    have hL : ∀ i, Loc (D.expIdentity_18 X i) := fun i => Loc.rootSharpMordellConjecture (evalInProof_31.1 i).1 (hfunImpl i)
    calc _ = normLeBoundedContinuousFunction w.W (D.expIdentity_18 X) (D.a₂.toNNReal • 1) := by
          unfold normLeBoundedContinuousFunction
          refine congrArg (boxSum Finset.univ) (funext fun i => ?_)
          haveI : NeZero (D.M i.1) := ⟨(adjoinMembershipNeZeroNe D i.1).2.1⟩
          haveI : NeZero D.v₁ := ⟨(adjoinMembershipNeZeroNe D i.1).2.2.1⟩
          haveI : NeZero (D.v' i.1) := ⟨(adjoinMembershipNeZeroNe D i.1).2.2.2⟩
          have insertInProof_7 : D.toNNRealInProof i.1 p = D.a₂ := by simp only [AdjoinMembershipNeZeroScData.toNNRealInProof, if_neg hPs, if_pos hP2]
          rw [insertInProof_7, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
          congr 1
          have hn : D.idealInProof_5 p = Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)} := by
            simp only [AdjoinMembershipNeZeroScData.idealInProof_5, if_neg hPs]
          exact setoidExtIffGt w.W (X i)
            (setoidIdentity_17 (adjoinMembershipEqMul D i.1) (D.hAdjoinMembershipIdentity i.1) (w.linearIndependentMemSubmodule 1) ⟨D.u i.1, rfl⟩ hn)
      _ = D.a₂.toNNReal • normLeBoundedContinuousFunction w.W (D.expIdentity_18 X) 1 := spanIdentitySmulApplyEq w.W _ _
      _ = D.a₂.toNNReal • D.IsAlgebraicCoeffCondition X := by
          rw [yIdentity w.W hI hL]
          rfl

end ZeroFreeHalfPlane.Field.QuantitativeImpl.CastEqZeroIffHltTheory
