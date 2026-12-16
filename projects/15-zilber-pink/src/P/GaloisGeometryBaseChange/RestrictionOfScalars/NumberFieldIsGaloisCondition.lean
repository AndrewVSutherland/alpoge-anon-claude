module
public import P.GaloisReductionEstimates.LiftingModels.Height

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

structure NumberFieldBasisFinrankActData (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : ArithmeticGaussianGeometry) where
  W : GaussianGeometry L
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (W.M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  hCardIdentity : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), FiniteMassSubmoduleSystem.rank (e κ S) = Fintype.card D * FiniteMassSubmoduleSystem.rank S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ),
    e κ' (S.map t) = (e κ S).map (idealMemAdjoin b t)
  matrixSub : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ'),
    e κ (S.comap t) = (e κ' S).comap (idealMemAdjoin b t)
  matrixBound_17 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ), DerivationIntermediateFieldCondition b A (e κ S)
  hSIdentity : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), DerivationIntermediateFieldCondition b A S → ∃ S', e κ S' = S
  eqvInProof_3 : ∀ (g : renamingGroup MixedAlphabetIndex) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    e κ ((W.act.hom g).app κ S) = (A.act.hom g).app (κ × D) (e κ S)
  ext : ∀ (κ : Type) [Fintype κ], A.M.Sub κ →o W.M.Sub κ
  zEqW : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), e κ (ext κ U) = SubmoduleSystem.Sub.pi fun _ : D => U
  hStepIdentity : ∀ (x : PartitionPath MixedAlphabetIndex) (a : ℝ), x.IsFinitelySupportedFiltration → (W.F x).step a = ext Unit ((A.F x).step a)

def NumberFieldBasisFinrankActData.resSub {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    {b : Module.Basis D ℚ L} {A : ArithmeticGaussianGeometry} (evalIdentity_4 : NumberFieldBasisFinrankActData L b A) (ω : Module.Basis D ℤ (𝓞 L)) {P : Nat.Primes}
    (ι : 𝓞 L →+* AlgebraicClosureZMod P) {κ : Type} [Fintype κ] [DecidableEq κ] (S : evalIdentity_4.W.M.Sub κ) : (A.res P).M.Sub κ :=
  (A.red P (evalIdentity_4.e κ S)).map (matrixInProof_108 ω ι κ)

def NumberFieldIsGaloisCondition_4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : ArithmeticGaussianGeometry)
    (ω : Module.Basis (Fin (Module.finrank ℚ L)) ℤ (𝓞 L)),
    ∃ b : Module.Basis (Fin (Module.finrank ℚ L)) ℚ L, (∀ j, b j = (ω j : L)) ∧ ∃ evalIdentity_4 : NumberFieldBasisFinrankActData L b A,
      (∀ {κ : Type} [Fintype κ] (S : evalIdentity_4.W.M.Sub κ), evalIdentity_4.W.IsStepGenerated S → A.IsStepGenerated (evalIdentity_4.e κ S)) ∧
      (∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), A.IsStepGenerated U → evalIdentity_4.W.IsStepGenerated (evalIdentity_4.ext κ U)) ∧
      (∀ {κ : Type} [Fintype κ] (S : evalIdentity_4.W.M.Sub κ), ∀ ε > 0, ∃ S', evalIdentity_4.W.IsStepGenerated S' ∧ RealValuedLattice.rankDistance S S' < ε) ∧
      (∀ (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : evalIdentity_4.W.M.Sub κ) (a : 𝓞 L), a ≠ 0 →
        A.localImageDefectENNReal ℓ (idealMemAdjoin ω (a • (1 : Matrix κ κ (𝓞 L)))) (evalIdentity_4.e κ S) =
          (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (FiniteMassSubmoduleSystem.rank S)) ∧
      ∀ (P : Nat.Primes), ValuationCondition L P → ∀ ι : 𝓞 L →+* AlgebraicClosureZMod P,
        (∀ (g : renamingGroup MixedAlphabetIndex) {κ : Type} [Fintype κ] [DecidableEq κ] (S : evalIdentity_4.W.M.Sub κ),
          evalIdentity_4.resSub ω ι ((evalIdentity_4.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (evalIdentity_4.resSub ω ι S)) ∧
        (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (S : evalIdentity_4.W.M.Sub κ)
          (S' : evalIdentity_4.W.M.Sub κ'), evalIdentity_4.resSub ω ι (S.directSum S') = (evalIdentity_4.resSub ω ι S).directSum (evalIdentity_4.resSub ω ι S')) ∧
        (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L))
          (S : evalIdentity_4.W.M.Sub κ), (evalIdentity_4.resSub ω ι S).map (t.map ι) ≤ evalIdentity_4.resSub ω ι (S.map (toF t))) ∧
        ∀ U : A.M.Sub Unit, evalIdentity_4.resSub ω ι (evalIdentity_4.ext Unit U) = A.red P U

end ZeroFreeHalfPlane.Field
