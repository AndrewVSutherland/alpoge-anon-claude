module
public import P.GaloisPrimeEstimates.ResidueCoordinates.Lam

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.BasisLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

theorem logBound_8 {j : ℕ} (hj : j < G.N) : ∃ g : mixedRenamingGroup,
    (∀ k < G.n, moveVar g (G.X k) = fun ω => expIdentity_3 b (G.X k ω) (G.icoInProof k * lieLeNorm b (G.unpairPair j ω))) ∧ moveVar g G.Z = G.ZcImpl j := by
  classical
  let submoduleZModEqCol : MixedSampleSpace → ((k : Fin G.n) → expIdentity D (G.submoduleInProof_18 k)) := fun ω k => G.X k ω
  let W : MixedSampleSpace → expIdentity D G.MatrixTraceCondition × expIdentity D G.B₀ := fun ω => (G.unpairPair j ω, G.ZcImpl j ω)
  obtain ⟨algebraicClosureInProof_18, hLogFactorial_2, hI⟩ := indepIff.mp G.valuationIdentity_2
  obtain ⟨hZImpl, hIndepIff_58, -⟩ := indepIff.mp hLogFactorial_2
  obtain ⟨-, hCs, -⟩ := indepIff.mp hIndepIff_58
  have hW : IsUniformLocal W :=
    ((iffCardSubmoduleIndep (E := fun i : Fin G.N => fun ω => (G.unpairPair i ω, G.ZcImpl i ω))).mp hCs).1 ⟨j, hj⟩
  have hXZ : Indep submoduleZModEqCol G.Z :=
    hI.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) fun ω ω' h => congrArg Prod.fst h
  have indepInProof_38 : Indep submoduleZModEqCol W :=
    hI.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) fun ω ω' h => congrArg (fun p => p.2.2 ⟨j, hj⟩) h
  have hV : IsUniformLocal fun ω => (submoduleZModEqCol ω, G.Z ω) := indepIff.mpr ⟨algebraicClosureInProof_18, hZImpl, hXZ⟩
  obtain ⟨hS, hSI⟩ := Indep.mvPolynomialDvdAeval algebraicClosureInProof_18 indepInProof_38 fun w : expIdentity D G.MatrixTraceCondition × expIdentity D G.B₀ =>
    Equiv.addRight (fun k : Fin G.n => expIdentity_2 b (G.submoduleInProof_18 k) (G.icoInProof k * lieLeNorm b w.1))
  have hZc : IsUniformLocal (G.ZcImpl j) := ExportDependsOnTheory.submoduleHASubmodule hW
  have hSLeZ := hSI.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
    (show IsDeterminedBy (G.ZcImpl j) W from fun ω ω' h => congrArg Prod.snd h)
  have hV' := indepIff.mpr ⟨hS, hZc, hSLeZ⟩
  obtain ⟨g, hg⟩ := conj' hV.1 hV'.1 (ExportDependsOnTheory.bothInProof hV hV')
  refine ⟨g, fun k hk => ?_, ?_⟩
  · funext ω
    exact congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  · funext ω
    exact congrArg Prod.snd (congrFun hg ω)

end ZeroFreeHalfPlane.Field.BasisLamTheory
