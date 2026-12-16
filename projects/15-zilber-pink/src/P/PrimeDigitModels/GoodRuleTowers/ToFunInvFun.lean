module

public import P.PrimeDigitModels.WeightApproximation.StarIdentity
import P.Framework.PrimePowerFiltrations.EquivariantRules.Right

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory
open _root_.ArithmeticProofFramework
open RadialMetricAction ResidueGeometry DependsOnIndATheory
variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

def toFunInvFun (Γ : Type) [AddCommGroup Γ] : Γ × Γ ≃+ Γ × Γ where
  toFun c := (c.2, c.1 + c.2)
  invFun c := (c.2 - c.1, c.1)
  left_inv c := by simp
  right_inv c := by simp
  map_add' a b := Prod.ext rfl (add_add_add_comm _ _ _ _)

omit [AddCommGroup Γ] in
theorem eqvSmulGt {x : (MixedSampleSpace → Γ) → W.M.F} (hx : IsCenteredEquivariant x) (c : ℝ≥0) : IsCenteredEquivariant fun E => c • x E :=
  ⟨fun g E hE => by rw [smul_comm, hx.eqv g E hE], fun E hE => (hx.isCentered E hE).smul c⟩

variable [W.IsDense] {x y : (MixedSampleSpace → Γ) → W.M.F}
theorem addIdentity_56 (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (c : ℝ≥0) (hx' : IsCenteredEquivariant (shiftProj W c x))
    (hy' : IsCenteredEquivariant (shiftProj W c y)) {E E' V V' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables (pairVariables E E') (pairVariables V V'))) :
    projFixedByStabilizer (pairVariables E V) ((x E' ⊞₂ c • entropyFiltration W fun ω => E ω + E' ω) ⊞₂
      (y V' ⊞₂ c • entropyFiltration W fun ω => V ω + V' ω)) = shiftProj W c x E ⊞₂ shiftProj W c y V := by
  have part : ∀ {A A' : MixedSampleSpace → Γ} {z : (MixedSampleSpace → Γ) → W.M.F}, IsCenteredEquivariant z → IsUniformLocal (pairVariables A A') →
      (fun u => IsPolarToInvariants u ∧ IsFixedByStabilizer (pairVariables A A') u) (z A' ⊞₂ c • entropyFiltration W fun ω => A ω + A' ω) :=
    fun {A A' z} hz u =>
      have t : IsUniformLocal (pairVariables A' fun ω => A ω + A' ω) := u.comp (uniqueApplySymmApply (toFunInvFun Γ).toEquiv)
      ⟨topEqv hz (eqvSmulGt submoduleInProof_64 c) t, ((eqvStarIdentity hz.eqv (eqvSmulGt submoduleInProof_64 c).eqv).aevalEqU t).mono
        (dependsOnGt (fun p : Γ × Γ => (p.2, p.1 + p.2)) _)⟩
  have bound := distBound_55 h.pEqZero (submoduleInjective E E') (submoduleInjective V V') (part hx h.computableGt).2
    (part hy h.snd).2 (part hx h.computableGt).1 (addIdentity_17 hx.eqv c h.computableGt ▸ hx'.isCentered E h.computableGt.computableGt)
  rw [← addIdentity_17 hx.eqv c h.computableGt, ← addIdentity_17 hy.eqv c h.snd,
    (matrixConditionIffPolynomialIff _).1 (hy'.isCentered V h.snd.computableGt)] at bound
  simpa using bound

theorem indAllInProof_2 (hx : IsCenteredEquivariant x) (hy : IsCenteredEquivariant y) (c : ℝ≥0) (hx' : IsCenteredEquivariant (shiftProj W c x))
    (hy' : IsCenteredEquivariant (shiftProj W c y)) (h : Le x y) : Le (shiftProj W c x) (shiftProj W c y) := fun E V hEV => by
  have F := eqvSmulGt submoduleInProof_64 (W := W) (Γ := Γ) c
  obtain ⟨B, hB, ind⟩ := isRatLeSqrt (Γ × Γ) hEV.1
  have all : IsUniformLocal (pairVariables (pairVariables E fun ω => (B ω).1) (pairVariables V fun ω => (B ω).2)) :=
    equivProdProdProdComm (indepIff.2 ⟨hEV, hB, ind.symm⟩ : IsUniformLocal (pairVariables (pairVariables E V) B))
  have existsMatrixFull : IsUniformLocal (pairVariables (pairVariables (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2)
    (pairVariables V fun ω => (B ω).2)) := all.addGt id
  have step := compDefMapAddGt (toFunInvFun Γ) (starIdentity_6 hx F hy.eqv F.eqv h (submoduleInProof_68.smul c)) _ _ all
  simp only [starIdentity, Function.comp_def, toFunInvFun, AddEquiv.coe_mk, Equiv.coe_fn_mk] at step
  rw [← addIdentity_56 hx hy c hx' hy' all, ← addIdentity_56 hx hy c hx' hy' existsMatrixFull, addIdentity_128]
  exact congrArg (projFixedByStabilizer (pairVariables E V)) step

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory
