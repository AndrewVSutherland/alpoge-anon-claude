import P.AbcPolynomialMethod.AtomRules.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.AtomRules.ZModEqZero

namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)

variable {T : FinDecDepRulesData} {p : ℕ} [Fact p.Prime] {W : ResidueGeometry.ResidueGaussianGeometry p} {A : Type} [Fintype A]

theorem evalIdentity_255 (ξ : SubmoduleZModCarrier W T.n) (Z : A → MixedSampleSpace → ZMod (p ^ T.n))
    (w : G.matrixInProof_2 T.dep → A → WittVectorSubfieldCarrier p) (σ : ℝ) (s : UltrafilterTendstoAtTopRepData) (Y : T.V → T.ι → WittVectorSubfieldCarrier p) (hY : Y T.o = 0)
    (b : Bool) (x : submoduleInProof_6 (IhCases T.ι T.V)) :
    subInProof_57 ξ Z w σ s Y x =
      ((up T s b x).map (G.DepTightData.map fun v : Pt T => Y v.1)).eval (subInProof_29 ξ Z w σ) := by
  have hf : (fun v : Pt T => Y v.1) 0 = 0 := hY
  unfold subInProof_57 up
  rw [accCardIdentity_4]
  congr 2
  funext a
  exact (depIdentity_43 s (fun v : Pt T => Y v.1) hf (fun v => ((v, b) : Pt T)) a).symm

end Arithmetic.AllDegreesForm
