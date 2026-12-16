import P.ResidueGeometry.ModuleRealizations.SubmoduleSubfieldSubfield
import P.ResidueGeometry.ModuleRealizations.PrimeSubfieldCondition
import P.ResidueGeometry.ModuleRealizations.SubtypeLinearEquiv
import P.ResidueGeometry.ModuleRealizations.SubmoduleSubfieldZMod
import P.ResidueGeometry.ModuleRealizations.AddSubmonoidSubmoduleSubfield
import P.ResidueGeometry.ModuleRealizations.LamZModCondition
import P.ResidueGeometry.ModuleRealizations.Reduce
import P.ResidueGeometry.ModuleRealizations.PrimeNeZeroCondition
import P.ResidueGeometry.ModuleRealizations.Subgroup
import P.ResidueGeometry.ModuleRealizations.SpecMove
import P.ResidueGeometry.ModuleRealizations.MoveComapBound
import P.ResidueGeometry.ModuleRealizations.MoveLam
import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition6
import P.ResidueGeometry.ModuleRealizations.SubmoduleZModCondition
import P.ResidueGeometry.ModuleRealizations.Matrix4
import P.ResidueGeometry.ModuleRealizations.HruleMatrix
import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition4
import P.ResidueGeometry.ModuleRealizations.TransvectionTransvectionMulApplyOfNe
import P.ResidueGeometry.ModuleRealizations.Matrix
import P.ResidueGeometry.ModuleRealizations.LastCastSuccNeLast
import P.ResidueGeometry.ModuleRealizations.HZBetaReduce
import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition5

namespace Arithmetic.AllDegreesForm
open ModFibreTransportBotData ModFibreTransportBotData.IsAlgClosedCharZeroCondition

theorem limOutWord : ArithmeticAllDegreesFormCondition_17 :=
  limUniq succWittVector subZeroLeAntisymm aevalIdentityTop limOut supportToList_2 wordInProof_3 zModSubmoduleSubfield overLineLaw
      limCancel
    inlInProof_23 subtypeLinearEquiv commSubgroupSub hclosureHcong

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm
open ModFibreTransportBotData ModFibreTransportBotData.IsAlgClosedCharZeroCondition

theorem fixLineLamHa : LamSubfieldCondition :=
  limLam fixLine equivIdentity_8 submoduleSubfieldSubgroupZMod disjointElimBind_2 lamAevalIdentity lamHa
      (supportToList succWittVector)
    lamAct limLam_2 lamSubmoduleSubfield lamInlInr topInProof_14 lamComapBound

end Arithmetic.AllDegreesForm

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm

theorem lamHZ : LamCondition_4 :=
  linesLam lamGamIdentity namesEmbedding lamKey lamUnfold lamLine lamHZ_2 zModCIdentity
      specMove lamSpan
    moveLam zModIdeal lamMeasurableSet moveComapBound lamSubmoduleSubfield comapBoundTor

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

namespace Arithmetic.AllDegreesForm

theorem lamCondition_2 : LamCondition_3 :=
  ModFibreTransportBotData.FramesImpl.frameRule ModFibreTransportBotData.FramesImpl.matrixCondition_21 ModFibreTransportBotData.FramesImpl.wittVectorIsUnitOfCoeffZeroNeZero
    ModFibreTransportBotData.FramesImpl.matrixDetTransvectionOfNe ModFibreTransportBotData.FramesImpl.ruleEventuallyAll
        ModFibreTransportBotData.FramesImpl.ruleEquiv

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm
open ModFibreTransportBotData.FramesImpl

theorem gramNormalLimRule : LamCondition_2 :=
  gramNormal limRule_2 hruleZeta ruleZeta hruleMatrix hruleHbase limKey limMatrix
      keyInProof subfieldMatrix
    limInProof hruleMatrix_2

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm
open ModFibreTransportBotData ModFibreTransportBotData.FramesImpl

theorem limRule_3 : LamCondition_9 :=
  limRule_5 succWittVector absurdMatrix ruleHY hZBetaReduce ruleHZ

end Arithmetic.AllDegreesForm

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace RuleZeroHomTheory
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n : ℕ}

theorem zModGt_12 {A : Type} [Fintype A] [DecidableEq A] {Z : A → MixedSampleSpace → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) :
    IsUniformLocal fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp [ha]⟩
  exact hZImpl.comp (ResidueGeometry.cardEqFintypeCardCardSubtype f hf)

theorem matrixInProof_136 : OrthonormalCondition (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

section Rule
variable [NeZero p] {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n} {κ : ℝ}

theorem matrixEqZMod (F : BaseSubmoduleZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → MixedSampleSpace → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : WittVectorSubfieldCarrier p)) d =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d hZImpl (zModGt_12 hZImpl L ha) matrixInProof_136
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (zModGt_12 hZImpl L ha)] at h
  rw [h]
  rfl

end Rule

theorem yIdentity_6 (lim : PrimeSubfieldCondition_2) {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {x x' : ℕ → M.F} {y y' : M.F}
    (hx : AtTopCondition_2 p x y) (hx' : AtTopCondition_2 p x' y')
    (isOpenMemTarget : ∃ C : ℝ, ∀ᶠ D in atTop, CondSuccCondition (x D) (x' D) (C / (p : ℝ) ^ D)) : y = y' := by
  obtain ⟨C, hC⟩ := isOpenMemTarget
  obtain ⟨c', hc'⟩ := hx'
  have hy' : AtTopCondition_2 p x y' := ⟨C + c', (hC.and hc').mono fun D h => by
    rw [add_div]
    exact h.1.trans h.2⟩
  exact (lim p M x).2.1 y y' hx hy'

end RuleZeroHomTheory

end Arithmetic.AllDegreesForm

end

end
