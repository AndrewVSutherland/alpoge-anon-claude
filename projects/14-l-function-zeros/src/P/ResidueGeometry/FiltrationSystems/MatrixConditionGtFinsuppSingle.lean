module
public import P.ResidueGeometry.FiltrationSystems.WittVectorLow
public import P.ResidueGeometry.FiltrationSystems.GramEqDet
public import P.Framework.PrimePowerFiltrations.LiftingModels.TagMove
import P.ResidueGeometry.FiltrationSystems.Forms
import P.ResidueGeometry.FiltrationSystems.ElimInr
import P.Framework.PrimePowerFiltrations.LiftingModels.Below

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} [W.IsDense] (S : PrimePowerFiltrationSystem D)
  {γ : ℝ → ℝ≥0} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : SubringLamCondition p γ lam)
namespace PrimePowerFiltrationSystem
include ok

theorem coneLam_2 (g : stableGLModPow p m) : SmulBoxMatrixInfixlData {y | Cone (S.wittVectorLow γ lam ι '' {N | ArithmeticCondition g N}) y} where
  zero := .zero
  smul c _ h := .smul c h
  box _ h _ h' := .box h h'
  add x hx y hy z hz := by
    obtain ⟨d, mulEqCard, hx, hy, hz⟩ := ((atTopInProof_13 g).and ((S.yMemForms ok hx).and
      ((S.yMemForms ok hy).and (S.yMemForms ok hz)))).exists
    exact (S.formsLam ok mulEqCard).add x hx y hy z hz

theorem atTopAnd (g : stableGLModPow p m) (y : W.M.F) (h : Cone (S.wittVectorLow γ lam ι '' {N | ArithmeticCondition g N}) y) :
    SubMatrixLowRelEqCases y := by
  obtain ⟨d, mulEqCard, hy⟩ := ((atTopInProof_13 g).and (S.yMemForms ok h)).exists
  exact S.topLow ok mulEqCard hy

theorem lamEqFinrankIdentity (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    ∃ o, L2Filtration.IsOpposite (S.wittVectorLow γ lam ι (isHomogeneousMemAlgebraMap (ResidueGeometry.column (1 : stableGLModPow p m) l) j)) o ∧
    ∀ N, (∃ j' ≤ j, N = isHomogeneousMemAlgebraMap (ResidueGeometry.column (1 : stableGLModPow p m) l) j') ∨ FinrankIdentityCondition 1 l N →
      L2Filtration.PairingsCancelOnSteps (S.wittVectorLow γ lam ι (isHomogeneousMemAlgebraMap (ResidueGeometry.column (1 : stableGLModPow p m) l) j)) o (S.wittVectorLow γ lam ι N) := by
  have line : ∀ {i}, i ≤ m + 1 → S.wittVectorLow γ lam ι (isHomogeneousMemAlgebraMap (ResidueGeometry.column (1 : stableGLModPow p m) l) i) =
      S.G γ (m + 1) i (isHomogeneousIdentity ι (basisVec l : VectorModPow p m)) := fun hi =>
      (S.lamEqWittVector (submoduleFgSpanSingleton _ _)).trans (S.wittVectorEqAdd ok.pf submoduleSubfield_7 hi)
  obtain ⟨o, topInProof, topInProof_2, on, comapBound⟩ := S.submoduleSubfieldBound ok (ι := ι) l hj
  refine ⟨o, line hj ▸ topInProof, fun N hN => line hj ▸ ?_⟩
  rcases hN with ⟨j', hj', rfl⟩ | off
  · exact line (hj'.trans hj) ▸ comapBound j' hj'
  obtain ⟨d, inrInProof_2⟩ := S.existsElimInrLam (ι := ι) ok off
  have z := (S.lamRangeImage (ι := ι) ok (off.imp (·.1) (·.1))).1
  have hEqvReflIdentity := ((S.eqvReflSubmoduleMatrix ok.pf hj).eqv.aevalEqU submoduleZModSubmoduleSubfield).renamingZIdentity 
    (dependsOnSubmoduleSubfield (Finset.mem_singleton_self (elimBind p m ι l)))
  rw [topInProof.sEqStep, matrixEqZero_6 disjointElimBind.symm z inrInProof_2 hEqvReflIdentity,
    matrixEqZero_6 disjointElimBind.symm z inrInProof_2 on, add_zero]

open Classical in
private theorem lamEqWittVector_3 {N : subringInProof_5 p m} (h : ModulesCondition N) : ∀ᶠ d in atTop, S.wittVectorLow γ lam ι N =
    if N.FG then S.wittVector_4 γ ι (N ⊓ low p m d) else S.wittVector_4 γ ι (N ⊓ low p m d) ⊞₂ S.spanRange_6 γ lam ι m d := by
  by_cases fg : N.FG
  · obtain ⟨d, hd⟩ := lowIff.1 fg
    filter_upwards [eventually_ge_atTop d] with e he
    rw [ite_eq_left fg, S.lamEqWittVector fg,
      inf_eq_left (b := low p m e).2 (hd.trans (Finsupp.supported_mono (Set.Iio_subset_Iio he)))]
  · obtain ⟨d, hd⟩ := eventually_atTop.1 (h.resolve_left fg)
    filter_upwards [eventually_ge_atTop d] with e he
    rw [ite_eq_right fg, S.lamEqWittVector_2 ok fun l hl => hd l (he.trans hl)]

open Classical in
theorem matrixConditionGtFinsuppSingle : SupportedEqSpanSingleSupportSingleTheory.MatrixCondition_17 (fun N : {N : subringInProof_5 p m // ModulesCondition N} => S.wittVectorLow γ lam ι N.1)
    fun (g : stableGLModPow p m) N => ⟨valuationStrictBound g N.1, N.2.valuationStrictBound g⟩ := by
  intro g _ _ _ _ t a α
  obtain ⟨d, ⟨keep, -⟩, hz⟩ := ((lowIdentity_7 g).and (eventually_all.2 fun i =>
    (S.lamEqWittVector_3 (ι := ι) ok (a i).2).and (S.lamEqWittVector_3 (ι := ι) ok ((a i).2.valuationStrictBound g)))).exists
  simp only [fun i => (hz i).1, fun i => (hz i).2, iffNIdentityInvMulCancel]
  have move : ∀ N : subringInProof_5 p m, FiniteMassSubmoduleSystem.mapFiltration (W.act.hom (stableGLToRenaming _ ι g)) (W.rank_act _ Unit)
      (S.wittVector_4 γ ι (N ⊓ low p m d)) = S.wittVector_4 γ ι (valuationStrictBound g N ⊓ low p m d) := fun N => by
    rw [← GaussianGeometry.actFiltration, ← W.arithmeticActionLeftMulMatrix, S.matrixZModEqWittVector ok.pf (leLowIff (lowInProof d) inf_le_right), submoduleMapInfEq,
      keep]
  exact SupportedEqSpanSingleSupportSingleTheory.appCone_2 _ (W.rank_act _) (S.wittVectorLow_2 ok m d).1
    (by simpa [keep] using move (low p m d)) (fun _ => move _) (fun _ => move _)
    (fun _ => ⟨S.wittVectorLow_3 ok inf_le_right, S.wittVectorLow_3 ok inf_le_right⟩)
    (fun _ => ⟨S.wittVectorLow_3 ok inf_le_right, S.wittVectorLow_3 ok inf_le_right⟩) _ t α

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.PrimePowerModules
