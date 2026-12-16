module
public import P.WittLinearExtension.TeichmullerFibres.SubmoduleZModFixOnePointData
public import P.WittLinearExtension.TeichmullerFibres.FibSubfieldOnePointTeichmullerData
public import P.WittLinearExtension.TeichmullerFibres.ExistsEncodeBoundSubgroupZMod
public import P.WittLinearExtension.TeichmullerFibres.AntitoneConditionGam
public import P.WittLinearExtension.TeichmullerFibres.GamCone
public import P.WittLinearExtension.TeichmullerFibres.GamConeRev
public import P.WittLinearExtension.TeichmullerFibres.SubmonoidEndAlgebraMap
public import P.WittLinearExtension.TeichmullerFibres.SubmoduleZMod
public import P.WittLinearExtension.TeichmullerFibres.SubmonoidEndAct
public import P.WittLinearExtension.TeichmullerFibres.MatrixZMod
public import P.WittLinearExtension.TeichmullerWords.LamGt
public import P.ResidueGeometry.PrimeErrorTerms.Exact
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.ConeEqv2
public import P.Framework.PrimePowerFiltrations.LiftingModels.OnePointZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms ArtinLSeries.WittLinearExtension

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n r : ℕ}

namespace MeasurableSetActTheory

omit [W.IsDense] in
theorem encodeBoundGt (ι : ℕ ↪ ℕ) (m r : ℕ) :
    IsUniformLocal (fun ω (α : Fin (r + 1)) => encodeBound (p := p) (m := m) ι r α ω) := by
  have h := matrixZModZModGt (p := p) (ι := ι) (1 : stableGLModPow p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => isHomogeneousIdentity ι (ResidueGeometry.column (1 : stableGLModPow p m) l) ω) =
      fun ω α => encodeBound (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [encodeBound]
    rw [IsDenseAtTopTheory.finrankLeTotalDegree]
  rwa [e] at h

theorem encodeBound_9 [NeZero p] {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ windowRange p) {lam : ℝ≥0} (ok : SubringLamCondition p (gam U) lam)
    {m : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
    {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {ξ : SubmoduleZModCarrier W (m + 1)} (hξ : LamGamCondition S U lam m ξ)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : AntitoneCondition (m + 1) c) {η : MonotoneCharZeroCondition p W.M}
    (hη : FibIsDenseTheory.FibSubfieldOnePointTeichmullerData S ι hφ (X := X) (U := U) ξ c η) :
    SubmoduleZModFixOnePointData S (m + 1) U (fun ω α => encodeBound (m := m) ι r α ω) 0 c η := by
  obtain ⟨hcon, hSLeUniv, sqrtLog_7, hfix, hpos, hneg⟩ := FibIsDenseTheory.antitoneConditionGam S ι hφ hU hUI ok hξ hX hc hη
  have hinf := FibIsDenseTheory.gamCone S ι hφ hU hUI ok hξ hX hc hη
  have hallImpl := FibIsDenseTheory.gamConeRev S ι hφ hU hUI ok hξ hX hc hη
  have h0 : SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some (0 : ℤ)) = ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    simp [SpecAlgebraicClosureCarrier.mvPolynomialEqAeval, SpecAlgebraicClosureCarrier.idealInclusion, onePointEmbedding]
  refine ⟨hη.transNeENNReal, hfix, hpos, hneg, sqrtLog_7, fun y hy hg => ?_, fun hg => ?_, fun hf => (hinf hf).1,
    fun hf => (hinf hf).2.1, fun hf => (hinf hf).2.2.1, fun hf => (hinf hf).2.2.2, fun hi => (hallImpl hi).1,
    fun hi => (hallImpl hi).2⟩
  · rw [h0]
    exact hcon y hy hg
  · rw [h0]
    exact hSLeUniv hg

end MeasurableSetActTheory

theorem existsIco (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ windowRange p) {lam : ℝ≥0}
    (ok : SubringLamCondition p (gam U) lam) {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) (hn : 1 ≤ n) :
    ∃ η : ℤ → (Fin (r + 1) → ℕ → ℝ≥0) → MonotoneCharZeroCondition p W.M,
      (∀ v₀ c, AntitoneCondition n c → SubmoduleZModFixOnePointData S n U Z v₀ c (η v₀ c)) ∧
      ∀ v₀ c zMod_277 c', AntitoneCondition n c → AntitoneCondition n c' → CastSuccSuccCondition p (gam_2 c' U) →
        conePairing (η v₀ c) (η zMod_277 c') = coneInProof_3 p n (gam_2 c U) (gam_2 c' U) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ι⟩ : Nonempty (ℕ ↪ ℕ) := ⟨Function.Embedding.refl ℕ⟩
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.gamIdentity_4 hU hUI ok m ι
  obtain ⟨ξ, hξ⟩ := ArtinLSeries.WittLinearExtension.lamGt_18 p W D S U lam m hU hUI ok
  have hN : ∀ c : Fin (r + 1) → ℕ → ℝ≥0, ∃ η : MonotoneCharZeroCondition p W.M,
      AntitoneCondition (m + 1) c → FibIsDenseTheory.FibSubfieldOnePointTeichmullerData S ι hφ (X := X) (U := U) ξ c η := by
    intro c
    by_cases hc : AntitoneCondition (m + 1) c
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · obtain ⟨η, h⟩ := ZeroNeTopMeasurableConstTheory.existsEncodeBoundSubgroupZMod S ι hφ hU hUI ok hξ hX hc
        exact ⟨η, fun _ => h⟩
      · obtain ⟨η, h⟩ := FibIsDenseTheory.existsMeasurePrimeGam S ι hφ hr hU hUI ok hξ hX hc
        exact ⟨η, fun _ => h⟩
    · exact ⟨submonoidEnd.coeffEqSupport _ 0, fun h => absurd h hc⟩
  choose specCommRingCat_9 hValueNonneg_4 using hN
  have hL := MeasurableSetActTheory.encodeBoundGt (p := p) ι m r
  have hG : ∀ v₀ : ℤ, ∃ g : mixedRenamingGroup, moveVar g (fun ω α => encodeBound (m := m) ι r α ω) =
      fun ω => aevalIdentity_6 (v₀ : ZMod (p ^ (m + 1))) (Z ω) :=
    fun v₀ => ResidueGeometry.LevelLift.algebraicNumbersEqConj hL (PrimeCharPCondition_5.aevalIdentityGt hZImpl _)
  choose g hg using hG
  refine ⟨fun v₀ c => submonoidEnd.algebraMapInProof_7 (FibIsDenseTheory.subfieldInProof_39 (-(v₀ : PrimeFieldClosure p)))
      (submonoidEnd.hom (W.act.hom (g v₀)) (W.rank_act (g v₀) Unit) (specCommRingCat_9 c)), fun v₀ c hc => ?_,
    fun v₀ c zMod_277 c' hc hc' hi => ?_⟩
  · exact FibIsDenseTheory.submonoidEndAlgebraMap S hW hU hUI hZImpl hc
      (FibIsDenseTheory.submonoidEndAct S hU.measurableSet hUI hL (hg v₀) hc (MeasurableSetActTheory.encodeBound_9 S hU hUI ok ι hφ hξ hX hc (hValueNonneg_4 c hc)))
  · exact FibIsDenseTheory.submoduleZMod_98 S ι hφ hU hUI ok hξ hX hc hc' hi (hValueNonneg_4 c hc) (hValueNonneg_4 c' hc') hZImpl (hg v₀) (hg zMod_277)

end ArtinLSeries.ProjectiveLineCones
