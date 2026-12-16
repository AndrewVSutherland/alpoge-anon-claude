module
public import P.WittLinearExtension.TeichmullerFibres.FibSubfieldOnePointTeichmullerData
public import P.WittLinearExtension.TeichmullerFibres.HyPos
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixEqZero
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory_2.RevMeasurableSetTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {ξ : SubmoduleZModCarrier W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}


omit [NeZero p] in
private theorem filterCofinite_2 {P : OnePoint (PrimeFieldClosure p) → Prop}
    (h : ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 → P ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) : ∀ᶠ s in Filter.cofinite, P s := by
  rw [Filter.eventually_cofinite]
  refine (Set.toFinite ({OnePoint.infty, ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))} :
    Set (OnePoint (PrimeFieldClosure p)))).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    exact absurd (h (Units.mk0 t h0) h1) hs

theorem matrixSubmonoidEnd (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam)
    (hξ : LamGamCondition S U lam m ξ)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) (hc : AntitoneCondition (m + 1) c)
    {η : MonotoneCharZeroCondition p W.M} (hη : FibSubfieldOnePointTeichmullerData S ι hφ (X := X) (U := U) ξ c η) {w : W.M.F}
    (hw : (powBoundFinsuppSingle hφ (X := X) r).DifferentiableOnIccCondition w) :
    conePairing (submonoidEnd.coeffEqSupport _ w) η = conePairing w (gamEncodeBound (U := U) (m := m) S ι c) := by
  classical
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hfix : ∀ (D : ℕ) (t : (PrimeFieldClosure p)ˣ), subgroupSub ((powBoundFinsuppSingle hφ (X := X) r).tor p D t)⁻¹ • w = w := by
    intro D t
    refine ArithmeticProofFramework.PrimePowerModules.subgroupSubEqX fun a => ?_
    rw [← map_inv, MatrixZModCondition.torEqPow]
    exact MatrixZModCondition.stabInProof (hw a) _
  have hSubfieldDistinct_3 : ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 →
      conePairing w (η.ringHomBound ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) = conePairing w (gamEncodeBound (U := U) (m := m) S ι c) := by
    intro s hs
    rw [hη.fib s hs]
    obtain ⟨c', hc'⟩ := subgroupSubGt_2 S ι hφ hU hUI ok hξ hX hc s
    have lim : Tendsto (fun D : ℕ => radius w * (|c'| / (p : ℝ) ^ D * √(ArithmeticProofFramework.totalRank (W.M.Sub Unit))))
        atTop (𝓝 0) := by
      simpa using ((ArtinLSeries.WittLinearExtension.PrimeSubfieldCondition_2.tendstoPeriodic p |c'|).mul_const
        (√(ArithmeticProofFramework.totalRank (W.M.Sub Unit)))).const_mul (radius w)
    have hle : |conePairing w (ξ (encodeBound ι r) (matrixInProof_53 r (WittVector.teichmuller p (s : PrimeFieldClosure p))) (evalEqZero_2 (m + 1) c)) -
        conePairing w (gamEncodeBound (U := U) (m := m) S ι c)| ≤ 0 := by
      refine ge_of_tendsto lim ?_
      filter_upwards [hc'] with D hD
      have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
      have hd := ArtinLSeries.WittLinearExtension.PrimeSubfieldCondition_2.distBound_35 (div_nonneg (abs_nonneg c') hpos.le)
        (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le))
      have he : conePairing w (gamEncodeBound (U := U) (m := m) S ι c) =
          conePairing w (subgroupSub ((powBoundFinsuppSingle hφ (X := X) r).tor p D (adjoinRoot D s))⁻¹ • gamEncodeBound (U := U) (m := m) S ι c) := by
        conv_rhs => rw [← hfix D (adjoinRoot D s)]
        rw [subgroupInProof_17.matrixIdentity_9]
      rw [he]
      refine (matrixLeDist_2 _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (valueNonneg _))
      rw [dist_comm]
      exact hd
    have h0 := abs_nonpos_iff.mp hle
    linarith
  have logHeightLeFinrank : ∀ᶠ s in cofinite, conePairing ((submonoidEnd.coeffEqSupport _ w : MonotoneCharZeroCondition p W.M).ringHomBound s) (η.ringHomBound s) = conePairing w (gamEncodeBound (U := U) (m := m) S ι c) :=
    filterCofinite_2 fun s hs => by rw [submonoidEnd.zIdentity_3]; exact hSubfieldDistinct_3 s hs
  exact tendsto_nhds_unique (submonoidEnd.tendstoGtMatrix (submonoidEnd.coeffEqSupport _ w) η)
    (tendsto_const_nhds.congr' (logHeightLeFinrank.mono fun s h => h.symm))

end ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory_2.RevMeasurableSetTheory
