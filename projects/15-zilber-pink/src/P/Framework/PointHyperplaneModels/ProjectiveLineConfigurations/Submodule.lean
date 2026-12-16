module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.EnumOnePoint
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.TendstoNhdsUniqueHEGt
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.ClipTendstoIffDistTendstoZero

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev MonotoneCharZeroCondition (M : FiniteMassSubmoduleSystem.{0} K) := submonoidEnd (Frobenius.ofPerfectRing K p) M
def submoduleInProof_34 (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) : MonotoneCharZeroCondition p M :=
  haveI : Nonempty (MonotoneCharZeroCondition p M) := ⟨0⟩
  limUnder atTop fun f => ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • (frobeniusData (Frobenius.ofPerfectRing K p) N z f).saturatedFiltration.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → OneCoordFiltration M)
theorem tendstoGtValuationBound : Tendsto (fun f => ((Frobenius.ofPerfectRing K p).Q f)⁻¹ •
    (frobeniusData (Frobenius.ofPerfectRing K p) N z f).saturatedFiltration.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f) atTop (𝓝 (submoduleInProof_34 p N z)) :=
  (ArithmeticProofFramework.BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.cauchySeqInProof (fun f => LeOfTendstoOfTendstoSqueezeZeroTheory.labGt_2 _ N z f)
    fun v _ => LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtLab _ (Fact.out : p.Prime).one_lt (z v)).tendsto_limUnder
theorem submoduleIdentity_2 (s : OnePoint K) : (submoduleInProof_34 p N z).ringHomBound s = frobeniusLimit p N z s := by
  have hf : LipschitzWith 1 (fun ξ : MonotoneCharZeroCondition p M => ξ.ringHomBound s) := LipschitzWith.mk_one fun ξ η => submonoidEnd.distBound_21 ξ η s
  exact tendsto_nhds_unique (((hf.continuous.tendsto _).comp (tendstoGtValuationBound p N z)).congr
    fun f => LeOfTendstoOfTendstoSqueezeZeroTheory.submonoidEndEq _ N z f s) (tendstoAtTop_5 p N z s)
theorem submoduleInProof_52 : submonoidEnd.DegMatrixCondition N z (submoduleInProof_34 p N z) :=
  ArithmeticProofFramework.BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.matrixLeOfTendstoOfTendsto (fun f => LeOfTendstoOfTendstoSqueezeZeroTheory.labGt_2 _ N z f)
    (fun v _ => LeOfTendstoOfTendstoSqueezeZeroTheory.tendstoGtLab _ (Fact.out : p.Prime).one_lt (z v)) (tendstoGtValuationBound p N z)
theorem submoduleIdentity_7 (s : OnePoint K) : radius (submoduleInProof_34 p N z) = radius (frobeniusLimit p N z s) := by
  rw [← submoduleIdentity_2 p N z s, submonoidEnd.matrixIdentityMatrixEq]
theorem submoduleIdentity_194 [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) :
    submoduleInProof_34 p {a, b} z = submonoidEnd.coeffEqSupport _ (z a ⊞₂ z b) :=
  submonoidEnd.submonoidEndStepEq _ _ fun s => by rw [submoduleIdentity_2, injInjectiveEq p z s h, submonoidEnd.zIdentity_3]
theorem addLeMatrix {a b : OnePoint K} (h : a ≠ b) (x y : OneCoordFiltration M) {ξ : MonotoneCharZeroCondition p M} (hξ : ξ.MatrixSubmonoidEndCondition) :
    submonoidEnd.isIntegralToSubring a x ξ + submonoidEnd.isIntegralToSubring b y ξ - ξ.ringHomEqSupport ≤ conePairing ξ (submonoidEnd.coeffEqSupport _ (x ⊞₂ y)) := by
  classical
  have H := (submoduleInProof_52 p {a, b} fun v => if v = a then x else y).le ξ hξ
  rw [submoduleIdentity_194 p _ h] at H
  simpa [submonoidEnd.TotalDegreeTopCondition, Finset.sum_pair h, h.symm] using H
theorem appSubmodule {M' : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M') (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) :
    submoduleInProof_34 p N (fun v => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z v)) = (submoduleInProof_34 p N z).hom φ hφ :=
  submonoidEnd.submonoidEndStepEq _ _ fun s => by rw [submoduleIdentity_2, appRangeCondition, submonoidEnd.appIdentity_5, submoduleIdentity_2]
theorem submoduleIdentity_28 {n n' : OneCoordFiltration M} (hn : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v)) (a : OnePoint K → ℝ≥0) :
    submoduleInProof_34 p N (fun v => z v ⊞₂ a v • n) = submoduleInProof_34 p N z ⊞₂ submonoidEnd.coeffEqSupport _ ((∑ v ∈ N, a v) • n) := by
  have hupImpl : ∑ v ∈ N, conePairing (z v) n ≤ conePairing (submoduleInProof_34 p N z) (submonoidEnd.coeffEqSupport _ n) := by
    rw [matrixIdentity, ← submonoidEnd.matrixIdentity_49]; exact (submoduleInProof_52 p N z).le _ (by simp [submonoidEnd.MatrixSubmonoidEndCondition, submonoidEnd.matrixEqZero_9])
  refine submonoidEnd.submonoidEndStepEq _ _ fun s => ?_
  rw [submonoidEnd.antisymmMatrixBoundEq_2 _ _ s ?_, submoduleIdentity_2, submoduleIdentity_2, submonoidEnd.zIdentity_3, sumIdentity_6 p N z s hn hk a]
  rw [submonoidEnd.zIdentity_3, submoduleIdentity_2, submonoidEnd.matrixLintegralCongrEq, matrixIdentity_2, matrixIdentity_2]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hupImpl) (NNReal.coe_nonneg _)
  have h0 := Finset.sum_add_distrib.symm.trans (Finset.sum_eq_zero fun v hvImpl => (L2Filtration.IsOpposite.iffStepAddComm hn).1 (hk v hvImpl))
  linarith [matrixBound_6 p N z s n', L2Filtration.IsOpposite.matrixNonpos hn (frobeniusLimit p N z s)]

theorem matrixBound_19 (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) (ξ : ℝ≥0) (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (η : MonotoneCharZeroCondition p M) : conePairing (submoduleInProof_34 p N z) η / ξ ≤ submonoidEnd.isIntegralToSubring s (ξ⁻¹ • frobeniusLimit p N z s) η :=
  LeOfTendstoOfTendstoSqueezeZeroTheory.matrixBound_86 _ N z (tendstoGtValuationBound p N z) h2 hs (tendstoAtTop_5 p N z s) hξ h0 η
theorem distLeSubmodule_2 {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') :
    dist ((submoduleInProof_34 p N z).valueNonnegPolynomialLe d) (submoduleInProof_34 p N fun v => d.mapFiltration (z v)) ^ 2 ≤
      radius (submoduleInProof_34 p N fun v => d.mapFiltration (z v)) ^ 2 - radius (submoduleInProof_34 p N z) ^ 2 := by
  have H := submoduleInProof_52 p N z
  obtain ⟨hfin, hdegImpl⟩ := submonoidEnd.lowLimLe N z d H.fin
  have hs := (submoduleInProof_52 p N fun v => d.mapFiltration (z v)).powLeDist hfin
  rw [(submonoidEnd.matrixIdentity_322 (submoduleInProof_34 p N z) (submoduleInProof_34 p N z) d).2] at hs
  linarith [H.eq]
private theorem submoduleLeMatrix_3 {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (h3 : 3 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) : radius (submoduleInProof_34 p N z) ^ 2 - (N.card - 2) * (radius (submoduleInProof_34 p N z) *
      (radius (submoduleInProof_34 p N fun v => d.mapFiltration (z v)) - radius (submoduleInProof_34 p N z))) ≤
        conePairing (d.mapFiltration (frobeniusLimit p N z s)) (((submoduleInProof_34 p N z).valueNonnegPolynomialLe d).ringHomBound s) := by
  classical
  set c : ℝ≥0 := ((N.card - 2 : ℕ) : ℝ≥0)
  have hcR : (c : ℝ) = N.card - 2 := by
    simp only [c, NNReal.coe_natCast, Nat.cast_sub (by omega : 2 ≤ N.card), Nat.cast_ofNat]
  have hcpos : (0 : ℝ) < c := by simp [c]; omega
  have addBound_2 := matrixBound_19 p N z (by omega) hs c hcR.ge (NNReal.coe_pos.1 hcpos).ne' (submoduleInProof_34 p N z)
  rw [matrixEqPow, div_le_iff₀ hcpos] at addBound_2
  have e : ∀ v ∈ N, Function.update z s (c⁻¹ • frobeniusLimit p N z s) v = z v := fun v hvImpl =>
    Function.update_of_ne (by rintro rfl; exact hs hvImpl) _ _
  have H := submoduleInProof_52 p N z
  have D1 := ArithmeticProofFramework.BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.insertEqAdd hs e (submoduleInProof_34 p N z)
  obtain ⟨hfin, hdegImpl⟩ := submonoidEnd.lowLimLe (insert s N) (Function.update z s (c⁻¹ • frobeniusLimit p N z s)) d H.fin
  have D2 := ArithmeticProofFramework.BinaryForms.LeOfTendstoOfTendstoSqueezeZeroTheory.insertEqAdd hs (fun v hvImpl => congrArg d.mapFiltration (e v hvImpl)) ((submoduleInProof_34 p N z).valueNonnegPolynomialLe d)
  simp only [Function.update_self] at D1 D2
  have cf := submonoidEnd.matrixBound_3 (ξ := (submoduleInProof_34 p N z).valueNonnegPolynomialLe d) (s := s) (z := d.mapFiltration (c⁻¹ • frobeniusLimit p N z s))
  rw [d.continuousContinuousEq_2, matrixIdentity_4, NNReal.coe_inv, le_inv_mul_iff₀ hcpos] at cf
  have hle := (submoduleInProof_52 p N fun v => d.mapFiltration (z v)).le _ hfin
  have hcs := (le_abs_self _).trans (matrixLeMul ((submoduleInProof_34 p N z).valueNonnegPolynomialLe d) (submoduleInProof_34 p N fun v => d.mapFiltration (z v)))
  rw [(submonoidEnd.matrixIdentity_322 (submoduleInProof_34 p N z) (submoduleInProof_34 p N z) d).2] at hcs
  rw [d.continuousContinuousEq_2] at D2
  rw [← hcR]
  nlinarith [H.eq, hcpos.le]
theorem distCard_2 {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) :
    let S := radius (frobeniusLimit p N z s)
    let S' := radius (frobeniusLimit p N (fun v => d.mapFiltration (z v)) s)
    dist (d.mapFiltration (frobeniusLimit p N z s)) (frobeniusLimit p N (fun v => d.mapFiltration (z v)) s) ≤
      √(2 * (N.card - 2) * (S * (S' - S))) + √(S' ^ 2 - S ^ 2) := by
  intro S S'
  have hip := submoduleLeMatrix_3 p N z d h3 hs
  have h2 := distLeSubmodule_2 p N z d
  rw [submoduleIdentity_7 p N z s, submoduleIdentity_7 p N _ s] at hip h2
  have h1 : dist (d.mapFiltration (frobeniusLimit p N z s)) (((submoduleInProof_34 p N z).valueNonnegPolynomialLe d).ringHomBound s) ^ 2 ≤ 2 * (N.card - 2) * (S * (S' - S)) := by
    rw [integrableOnEqIoi, d.matrixIdentityEq_3, submonoidEnd.matrixIdentityMatrixEq, (submonoidEnd.matrixIdentity_322 (submoduleInProof_34 p N z) (submoduleInProof_34 p N z) d).2, submoduleIdentity_7 p N z s]
    linarith
  refine (dist_triangle _ _ _).trans (add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt h1)) ?_)
  rw [← submoduleIdentity_2]
  exact (submonoidEnd.distBound_21 _ _ s).trans ((le_abs_self _).trans (Real.abs_le_sqrt h2))
theorem distCardLeAntisymmGt {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (h3 : 3 ≤ N.card) {s : OnePoint K} (hs : s ∉ N)
    (h : radius (frobeniusLimit p N (fun v => d.mapFiltration (z v)) s) ≤ radius (frobeniusLimit p N z s)) :
    d.mapFiltration (frobeniusLimit p N z s) = frobeniusLimit p N (fun v => d.mapFiltration (z v)) s := by
  have he : radius (frobeniusLimit p N (fun v => d.mapFiltration (z v)) s) = radius (frobeniusLimit p N z s) := le_antisymm h (smulContLe p N z s d s)
  simpa [he] using distCard_2 p N z d h3 hs
end ArithmeticProofFramework.ResidueGeometry
