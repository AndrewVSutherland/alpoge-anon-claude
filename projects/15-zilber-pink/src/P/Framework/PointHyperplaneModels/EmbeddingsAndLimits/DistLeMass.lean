module
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.NormLeN
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.SFiniteConvComm
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
open RadialMetricAction BinaryForms SubmoduleSystem FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

def coneZMod_4 (L : OnePoint K → OneCoordFiltration M) (c : ℝ≥0) (s : OnePoint K) : OneCoordFiltration (finsuppEqAdd M) :=
  mapFiltration (zMod_33 M) zModApp (L s) ⊞₂ c • normLeN M s

omit [IsAlgClosed K] in
private theorem sDistinct_10 (s : OnePoint K) : ∃ s', s ≠ s' := by
  by_cases h : s = OnePoint.infty
  · exact ⟨((0 : K) : OnePoint K), by rw [h]; exact (OnePoint.coe_ne_infty _).symm⟩
  · exact ⟨_, h⟩

section One
variable (hM : M.mass = 1) {L : OnePoint K → OneCoordFiltration M} {c : ℝ≥0} {s s' : OnePoint K}
include hM
omit [IsAlgClosed K]

theorem coneZMod_3 (h : s ≠ s') (c : ℝ≥0) (x : OneCoordFiltration M) :
    IdealIndRenameBindData (c • normLeN M s) (c • normLeN M s') (mapFiltration (zMod_33 M) zModApp x) :=
  ((valBotOneIdentity hM h).iffStepAddComm.1 (zMod_98 hM s s' x)).stepCondition c

theorem coneZMod_2 (h : s ≠ s') (o : L2Filtration.IsOpposite (L s) (L s')) : L2Filtration.IsOpposite (coneZMod_4 L c s) (coneZMod_4 L c s') :=
  (matrixIdentityHnEq ((valBotOneIdentity hM h).smul c) (coneInProof_5 _ _ o) (coneZMod_3 hM h c _) (coneZMod_3 hM h c _)).1

theorem coneZModCone (h : s ≠ s') (o : L2Filtration.IsOpposite (L s) (L s')) {y : OneCoordFiltration M} (k : L2Filtration.PairingsCancelOnSteps (L s) (L s') y) :
    L2Filtration.PairingsCancelOnSteps (coneZMod_4 L c s) (coneZMod_4 L c s') (mapFiltration (zMod_33 M) zModApp y) := by
  refine (coneZMod_2 hM h o).iffStepAddComm.2 ((matrixIdentityHnEq ((valBotOneIdentity hM h).smul c) (coneInProof_5 _ _ o)
    (coneZMod_3 hM h c _) (coneZMod_3 hM h c _)).2 _ (coneZMod_3 hM h c _) ?_)
  have e := o.iffStepAddComm.1 k
  rwa [IdealIndRenameBindData, matrixIdentity_43, matrixIdentity_43]

theorem coneZModEqMul (hc : c ≠ 0) (s : OnePoint K) : (coneZMod_4 L c s).rankMeasure = (L s).rankMeasure ∗ measureInProof_8 (c * (1 / 2)) := by
  have e : (normLeN M s).rankMeasure = measureInProof_8 (1 / 2) := subEqStep (L := (finsuppEqAdd M).Sub Unit) (oneIdentity_43 hM) (flatSubEq hM s)
  rw [coneZMod_4, L2Filtration.measureIdentity_9, L2Filtration.prodIdentity_14, coneIdentity_3, measureIdentity_27 e hc]
  · rfl
  · intro a b
    exact mulIdentity_194 (indepEqStep hM) ⟨_, rfl⟩ ⟨s, b / c, L2Filtration.stepBoundInProof hc _ _⟩

theorem distEqMul_10 (s : OnePoint K) : dist (mapFiltration (zMod_33 M) zModApp (L s)) (coneZMod_4 L c s) = c * (1 / 2) := by
  rw [coneZMod_4, distIdentity_4, valuationIdentity_3, normLeN, sqEqSqValueNonnegEq_3 (L := (finsuppEqAdd M).Sub Unit) (oneIdentity_43 hM) (flatSubEq hM s)]
end One

omit [CharP K p] [IsAlgClosed K] in
theorem zModIff_7 {L : OnePoint K → OneCoordFiltration M} {y : OneCoordFiltration M} : OnePointInftyCondition L y ↔
    L2Filtration.PairingsCancelOnSteps (L (onePointEmbedding p (0 : ZMod p))) (L (onePointEmbedding p (1 : ZMod p))) y ∧
      L2Filtration.PairingsCancelOnSteps (L (onePointEmbedding p (0 : ZMod p))) (L (onePointEmbedding p .infty)) y ∧
        L2Filtration.PairingsCancelOnSteps (L (onePointEmbedding p (1 : ZMod p))) (L (onePointEmbedding p .infty)) y := by
  rw [zModEqOnePoint, evalIdentity_34, onePointIdentity_4]
  rfl

omit [CharP K p] [IsAlgClosed K] in
theorem impInProof_3 {M' : FiniteMassSubmoduleSystem.{0} K} {L : OnePoint K → OneCoordFiltration M} {L' : OnePoint K → OneCoordFiltration M'} {y : OneCoordFiltration M} {y' : OneCoordFiltration M'}
    (h : ∀ s s', s ≠ s' → L2Filtration.PairingsCancelOnSteps (L (onePointEmbedding p s)) (L (onePointEmbedding p s')) y → L2Filtration.PairingsCancelOnSteps (L' (onePointEmbedding p s)) (L' (onePointEmbedding p s')) y')
    (k : OnePointInftyCondition L y) : OnePointInftyCondition L' y' := by
  rw [zModIff_7 p] at k ⊢
  have h01Impl : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by simp
  exact ⟨h _ _ h01Impl k.1, h _ _ (OnePoint.coe_ne_infty _) k.2.1, h _ _ (OnePoint.coe_ne_infty _) k.2.2⟩

theorem coneZModGePow (hM : M.mass = 1) {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L) (i : ℕ) :
    OnePointTopPlaceData p (coneZMod_4 L ((p : ℝ≥0) ^ i)⁻¹) := by
  have hc : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  refine ⟨fun s s' h => coneZMod_2 hM ((onePointEmbedding p).injective.ne h) (hL.topInProof s s' h), fun s => ?_⟩
  have hz : ∀ v ∈ rangeBound K, ∀ a, SubmoduleSystem.GeneratedBy (Set.range ((zMod_33 M).app Unit)) Unit
      ((mapFiltration (zMod_33 M) zModApp (L v)).step a) := fun v _ a => .gen ⟨_, rfl⟩
  have hz' : ∀ v ∈ rangeBound K, ∀ a,
      SubmoduleSystem.GeneratedBy {U | ∃ s a, U = (normLeN M s).step a} Unit ((((p : ℝ≥0) ^ i)⁻¹ • normLeN M v).step a) :=
    fun v _ a => .gen ⟨v, _, L2Filtration.stepBoundInProof hc _ _⟩
  have e₁ : frobeniusLimit p (rangeBound K) L (onePointEmbedding p s) = L (onePointEmbedding p s) := hL.placeInProof s
  have e₂ : frobeniusLimit p (rangeBound K) (fun v => ((p : ℝ≥0) ^ i)⁻¹ • normLeN M v) (onePointEmbedding p s) =
      ((p : ℝ≥0) ^ i)⁻¹ • normLeN M (onePointEmbedding p s) :=
    (powGt_12 p (topInjective p hM) i).placeInProof s
  have e := tendstoNhdsUniqueHEGt p (rangeBound K) _ _ (onePointEmbedding p s) (indepEqStep hM) hz hz'
  rw [appRangeCondition, e₁, e₂] at e
  exact e

omit [IsAlgClosed K] in
theorem appSub_6 {N P : FiniteMassSubmoduleSystem.{0} K} {φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : ∀ A, rank (M := N) (φ.app Unit A) = rank A)
    {ψ : N.toSubmoduleSystem.Hom P.toSubmoduleSystem} (hψ : ∀ A, rank (M := P) (ψ.app Unit A) = rank A) (A : M.Sub Unit) :
    rank (M := P) ((ψ.comp φ).app Unit A) = rank A := (hψ _).trans (hφ A)

omit [IsAlgClosed K] in
theorem coneIdentity_43 {N P : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (hφ) (ψ : N.toSubmoduleSystem.Hom P.toSubmoduleSystem) (hψ) (x : OneCoordFiltration M) :
    mapFiltration (ψ.comp φ) (appSub_6 hφ hψ) x = mapFiltration ψ hψ (mapFiltration φ hφ x) := L2Filtration.ext (funext fun _ => rfl)

structure MetricSpaceCountablePolynomialDep (L : OnePoint K → OneCoordFiltration M) (r : ℝ) (ν : Measure ℝ) where
  N : FiniteMassSubmoduleSystem.{0} K
  mass : N.mass = 1
  φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem
  hAppIdentity_2 : ∀ A : M.Sub Unit, rank (M := N) (φ.app Unit A) = rank A
  T : OnePoint K → OneCoordFiltration N
  setoidGt : OnePointTopPlaceData p T
  comapBound : ∀ s s' y, s ≠ s' → L2Filtration.PairingsCancelOnSteps (L (onePointEmbedding p s)) (L (onePointEmbedding p s')) y →
    L2Filtration.PairingsCancelOnSteps (T (onePointEmbedding p s)) (T (onePointEmbedding p s')) (mapFiltration φ hAppIdentity_2 y)
  dist_le : ∀ s, dist (T s) (mapFiltration φ hAppIdentity_2 (L s)) ≤ r
  tail : ∀ s (A : ℝ≥0), ∃ y, L2Filtration.LowStepFtopData y (A + r) ∧ dist (T s) y ≤ dist (L s) ((L s).truncate A)
  law : ∀ s, (T s).rankMeasure = (L s).rankMeasure ∗ ν

variable {p} {L : OnePoint K → OneCoordFiltration M} {r r' : ℝ} {ν : Measure ℝ}

def MetricSpaceCountablePolynomialDep.aevalIff (hM : M.mass = 1) (hL : OnePointTopPlaceData p L) : MetricSpaceCountablePolynomialDep p L 0 (Measure.dirac 0) where
  N := M
  mass := hM
  φ := Hom.idImpl _
  hAppIdentity_2 _ := rfl
  T := L
  setoidGt := hL
  comapBound _ _ _ _ k := k
  dist_le s := (dist_self (L s)).le
  tail s A := ⟨(L s).truncate A, (L2Filtration.lowIteEqLeft _ _).mono (add_zero _).ge, le_rfl⟩
  law _ := (Measure.conv_dirac_zero _).symm

def MetricSpaceCountablePolynomialDep.succImpl [SFinite ν] (S : MetricSpaceCountablePolynomialDep p L r ν) (i : ℕ) (h : r + (((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2) ≤ r') :
    MetricSpaceCountablePolynomialDep p L r' (ν ∗ measureInProof_8 ((((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2))) where
  N := finsuppEqAdd S.N
  mass := oneIdentity_43 S.mass
  φ := (zMod_33 S.N).comp S.φ
  hAppIdentity_2 := appSub_6 S.hAppIdentity_2 zModApp
  T := coneZMod_4 S.T ((p : ℝ≥0) ^ i)⁻¹
  setoidGt := coneZModGePow p S.mass S.setoidGt i
  comapBound s s' y ne k := by
    rw [coneIdentity_43 S.φ S.hAppIdentity_2 (zMod_33 S.N) zModApp]
    exact coneZModCone S.mass ((onePointEmbedding p).injective.ne ne) (S.setoidGt.topInProof s s' ne) (S.comapBound s s' y ne k)
  dist_le s := by
    rw [coneIdentity_43 S.φ S.hAppIdentity_2 (zMod_33 S.N) zModApp]
    refine (dist_triangle _ (mapFiltration (zMod_33 S.N) zModApp (S.T s)) _).trans ?_
    rw [dist_comm, distEqMul_10 S.mass, (isometryCone _ _).dist_eq]
    linarith [S.dist_le s]
  tail s A := by
    obtain ⟨y, hy, hd⟩ := S.tail s A
    obtain ⟨s', hs⟩ := sDistinct_10 s
    refine ⟨mapFiltration (zMod_33 S.N) zModApp y ⊞₂ ((p : ℝ≥0) ^ i)⁻¹ • normLeN S.N s,
      (LowStepFtopData.box (LowStepFtopData.isometryOfDistEq _ _ _ hy) ((lowIteEqLeft_2 _).smul _)).mono (by linarith), ?_⟩
    rw [coneZMod_4, IdealIndRenameBindData.distBound ((valBotOneIdentity S.mass hs).smul _) (coneZMod_3 S.mass hs _ _) (coneZMod_3 S.mass hs _ _),
      (isometryCone _ _).dist_eq]
    exact hd
  law s := by
    have hc : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
    rw [coneZModEqMul S.mass hc, S.law, Measure.conv_assoc]

variable (p) in
def subalgebraGt (i₀ n : ℕ) : ℝ := (((p : ℝ≥0) ^ (i₀ + n))⁻¹ : ℝ≥0)

theorem subalgebraGtPos (i₀ n : ℕ) : 0 < subalgebraGt p i₀ n :=
  NNReal.coe_pos.2 (inv_pos.2 (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _))

theorem subalgebraGtBound (i₀ n : ℕ) : 2 * subalgebraGt p i₀ (n + 1) ≤ subalgebraGt p i₀ n := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hx : (0 : ℝ) < (p : ℝ) ^ (i₀ + n) := pow_pos (by linarith) _
  simp only [subalgebraGt, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast, ← add_assoc, pow_succ, NNReal.coe_mul]
  rw [mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
  exact mul_le_of_le_one_right (inv_nonneg.2 hx.le)
    (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact hp)

theorem subalgebraGt_3 (hM : M.mass = 1) (hL : OnePointTopPlaceData p L) (i₀ n : ℕ) :
    Nonempty (MetricSpaceCountablePolynomialDep p L (subalgebraGt p i₀ 0 - subalgebraGt p i₀ n) (measureInProof_15 (subalgebraGt p i₀) n)) := by
  induction n with
  | zero =>
    rw [sub_self]
    exact ⟨MetricSpaceCountablePolynomialDep.aevalIff hM hL⟩
  | succ n ih =>
    obtain ⟨S⟩ := ih
    have h := subalgebraGtBound (p := p) i₀ n
    exact ⟨S.succImpl (i₀ + n) (by simp only [subalgebraGt] at h ⊢; linarith)⟩
end ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
