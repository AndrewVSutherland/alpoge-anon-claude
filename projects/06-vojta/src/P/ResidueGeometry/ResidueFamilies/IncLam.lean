module
public import P.ResidueGeometry.ResidueFamilies.PolynomialIffLeLam
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.RenamingSubgroup
import P.ResidueGeometry.ResidueFamilies.ExistsSubIffIsRat
import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv
import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
public import P.ResidueGeometry.ScaleRegimes.SitesLam2
public import P.ResidueGeometry.ResidueFamilies.BLeIsRat2
public import P.ResidueGeometry.ResidueFamilies.ExistsSubIffIsRat3
public import P.ResidueGeometry.ResidueFamilies.IncLift

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}
abbrev _root_.Arithmetic.ScaleRegime.FamImpl (A : ArithmeticGaussianGeometry) (n C₀ : ℕ) (s : Sc) := ∀ p : submoduleInProof_12 C₀ s.J, LamDenseIsDenseLamData (p := p.1) (A.res p.1) n s.lam (Arithmetic.ScaleRegime.subringMembership s)
def _root_.Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData {s : Sc} (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : submoduleInProof_12 C₀ s.J, (MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : MixedSampleSpace → ℤ) : Prop :=
  EvalGtNcardCondition ς fun p => ∀ E, FilterPrimesPrimesCondition s E V → dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (x p E)) ≤ e
section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {submoduleInProof_29 : ResidueGaussianGeometry p} {lam η : ℝ} (S : LamDenseIsDenseLamData submoduleInProof_29 n lam η)
end Inc
namespace RedAlgebraMapMapAlgebraMapOnFunData
variable {s : Sc} {𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : submoduleInProof_12 C₀ s.J, (MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : MixedSampleSpace → ℤ}
theorem _root_.Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData.mono (h : Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e y x V) {ratMono_2 e' : ℝ} (renamingInProof_10 : ς ≤ ratMono_2) (he : e ≤ e') : Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ratMono_2 e' y x V :=
  EvalGtNcardCondition.mono h renamingInProof_10 fun _ H E hE => (H E hE).trans he
theorem _root_.Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData.g (h : Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : mixedRenamingGroup) :
    Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e (g • y) x (moveVar g V) := EvalGtNcardCondition.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : MixedSampleSpace → Γ), moveVar g⁻¹ (moveVar g Z) = Z ∧ moveVar g (moveVar g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω => congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.locInProof (hV.locInProof g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, LamDenseIsDenseLamData.appMapTopEq, resIdentity_7, _root_.dist_smul]
  exact H _ hat
end RedAlgebraMapMapAlgebraMapOnFunData
private theorem _root_.Arithmetic.ScaleRegime.submoduleBound_14 (n C₀ : ℕ)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ p : submoduleInProof_12 C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [Arithmetic.ScaleRegime.logLeArithmetic,
    Arithmetic.ScaleRegime.aevalIdentity_9 (n * (C₀ + 1)) 1 (Arithmetic.ScaleRegime.addLeSubring_2 n C₀) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound_2,
    Arithmetic.ScaleRegime.cBound 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s hLogIdentity_9 hl ⟨ht, _, hJImpl⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * (Arithmetic.ScaleRegime.sumIffAeval s)) := by gcongr; exact this.trans (mul_le_mul_of_nonneg_left hLogIdentity_9 (by positivity))
    _ = n * (C₀ + 1) * (Arithmetic.ScaleRegime.sumIffAeval s) ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans hJImpl
set_option linter.unusedVariables false in
theorem _root_.Arithmetic.ScaleRegime.arithmeticSubIff_8 (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] (hAddLeArithmetic : 4 * c + 5 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : MixedSampleSpace → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (entropyFiltration (𝒮 p).W)) → MatrixPosCardBitsData s n C₀ V' →
    eventProbability (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e y x V → Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς (e + s.tiImpl c) y x V' := by
  filter_upwards [Arithmetic.ScaleRegime.nLeLam (c + 1) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.submoduleBound_14 n C₀,
    Arithmetic.ScaleRegime.cBound 4 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.cLeLam 4 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.antitoneStrictBound]
    with s binEntropyBound card hJImpl hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx mulEqCard hVV' h
  clear hAddLeArithmetic
  refine EvalGtNcardCondition.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, valuationIdentity_2, isOpenMemTarget⟩ := mulEqCard.2 p
  have j0Impl : 0 ≤ s.J⁻¹ := by positivity
  have hPowerSeriesGt : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : FilterPrimesPrimesCondition s E₀ V := by
    refine ⟨valuationIdentity_2, (ENNRealIsDenseTheory.addBound_5 isOpenMemTarget hVV' fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, submoduleInProof_2, submoduleInProof_2, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hPowerSeriesGt (pow_nonneg j0Impl 4)]
  have matrixInProof_15 : eventProbability (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹ ^ 3 := by
    refine (ENNRealIsDenseTheory.addBound_5 isOpenMemTarget hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hPowerSeriesGt (pow_nonneg j0Impl 4), mul_le_mul_of_nonneg_left hPowerSeriesGt (pow_nonneg j0Impl 3),
        pow_nonneg j0Impl 3]
  have mulMemOfReal : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ j0Impl hPowerSeriesGt 3).trans (by norm_num)
  have le : DistSubmoduleCondition 0 (x p) fun E => (1 : ℝ≥0) • entropyFiltration (𝒮 p).W E := by simpa only [one_smul] using valuationIffComap.1 (hx p).2
  have move := distLeBinEntropy (hx p).1 le valuationIdentity_2 hE.1 matrixInProof_15 mulMemOfReal
  have dimInProof := (binEntropyBound _ _ (pow_nonneg j0Impl 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four : 4 ≤ s.lam ^ (c + 1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [LamDenseIsDenseLamData.distIdentity_8]
  refine move.trans (le_trans ?_ dimInProof)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr
variable (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.Arithmetic.ScaleRegime.arithmeticSubIff_3 (c : ℕ)
    (hAddLeArithmetic : 4 * c + 5 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : MixedSampleSpace → ℤ),
    (∀ p E, IsUniformLocal E → IntegrableDoubleFactorialCondition (x p E) ∧ radius (x p E) ≤ 1 ∧ (x p E).firstMoment = 0) → MatrixPosCardBitsData s n C₀ V → ς < 1 → e ≤ 1 / 2 →
    IsRat d y R B → Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e y x V →
    ∃ y', IsRat d y' ((Arithmetic.ScaleRegime.sumIffAeval s) + 1) B ∧ Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς (e + s.tiImpl c) y' x V := by
  filter_upwards [Arithmetic.ScaleRegime.distBound_23 (c + 1) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.arithmeticSubIff_6,
    Arithmetic.ScaleRegime.valuePos_13 h₀,
    Arithmetic.ScaleRegime.evalEqDep 100 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.lamBound_2,
    Arithmetic.ScaleRegime.lamBound_4 2 0 0 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.antitoneStrictBound]
    with s clip hat hn ht ⟨_, tendstoGtCoeff, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx mulEqCard renamingInProof_10 he hy h
  clear hAddLeArithmetic
  set a := (Arithmetic.ScaleRegime.sumIffAeval s).toNNReal
  have ha : (a : ℝ) = (Arithmetic.ScaleRegime.sumIffAeval s) := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √(Arithmetic.ScaleRegime.sumIffAeval s) ≤ (Arithmetic.ScaleRegime.sumIffAeval s) := by
    have : 10 ≤ √(Arithmetic.ScaleRegime.sumIffAeval s) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ (Arithmetic.ScaleRegime.sumIffAeval s) by linarith)]
  have isOpenMemTarget : ∀ p E, IsUniformLocal E → dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (x p E)) ≤ e →
      dist (A.reduceFiltration p.1 (y.truncate a)).shiftByNegFirstMoment ((𝒮 p).evalEqZero_2 (x p E)) ≤ e + s.tiImpl (c + 1) ∧
        |(y.truncate a).firstMoment| ≤ e + s.tiImpl (c + 1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le (tendstoGtCoeff.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (L2Filtration.lipschitzWithGtLam a).dist_le_mul (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (x p E))
    rw [← LamDenseIsDenseLamData.distIdentity_8, LamDenseIsDenseLamData.submoduleLocEq_3, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← ArithmeticGaussianGeometry.resIdentity_10] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := distBound_2 (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.reduceFiltration p.1 (y.truncate a))
      (((𝒮 p).coneIdentityMatrixIdentityEq _).1.trans mean)
    rw [ArithmeticGaussianGeometry.resIdentity_2] at h₄
    exact ⟨h₄.1.trans h₃, h₄.2.trans h₃⟩
  obtain ⟨p, hp⟩ := EvalGtNcardCondition.jLeFinrank h renamingInProof_10 hn
  obtain ⟨E, hE⟩ := hat mulEqCard p
  have mean := (isOpenMemTarget p E hE.1 (hp E hE)).2
  have mulMemOfReal : s.tiImpl (c + 1) ≤ 1 / 2 := by
    have := anti (show 0 + 0 + 1 ≤ c + 1 by omega)
    rw [pow_zero, Sc.tiImpl, Sc.tiImpl, pow_zero] at small
    rw [Sc.tiImpl, Sc.tiImpl] at this
    rw [Sc.tiImpl]
    linarith
  refine ⟨_, (hy.inlConditionLeDist hA a).mono (by linarith) le_rfl, EvalGtNcardCondition.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.resIdentity_6]
  exact (isOpenMemTarget p E hE.1 (H E hE)).1.trans (by linarith [anti (Nat.le_succ c)])
theorem _root_.Arithmetic.ScaleRegime.bLeIsRat (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : 30 * c + 49 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∃ C' : ℕ, C' = 30 * c + 47 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) {Γ : Type} (Z : MixedSampleSpace → Γ) (v : A.M.F)
    (R B : ℝ) (existsAnalyticAtMulPos : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (projFixedByStabilizer Z v) ≤ s.tiImpl c ∧ EvalGtNcardCondition (s.tiImpl c) fun p =>
      dist (A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2 (projFixedByStabilizer Z (existsAnalyticAtMulPos p))) ≤ dist (A.reduceFiltration p.1 v) ((𝒮 p).evalEqZero_2 (existsAnalyticAtMulPos p)) + s.tiImpl c) := by
  obtain ⟨C', hArithmetic_2, hC'⟩ := Arithmetic.ScaleRegime.bLeIsRat_2 hA h₀ (c + 1) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    Arithmetic.ScaleRegime.lamBound_4 3 0 c (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.cLeLam 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.antitoneStrictBound]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B existsAnalyticAtMulPos hZImpl hvImpl hR hB
  clear hAddLeArithmetic hArithmetic_2
  rw [pow_zero, mul_one, add_zero] at small
  have mvPowerSeriesConstantCoeff_5 := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.distBound_27 hZImpl v mvPowerSeriesConstantCoeff_5).and
    (eventually_all.2 fun p => Lift.distBound_27 hZImpl (existsAnalyticAtMulPos p) mvPowerSeriesConstantCoeff_5)).exists
  have := Lift.subgroupInProof_26 Z I
  obtain ⟨w, hw, isOpenMemTarget, hMeanRat⟩ := mean (Lift.subgroupInProof_23 Z I) v R B hvImpl (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add isOpenMemTarget hI).trans (by linarith)),
    hMeanRat.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.distBound_59 (Lift.subgroupInProof_23 Z I) (A.reduceFiltration p.1 v) ((𝒮 p).evalEqZero_2 (existsAnalyticAtMulPos p))
  have h₃ := hIP p
  rw [← LamDenseIsDenseLamData.distIdentity_8, LamDenseIsDenseLamData.projIdentity_8] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
theorem _root_.Arithmetic.ScaleRegime.isRelPrimeBind (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : 30 * c + 79 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) (v : A.M.F) (R B : ℝ) (existsAnalyticAtMulPos : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → EvalGtNcardCondition (s.tiImpl c) fun p =>
      radius (polynomialIff (existsAnalyticAtMulPos p)) ≤ dist (A.reduceFiltration p.1 v) ((𝒮 p).evalEqZero_2 (existsAnalyticAtMulPos p)) + s.tiImpl c := by
  obtain ⟨C', hArithmetic_2, hC'⟩ := Arithmetic.ScaleRegime.bLeIsRat (n := n) hA h₀ (c + 1) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  filter_upwards [hC',
    Arithmetic.ScaleRegime.lamBound_4 2 0 c (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.cLeLam 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.antitoneStrictBound]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B existsAnalyticAtMulPos hvImpl hR hB
  clear hAddLeArithmetic hArithmetic_2
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, isOpenMemTarget, hMeanRat⟩ := proj 𝒮 (fun _ => ()) v R B existsAnalyticAtMulPos ⟨∅, fun _ _ _ => rfl⟩ hvImpl
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [polynomialIffIdentity_2, (matrixConditionIffPolynomialIff v).1 (matrixCondition_2 hvImpl.mean)] at isOpenMemTarget
  refine hMeanRat.mono (anti c.le_succ) fun p h => ?_
  rw [polynomialIffIdentity_2] at h
  have := dist_triangle_left ((𝒮 p).evalEqZero_2 (polynomialIff (existsAnalyticAtMulPos p))) 0 (A.reduceFiltration p.1 w)
  rw [← radius, ← radius, ((𝒮 p).coneIdentityMatrixIdentityEq _).2, (resIdentity_2 p.1 w).2, radius.eq_1 w] at this
  linarith
theorem _root_.Arithmetic.ScaleRegime.submoduleMatrixLeLam (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : 36 * c + 183 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F)
    (R D : ℝ) (valueNonpos : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, IsFixedByStabilizer (pairVariables B.X B.Y) (valueNonpos p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2) (3 * D + s.lam ^ C') ∧ dist w (projFixedByStabilizer B.X w) ≤ s.tiImpl c ∧
      radius w ≤ 3 * radius z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ EvalGtNcardCondition (s.tiImpl c) fun p =>
        let e := 3 * dist (A.reduceFiltration p.1 z) ((𝒮 p).evalEqZero_2 (valueNonpos p)) + 20
        let u := countableAlgebraicNumbers (toNNRealSubmodule_3 (Arithmetic.ScaleRegime.subringMembership s) s.lam) B (valueNonpos p)
        dist (B.g 6 • A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2 (projFixedByStabilizer B.submoduleZMod_5 u)) ≤ e ∧ radius (polynomialIff u) ≤ e ∧ radius (polynomialIff (projFixedByStabilizer B.submoduleZMod_5 u)) ≤ e) := by
  obtain ⟨C₁, hArithmetic_2, pre⟩ := Arithmetic.ScaleRegime.existsSubIffIsRat hA h₀ (c + 3) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  obtain ⟨C₂, hArithmeticLogBound, proj⟩ := Arithmetic.ScaleRegime.bLeIsRat (n := n) hA h₀ (c + 3) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    Arithmetic.ScaleRegime.isRelPrimeBind (n := n) hA h₀ (c + 3) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.submoduleBound_4 h₀,
    Arithmetic.ScaleRegime.cLeLam 18 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.aevalIdentity_9 1 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.evalEqDep 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.lamBound 3 m (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.cBound 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.lamBound_4 5 0 c (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.antitoneStrictBound]
    with s pre proj isRelPrimeBind idealLeOne hl tendstoGtCoeff ht hm hJImpl small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D valueNonpos hq hq' partitionEntropy hz hR hD fix
  clear hAddLeArithmetic hArithmetic_2 hArithmeticLogBound
  have h1 : 1 ≤ s.lam := by linarith
  have finrankEqSubmodule : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have hOneBound_28 : s.tiImpl (c + 3) ≤ 1 := by simpa [Sc.tiImpl] using anti (Nat.zero_le (c + 3))
  have realInProof_90 : 5 * s.tiImpl (c + 3) ≤ s.tiImpl c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨finrankEqSubmodule (by omega), finrankEqSubmodule (by omega), by positivity⟩
  have low : 18 ≤ s.lam * (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), finrankEqSubmodule (show c + 1 ≤ c + 2 by omega), finrankEqSubmodule (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left tendstoGtCoeff (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.logIdentity_7 B hq hq'] at partitionEntropy ⊢
  obtain ⟨v, hPreArithmetic_2, hPreArithmetic_3, hPreArithmetic⟩ := pre (fun i => B.g (toNNRealSubmodule i) • z) R D B.I (toNNRealSubmodule_3 (Arithmetic.ScaleRegime.subringMembership s) s.lam) (fun _ => hz.g hA _)
    (hR.trans (finrankEqSubmodule (by omega))) hD partitionEntropy (Arithmetic.ScaleRegime.lamBound_21 (by linarith))
  obtain ⟨u, hProjSubmoduleSize, hSymbol_5, hProjSubmoduleSize_2⟩ := proj 𝒮 (submoduleSize B.I) v _ _ (fun p => hZImpl p.1 (fun i => (toNNRealSubmodule i : ℤ))
    (fun i => B.g (toNNRealSubmodule i) • valueNonpos p) 6 ⊞₂ toNNRealSubmodule_3 (Arithmetic.ScaleRegime.subringMembership s) s.lam • negCoordinateFiltration (𝒮 p).W B.I) (submoduleSize_4 _).1 hPreArithmetic_2 (by linarith)
    (by linarith)
  have hLocIdentity_3 : Loc B.submoduleZMod_5 := Loc.locInProof ⟨_, dependsOnCoord q B.naturalInProof_3⟩ _
  obtain ⟨w, submoduleCondition_67, hBoxRat_2, hBoxRat⟩ := proj 𝒮 B.submoduleZMod_5 u _ _ (fun p => countableAlgebraicNumbers (toNNRealSubmodule_3 (Arithmetic.ScaleRegime.subringMembership s) s.lam) B (valueNonpos p)) hLocIdentity_3 hProjSubmoduleSize
    (by linarith) (by linarith)
  have hArithmeticIdentity_3 := isRelPrimeBind 𝒮 u _ _ (fun p => countableAlgebraicNumbers (toNNRealSubmodule_3 (Arithmetic.ScaleRegime.subringMembership s) s.lam) B (valueNonpos p)) hProjSubmoduleSize (by linarith) (by linarith)
  have hSubmoduleZModIdentity_4 := isRelPrimeBind 𝒮 w _ _ (fun p => projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 (Arithmetic.ScaleRegime.subringMembership s) s.lam) B (valueNonpos p))) submoduleCondition_67 (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (submoduleCondition_67.g hA _).mono (by linarith) (by linarith [step m]), ?_, ?_,
    ((((hPreArithmetic.depGt hProjSubmoduleSize_2).depGt hBoxRat).depGt hArithmeticIdentity_3).depGt hSubmoduleZModIdentity_4).mono (by linarith) ?_⟩
  ·
    have cc := (submoduleMatrixIsClosed (X := A.M.F) B.submoduleZMod_5).1.projIdentitySmul (submoduleMatrixIsClosed B.submoduleZMod_5).2
    rw [← _root_.dist_smul (B.g 6), locIdentity_3, smul_inv_smul]
    exact ((IsCompleteCAT0.distBound_14 cc w (IsCompleteCAT0.projMembership cc u)).trans hBoxRat_2).trans (by linarith [pos (c + 3)])
  · have genIdentity : ∀ (g : mixedRenamingGroup) (y : A.M.F), radius (g • y) = radius y := fun g y => by
      rw [radius, radius, ← _root_.dist_smul g y, valueEqZero_4]
    have h₁ := Lift.distLeMulNNRealLe B.submoduleZMod_5 u
    have h₂ := Lift.distLeMulNNRealLe (submoduleSize B.I) v
    simp only [genIdentity, Fin.sum_univ_three] at hPreArithmetic_3 ⊢
    unfold radius at h₁ h₂ hPreArithmetic_3 ⊢
    linarith [dist_triangle w (projFixedByStabilizer B.submoduleZMod_5 u) 0, dist_triangle u (projFixedByStabilizer (submoduleSize B.I) v) 0]
  · rintro p ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    have h₁ := h₁ fun i => (𝒮 p).evalEqZero_2 (B.g (toNNRealSubmodule i) • valueNonpos p)
    rw [← Lift.labelMonoGt B hq hq' (idealLeOne p) _ (fix p), LamDenseIsDenseLamData.coneIdentityMatrixEq, LamDenseIsDenseLamData.isometryDistEqEq, LamDenseIsDenseLamData.submoduleIdentity_10,
      LamDenseIsDenseLamData.appIncGt _ (injectiveGtAlgebraicClosure (idealLeOne p))] at h₂
    have lab : ∀ g : mixedRenamingGroup, dist (A.reduceFiltration p.1 (g • z)) ((𝒮 p).evalEqZero_2 (g • valueNonpos p)) = dist (A.reduceFiltration p.1 z) ((𝒮 p).evalEqZero_2 (valueNonpos p)) :=
      fun g => by rw [resIdentity_7, LamDenseIsDenseLamData.appMapTopEq, _root_.dist_smul]
    simp only [lab, Fin.sum_univ_three] at h₁
    have h₂ := h₂.trans (add_le_add_left h₁ _)
    rw [resIdentity_7, smul_inv_smul]
    exact ⟨by linarith, by linarith [pos (c + 3)], by linarith⟩
end ArithmeticProofFramework.ResidueGeometry
