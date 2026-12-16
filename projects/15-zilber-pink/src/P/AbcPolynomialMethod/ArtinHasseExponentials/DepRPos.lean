module

public import P.AbcPolynomialMethod.GeneralPosition.GeneralPosition
public import P.AbcPolynomialMethod.GradedOperatorSlices.MvPolynomialEqZero
public import P.AbcPolynomialMethod.ArtinHasseExponentials.LiftIdentity
public import P.AbcPolynomialMethod.ArtinHasseExponentials.Submodule
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.EvalEqZero
import P.AbcPolynomialMethod.ArtinHasseExponentials.FinsuppWeightIdentity
import P.AbcPolynomialMethod.ArtinHasseExponentials.Submodule2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem depSurj {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (intermediateFieldAlgebraicClosure p) A]
    {T : WittCoordinatePolynomials.ProjectiveVarietiesCondition (WittCoordinatePolynomials.elimInrDep dep) →₀ A} {D : ℕ}
    (h : WittCoordinatePolynomials.SubmoduleFinrankBoundCondition p (intermediateFieldAlgebraicClosure p) T)
    (hCutEqMin : ∀ I (β : WittCoordinatePolynomials.elimInr dep),
      p ^ (D + β.1.2 + 1) ≤ WittCoordinatePolynomials.mapDomainEqDegree p I β → T I = 0) {N : ℝ}
    (hN : N ≤ p) : Nonempty (PrimeDepDepData p T D N) := by
  obtain ⟨π, e, hd, hl⟩ := WittCoordinatePolynomials.liftIdentity_5 p dep (intermediateFieldAlgebraicClosure p)
  obtain ⟨ϱ, ν, hL⟩ := hl A D T h hCutEqMin
  obtain ⟨μ, hμ⟩ := RestrictSupportUnivSpanRightTheory.existsMvPolynomial_2 (K := intermediateFieldAlgebraicClosure p) ν fun β γ =>
    RestrictSupportUnivSpanRightTheory.commuteInProof_9 h (hL.integralIdentityMem β) (hL.integralIdentityMem γ)
  obtain ⟨b, hb⟩ := RestrictSupportUnivSpanRightTheory.submoduleEqLinearMap (π N) {a | WittCoordinatePolynomials.finsuppWeight p 1 a < N}
    (hd.surj N hN) (by
      rw [hd.ker N hN, WittCoordinatePolynomials.submoduleDep_9]
      congr 1
      ext a
      simp [not_lt])
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ : (fun β => μ (MvPolynomial.X β)) = ν) ▸ hL, b, hb⟩⟩
theorem distLeAdd.aevalEqRange {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
    {Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {κ : ℝ}
    {X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ} {P : IdealIndRenameBindData} {D : ℕ} (m : distLeAdd X P D) (h : P.R + P.Δ + 3 ≤ p)
    (I : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)) (β : B)
    (hI : p ^ (D + j β + 1) ≤ WittCoordinatePolynomials.mapDomainEqDegree p I β) : m.a.T I = 0 := by
  refine RestrictSupportUnivSpanRightTheory.fEqZero_5 m.a.G fun d => ?_
  by_cases hNeInProof : m.a.G.π (d + WittCoordinatePolynomials.mapDomainEqDegree p I) = 0
  · rw [m.a.hMulEqAdd_2 I d, hNeInProof, zero_mul]
  have h1 := m.top _ hNeInProof β
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [comapInProof, div_le_iff₀ (pow_pos hp _)] at h1
  have h2 : (p : ℝ) ^ (D + j β + 1) ≤ (d + WittCoordinatePolynomials.mapDomainEqDegree p I) β := by
    exact_mod_cast hI.trans (Nat.le_add_left _ _)
  rw [pow_succ] at h2
  nlinarith [pow_pos hp (D + j β)]
namespace SubringGenEvalCanData
variable (S : SubringGenEvalCanData dep)
abbrev comapInProof (d : WittCoordinatePolynomials.elimInr dep → ℕ) (β : WittCoordinatePolynomials.elimInr dep) : ℝ :=
  WittCellGeometry.comapInProof S.p (fIff dep) S.ddImpl d β

private theorem cardDepLe : S.P.ε ≤ 1 / 100 := by
  have h0 : (0 : ℝ) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) := Nat.cast_nonneg _
  nlinarith [S.ok.cardDepLe, S.ok.ε_pos, mul_nonneg h0 S.ok.ε_pos.le]
private theorem valuePos_163 : 0 < S.P.Δ := by
  by_contra h
  nlinarith [S.ok.factorialBound, S.ok.ε_pos]
private theorem castPosOutLt : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem valuePos_7 : 0 < S.P.N := by
  by_contra h
  nlinarith [S.ok.variableChangeEq, S.valuePos_163, S.ok.ε_pos]
theorem factorialBoundValuePosLe : 8 ≤ S.P.Δ := by nlinarith [S.ok.factorialBound, S.cardDepLe, S.valuePos_163]
theorem cutValuePosLe : S.P.N ≤ S.p := by linarith [S.ok.hMulBound_2, S.cut, S.valuePos_7, S.valuePos_163]
theorem valuePos_41 : 0 < S.elimInrDep_6 := Finset.prod_pos fun _ _ => pow_pos S.castPosOutLt _
theorem diffEventuallySubsetLe : S.X.submoduleMatrix_5 S.P ≤ S.X.idealMvPowerSeries S.P := by
  refine S.X.C.cellBound (S.P.measurableSetSubring.diff S.P.measurableSetSubring_2) S.P.measurableSetSubring_3
    (HasSubset.Subset.eventuallyLE ?_)
  rintro ω ⟨hM, hg⟩
  refine ⟨hM, ?_⟩
  by_cases hvImpl : ∃ β, S.P.A + S.P.Δ ≤ morGt ω β
  · exact Or.inl hvImpl
  push_neg at hvImpl
  obtain ⟨β, hβ⟩ := not_forall.1 fun (h' : ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < S.P.R) =>
    hg ⟨fun β => ⟨(hM β).1, hvImpl β⟩, h'⟩
  have := Finset.single_le_sum (fun γ _ => (hM γ).2) (Finset.mem_univ β)
  exact Or.inr (show S.P.N ≤ ∑ γ, (ω γ).2 by
    linarith [not_lt.1 (not_and.1 hβ (hM β).2), S.ok.hMulBound_2, S.valuePos_7])
theorem interSubsetLeftEventuallyLELe : S.X.idealMvPowerSeries S.P ≤ S.X.M S.P :=
  S.X.C.cellBound S.P.measurableSetSubring_3 S.P.measurableSetSubring
    (HasSubset.Subset.eventuallyLE Set.inter_subset_left)
private theorem depIdentity_61 :
    S.P.subringInProof_28 \ S.P.subringInProof_50 = S.P.subringInProof_55 (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) := by
  ext ω
  simp [IdealIndRenameBindData.subringInProof_28, IdealIndRenameBindData.subringInProof_50, IdealIndRenameBindData.subringInProof_55, IdealIndRenameBindData.subringInProof_49, coeffCondition, CoeffEvalCondition, forall_and]
  tauto
private theorem measurableSetCoeffCondition : MeasurableSet (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) := by
  simp only [coeffCondition, CoeffEvalCondition, Set.setOf_and, Set.setOf_forall]
  refine (MeasurableSet.iInter fun β => measurableSet_le measurable_const
    (measurable_pi_apply β)).inter ((measurableSet_lt (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const))
theorem analyticAtEqDep : S.X.analyticAtInProof S.P =
    (existsCastSubmatrix (fIff dep) S.κ).real (S.P.subringInProof_55 (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N)) := by
  have hO := S.P.measurableSetSubring_3 (B := WittCoordinatePolynomials.elimInr dep)
  have hM := S.P.measurableSetSubring (B := WittCoordinatePolynomials.elimInr dep)
  have hsub : (S.P.subringInProof_50 : Set (subringInProof (WittCoordinatePolynomials.elimInr dep))) ⊆ S.P.subringInProof_28 := Set.inter_subset_left
  rw [MatrixMvPolynomialMatrixZeroLocus.analyticAtInProof, RealValuedLattice.rel, MatrixMvPolynomialMatrixZeroLocus.M, MatrixMvPolynomialMatrixZeroLocus.idealMvPowerSeries, ← S.X.C.hCellIdentity _ _ hM hO, Set.inter_eq_right.2 hsub,
    S.X.C.hCellEqReal _ hM, S.X.C.hCellEqReal _ hO, ← measureReal_sdiff hsub hO, depIdentity_61, S.X.law]
private theorem mulNonneg_13 {x : WittCoordinatePolynomials.elimInr dep → ℝ}
    (hx : x ∈ coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) (β) : 0 ≤ x β ∧ x β ≤ 4 * S.P.N :=
  ⟨hx.1 β, by
    linarith [Finset.single_le_sum (fun γ _ => hx.1 γ) (Finset.mem_univ β), hx.2.1, S.valuePos_7]⟩
theorem analyticAtLeCard : |S.X.analyticAtInProof S.P - S.P.r * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N)| ≤
    10 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε *
      (S.P.r * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N)) := by
  rw [S.analyticAtEqDep]
  exact S.ok.hMulBound_9 _ S.measurableSetCoeffCondition fun x hx => S.mulNonneg_13 hx
private theorem cardLeAnalyticAt :
    S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) ≤ 2 * S.X.analyticAtInProof S.P := by
  have h0 : (0 : ℝ) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) := Nat.cast_nonneg _
  have hb : (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * S.P.Δ < S.P.N := by
    rw [S.ok.variableChangeEq]
    nlinarith [S.ok.cardDepLe, S.ok.ε_pos, S.valuePos_7, mul_nonneg h0 S.ok.ε_pos.le]
  have hG : Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) S.P.Δ) ⊆
      coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N := fun x hx => by
    simp at hx
    refine ⟨fun β => (hx β).1, ?_, by simp⟩
    have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (hx β).2.le
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have hvImpl : volume.real (Set.pi Set.univ fun _ : WittCoordinatePolynomials.elimInr dep => Set.Ico (0 : ℝ) S.P.Δ) =
      S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) := by
    rw [measureReal_def, Real.volume_pi_Ico_toReal fun _ => S.valuePos_163.le]
    simp
  have h := (abs_le.1 (S.ok.hMulBound_9 _ (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    fun x hx => S.mulNonneg_13 (hG hx))).1
  rw [hvImpl] at h
  have hm : (existsCastSubmatrix (fIff dep) S.κ).real (S.P.subringInProof_55 (Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) S.P.Δ)) ≤
      S.X.analyticAtInProof S.P := by
    rw [S.analyticAtEqDep]
    exact measureReal_mono (Set.inter_subset_inter_right _ fun ω h => hG h)
  nlinarith [S.ok.cardDepLe, S.ok.ε_pos, mul_nonneg h0 S.ok.ε_pos.le,
    mul_pos S.ok.r_pos (pow_pos S.valuePos_163 (Fintype.card (WittCoordinatePolynomials.elimInr dep)))]
theorem analyticAtPos : 0 < S.X.analyticAtInProof S.P := by
  linarith [S.cardLeAnalyticAt,
    mul_pos S.ok.r_pos (pow_pos S.valuePos_163 (Fintype.card (WittCoordinatePolynomials.elimInr dep)))]
theorem cardLeAnalyticAt_2 : S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep) ≤ 2 * S.X.analyticAtInProof S.P :=
  S.cardLeAnalyticAt
theorem toCMemIntegralBound {t d : WittCoordinatePolynomials.elimInr dep → ℕ} : d ∈ S.integralBound t ↔
    ∀ β, t β / (S.p : ℝ) ^ β.1.2 ≤ S.comapInProof d β ∧ S.comapInProof d β < (t β + 1) / (S.p : ℝ) ^ β.1.2 := by
  simp only [integralBound, Set.mem_setOf_eq, comapInProof, WittCellGeometry.comapInProof]
  refine forall_congr' fun β => ?_
  have hr : (0 : ℝ) < (S.p : ℝ) ^ β.1.2 := pow_pos S.castPosOutLt _
  rw [← Nat.floor_div_eq_div (K := ℝ), Nat.floor_eq_iff (by positivity), pow_add, ← div_div,
    div_le_div_iff_of_pos_right hr, div_lt_div_iff_of_pos_right hr]
  push_cast
  exact Iff.rfl
theorem integralBoundIff_8 {t d : WittCoordinatePolynomials.elimInr dep → ℕ} (s : WittCoordinatePolynomials.elimInr dep → ℕ) :
    d + S.p ^ S.ddImpl • s ∈ S.integralBound (t + s) ↔ d ∈ S.integralBound t := by
  simp [integralBound, Nat.add_mul_div_left _ _ (pow_pos S.hp.out.pos S.ddImpl)]
theorem cardLeLift : S.m.a.G.intermediateFieldGt {d | S.P.N + Fintype.card (WittCoordinatePolynomials.elimInr dep) * (S.P.Δ + 2) ≤
      ∑ β, S.comapInProof d β} ≤ S.m.lift (S.X.idealMvPowerSeries S.P) := by
  refine S.m.a.G.coordLeWithZero fun d hd => (S.m.liftBound_2 d).trans (S.m.mono (S.X.C.cellBound
    (S.P.measurableSetSubring_2.inter ?_) S.P.measurableSetSubring_3 (HasSubset.Subset.eventuallyLE ?_)))
  · simp only [IdealIndRenameBindData.y, Set.setOf_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rintro ω ⟨⟨hvImpl, hx⟩, hy⟩
  simp only [IdealIndRenameBindData.y, IdealIndRenameBindData.subringInProof_49, morGt, abs_le, Set.mem_setOf_eq] at hvImpl hy
  refine ⟨fun β => ⟨(hvImpl β).1, (hx β).1⟩, Or.inr (show S.P.N ≤ _ from ?_)⟩
  have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => show
    WittCellGeometry.comapInProof S.p (fIff dep) S.ddImpl d β ≤ (ω β).2 + (S.P.Δ + 2) by linarith [(hvImpl β).1, (hy β).1]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have hd' : _ ≤ ∑ β, WittCellGeometry.comapInProof S.p (fIff dep) S.ddImpl d β := hd
  linarith
theorem liftLeCard_2 : S.m.lift (S.X.idealMvPowerSeries S.P) ≤
    S.m.a.G.intermediateFieldGt {d | S.P.N - 2 * Fintype.card (WittCoordinatePolynomials.elimInr dep) ≤ ∑ β, S.comapInProof d β} := by
  refine (S.m.liftLeComap _ S.P.measurableSetSubring_3).trans
    (S.m.a.G.sBoundSubLe fun d ⟨ω, ⟨⟨_, aMemB⟩, hvImpl, _⟩, hy⟩ _ => ?_)
  simp only [IdealIndRenameBindData.y, IdealIndRenameBindData.subringInProof_49, morGt, abs_le, Set.mem_setOf_eq] at hvImpl hy
  have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => show
    (ω β).2 ≤ WittCellGeometry.comapInProof S.p (fIff dep) S.ddImpl d β + 2 by linarith [(hvImpl β).2, (hy β).2]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  rcases aMemB with ⟨β, hβ⟩ | h
  · exact absurd (hvImpl β).2 (not_lt.2 hβ)
  · show _ ≤ ∑ β, WittCellGeometry.comapInProof S.p (fIff dep) S.ddImpl d β
    have h' : S.P.N ≤ ∑ β, (ω β).2 := h
    linarith

variable {S}
theorem MatrixAlgCondition.mul {s s' : WittCoordinatePolynomials.elimInr dep → ℕ} {f g} (h : S.MatrixAlgCondition s f) (h' : S.MatrixAlgCondition s' g) :
    S.MatrixAlgCondition (s + s') (f * g) := fun d => by
  rw [mul_assoc, h' d, ← mul_assoc, h, smul_add, add_comm (S.p ^ S.ddImpl • s), add_assoc, mul_assoc]
theorem MatrixAlgCondition.oneLeValuation {s : WittCoordinatePolynomials.elimInr dep → ℕ} {f} (h : S.MatrixAlgCondition s f)
    (t : WittCoordinatePolynomials.elimInr dep → ℕ) :
    (S.oneLeValuation t).subInProof_3 f ≤ S.oneLeValuation (t + s) :=
  RestrictSupportUnivSpanRightTheory.hneSupportLe S.m.a.G h fun _ hi => (S.integralBoundIff_8 s).2 hi
theorem submoduleSpanInduction_10 {s : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep} {f}
    (h : f ∈ WittCoordinatePolynomials.submoduleInProof_196 S.p (intermediateFieldAlgebraicClosure S.p) S.ddImpl S.m.a.T s) : S.MatrixAlgCondition s f := by
  refine Submodule.span_induction (fun x ⟨I, hI, e⟩ d => e ▸ (S.m.a.hMulEqAdd_2 I d).trans
    (congrArg (fun x => S.m.a.G.π x * S.m.a.T I) (funext fun β => congrArg (d β + ·) (hI β))))
    (fun d => by simp) (fun x y _ _ hx hy d => by rw [add_mul, mul_add, hx, hy])
    (fun c x _ hx d => by rw [smul_mul_assoc, hx, mul_smul_comm]) h
private theorem matrixInProof_225 : S.MatrixAlgCondition 0 1 := fun d => by simp
private theorem MatrixAlgCondition.pow {s : WittCoordinatePolynomials.elimInr dep → ℕ} {f} (h : S.MatrixAlgCondition s f) (n : ℕ) :
    S.MatrixAlgCondition (n • s) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact matrixInProof_225
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
private theorem MatrixAlgCondition.integralBoundEqZero {s a : WittCoordinatePolynomials.elimInr dep → ℕ} {f} (h : S.MatrixAlgCondition s f) (hNeInProof : s ≠ a)
    (t : WittCoordinatePolynomials.elimInr dep → ℕ) :
    S.m.a.G.degreeOfEqMinpoly (S.integralBound (t + a)) * f * S.m.a.G.degreeOfEqMinpoly (S.integralBound t) = 0 :=
  RestrictSupportUnivSpanRightTheory.mulEqZero_13 S.m.a.G h fun _ hi hi' =>
    hNeInProof (add_left_cancel (funext fun β => (((S.integralBoundIff_8 s).2 hi) β).symm.trans (hi' β)))
variable (S)
theorem mvPolynomialMonomial_2 (a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) : S.MatrixAlgCondition a (S.h.μ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← MvPolynomial.C_apply, MvPolynomial.C_1, map_one, Finsupp.coe_zero]
    exact matrixInProof_225
  | add f g hf hg =>
    rw [← one_mul (1 : intermediateFieldAlgebraicClosure S.p), ← MvPolynomial.monomial_mul_monomial, map_mul, Finsupp.coe_add]
    exact hf.mul hg
  | single β n =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow, ← Finsupp.smul_single_one, Finsupp.coe_smul]
    exact (submoduleSpanInduction_10 (S.h.lift.integralIdentityMem β)).pow n
theorem depSubmodule_2 {Q : (WittCoordinatePolynomials.elimInr dep → ℕ) → Prop} {f}
    (h : f ∈ WittCoordinatePolynomials.iteratedPreimage S.p (intermediateFieldAlgebraicClosure S.p) (dep := WittCoordinatePolynomials.elimInrDep dep) S.m.a.T Q)
    (H : Set (WittCoordinatePolynomials.elimInr dep → ℕ)) :
    (S.m.a.G.intermediateFieldGt H).subInProof_3 f ≤ S.m.a.G.intermediateFieldGt {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  show f ∈ RestrictSupportUnivSpanRightTheory.submoduleSubalgebraEnd _ _
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact RestrictSupportUnivSpanRightTheory.hneSupportLe S.m.a.G (S.m.a.hMulEqAdd_2 I) fun d hd => ⟨d, hd, _, hI, rfl⟩
private theorem lead (a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) {U : Submodule (intermediateFieldAlgebraicClosure S.p) S.m.N.toSubmoduleSystem.subalgebraEnd}
    (hU : ∀ s : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep,
      (∀ ω, WittCoordinatePolynomials.finsuppWeight S.p ω s = WittCoordinatePolynomials.finsuppWeight S.p ω a) →
      WittCoordinatePolynomials.affineHeightImpl S.p a < WittCoordinatePolynomials.affineHeightImpl S.p s → ∀ f, S.MatrixAlgCondition s f → f ∈ U) :
    S.h.ϱ (MvPolynomial.monomial a 1) - S.h.μ (MvPolynomial.monomial a 1) ∈ U := by
  have h := S.h.lift.lead a Finset.univ.toList (Finset.nodup_toList _)
    fun β => Finset.mem_toList.2 (Finset.mem_univ β)
  beta_reduce at h
  rw [← RestrictSupportUnivSpanRightTheory.monomialEqUniv] at h
  refine (iSup₂_le ?_ : _ ≤ U) h
  intro s hs f hf
  exact hU s (RestrictSupportUnivSpanRightTheory.finsuppWeightIdentity hs.1) hs.2 f (submoduleSpanInduction_10 hf)
theorem mvPolynomialLeDep (a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) (t : WittCoordinatePolynomials.elimInr dep → ℕ) :
    (S.oneLeValuation t).subInProof_3 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
    S.m.a.G.intermediateFieldGt {d | ∃ s : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep,
      (∀ ω, WittCoordinatePolynomials.finsuppWeight S.p ω s = WittCoordinatePolynomials.finsuppWeight S.p ω a) ∧ d ∈ S.integralBound (t + s)} := by
  show S.h.ϱ _ ∈ RestrictSupportUnivSpanRightTheory.submoduleSubalgebraEnd (S.oneLeValuation t) _
  rw [← sub_add_cancel (S.h.ϱ _) (S.h.μ (MvPolynomial.monomial a 1))]
  refine add_mem (S.lead a fun s hs _ f hf => ?_) ?_
  · exact (hf.oneLeValuation t).trans (S.m.a.G.sBoundSubLe fun d hd _ => ⟨s, hs, hd⟩)
  · exact ((S.mvPolynomialMonomial_2 a).oneLeValuation t).trans (S.m.a.G.sBoundSubLe fun d hd _ => ⟨a, fun _ => rfl, hd⟩)
theorem integralBoundEqMvPolynomial (a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) (t : WittCoordinatePolynomials.elimInr dep → ℕ) :
    S.m.a.G.degreeOfEqMinpoly (S.integralBound (t + a)) * S.h.ϱ (MvPolynomial.monomial a 1) * S.m.a.G.degreeOfEqMinpoly (S.integralBound t) =
      S.h.μ (MvPolynomial.monomial a 1) * S.m.a.G.degreeOfEqMinpoly (S.integralBound t) := by
  have h := S.lead a (U := RestrictSupportUnivSpanRightTheory.submoduleInProof_89 (S.m.a.G.degreeOfEqMinpoly (S.integralBound (t + a))) (S.m.a.G.degreeOfEqMinpoly (S.integralBound t)))
    fun s _ hh f hf => RestrictSupportUnivSpanRightTheory.submoduleIffMul_2.2 (hf.integralBoundEqZero (fun e =>
      hh.ne' (congrArg (WittCoordinatePolynomials.affineHeightImpl S.p) (DFunLike.coe_injective e))) t)
  rw [RestrictSupportUnivSpanRightTheory.submoduleIffMul_2, mul_sub, sub_mul, sub_eq_zero] at h
  rw [h]
  exact RestrictSupportUnivSpanRightTheory.mulIdentity_224 S.m.a.G (S.mvPolynomialMonomial_2 a) fun _ hi => (S.integralBoundIff_8 a).2 hi
theorem integralBoundEqZero_3 {a a' : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep} (hNeInProof : a' ≠ a)
    (h : WittCoordinatePolynomials.affineHeightImpl S.p a ≤ WittCoordinatePolynomials.affineHeightImpl S.p a') (t : WittCoordinatePolynomials.elimInr dep → ℕ) :
    S.m.a.G.degreeOfEqMinpoly (S.integralBound (t + a)) * S.h.ϱ (MvPolynomial.monomial a' 1) * S.m.a.G.degreeOfEqMinpoly (S.integralBound t) = 0 := by
  show S.h.ϱ _ ∈ RestrictSupportUnivSpanRightTheory.submoduleInProof_89 _ _
  rw [← sub_add_cancel (S.h.ϱ _) (S.h.μ (MvPolynomial.monomial a' 1))]
  exact add_mem (S.lead a' fun s _ hh f hf => hf.integralBoundEqZero (fun e => (h.trans_lt hh).ne'
    (congrArg (WittCoordinatePolynomials.affineHeightImpl S.p) (DFunLike.coe_injective e))) t)
    ((S.mvPolynomialMonomial_2 a').integralBoundEqZero (fun e => hNeInProof (DFunLike.coe_injective e)) t)
private def top : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep :=
  Finsupp.equivFunOnFinite.symm fun β => S.p ^ β.1.2 * S.submoduleInProof_35
private theorem idealEqRingHom : S.cardEqLinearMap = Sub.subInProof_18 (S.h.μ (MvPolynomial.monomial S.top 1)) ⊥ := by
  rw [SubringGenEvalCanData.cardEqLinearMap, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp only [SubringGenEvalCanData.top, Finsupp.coe_equivFunOnFinite_symm]
theorem subBound_14 {a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.submoduleInProof_35) :
    Sub.subInProof_18 (S.h.μ (MvPolynomial.monomial a 1)) ⊥ ≤ S.cardEqLinearMap := by
  have e3Impl : MvPolynomial.monomial S.top (1 : intermediateFieldAlgebraicClosure S.p) =
      MvPolynomial.monomial (S.top - a) 1 * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le]
    exact fun β => by simpa [SubringGenEvalCanData.top] using h β
  rw [S.idealEqRingHom, e3Impl, map_mul, ← Sub.galoisConnectionSub, Sub.mulIdentity_15]
  exact ((Sub.galoisConnectionSub _).monotone_l ((Sub.galoisConnectionSub _).l_u_le ⊥)).trans (Sub.galoisConnectionSub _).l_bot.le
theorem subInProof_79 : S.m.a.G.IsLocalRingIdealCondition S.cardEqLinearMap :=
  S.idealEqRingHom ▸ S.m.a.G.subInProof_79 (S.mvPolynomialMonomial_2 S.top)
end SubringGenEvalCanData

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
