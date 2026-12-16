module

public import P.AbcPolynomialMethod.RankDimensionComparison.DisjointUnion
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryMeasureRealMonoTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem elimInrIdentity (p : ℕ) (ω : ι → ℝ) (a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep) :
    WittCoordinatePolynomials.finsuppWeight p ω a = ∑ β : WittCoordinatePolynomials.elimInr dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2)
        := by
  rw [WittCoordinatePolynomials.finsuppWeight, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_congr rfl fun β _ => by rw [nsmul_eq_mul]; ring

omit [Fintype ι] [DecidableEq ι] in
theorem mvPolynomialLeU {K : Type} [Field K] {s : Set (WittCoordinatePolynomials.ProjectiveVarietiesCondition dep)} {U : Submodule
    K (WittCoordinatePolynomials.idealMvPowerSeries K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := by
  rw [MvPolynomial.restrictSupport_eq_span]
  exact Submodule.span_le.2 (Set.image_subset_iff.2 h)

theorem aevalIdentityIdentity_32 (T : Finset ι) (β : WittCoordinatePolynomials.elimInr dep) : (aevalIdentity_3 (aevalEqZero_3 dep T) β : ℝ) =
    WittCoordinatePolynomials.valuationLtOne_2 T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [aevalIdentity_3, aevalEqZero_3, WittCoordinatePolynomials.valuationLtOne_2, h]

theorem aevalIdentityEqSum {B : Type} [Fintype B] [DecidableEq B] (T : Finset B) (f : B → ℝ) :
    ∑ β, (aevalIdentity_3 T β : ℝ) * f β = ∑ β ∈ T, f β := by
  simp [aevalIdentity_3, apply_ite (fun x : ℝ≥0 => (x : ℝ)), ite_mul, Finset.sum_ite_mem]

variable (S : SubringGenEvalCanData dep)

def finrankBound_4 (t : WittCoordinatePolynomials.elimInr dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (intermediateFieldAlgebraicClosure S.p)
    (WittCoordinatePolynomials.idealMvPowerSeries (intermediateFieldAlgebraicClosure S.p) dep) where
  carrier := {φ | (S.oneLeValuation t).subInProof_3 (S.h.ϱ φ) ≤ L}
  add_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq, map_add]
    exact (Sub.addBound_11 _ _ _).trans (sup_le hφ hψ)
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero, Sub.botIdentity]
    exact bot_le
  smul_mem' c φ hφ := by
    rw [Set.mem_ofPred_eq, map_smul]
    exact (Sub.smulMemLe _ _ _).trans hφ

private theorem finrankBoundIff_11 {t : WittCoordinatePolynomials.elimInr dep → ℕ} {L : S.m.N.Sub Unit} {φ} :
    φ ∈ finrankBound_4 S t L ↔ (S.oneLeValuation t).subInProof_3 (S.h.ϱ φ) ≤ L := Iff.rfl

theorem castPosOutLt : (0 : ℝ) < S.p := by
  exact_mod_cast S.hp.out.pos
theorem oneLeLam (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := by
  exact one_le_pow₀ (by exact_mod_cast S.hp.out.one_lt.le)
theorem comapIdentity_17 (d w : WittCoordinatePolynomials.elimInr dep → ℕ) (β : WittCoordinatePolynomials.elimInr dep) :
    S.comapInProof (d + w) β = S.comapInProof d β + w β / (S.p : ℝ) ^ (S.ddImpl + β.1.2) := by
  simp [SubringGenEvalCanData.comapInProof, WittCellGeometry.comapInProof, add_div]
theorem cardBound_75 : Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ ≤ S.P.N / 100 := by
  have h := mul_le_mul_of_nonneg_right S.ok.cardDepLe S.valuePos_7.le
  have := mul_pos S.ok.ε_pos S.valuePos_7
  rw [S.ok.variableChangeEq]
  nlinarith

private theorem cardBound_9 :
    Fintype.card (WittCoordinatePolynomials.elimInr dep) * (S.P.Δ + 2) ≤ 2 * (Fintype.card (WittCoordinatePolynomials.elimInr
        dep) * S.P.Δ) := by
  nlinarith [S.factorialBoundValuePosLe, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep))]

variable {S} {t : WittCoordinatePolynomials.elimInr dep → ℕ} {C₀ : ℝ}
theorem powLeComap (h : S.GeneralPositionImpl t C₀) {s : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep} {d : WittCoordinatePolynomials.elimInr dep → ℕ}
    (hd : d ∈ S.integralBound (t + s)) (β : WittCoordinatePolynomials.elimInr dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.comapInProof d β ∧ S.comapInProof d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^
        β.1.2 := by
  obtain ⟨h1, h2⟩ := S.toCMemIntegralBound.1 hd β
  have h3 : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (oneLeLam S _) (pow_pos (castPosOutLt S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at h1 h2
  constructor <;> linarith [h.low β, h.high β]

theorem submoduleDepLeFinrankBound (h : S.GeneralPositionImpl t C₀) : WittCoordinatePolynomials.submoduleDep_9 S.p dep (intermediateFieldAlgebraicClosure S.p) 1 S.P.N ≤ finrankBound_4 S t
    (S.m.lift (S.X.idealMvPowerSeries S.P)) := by
  refine mvPolynomialLeU fun a ha => (S.mvPolynomialLeDep a t).trans
    ((S.m.a.G.sBoundSubLe fun d hd _ => ?_).trans S.cardLeLift)
  obtain ⟨s, hs, hd⟩ := hd
  have key := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (powLeComap h hd β).1
  have ha : S.P.N ≤ _ := ha
  rw [← hs 1, elimInrIdentity] at ha
  simp [Finset.sum_add_distrib] at key ha
  have := cardBound_9 S
  show _ ≤ _
  linarith

theorem scalarColumnImageBound_7 {Z : S.Ω.Sub Unit} {v : toLexInProof S.p dep S.P.N → intermediateFieldAlgebraicClosure S.p}
    (hvImpl : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ finrankBound_4 S t (S.m.lift Z)) : (S.oneLeValuation t).columnImage v ≤
             S.existsAlgebraicIndepOnInjective t Z := by
  refine le_inf (Sub.iffIffConst.2 fun x hx => ?_) (Sub.iffIffConst.2 fun x hx => ?_) <;>
    obtain ⟨w, hw, rfl⟩ := Sub.scalarColumnImageIff.1 hx
  · exact Sub.aevalMemSubmodule_3.2 fun i => by simpa [Pi.smul_def] using (S.oneLeValuation t).1.smul_mem (v i) hw
  · have := Sub.iffIffConst.1 ((finrankBoundIff_11 S).1 hvImpl) (Submodule.mem_map_of_mem hw)
    refine Submodule.mem_comap.2 ?_
    convert this using 1
    funext u
    simp [sumIdentity_15, SubringGenEvalCanData.matrixDep_2, map_sum, map_smul]

theorem liftBound_6 (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.idealMvPowerSeries S.P) := by
  exact (S.m.hLiftIdentity Y).ge.trans (S.m.mono (sup_le_sup (inf_comm _ _).le S.diffEventuallySubsetLe))

theorem logLeMax {f : S.m.N.toSubmoduleSystem.subalgebraEnd} (hf : f ∈ WittCoordinatePolynomials.iteratedPreimage S.p (intermediateFieldAlgebraicClosure S.p) (dep :=
    WittCoordinatePolynomials.elimInrDep dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.ddImpl + β.1.2)) (U : S.m.N.Sub Unit) :
    U.subInProof_3 f ≤ S.m.lift (S.X.idealMvPowerSeries S.P) := by
  refine (Sub.monotoneLLe f le_top).trans ?_
  rw [← S.m.a.G.univEqTop]
  refine (S.depSubmodule_2 hf _).trans ((S.m.a.G.sBoundSubLe fun d hd _ => ?_).trans S.cardLeLift)
  obtain ⟨d', -, w, hw, rfl⟩ := hd
  have h0 : ∀ β, 0 ≤ S.comapInProof d' β := fun β => by simp only [SubringGenEvalCanData.comapInProof, WittCellGeometry.comapInProof]; positivity
  have := cardBound_9 S
  have := cardBound_75 S
  show _ ≤ _
  simp only [comapIdentity_17, Finset.sum_add_distrib]
  linarith [Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => h0 β, S.ok.hMulBound_2, S.cut, S.valuePos_7,
      S.factorialBoundValuePosLe]

theorem sizeBound_10 (h : S.GeneralPositionImpl t C₀) (z : WittCoordinatePolynomials.elimInr dep → ℤ) (T : Finset ι) {θ : ℝ} {a :
    WittCoordinatePolynomials.ProjectiveVarietiesCondition dep}
    (ha : WittCoordinatePolynomials.finsuppWeight S.p (WittCoordinatePolynomials.valuationLtOne_2 T) a ≤ θ - 3 * Fintype.card
        (WittCoordinatePolynomials.elimInr dep) * S.P.Δ) {J : S.m.N.toSubmoduleSystem.subalgebraEnd}
    (hJImpl : J ∈ WittCoordinatePolynomials.iteratedPreimage S.p (intermediateFieldAlgebraicClosure S.p) (dep := WittCoordinatePolynomials.elimInrDep dep) S.m.a.T fun w =>
             ∀ β, w β ≤ 2 * S.p ^ (S.ddImpl + β.1.2)) :
    (S.oneLeValuation t).subInProof_3
        (WittCoordinatePolynomials.val (dep := WittCoordinatePolynomials.elimInrDep dep) S.m.a.T (WittCoordinatePolynomials.wittVector_2 S.p (intermediateFieldAlgebraicClosure
            S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (aevalIdentity_3 (aevalEqZero_3 dep T)) 0 ((aevalEqZero_3 dep T).card * S.P.A - θ)) := by
  rw [Sub.mulIdentity_15, Sub.mulIdentity_15]
  refine (Sub.monotoneLLe _ (Sub.monotoneLLe _ (S.mvPolynomialLeDep a t))).trans
    ((Sub.monotoneLLe _ (S.depSubmodule_2 hJImpl _)).trans (S.m.a.G.sBound_3 fun d hd => S.m.move _ _ d
        _ ?_))
  obtain ⟨d', ⟨s, hs, hd'⟩, w, hw, rfl⟩ := hd
  have hb : ∀ β, (w β : ℝ) / (S.p : ℝ) ^ (S.ddImpl + β.1.2) ≤ 2 := fun β => by
    rw [div_le_iff₀ (pow_pos (castPosOutLt S) _)]; exact_mod_cast hw β
  have key : ∑ β ∈ aevalEqZero_3 dep T, (S.P.A - (2 * S.P.Δ + 6) - (s β : ℝ) / (S.p : ℝ) ^ β.1.2) ≤
      ∑ β ∈ aevalEqZero_3 dep T, (S.P.A + S.P.Δ - 3 - S.comapInProof (d' + w) β) :=
    Finset.sum_le_sum fun β _ => by
      have := (powLeComap h hd' β).2; rw [comapIdentity_17]; linarith [hb β]
  rw [← hs, elimInrIdentity] at ha
  simp only [← aevalIdentityIdentity_32, aevalIdentityEqSum] at ha
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at key
  have hc : ((aevalEqZero_3 dep T).card : ℝ) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep) := by
    exact_mod_cast Finset.card_le_univ _
  have := S.factorialBoundValuePosLe
  simp only [Finset.sum_const, nsmul_eq_mul] at key
  nlinarith

theorem submoduleDepLeFinrankBound_3 (h : S.GeneralPositionImpl t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (WittCoordinatePolynomials.submoduleDep_10 S.p dep (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.valuationLtOne_2 T) (θ - 3 * Fintype.card
        (WittCoordinatePolynomials.elimInr dep) * S.P.Δ)).map
      (LinearMap.mulLeft (intermediateFieldAlgebraicClosure S.p) (S.h.e z)) ≤ finrankBound_4 S t (S.m.lift (S.subInProof_73 z T θ)) := by
  rw [Submodule.map_le_iff_le_comap]
  refine mvPolynomialLeU fun a ha => Submodule.mem_comap.2 ?_
  obtain ⟨J, hJImpl, hErrBound⟩ := S.h.lift.point z
  refine (finrankBoundIff_11 S).2 ?_
  rw [LinearMap.mulLeft_apply, map_mul, ← sub_add_cancel (S.h.ϱ (S.h.e z)) (_ * J), add_mul]
  exact (Sub.addBound_11 _ _ _).trans (sup_le ((Sub.mulIdentity_15 _ _ _).le.trans
    ((logLeMax hErrBound _).trans (S.m.mono le_sup_right)))
    ((sizeBound_10 h (fun β => z β.1.1) T ha hJImpl).trans (liftBound_6 _)))

theorem measurableSetBound_2 {B : Type} [Fintype B] (s t : B → ℝ≥0) (c : ℝ) :
    MeasurableSet {ω : subringInProof B | c ≤ natDegreeNeEval s t ω} := by
  exact measurableSet_le measurable_const (measurableInProof_4 s t)

theorem submoduleDepLeFinrankBound_2 (h : S.GeneralPositionImpl t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    WittCoordinatePolynomials.submoduleDep_9 S.p dep (intermediateFieldAlgebraicClosure S.p) (fun l => ω l) γ ≤ finrankBound_4 S t (S.m.lift (S.subInProof_74 ω γ)) := by
  refine mvPolynomialLeU fun a ha => (S.mvPolynomialLeDep a t).trans (S.m.a.G.coordLeWithZero fun d hd => ?_)
  obtain ⟨s, hs, hd⟩ := hd
  refine (S.m.liftBound_2 d).trans ((liftBound_6 _).trans (S.m.mono (sup_le_sup_right (inf_le_inf_left
      _ ?_) _)))
  rw [S.X.oneIdentity_7]
  have hy := S.P.measurableSubring (B := WittCoordinatePolynomials.elimInr dep)
  refine S.X.C.cellBound (S.P.measurableSetSubring_2.inter (by measurability)) (measurableSetBound_2 _ _
      _) (Filter.Eventually.of_forall fun x hx => ?_)
  obtain ⟨⟨hvImpl, -⟩, hy⟩ := hx
  have ha : γ ≤ _ := ha
  rw [← hs, elimInrIdentity] at ha
  show γ ≤ ∑ β, _
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have h1 := (powLeComap h hd β).1
  have h2 := (abs_le.1 (hy β)).1
  have h3 := (hvImpl β).1
  simp only [IdealIndRenameBindData.y, morGt] at h2 h3
  simp only [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (NNReal.coe_nonneg _)

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryMeasureRealMonoTheory
