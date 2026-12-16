module

public import P.LocalDegreesAtPrimes.WordMatrices.WordDiag
public import P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
import P.LocalDegreesAtPrimes.WordMatrices.ClosedMemMonoGt
import P.LocalDegreesAtPrimes.WordMatrices.WordFromCols
import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace SubMatrixWordWordData
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData} {d : ArakelovDegree A} (R : (linearIndependentEqInl d σ).Real)

theorem tendstoGt_14 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.IsStepGenerated (S J)) :
    R.C.IsPure (R.U (intermediateFieldGt S h)) ∧
      Tendsto (fun J => FiniteMassSubmoduleSystem.rank (S J)) σ.𝒰 (𝓝 (R.C.localRank (R.U (intermediateFieldGt S h)))) := by
  exact ⟨closedMem_2 R h, mulIdentityZeroLeOneGt R h ▸ tendstoGt_9 S⟩
theorem monoInfLeRightLe {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.IsStepGenerated (S J)) (h' : ∀ J, A.IsStepGenerated (S' J))
    (e : Tendsto (fun J => RealValuedLattice.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (intermediateFieldGt S h) ≤ R.U (intermediateFieldGt S' h') := by
  exact closedMemMonoGt R h h' e ▸ R.mono (selOfForallLe _ _ fun _ => inf_le_right)
theorem lIdentity_3 {l : SubMatrixWordWordData A σ} (h : l.WordCondition) (l' : SubMatrixWordWordData A σ) :
    ∃ l'' : SubMatrixWordWordData A σ, l''.WordCondition ∧ R.U l'' = R.U l ⊔ R.U l' := by
  exact ⟨xGtFromCols l l', h.mono (lBound_4 l l'), supLeMonoEq R l l'⟩
theorem valuationSubringEqS {l l' : SubMatrixWordWordData A σ} (h : l.WordCondition) (h' : l'.WordCondition) :
    ∃ l'' : SubMatrixWordWordData A σ, l''.WordCondition ∧ R.U l'' = R.U l ⊓ R.U l' := by
  exact ⟨cellLeExp l l', h.cellLeExp h', leInfMonoEq R h h'⟩
theorem WordCondition.mvPolynomialPolynomial_2 {l : SubMatrixWordWordData A σ} (h : l.WordCondition) (ϑ : ℝ) : (mvPolynomialPolynomial_2 ϑ l).WordCondition := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, by rw [neg_sub', sub_neg_eq_add]; exact (addBound_27 (-φ) ϑ o).2.trans (monotoneInProof_6 ϑ hφ)⟩
theorem WordCondition.valuationStrictBound {l : SubMatrixWordWordData A σ} (h : l.WordCondition) (g : ℕ → renamingGroup MixedAlphabetIndex) : (valuationStrictBound g l).WordCondition := by
  exact h.imp fun φ hφ => (monoActLe g hφ).trans' (congrArg (SubMatrixWordWordData.mvPolynomialPolynomial_2 (-φ)) (oIdentity g)).ge
def pointsImpl : Set R.C.X := {x | ∃ l : SubMatrixWordWordData A σ, l.WordCondition ∧ x.pt.1 = R.U l}
private theorem intermediateFieldAlgebraicNumbers : R.C.DerivationIntermediateFieldCondition {n | ∃ l : SubMatrixWordWordData A σ, l.WordCondition ∧ n = R.U l} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨_, o, negZeroLBound, rfl⟩⟩ <;> rintro _ ⟨l, h, rfl⟩
  · exact (h.U R).1
  · exact (h.U R).2.1
  · rintro _ ⟨l', -, rfl⟩
    exact (lIdentity_3 R h l').imp fun _ ⟨h, e⟩ => ⟨h, e.symm⟩
  · rintro _ ⟨l', h', rfl⟩
    exact (valuationSubringEqS R h h').imp fun _ ⟨h, e⟩ => ⟨h, e.symm⟩
  · exact fun ϑ => ⟨_, h.mvPolynomialPolynomial_2 (-ϑ), (neg_neg ϑ ▸ R.hEqInProof_6 (-ϑ) l).symm⟩
theorem closurePoints : IsClosedConvexNonempty (closure (pointsImpl R)) := by
  exact (intermediateFieldAlgebraicNumbers R).closureMembership_2
theorem xMemClosure {x : R.C.X} (hx : x ∈ closure (pointsImpl R))
    (h0 : R.C.toLatticeSystem.logIndex x.pt.1 = 0) :
    x ∈ closure {x' ∈ pointsImpl R | R.C.toLatticeSystem.logIndex x'.pt.1 = 0} := by
  exact (intermediateFieldAlgebraicNumbers R).xMemClosure hx h0
variable {𝔏 : Type} [CompleteRankLattice 𝔏] (𝔘 : CompleteRankLattice.UltrafilterSubmoduleSystemProduct σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
theorem oneIdentity_196 : totalRank 𝔏 = 1 := by
  exact tendsto_nhds_unique 𝔘.tendstoGtLam_4 (tendsto_const_nhds.congr fun _ => A.mass.symm)
theorem subEqS (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.IsStepGenerated (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' hw hd using fun J => A.dense Unit (S₀ J) (|σ.u J| + 1)⁻¹ (by positivity)
  refine ⟨S', hw, (RealValuedLattice.aEqB_5 (tendsto_nhds_unique (𝔘.tendstoGtStep_2 S₀ S') ?_)).symm⟩
  refine squeeze_zero' (.of_forall fun J => RealValuedLattice.valueNonneg_8 _ _) ?_
    (by simpa using σ.tendstoGt_6 1)
  filter_upwards [σ.atTopInProof] with J hJImpl
  refine (hd J).le.trans ?_
  rw [abs_of_pos hJImpl]
  exact inv_anti₀ hJImpl (by linarith)
theorem subIdentity_26 : ∃ grpOver : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.IsPure (grpOver S)) ∧
    (∀ S, R.C.localRank (grpOver S) = val S) ∧
    ∀ S (h : ∀ J, A.IsStepGenerated (S J)), grpOver (𝔘.cls S) = R.U (intermediateFieldGt S h) := by
  choose rep hw hc using subEqS 𝔘
  exact ⟨⟨fun S => R.U (intermediateFieldGt (rep S) (hw S)), fun S S' hS => monoInfLeRightLe R _ _
    (𝔘.clsIffTendsto.1 (by simpa only [hc] using hS))⟩, fun S => closedMem_2 R _,
    fun S => (mulIdentityZeroLeOneGt R _).trans ((𝔘.hClsEqTendstoGt _).symm.trans (congrArg val (hc S))),
    fun S h => le_antisymm (monoInfLeRightLe R _ _ (𝔘.clsIffTendsto.1 (hc _).le))
      (monoInfLeRightLe R _ _ (𝔘.clsIffTendsto.1 (hc _).ge))⟩
def placeInProof_13 : GeometryPlace 𝔏 := GeometryPlace.placeInProof_4 R.C (oneIdentity_196 𝔘) (subIdentity_26 R 𝔘).choose
  (subIdentity_26 R 𝔘).choose_spec.1
  (subIdentity_26 R 𝔘).choose_spec.2.1
private theorem placeIdentity_7 (β : ℝ) (S : 𝔏) : ∃ l, R.C.scale (-β) ((placeInProof_13 R 𝔘).realize S) = R.U l := by
  obtain ⟨S', h, rfl⟩ := subEqS 𝔘 S
  exact ⟨mvPolynomialPolynomial_2 β (intermediateFieldGt S' h),
    (congrArg _ ((subIdentity_26 R 𝔘).choose_spec.2.2 S' h)).trans (R.hEqInProof_6 β _).symm⟩
private theorem placeMemClosure_2 {y : L2Filtration 𝔏} (hy : (Set.range y.step).Finite)
    {r : ℝ} (hr : y.LowStepFtopData r) :
    (placeInProof_13 R 𝔘).realizeFiltration y ∈ closure (pointsImpl R) := by
  have hLInProof_7 : ∀ ϑ (l : SubMatrixWordWordData A σ), R.U (mvPolynomialPolynomial_2 ϑ l) = R.C.scale (-ϑ) (R.U l) := R.hEqInProof_6
  have UoImpl : R.U (o : SubMatrixWordWordData A σ) = R.C.o := R.unitInProof
  have lub := (placeInProof_13 R 𝔘).isLUB_realizeFiltration y hy
  have lo : R.U (mvPolynomialPolynomial_2 (-r) o) ≤ ((placeInProof_13 R 𝔘).realizeFiltration y).pt.1 := lub.1 ⟨-r, by
    simp only [hr.low _ le_rfl, (placeInProof_13 R 𝔘).subIdentity_2, hLInProof_7, UoImpl] <;> rfl⟩
  refine (intermediateFieldAlgebraicNumbers R).xMemAlgebraicIndependent (φ := r) (lub.2 ?_) ⟨_, ⟨_, ⟨r, le_rfl⟩, rfl⟩, lo⟩
    fun b hb => lub.2 ?_ <;> rintro _ ⟨β, rfl⟩
  · show R.C.scale (-β) ((subIdentity_26 R 𝔘).choose (y.step β)) ≤ R.C.scale (-r) R.C.o
    by_cases hβ : β ≤ r
    · obtain ⟨S, h, e⟩ := subEqS 𝔘 (y.step β)
      rw [← e, (subIdentity_26 R 𝔘).choose_spec.2.2 S h, ← hLInProof_7, ← UoImpl, ← hLInProof_7]
      exact R.mono ((monotoneInProof_6 β (oBound h)).trans (lBoundSubNonnegLe o hβ))
    · rw [hr.high β (lt_of_not_ge hβ)]
      exact ((congrArg _ (placeInProof_13 R 𝔘).subEqBot).trans (ClosedSubmoduleSystem.subEqBot_4 _)).le.trans bot_le
  · obtain ⟨l, e⟩ := placeIdentity_7 R 𝔘 β (y.step β)
    obtain ⟨l'', h'', e''⟩ := lIdentity_3 R ⟨r, le_rfl⟩ l
    exact (e.trans_le (le_sup_right.trans e''.ge)).trans (hb _ ⟨l'', h'', rfl⟩ (by
      rw [e'', ← e]
      exact sup_le lo (lub.1 ⟨β, rfl⟩)))
theorem placeMemClosure (y : L2Filtration 𝔏) : (placeInProof_13 R 𝔘).realizeFiltration y ∈ closure (pointsImpl R) := by
  have cl : IsClosed {y | (placeInProof_13 R 𝔘).realizeFiltration y ∈ closure (pointsImpl R)} :=
    isClosed_closure.preimage (placeInProof_13 R 𝔘).continuous_realizeFiltration
  exact cl.closure_subset (Metric.mem_closure_iff.2 fun ε hε =>
    let ⟨z, _, hz, hr, d⟩ := L2Filtration.rangeStrictBound y hε; ⟨z, placeMemClosure_2 R 𝔘 hz hr, d⟩)
def surjectiveIffValuation : GeometryPlace 𝔏 :=
  { placeInProof_13 R 𝔘 with
    B := closure (pointsImpl R), closedConvex := closurePoints R, realizeFiltration_mem := placeMemClosure R 𝔘 }
theorem grpOverIdentity_16 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.IsStepGenerated (S J)) :
    (surjectiveIffValuation R 𝔘).realize (𝔘.cls S) = R.U (intermediateFieldGt S h) := by
  exact (subIdentity_26 R 𝔘).choose_spec.2.2 S h
private theorem clsEqTop (g : ℕ → renamingGroup MixedAlphabetIndex) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
    (∀ S, val (γ₀ S) = val S) ∧
      γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  obtain ⟨F, hF, -⟩ := 𝔘.injectiveEqIsPushout 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨OrderHomClass.mono _, fun S S' _ => by simp only [FiniteMassSubmoduleSystem.subCardEq, A.rank_act, one_mul, le_rfl]⟩)
  refine ⟨F, hF, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [hF, 𝔘.hClsEqTendstoGt, FiniteMassSubmoduleSystem.subCardEq, A.rank_act]
  · rw [← 𝔘.idealInclusionEqTop, hF]
    exact congrArg 𝔘.cls (funext fun J => ((A.act.hom (g J)).app Unit).map_top')
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    simp only [← InfHomClass.map_inf 𝔘.cls, hF]
    exact congrArg 𝔘.cls (funext fun J => InfHomClass.map_inf _ (S J) (S' J))
theorem clsIdentity_4 (a : R.C.Action (ℕ → renamingGroup MixedAlphabetIndex)) (ha : ∀ g l, a.app g (R.U l) = R.U (valuationStrictBound g l))
    (g : ℕ → renamingGroup MixedAlphabetIndex) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : L2Filtration 𝔏 → L2Filtration 𝔏),
      (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧
      ∀ y n, (surjectiveIffValuation R 𝔘).isUnitIffEval (γ y) = a.shiftBoundSubtype g ((surjectiveIffValuation R 𝔘).isUnitIffEval y) ∧
        (surjectiveIffValuation R 𝔘).b (γ y) (a.shiftBoundSubtype g n) = (surjectiveIffValuation R 𝔘).b y n := by
  obtain ⟨γ₀, h₀, hvImpl, ht, hi⟩ := clsEqTop 𝔘 g
  have hEqInProof_34 : ∀ S, (surjectiveIffValuation R 𝔘).realize (γ₀ S) = a.app g ((surjectiveIffValuation R 𝔘).realize S) := fun S => by
    obtain ⟨S, h, rfl⟩ := subEqS 𝔘 S
    rw [h₀, grpOverIdentity_16 R 𝔘 _ (fun J => actApp _ (h J)), grpOverIdentity_16 R 𝔘 S h, ha, actIdentity_7]
  refine ⟨γ₀, L2Filtration.mapRankPreserving γ₀ hvImpl ht, h₀, fun _ _ => rfl, L2Filtration.isometryInProof_4 γ₀ hvImpl ht hi,
    fun y n => (surjectiveIffValuation R 𝔘).continuousPlaceEq _ (a.isometryInProof_3 g) _
      (L2Filtration.isometryInProof_4 γ₀ hvImpl ht hi).continuous
      (L2Filtration.lipschitzWithMkOneEq _ _ _) (fun y => ?_) (fun y hy => ?_) y n⟩
  · rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.measurableSndEq]
    rfl
  · have hy' : (Set.range (L2Filtration.mapRankPreserving γ₀ hvImpl ht y).step).Finite :=
      (hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩)
    refine L2Point.ext (Subtype.ext (a.appIdentity_16 g
      (fun β => R.C.scale_mem_C _ _ ((surjectiveIffValuation R 𝔘).pure _).1)
      (R.C.L_le_C _ ((surjectiveIffValuation R 𝔘).realizeFiltration y).pt.2) (R.C.L_le_C _ ((surjectiveIffValuation R 𝔘).realizeFiltration _).pt.2)
      ((surjectiveIffValuation R 𝔘).isLUB_realizeFiltration y hy) ?_))
    simp only [a.scale g _ _ ((surjectiveIffValuation R 𝔘).pure _).1, ← hEqInProof_34]
    exact (surjectiveIffValuation R 𝔘).isLUB_realizeFiltration _ hy'
theorem closureMembership (a : R.C.Action (ℕ → renamingGroup MixedAlphabetIndex)) (ha : ∀ g l, a.app g (R.U l) = R.U (valuationStrictBound g l))
    (g : ℕ → renamingGroup MixedAlphabetIndex)
    {x : R.C.X} (hx : x ∈ closure (pointsImpl R)) : a.shiftBoundSubtype g x ∈ closure (pointsImpl R) := by
  exact map_mem_closure (a.isometryInProof_3 g).continuous hx fun x ⟨l, hl, e⟩ =>
    ⟨_, hl.valuationStrictBound g, by rw [← ha, ← e]; rfl⟩
end SubMatrixWordWordData
end ArithmeticProofFramework
