module
public import P.Framework.GaussianModels.StepRankIntegrals.TendstoFstNormal
import P.Framework.GaussianModels.StepRankIntegrals.YIdentity
import P.Framework.GaussianModels.StepRankIntegrals.IntegralCongrAeOfForallGt
import P.Framework.GaussianModels.StepRankIntegrals.StepGt
import P.Framework.GaussianModels.StepRankIntegrals.IntegralLeReal

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

namespace RepresentsColumnFunctional
variable {Q : PartitionPath N → Prop} {J : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N} {M : FiniteMassSubmoduleSystem.{0} ℚ} {F : PartitionPath N → M.F}
  (r : RepresentsColumnFunctional Q J M F) (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ)

omit [DecidableEq N] in
private theorem isAdmissibleInProof_5 {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    (FilteredColumnSystem.twoColumnTest x x' ϑ).IsAdmissible Q :=
  ⟨fun b => by cases b <;> simpa [FilteredColumnSystem.twoColumnTest], fun _ => ⟨true, fun _ => by simp [FilteredColumnSystem.twoColumnTest]⟩⟩

include r in
private theorem degGt {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ}
    (hvImpl : GaussianRealCondition v) {x : κ → PartitionPath N} (hx : ∀ i, Q (x i)) (β : κ → ℝ) :
    jd v (fun i => F (x i)) β = J ⟨v, x, β⟩ := by
  rw [← r.deg (⟨v, x, β⟩ : FilteredColumnSystem N ρ κ) ⟨hx, hvImpl⟩, diteEqLeftOfFintypeGt]

include r h in
private theorem valueEqZero_6 {x : PartitionPath N} (hx : Q x) : (F x).firstMoment = 0 := by
  have hvImpl : (FilteredColumnSystem.identitySystem (fun _ : Unit => x) fun _ => 0).IsAdmissible Q :=
    ⟨fun _ => hx, fun j => ⟨j, fun j' => by simp [FilteredColumnSystem.identitySystem]⟩⟩
  have e := h.columnFunctionalAxioms.diag (fun _ : Unit => x) (fun _ => 0) fun _ => hx
  rw [← r.deg _ hvImpl, diteEqLeftOfFintypeGt] at e
  simpa [FilteredColumnSystem.identitySystem, matrixEqSum_3 r.mass] using e

include r hQ h
theorem withLpIdentity {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    J (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂ L2Filtration.jointRankMeasure (F x) (F x') := by
  have hm : (L2Filtration.jointRankMeasure (F x) (F x')).real Set.univ = 1 := by rw [L2Filtration.measureIdentity_5]; exact r.mass
  have i₂ := L2Filtration.integrableGtMeasure_2 (F x) (F x')
  calc J (FilteredColumnSystem.twoColumnTest x x' ϑ) = jd (fun _ _ => 1) (fun b => if b = true then F x' else F x)
        (fun b => if b = true then ϑ else 0) := by
        rw [← r.deg _ (isAdmissibleInProof_5 hx hx' ϑ), diteEqLeftOfFintypeGt]
        congr 1
        funext b
        cases b <;> rfl
    _ = ∫ p, (p.2 + ϑ + max (p.1 - p.2 - ϑ) 0) ∂ L2Filtration.jointRankMeasure (F x) (F x') := by
        rw [maxIdentity_9 r.mass]
        refine integral_congr_ae (.of_forall fun p =>
          show max p.1 (p.2 + ϑ) = p.2 + ϑ + max (p.1 - p.2 - ϑ) 0 from ?_)
        rw [← max_add_add_left]
        congr 1 <;> ring
    _ = _ := by
        have i₁ : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (L2Filtration.jointRankMeasure (F x) (F x')) :=
          i₂.add (integrable_const ϑ)
        have i₃ : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (L2Filtration.jointRankMeasure (F x) (F x')) :=
          ((((L2Filtration.memLpGtMeasure _ _).sub (L2Filtration.memLpGtMeasure_2 _ _)).integrable one_le_two).sub
            (integrable_const ϑ)).pos_part
        rw [integral_add i₁ i₃, integral_add i₂ (integrable_const ϑ), integral_const, hm,
          ← L2Filtration.measureIdentity_6, valueEqZero_6 r h hx', one_smul, zero_add]

private theorem gaussianRealIdentity_7 {x : PartitionPath N} (hx : Q x) :
    (F x).rankMeasure = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine SubmoduleZModCondition_7.gaussianRealIdentity_5 fun ϑ => ?_
  have e := h.pair I x PartitionPath.zero ϑ hx hQ.zero hI.aevalIff_18
  rw [withLpIdentity r hQ h hx hQ.zero, hI.valuationBoundEqNorm, r.zero, SubmoduleZModCondition_7.maxIdentity_18] at e
  linarith

private theorem pointSubmoduleEqSqrt {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') {ϑ : ℝ} (hValuePos_4 : 0 ≤ ϑ) :
    J (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ = L2Filtration.integratedRelativeRank (F x) (F x') ϑ := by
  rw [withLpIdentity r hQ h hx hx', L2Filtration.maxIdentity_2 _ _ _ hValuePos_4]
  ring
theorem stepEqNorm {x : PartitionPath N} (hx : Q x) (b : ℝ) : FiniteMassSubmoduleSystem.rank ((F x).step b) = gaussianRealReal x.norm b := by
  rw [← FiniteMassSubmoduleSystem.subCardEq, ← L2Filtration.rankMeasure_Ici_eq_val_step, gaussianRealIdentity_7 r hQ h hx, SubmoduleZModCondition_7.gaussianRealIdentity_3]
theorem valueEqZero_257 {x : PartitionPath N} (hx : Q x) (h0 : x ≠ PartitionPath.zero) (b : ℝ) : (F x).rankMeasure {b} = 0 := by
  rw [gaussianRealIdentity_7 r hQ h hx]
  exact SubmoduleZModCondition_7.gaussianRealEqZero (fun e => h0 ((hQ.plus hx).normIff_4.1 e)) b
theorem integrableOnEqIoi {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') :
    IntegrableOn (fun ϑ => (J (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ) + (J (FilteredColumnSystem.twoColumnTest x' x ϑ) - ϑ)) (Set.Ioi 0) ∧
    dist (F x) (F x') ^ 2 = 2 * ∫ ϑ in Set.Ioi 0, ((J (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ) + (J (FilteredColumnSystem.twoColumnTest x' x ϑ) - ϑ)) := by
  have e : Set.EqOn (fun ϑ => (J (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ) + (J (FilteredColumnSystem.twoColumnTest x' x ϑ) - ϑ))
      (fun ϑ => L2Filtration.integratedRelativeRank (F x) (F x') ϑ + L2Filtration.integratedRelativeRank (F x') (F x) ϑ) (Set.Ioi 0) := fun ϑ hValuePos_4 => by
    simp only [pointSubmoduleEqSqrt r hQ h hx hx' (le_of_lt hValuePos_4), pointSubmoduleEqSqrt r hQ h hx' hx (le_of_lt hValuePos_4)]
  have i₁ := L2Filtration.integrableOnIoi (F x) (F x')
  have i₂ := L2Filtration.integrableOnIoi (F x') (F x)
  refine ⟨(i₁.add i₂).congr_fun e.symm measurableSet_Ioi, ?_⟩
  have nn : 0 ≤ ∫ ϑ in Set.Ioi 0, (L2Filtration.integratedRelativeRank (F x) (F x') ϑ + L2Filtration.integratedRelativeRank (F x') (F x) ϑ) :=
    integral_nonneg fun _ => add_nonneg (integral_nonneg fun _ => RealValuedLattice.relNonneg _ _)
      (integral_nonneg fun _ => RealValuedLattice.relNonneg _ _)
  rw [setIntegral_congr_fun measurableSet_Ioi e, L2Filtration.distEqIoi,
    Real.sq_sqrt (mul_nonneg zero_le_two nn)]
theorem subLeNorm {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') : J (FilteredColumnSystem.twoColumnTest x x' 0) ≤ dist (F x) (F x') := by
  simp only [withLpIdentity r hQ h hx hx', zero_add, sub_zero, L2Filtration.maxEqRel]
  exact L2Filtration.relLeDist_3 (L := M.Sub Unit) r.mass _ _
theorem distEqValuationBound {I : Finset N} {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hc : PartitionPath.OnCommonChain I x x') :
    dist (F x) (F x') = PartitionPath.entropyProfileDist I x x' := by
  have sym : PartitionPath.entropyProfileDist I x' x = PartitionPath.entropyProfileDist I x x' := by
    simp only [PartitionPath.entropyProfileDist, ← neg_sub (x.entropyQuantile I _), neg_sq]
  have e : Set.EqOn (fun ϑ => (J (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ) + (J (FilteredColumnSystem.twoColumnTest x' x ϑ) - ϑ))
      (fun ϑ => gaussianPositivePart (PartitionPath.entropyProfileDist I x x') ϑ + gaussianPositivePart (PartitionPath.entropyProfileDist I x x') ϑ)
      (Set.Ioi 0) := fun ϑ _ => by
    simp only [h.pair I x x' ϑ hx hx' hc, h.pair I x' x ϑ hx' hx hc.symm, sym, add_sub_cancel_left]
  have d := (integrableOnEqIoi r hQ h hx hx').2
  rw [setIntegral_congr_fun measurableSet_Ioi e, SubmoduleZModCondition_7.ioiEqPow_3] at d
  exact (pow_left_inj₀ dist_nonneg (Real.sqrt_nonneg _) two_ne_zero).1 d
theorem addEqRange {x : PartitionPath N} (hx : Q x) : (F x).firstMoment = 0 ∧ radius (F x) = x.norm := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine ⟨valueEqZero_6 r h hx, ?_⟩
  rw [radius, ← r.zero, distEqValuationBound r hQ h hx hQ.zero hI.aevalIff_18, hI.valuationBoundEqNorm]
theorem evalIffEqScaleRoots {x : PartitionPath N} (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.dilate ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hAevalIffEval : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have hs : Q (x.dilate ξ) := hQ.scale hx hAevalIffEval
  have s₁ : x.dilate 1 = x := funext fun t => by simp [PartitionPath.dilate]
  have c := hI.evalIff_13 hAevalIffEval one_pos
  have d := hI.valuationBoundEqNorm_2 hAevalIffEval one_pos
  rw [s₁] at c d
  refine SubmoduleZModCondition_7.yIdentity_17 ?_ ?_
  · rw [(addEqRange r hQ h hs).2, (addEqRange r hQ h hx).2, (hQ.plus hx).evalIffEqNorm hAevalIffEval]
  · rw [distEqValuationBound r hQ h hs hx c, d, (addEqRange r hQ h hx).2]
theorem tendstoGt_8 {I : Type*} (l : Filter I) (Q' : PartitionPath N → Prop) (le : ∀ x, Q' x → Q x) (z : Q' PartitionPath.zero)
    (M' : I → FiniteMassSubmoduleSystem.{0} ℚ) (hM' : ∀ i, (M' i).mass = 1) (F' : ∀ i, PartitionPath N → (M' i).F)
    (h0 : ∀ i, F' i PartitionPath.zero = 0)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ), s.IsAdmissible Q' →
      Tendsto (fun i => integratedColumnRank (F' i) s) l (𝓝 (J s)))
    {ι : Type} [Fintype ι] (w : submoduleInProof_72 ℚ ({x // Q' x} × ℝ) ι) :
    Tendsto (fun i => FiniteMassSubmoduleSystem.rank (M := M' i) (w.eval (subInProof_62 Q' (F' i)))) l
      (𝓝 (FiniteMassSubmoduleSystem.rank (M := M) (w.eval (subInProof_62 Q' F)))) := by
  refine submoduleInProof_72.tendstoGt_9 l M' (fun i => subInProof_62 Q' (F' i)) M (subInProof_62 Q' F) (fun v a => ?_) w
  refine SubmoduleZModCondition_7.tendstoGt_22 l M' hM' (fun i (c : {x // Q' x}) => F' i c.1) M r.mass
    (fun c => F c.1) (fun c => c.1 = PartitionPath.zero) (a₀ := ⟨PartitionPath.zero, z⟩) rfl
    (fun i c (hc : c.1 = _) => show F' i c.1 = 0 by rw [hc, h0])
    (fun c (hc : c.1 = _) => show F c.1 = 0 by rw [hc, r.zero])
    (fun c hc b => valueEqZero_257 r hQ h (le _ c.2) hc b) (fun v a β hvImpl => ?_) v a
  have t := lim ⟨v, fun k => (a k).1, β⟩ ⟨fun k => (a k).2, hvImpl⟩
  rw [← degGt r hvImpl (fun k => le _ (a k).2) β] at t
  simpa only [diteEqLeftOfFintypeGt] using t

private theorem submoduleSystemSub_29 {infinitePlaceInProof : Type} (x x' : infinitePlaceInProof → PartitionPath N) (hx : ∀ a, Q (x a))
    (hx' : ∀ a, Q (x' a)) {a₀ : infinitePlaceInProof} (z : x a₀ = PartitionPath.zero)
    (z' : ∀ a, x a = PartitionPath.zero → x' a = PartitionPath.zero)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinitePlaceInProof)
      (β : κ → ℝ), GaussianRealCondition v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (infinitePlaceInProof × ℝ)) :
    FiniteMassSubmoduleSystem.rank (M := M) (SubmoduleSystem.Sub.isUnitGtElim v fun i => (a i).elim ⊤ (subInProof_78 fun c => F (x' c))) =
      FiniteMassSubmoduleSystem.rank (M := M) (SubmoduleSystem.Sub.isUnitGtElim v fun i => (a i).elim ⊤ (subInProof_78 fun c => F (x c))) := by
  refine tendsto_nhds_unique tendsto_const_nhds (SubmoduleZModCondition_7.tendstoGt_22 (⊤ : Filter Unit)
    (fun _ => M) (fun _ => r.mass) (fun _ c => F (x' c)) M r.mass (fun c => F (x c))
    (fun c => x c = PartitionPath.zero) z
    (fun _ c hc => show F (x' c) = 0 by rw [z' c hc, r.zero])
    (fun c hc => show F (x c) = 0 by rw [hc, r.zero])
    (fun c hc b => valueEqZero_257 r hQ h (hx c) hc b) (fun v a β hvImpl => ?_) v a)
  show Tendsto (fun _ => jd v (fun k => F (x' (a k))) β) ⊤ (𝓝 (jd v (fun k => F (x (a k))) β))
  rw [degGt r hvImpl (fun k => hx' (a k)), degGt r hvImpl (fun k => hx (a k)), e v a β hvImpl]
  exact tendsto_const_nhds

theorem submoduleSystemSub_14 {infinitePlaceInProof : Type} (x x' : infinitePlaceInProof → PartitionPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = PartitionPath.zero ∧ x' a = PartitionPath.zero) (z' : ∀ a, x a = PartitionPath.zero ↔ x' a = PartitionPath.zero)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinitePlaceInProof) (β : κ → ℝ),
      GaussianRealCondition v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → infinitePlaceInProof) (b : κ → ℝ) :
    FiniteMassSubmoduleSystem.rank (M := M) (SubmoduleSystem.Sub.isUnitGtElim v fun i => (F (x' (a i))).step (b i)) =
      FiniteMassSubmoduleSystem.rank (M := M) (SubmoduleSystem.Sub.isUnitGtElim v fun i => (F (x (a i))).step (b i)) := by
  obtain ⟨a₀, h₀, -⟩ := z
  exact submoduleSystemSub_29 r hQ h x x' hx hx' h₀ (fun c => (z' c).1) e v fun i => some (a i, b i)
theorem appIdentity_2 : ∃ (M' : FiniteMassSubmoduleSystem.{0} ℚ) (F' : PartitionPath N → M'.F), RepresentsColumnFunctional Q J M' F' ∧
    ∀ (ι : Type) [Fintype ι], M'.genClosure (subInProof_65 Q F') ι = Set.univ := by
  classical
  let φ := FiniteMassSubmoduleSystem.mapFiltration (M.genInProof_3 (subInProof_65 Q F)) (FiniteMassSubmoduleSystem.genInProof_4 Unit)
  have mem : ∀ x, Q x → F x ∈ Set.range φ := fun x hx => by
    rw [FiniteMassSubmoduleSystem.rangeEqStep]
    exact fun a => FiniteMassSubmoduleSystem.aMembership_7 (.gen ⟨x, a, hx, rfl⟩)
  let F' : PartitionPath N → (M.gen (subInProof_65 Q F)).F := fun x => if hx : Q x then (mem x hx).choose else 0
  have hF' : ∀ x, Q x → φ (F' x) = F x := fun x hx => by
    simpa only [F', hx, ↓reduceDIte] using (mem x hx).choose_spec
  refine ⟨_, F', ⟨FiniteMassSubmoduleSystem.genInProof_4.eNNRealLeMetric.symm.trans r.mass, ?_, fun s hs => ?_⟩, fun ι _ => ?_⟩
  · refine (FiniteMassSubmoduleSystem.isometryCone _ _).injective (?_ : φ (F' PartitionPath.zero) = φ 0)
    exact (hF' _ hQ.zero).trans (r.zero.trans (FiniteMassSubmoduleSystem.coneEqZero _ _).symm)
  · rw [← r.deg s hs, diteEqLeftOfFintypeGt, diteEqLeftOfFintypeGt,
      ← SubmoduleZModCondition_7.integralCongrAeOfForallGt FiniteMassSubmoduleSystem.genInProof_4 s.v (fun i => F' (s.x i)) s.β]
    exact congrArg (jd s.v · s.β) (funext fun i => hF' _ (hs.1 i))
  · refine Set.eq_univ_of_univ_subset ?_
    rw [← FiniteMassSubmoduleSystem.genEqUniv_2 (𝒰 := subInProof_65 Q F) (ι := ι)]
    refine FiniteMassSubmoduleSystem.genClosure.mono fun U hU => FiniteMassSubmoduleSystem.aMembership_7 (.gen ?_)
    obtain ⟨x, a, hx, e⟩ := hU
    refine ⟨x, a, hx, FiniteMassSubmoduleSystem.genInProof_4.injectiveAlgebraMap ?_⟩
    rw [e, ← hF' x hx, FiniteMassSubmoduleSystem.coneEqApp]
theorem subEqApp (gen : ∀ (ι : Type) [Fintype ι], M.genClosure (subInProof_65 Q F) ι = Set.univ) :
    ∃ a : SubmoduleSystem.Action (renamingGroup N) M.toSubmoduleSystem,
      (∀ g ι [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) ((a.hom g).app ι S) = FiniteMassSubmoduleSystem.rank S) ∧
      ∀ (g : renamingGroup N) x b, Q x → (a.hom g).app Unit ((F x).step b) = (F (x.move g.1)).step b := by
  let _ : MulAction (renamingGroup N) ({x // Q x} × ℝ) :=
    { smul := fun g p => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have mulMemLinearMap : Set.range (subInProof_62 Q F) = subInProof_65 Q F := Set.ext fun U =>
    ⟨fun ⟨p, e⟩ => ⟨p.1.1, p.2, p.1.2, e.symm⟩, fun ⟨x, a, hx, e⟩ => ⟨(⟨x, hx⟩, a), e.symm⟩⟩
  obtain ⟨b, hb⟩ := FiniteMassSubmoduleSystem.subEqApp (G := renamingGroup N) M (subInProof_62 Q F)
      (fun ι _ => by rw [mulMemLinearMap]; exact gen ι) (by
    intro g ι κ _ _ a t
    rw [← FiniteMassSubmoduleSystem.submoduleSystemIdentity_7, ← FiniteMassSubmoduleSystem.submoduleSystemIdentity_7]
    exact (submoduleSystemSub_29 r hQ h (fun c : {x // Q x} => c.1) (fun c => c.1.move g.1)
      (fun c => c.2) (fun c => hQ.move c.2 g.2) (a₀ := ⟨PartitionPath.zero, hQ.zero⟩) rfl
      (fun c (hc : c.1 = _) => show c.1.move g.1 = _ by rw [hc, PartitionPath.aevalIffIdentity_2])
      (fun v a' β hvImpl => h.columnFunctionalAxioms.move ⟨v, fun i => (a' i).1, β⟩ g.1 ⟨fun i => (a' i).2, hvImpl⟩ g.2)
      t a).symm)
  exact ⟨b.toAction, b.logLeNatAbs, fun g x c hx => hb g (⟨x, hx⟩, c)⟩
end RepresentsColumnFunctional

end ArithmeticProofFramework
