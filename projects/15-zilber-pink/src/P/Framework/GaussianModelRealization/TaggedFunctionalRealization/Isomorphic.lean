module
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.GenDirectSumSubmodules
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.InstCompleteSpaceSub

@[expose] public section

open Filter Topology
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub

namespace GenDirectSumSubmodulesMatrixSubCases
variable {R : Type} [CommRing R] {A : Type} {M : CompleteMeasuredSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

def evalDistinctEqComapSubmodule (U V : A → M.toSubmoduleSystem.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub ι) :=
  closure (Set.range fun e : GenDirectSumSubmodulesMatrixSubCases R A ι => (e.eval U, e.eval V))

def isAlgClosedIsLocalRing (U : A → M.toSubmoduleSystem.Sub Unit) (ι : Type) [Fintype ι] : Set (M.toSubmoduleSystem.Sub ι) := {S | (S, S) ∈ evalDistinctEqComapSubmodule U U ι}

def RelEvalCondition (U V : A → M.toSubmoduleSystem.Sub Unit) : Prop :=
  ∀ (ι : Type) [Fintype ι] (e e' : GenDirectSumSubmodulesMatrixSubCases R A ι), M.rel (e.eval V) (e'.eval V) = M.rel (e.eval U) (e'.eval U)

variable {U V : A → M.toSubmoduleSystem.Sub Unit} {S S' T T' : M.toSubmoduleSystem.Sub ι} {B B' : M.toSubmoduleSystem.Sub κ}

theorem evalMembership_2 (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : (e.eval U, e.eval V) ∈ evalDistinctEqComapSubmodule U V ι :=
  subset_closure ⟨e, rfl⟩

theorem evalIdentityEvalMembershipMem (a : A) : ((U a).pow ι, (V a).pow ι) ∈ evalDistinctEqComapSubmodule U V ι := by
  obtain ⟨e, he⟩ := evalIdentity_21.{u} (R := R) a ι
  simpa only [he] using evalMembership_2 (U := U) (V := V) e

theorem tendstoGtEval_3 : (S, S') ∈ evalDistinctEqComapSubmodule U V ι ↔ ∃ e : ℕ → GenDirectSumSubmodulesMatrixSubCases R A ι,
    Tendsto (fun n => (e n).eval U) atTop (𝓝 S) ∧ Tendsto (fun n => (e n).eval V) atTop (𝓝 S') := by
  rw [evalDistinctEqComapSubmodule, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨x, hx, hlim⟩
    choose e he using hx
    have hx' : x = fun n => ((e n).eval U, (e n).eval V) := funext fun n => (he n).symm
    subst hx'
    exact ⟨e, (continuous_fst.tendsto _).comp hlim, (continuous_snd.tendsto _).comp hlim⟩
  · rintro ⟨e, h1, h2⟩
    exact ⟨fun n => ((e n).eval U, (e n).eval V), fun n => ⟨e n, rfl⟩, h1.prodMk_nhds h2⟩

theorem directSumSubmodulesMembership (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (B, B') ∈ evalDistinctEqComapSubmodule U V κ) :
    (S.directSum B, S'.directSum B') ∈ evalDistinctEqComapSubmodule U V (ι ⊕ κ) := by
  obtain ⟨e, h1, h2⟩ := tendstoGtEval_3.1 h
  obtain ⟨e', h1Impl, h2'⟩ := tendstoGtEval_3.1 h'
  exact tendstoGtEval_3.2 ⟨fun n => .directSumSubmodules (e n) (e' n), EMetricSpaceEqOfEdistEqZeroTheory.tendstoGtDirectSumSubmodules h1 h1Impl,
      EMetricSpaceEqOfEdistEqZeroTheory.tendstoGtDirectSumSubmodules h2 h2'⟩

theorem tendstoGtMem {t : Matrix κ ι R} (ht : ValuationSubringFintyCondition t) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) :
    (S.map t, S'.map t) ∈ evalDistinctEqComapSubmodule U V κ := by
  obtain ⟨e, h1, h2⟩ := tendstoGtEval_3.1 h
  exact tendstoGtEval_3.2 ⟨fun n => .map t ht (e n), EMetricSpaceEqOfEdistEqZeroTheory.tendstoGt_4 t h1,
      EMetricSpaceEqOfEdistEqZeroTheory.tendstoGt_4 t h2⟩

theorem comapSubmoduleMembership (t : Matrix κ ι R) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (B, B') ∈ evalDistinctEqComapSubmodule U V κ) :
    (S ⊓ B.comap t, S' ⊓ B'.comap t) ∈ evalDistinctEqComapSubmodule U V ι := by
  obtain ⟨e, h1, h2⟩ := tendstoGtEval_3.1 h
  obtain ⟨e', h1Impl, h2'⟩ := tendstoGtEval_3.1 h'
  exact tendstoGtEval_3.2 ⟨fun n => .elimFromRows t (e n) (e' n),
      EMetricSpaceEqOfEdistEqZeroTheory.tendstoGt_2 h1 (EMetricSpaceEqOfEdistEqZeroTheory.tendstoGtComapSubmodule t h1Impl),
    EMetricSpaceEqOfEdistEqZeroTheory.tendstoGt_2 h2 (EMetricSpaceEqOfEdistEqZeroTheory.tendstoGtComapSubmodule t h2')⟩

theorem subMem (t : Matrix κ ι R) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (B, B') ∈ evalDistinctEqComapSubmodule U V κ) :
    (S.map t ⊔ B, S'.map t ⊔ B') ∈ evalDistinctEqComapSubmodule U V κ := by
  classical
  simpa only [Sub.directSumSubmodulesIdentity, Sub.matrixEqS] using
    tendstoGtMem (matrixFromCols t) (directSumSubmodulesMembership h h')

theorem comapSubmoduleMembership_3 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (htsImpl : t * s = 1)
    (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) : (S.comap s, S'.comap s) ∈ evalDistinctEqComapSubmodule U V κ := by
  have ht : ValuationSubringFintyCondition t := matrixIff_11.2 ⟨s, htsImpl⟩
  have hle : ∀ X : M.toSubmoduleSystem.Sub ι, X.map t ⊓ X.comap s = X.comap s := fun X =>
    inf_eq_right.2 fun y hy => ⟨_, hy, by rw [arithmeticActionIdentity_4, htsImpl, arithmeticActionEqEval]⟩
  simpa only [hle] using comapSubmoduleMembership s (tendstoGtMem ht h) h

theorem subSubMemMem (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (T, T') ∈ evalDistinctEqComapSubmodule U V ι) :
    (S ⊔ T, S' ⊔ T') ∈ evalDistinctEqComapSubmodule U V ι := by
  classical
  simpa only [Sub.matrixEqS] using subMem (1 : Matrix ι ι R) h h'

theorem subMem_2 (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (T, T') ∈ evalDistinctEqComapSubmodule U V ι) :
    (S ⊓ T, S' ⊓ T') ∈ evalDistinctEqComapSubmodule U V ι := by
  classical
  simpa only [Sub.comapIffValuation_4] using comapSubmoduleMembership (1 : Matrix ι ι R) h h'

theorem sBound_12 (hUV : ∀ a, U a ≤ V a) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) : S ≤ S' :=
  closure_minimal (Set.range_subset_iff.2 fun e => evalBoundInProof_7 hUV e) EMetricSpaceEqOfEdistEqZeroTheory.isClosedBound h

theorem algebraicIndependentIffIsAlgebraic_2 : S ∈ isAlgClosedIsLocalRing U ι ↔ ∃ e : ℕ → GenDirectSumSubmodulesMatrixSubCases R A ι, Tendsto (fun n => (e n).eval U) atTop (𝓝 S) := by
  show (S, S) ∈ evalDistinctEqComapSubmodule U U ι ↔ _
  exact tendstoGtEval_3.trans (exists_congr fun _ => and_self_iff)

theorem isClosedInProof_7 : IsClosed (isAlgClosedIsLocalRing U ι) :=
  isClosed_closure.preimage (continuous_id.prodMk continuous_id)

theorem evalIdentityMem {f : A → A} (h : (S, S') ∈ evalDistinctEqComapSubmodule V (U ∘ f) ι) : S' ∈ isAlgClosedIsLocalRing U ι := by
  obtain ⟨e, -, h2⟩ := tendstoGtEval_3.1 h
  exact algebraicIndependentIffIsAlgebraic_2.2 ⟨fun n => (e n).genDirectSumSubmodules f, by simpa only [evalIdentity_73] using h2⟩

theorem edistStrictBound (h : S ∈ isAlgClosedIsLocalRing U ι) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ e : GenDirectSumSubmodulesMatrixSubCases R A ι, edist S (e.eval U) < ε := by
  obtain ⟨e, he⟩ := algebraicIndependentIffIsAlgebraic_2.1 h
  obtain ⟨n, hn⟩ := (EMetric.tendsto_nhds.1 he ε hε).exists
  exact ⟨e n, by rw [edist_comm]; exact hn⟩

namespace RelEvalCondition

theorem idealIdentity_5 (hI : RelEvalCondition U V) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (T, T') ∈ evalDistinctEqComapSubmodule U V ι) :
    M.rel S' T' = M.rel S T := by
  obtain ⟨e, h1, h2⟩ := tendstoGtEval_3.1 h
  obtain ⟨e', h1Impl, h2'⟩ := tendstoGtEval_3.1 h'
  refine tendsto_nhds_unique (EMetricSpaceEqOfEdistEqZeroTheory.tendstoGtRel h2 h2') ?_
  simpa only [hI ι] using EMetricSpaceEqOfEdistEqZeroTheory.tendstoGtRel h1 h1Impl

theorem edistIdentity (hI : RelEvalCondition U V) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (T, T') ∈ evalDistinctEqComapSubmodule U V ι) :
    edist S' T' = edist S T := by
  rw [EMetricSpaceEqOfEdistEqZeroTheory.edistEqRel, EMetricSpaceEqOfEdistEqZeroTheory.edistEqRel, hI.idealIdentity_5 h h', hI.idealIdentity_5 h' h]

theorem valuationIffComap (hI : RelEvalCondition U V) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (T, T') ∈ evalDistinctEqComapSubmodule U V ι) : S' ≤ T' ↔ S ≤ T := by
  have key : ∀ X Y : M.toSubmoduleSystem.Sub ι, X ≤ Y ↔ M.rel X Y = 0 := fun _ _ => ⟨M.rel_eq_zero_of_le, M.strict⟩
  rw [key, key, hI.idealIdentity_5 h h']

theorem isomorphicImpl (hI : RelEvalCondition U V) (h : (S, S') ∈ evalDistinctEqComapSubmodule U V ι) (h' : (S, T') ∈ evalDistinctEqComapSubmodule U V ι) : S' = T' :=
  edist_eq_zero.1 (by rw [hI.edistIdentity h h', edist_self])

theorem existsIsomSMembership (hI : RelEvalCondition U V) (h : S ∈ isAlgClosedIsLocalRing U ι) : ∃ S', (S, S') ∈ evalDistinctEqComapSubmodule U V ι := by
  obtain ⟨e, he⟩ := algebraicIndependentIffIsAlgebraic_2.1 h
  have hc : CauchySeq fun n => (e n).eval V := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 he.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [hI.edistIdentity (evalMembership_2 (e m)) (evalMembership_2 (e n))]
    exact hN m hm n hn
  obtain ⟨S', hS'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨S', tendstoGtEval_3.2 ⟨e, he, hS'⟩⟩

theorem sMembership_6 (hI : RelEvalCondition U V) {f : A → A} {S'' : M.toSubmoduleSystem.Sub ι} (h : (S, S') ∈ evalDistinctEqComapSubmodule U (U ∘ f) ι)
    (h' : (S', S'') ∈ evalDistinctEqComapSubmodule U V ι) : (S, S'') ∈ evalDistinctEqComapSubmodule U (V ∘ f) ι := by
  obtain ⟨e, h1, h2⟩ := tendstoGtEval_3.1 h
  refine tendstoGtEval_3.2 ⟨e, h1, ?_⟩
  rw [tendsto_iff_edist_tendsto_0] at h2 ⊢
  have key : ∀ n, edist ((e n).eval (V ∘ f)) S'' = edist ((e n).eval (U ∘ f)) S' := fun n => by
    simpa only [evalIdentity_73] using hI.edistIdentity (evalMembership_2 ((e n).genDirectSumSubmodules f)) h'
  simpa only [key] using h2
end RelEvalCondition
end GenDirectSumSubmodulesMatrixSubCases

end ArithmeticProofFramework
