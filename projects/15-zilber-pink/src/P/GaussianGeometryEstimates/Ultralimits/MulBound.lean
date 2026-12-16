module
public import P.GaussianGeometryEstimates.Ultralimits.Isomorphic
public import P.GaussianGeometryEstimates.Ultralimits.IsBigOCompTendsto
import P.GaussianGeometryEstimates.Ultralimits.FilterIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction IsBigOReflAsymptoticsTheory
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)
variable {σ τ : Type} [Fintype σ] [Fintype τ]
theorem bothLamGt [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} {E E'} (h : R.FilterPrimesPrimesCondition Z E) (h' : R.FilterPrimesPrimesCondition Z E') (a) :
    S.CondSuccCondition (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  induction a using Pi.single_induction with
  | zero =>
    refine isLittleOZeroMono ?_
    filter_upwards [S.lamInProof_3, h.1, h'.1] with p hz hu hu'
    rw [IsBigOReflAsymptoticsTheory.valueEqZero_87 hz hu, IsBigOReflAsymptoticsTheory.valueEqZero_87 hz hu']
  | add a b ha hb =>
    refine ((isLittleOZeroMono ?_).trans (IsBigOReflAsymptoticsTheory.matrixInProof_149 ha hb)).trans
      (isLittleOZeroMono ?_)
    · filter_upwards [S.lamInProof_3, h.1] with p hz hu using hz.add _ a b hu
    · filter_upwards [S.lamInProof_3, h'.1] with p hz hu using (hz.add _ a b hu).symm
  | single q t =>
    have one := IsBigOReflAsymptoticsTheory.rootFilterPrimesGt (S := S) (h.comp (IsBigOReflAsymptoticsTheory.only q.1))
      (h'.comp (IsBigOReflAsymptoticsTheory.only q.1)) (Pi.single ((), q.2) t)
    refine ((isLittleOZeroMono ?_).trans one).trans (isLittleOZeroMono ?_)
    · filter_upwards [S.lamInProof_3, h.1] with p hz hu using IsBigOReflAsymptoticsTheory.singleIdentity_23 hz hu q t
    · filter_upwards [S.lamInProof_3, h'.1] with p hz hu using (IsBigOReflAsymptoticsTheory.singleIdentity_23 hz hu q t).symm

theorem singleGt_2 {Z : submoduleProjectiveVarieties} {z} (h : R.MeasureUniformOnCondition Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.logHeightLeFinrank_2 z ∧
    ∀ E, R.FilterPrimesPrimesCondition (fun _ : Unit => Z) E → S.KillingFormToSubmoduleCondition x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, hD, distInProof_12, isOpenMemTarget⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, hx⟩ := IsBigOReflAsymptoticsTheory.filterIdentity_2 adm distInProof_12.1 isOpenMemTarget
  obtain ⟨g, hg⟩ := UltrafilterFilterAtTopUniformOnData.existsProjectiveVarietiesReal (Z := fun _ : Unit => L) (Z' := fun _ : Unit => Z) hL.1 h.1
    (UltrafilterFilterAtTopUniformOnData.LocMeasureCondition_2.monoValueNonneg hL h)
  refine ⟨g • x, (S.antisymmInvSmulSmulEq g x).trans_le ((S.csInfLeInlConditionLe hx).trans hD), fun E hE => ?_⟩
  have hgEImpl := (distInProof_12.smul hL.1 g).fIdentityIsBigO hg
  refine ((KillingFormToSubmoduleCondition.valuationStrictBound ⟨y, hx, isOpenMemTarget⟩ g).congr (isLittleOZeroMono ?_)).congr
    (IsBigOReflAsymptoticsTheory.rootFilterPrimesGt hgEImpl hE _)
  filter_upwards [S.lamInProof_3, distInProof_12.1] with p hz hu using hz.zMod_5 _ _ _ hu

private theorem overIdentity [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.MeasureUniformOnCondition (Z α) (z α)) {E} (hE : R.FilterPrimesPrimesCondition Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.logHeightLeFinrank_2 (z q.1)) ∧ S.KillingFormToSubmoduleCondition x fun p => S.ζ p (E p) a := by
  induction a using Pi.single_induction with
  | zero =>
    have D0Impl : S.D 0 = 0 := by simpa [MetricSpaceZeroMulActionCombClass.zero_smul'] using S.natAbsEqMul_2 0 0
    refine ⟨0, by simp [D0Impl], polynomialIdentityEqZero.congr (isLittleOZeroMono ?_)⟩
    filter_upwards [S.lamInProof_3, hE.1] with p hz hu using (IsBigOReflAsymptoticsTheory.valueEqZero_87 hz hu).symm
  | add a b ha hb =>
    obtain ⟨x, hx, submatrixInProof⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨x ⊞ y, (S.addBound_47 x y).trans ?_, (submatrixInProof.box ry).congr (isLittleOZeroMono ?_)⟩
    · simpa [add_mul, Finset.sum_add_distrib] using add_le_add hx hy
    · filter_upwards [S.lamInProof_3, hE.1] with p hz hu using (hz.add _ a b hu).symm
  | single q t =>
    obtain ⟨x, hx, submatrixInProof⟩ := S.singleGt_2 (h q.1) q.2
    have hq := hE.comp (IsBigOReflAsymptoticsTheory.only q.1)
    refine ⟨t • x, ?_, ((submatrixInProof _ hq).smul t).congr (isLittleOZeroMono ?_)⟩
    · rw [S.natAbsEqMul_2, Finset.sum_eq_single q
        (fun r _ hr => by rw [Pi.single_eq_of_ne hr, NNReal.coe_zero, zero_mul]) (by simp),
        Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.2
    · filter_upwards [S.lamInProof_3, hE.1, hq.1] with p hz hu hu'
      rw [IsBigOReflAsymptoticsTheory.singleIdentity_23 hz hu q t, ← hz.smul _ t _ hu']
      congr 1
      ext r
      simp [Pi.single_apply]

omit [Fintype σ] in
private theorem locInProof_43 {Z : σ → submoduleProjectiveVarieties} (h : ∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).elim fun _ hz => hz.1 () i

private theorem unfoldHEGt [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} (l : ∀ α i, Loc (Z α i)) {E} (hE : R.FilterPrimesPrimesCondition Z E) {a}
    {x : S.X} (hx : S.KillingFormToSubmoduleCondition x fun p => S.ζ p (E p) a) : S.KillingFormToSubmoduleCondition (S.K Z a) fun p => S.ζ p (E p) a := by
  unfold K
  split_ifs with hc
  · obtain ⟨E', hEImpl, hx'⟩ := hc.2.choose_spec
    exact hx'.congr (S.bothLamGt (IsBigOReflAsymptoticsTheory.subsingletonElimInProof_3 _ _ hEImpl) hE a)
  · exact absurd ⟨l, x, E, IsBigOReflAsymptoticsTheory.subsingletonElimInProof_3 _ _ hE, hx⟩ hc

private theorem aEqZero_7 {Z : σ → submoduleProjectiveVarieties} (hi : ¬ R.MeasureUniformOnCondition_2 Z) (a) : S.K Z a = 0 := by
  classical
  unfold K
  split_ifs with hc
  · obtain ⟨-, E, hE, -⟩ := hc.2
    exact absurd ((IsBigOReflAsymptoticsTheory.subsingletonElimInProof_3 _ (Classical.decEq σ) hE).primesIffFIdentity hc.1) hi
  · rfl

private theorem valueEqZero_4 (g : ProjectiveVarietiesImpl) : g • (0 : S.X) = 0 := by
  have e : g • ((0 : ℝ≥0) • (0 : S.X)) = (0 : ℝ≥0) • (g • 0) := Subtype.ext (S.filterIdentity_7 g 0 _)
  rwa [MetricSpaceZeroMulActionCombClass.zero_smul', MetricSpaceZeroMulActionCombClass.zero_smul'] at e

theorem overIdentityUnfoldGt [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} (h : ∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z) {E} (hE : R.FilterPrimesPrimesCondition Z E) (a) :
    S.KillingFormToSubmoduleCondition (S.K Z a) fun p => S.ζ p (E p) a := by
  choose z hz using h
  obtain ⟨x, -, hx⟩ := S.overIdentity hz hE a
  exact S.unfoldHEGt (fun α i => (hz α).1 () i) hE hx

theorem combIdentity_2 [DecidableEq σ] (Z : σ → submoduleProjectiveVarieties) (h : ∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z) (hi : R.MeasureUniformOnCondition_2 Z) :
    ∃ c : CombAddIdentityMatrixCombData S.X (σ × Fin R.n) (cardEqT σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := UltrafilterFilterAtTopUniformOnData.zModLePow (locInProof_43 h) hi
  have red := fun a => S.overIdentityUnfoldGt h hE a
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · refine (red (a + b)).isomorphicImpl (((red a).box (red b)).congr (isLittleOZeroMono ?_))
    filter_upwards [S.lamInProof_3, hE.1] with p hz hu using (hz.add _ a b hu).symm
  · refine (red (t • a)).isomorphicImpl (((red a).smul t).congr (isLittleOZeroMono ?_))
    filter_upwards [S.lamInProof_3, hE.1] with p hz hu using (hz.smul _ t a hu).symm
  · exact tendsto_nhds_unique ((red a).tendstoGtLim (red b)) (IsBigOReflAsymptoticsTheory.tendstoGtMatrix_12 hE.1 a b)

theorem locLamGt (Z : σ → submoduleProjectiveVarieties) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z)
    (hi : R.MeasureUniformOnCondition_2 Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := UltrafilterFilterAtTopUniformOnData.zModLePow (locInProof_43 h) hi
  refine (S.overIdentityUnfoldGt h hE a).isomorphicImpl
    ((S.overIdentityUnfoldGt (fun β => h (e β)) (hE.comp e) _).congr (isLittleOZeroMono ?_))
  filter_upwards [S.lamInProof_3, hE.1] with p hz hu using (hz.sub _ e a hu ha).symm

theorem impSmulGt (Z : σ → submoduleProjectiveVarieties) (g : ProjectiveVarietiesImpl) (a) (h : ∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have l := locInProof_43 h
  by_cases hi : R.MeasureUniformOnCondition_2 Z
  · obtain ⟨E, hE⟩ := UltrafilterFilterAtTopUniformOnData.zModLePow l hi
    have hs : ∀ α, ∃ z, R.MeasureUniformOnCondition (g • Z α) z :=
      fun α => (h α).imp fun _ hz => UltrafilterFilterAtTopUniformOnData.LocMeasureCondition_2.smul hz g
    refine ((S.overIdentityUnfoldGt h hE a).valuationStrictBound g).isomorphicImpl
      ((S.overIdentityUnfoldGt hs (hE.smul l g) a).congr (isLittleOZeroMono ?_))
    filter_upwards [S.lamInProof_3, hE.1] with p hz hu using (hz.zMod_5 _ a _ hu).symm
  · have hi' : ¬ R.MeasureUniformOnCondition_2 fun α => g • Z α := fun h' =>
      hi (h'.monoValueNonneg_2 (fun α i => (l α i).locInProof (g i)) l (UltrafilterFilterAtTopUniformOnData.zeroGtCongrGt l g))
    rw [S.aEqZero_7 hi, S.aEqZero_7 hi', S.valueEqZero_4]

theorem impLocEq (Z Z' : σ → submoduleProjectiveVarieties) (a) (h : ∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.RealCondition_2 (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  by_cases hi : R.MeasureUniformOnCondition_2 Z
  · obtain ⟨E, hE⟩ := UltrafilterFilterAtTopUniformOnData.zModLePow (locInProof_43 h) hi
    exact (S.overIdentityUnfoldGt h hE a).isomorphicImpl (S.unfoldHEGt l (hE.fIdentityIsBigO e) (S.overIdentityUnfoldGt h hE a))
  · have hi' : ¬ R.MeasureUniformOnCondition_2 Z' := fun h' => hi (h'.monoValueNonneg_2 l (locInProof_43 h)
      (UltrafilterFilterAtTopUniformOnData.monoValueNonneg_3 l (locInProof_43 h) fun α => (e α).symm))
    rw [S.aEqZero_7 hi, S.aEqZero_7 hi']

theorem updateIdentity_2 [DecidableEq σ] (Z : σ → submoduleProjectiveVarieties) (α γ : σ) (β χ : uniformOnInProof) (a) (hNeInProof : α ≠ γ)
    (h : ∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z) (hi : R.MeasureUniformOnCondition_2 Z) (hβ : R.FilterExpCondition_2 β) (bothInProof_3 : R.FilterExpCondition_2 χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.MeasureUniformOnCondition (β • Z α + χ • Z γ) z)
    (hl : ∀ l, subMembership (fun j => a (α, j)) l ≤ subMembership (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := UltrafilterFilterAtTopUniformOnData.zModLePow (locInProof_43 h) hi
  have l' : ∀ δ i, Loc (Function.update Z α (β • Z α + χ • Z γ) δ i) := fun δ i => by
    by_cases hδ : δ = α
    · rw [hδ, Function.update_self]
      exact hs.elim fun _ hz => hz.1 () i
    · rw [Function.update_of_ne hδ]
      exact locInProof_43 h δ i
  have hEImpl := hE.mvPolynomialDvdAeval (χ := χ) hNeInProof hβ h0
  refine (S.unfoldHEGt l' hEImpl ((S.overIdentityUnfoldGt h hE a).congr (isLittleOZeroMono ?_))).isomorphicImpl
    ((S.overIdentityUnfoldGt h hE a).congr (isLittleOZeroMono ?_)) <;>
  · filter_upwards [S.lamInProof_3, hE.1, IndexOfDiscreteTheory.filterPrimesIsUnit hβ h0] with p hz hu hb
    exact (hz.mvPolynomialDvdAeval _ a α γ _ _ hNeInProof hb hu hl).symm

theorem mulBoundInProof_50 (Z : submoduleProjectiveVarieties) (z) (a : Fin R.n → ℝ≥0) (h : R.MeasureUniformOnCondition Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ eNNRealLeMetric R.n S.κ a * R.logHeightLeFinrank_2 z := by
  obtain ⟨E, hE⟩ := UltrafilterFilterAtTopUniformOnData.zModLePow h.1 (UltrafilterFilterAtTopUniformOnData.LocMeasureCondition_2.cardCompTendsto h)
  obtain ⟨x, hD, hx⟩ := S.overIdentity (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.overIdentityUnfoldGt (fun _ => ⟨z, h⟩) hE _).isomorphicImpl hx]
  refine hD.trans_eq ?_
  rw [Fintype.sum_prod_type, Fintype.sum_unique, eNNRealLeMetric, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end IndepCondition

end ArithmeticProofFramework.Ultralimits
