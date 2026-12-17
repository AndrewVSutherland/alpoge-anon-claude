import P.TranscendenceValuations.SeparableDerivations.PsiIsTranscendenceBasis
import P.TranscendenceValuations.ResidueMaps.MdFgSpanSingleton
import P.TranscendenceValuations.ResidueMaps.IsIntegralIdeal
import P.TranscendenceValuations.PrimeReductionFilters.ValRevRev
import P.TranscendenceValuations.ResidueMaps.LinSubAddMinCancel
set_option autoImplicit false

namespace UniformBounds.RangeCompFgTopIffTheory
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set Filter
open UniformBoundedness.ReductionModP (frameInProof GenLinMonPerfectFieldData filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3 grpOver)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition evalEqPow indFinBasis)
open UniformBoundedness.RelativeReductionModP.IntermediateFieldSubgroupEquiv (submoduleEqResidue submoduleEqW)
open UniformBounds.CoeffSuccCCurryUncurryTheory (coeffIffRange finrankIdentity nz submoduleInProof_8)
open DynamicalSetting (AlgebraicClosureCarrier)

theorem smulApplyMulSmulCommEq {K σ : Type} [Field K] [Fintype σ] {W : ValuationSubring K} {a ν : K} {Z : σ → K} (ha : a ∈ W) (hν : ν ∈ W) (hZImpl : ∀ i, Z i ∈ W) (s : ℕ) (α : σ → ℕ) :
    submoduleInProof_2 W (a ^ s * (∏ i, Z i ^ α i) * ν) = submoduleInProof_2 W a ^ s * (∏ i, submoduleInProof_2 W (Z i) ^ α i) * submoduleInProof_2 W ν := by
  have e := (congrArg (submoduleInProof_2 W) (co ⟨a, ha⟩ ⟨ν, hν⟩ (fun i => ⟨Z i, hZImpl i⟩) s α)).symm.trans (submoduleEqResidue _)
  simp only [map_mul, map_pow, map_prod, ← submoduleEqResidue] at e
  exact e

theorem spanEqTop {W : Wf AlgebraicClosureCarrier} (red : KillingFormToSubmoduleCondition W) {E K σ ι : Type} [Field E] [Field K] [Algebra AlgebraicClosureCarrier E] [Algebra AlgebraicClosureCarrier K] [subringPadicAlgCl AlgebraicClosureCarrier E] [subringPadicAlgCl AlgebraicClosureCarrier K] [Algebra E K]
    [IsScalarTower AlgebraicClosureCarrier E K] [Fintype σ] [DecidableEq σ] [Finite ι] {z : σ → E} {D₀ : σ → Derivation AlgebraicClosureCarrier E E} {D : σ → Derivation AlgebraicClosureCarrier K K} (f₀ : subringInProof_4 z D₀)
    (f : subringInProof_4 (algebraMap E K ∘ z) D) {μ : ι → K} (top : span E (range μ) = ⊤) {ω : K} (hSubringIdentityDistinct : ω ≠ 0) {s : ℕ} (s0 : 0 < s) {G H M : Submodule AlgebraicClosureCarrier K} (ptsImage : M.FG)
    (valuationLtOne : UniformBoundedness.RelativeReductionModP.ValuationCondition W (algebraMap E K ∘ z) s G {1} (fun _ => H) M) (hH : ω ∈ H)
    (hG : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → ∀ o : Option ι, ω ^ s * (∏ i, algebraMap E K (z i) ^ α i) * o.elim 1 μ ∈ G) : span E (M : Set K) = ⊤ := by
  have : subringPadicAlgCl AlgebraicClosureCarrier AlgebraicClosureCarrier := coeffIffRange (fg_top_iff.2 inferInstance)
  obtain ⟨k1Impl, -, k2Impl, k3⟩ := evalEqPow W red E K
  have e0 : ∃ᶠ p in filterInProof, p.Prime ∧ p ≡ 1 [MOD s] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one s0.ne').mono fun _ a => ⟨a.1, a⟩)
  obtain ⟨p, ⟨pp, p1⟩, ⟨⟨o⟩, -⟩, ⟨⟨o₁⟩, _, _⟩, ⟨⟨o₂⟩, -⟩, q1Impl, q2Impl, q3Impl, q4Impl, q5, m1, n1, prodEqMul, maxLeMaxRightMap⟩ := (e0.and_eventually (k1Impl.and ((evalEqPow W red AlgebraicClosureCarrier K).1.and ((evalEqPow W red AlgebraicClosureCarrier E).1.and
    ((k2Impl _ (finite_range μ)).and ((k3 _ _ (fg_span (finite_range μ)) (spanInProof_6 ptsImage)).1.and (((indFinBasis W red E E).2 σ z D₀ (finrankIdentity f₀)).and (((indFinBasis W red K K).2 σ _ D (finrankIdentity f)).and
      (Eventually.and valuationLtOne ((red.mem K ω).and ((nz red hSubringIdentityDistinct).and ((eventually_all.2 fun i => red.mem K (algebraMap E K (z i))).and
        (eventually_all.2 fun i => red.mem K (μ i)))))))))))))).exists
  obtain ⟨j, hj⟩ : ∃ j, p = s * (j + 1) + 1 := by
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' pp.one_le).1 p1.symm
    have := pp.two_le
    rcases j with _ | j
    · omega
    · exact ⟨j, by omega⟩
  obtain ⟨hFK, packInProof, -⟩ := q3Impl
  obtain ⟨D', fr', -⟩ := q4Impl
  obtain ⟨C₀, c₀⟩ := UniformBoundedness.ReductionModP.charPOfInjectiveAlgebraMapAlgebra _ _ _ σ _ hFK pp packInProof
  obtain ⟨C, c⟩ := UniformBoundedness.ReductionModP.charPOfInjectiveAlgebraMapAlgebra _ _ _ σ _ D' pp fr'
  refine top_le_iff.1 (top.ge.trans (q2Impl.2.2 (le_top.trans (aevalEqSpan (submoduleInProof_2 (W E p) ∘ z) (submoduleInProof_2 (W K p) ∘ μ) C c₀.gen c.lin
    ⟨_, (c.mon fun _ => ⟨p - 1, Nat.sub_lt pp.pos one_pos⟩).trans (if_pos fun _ => Nat.sub_add_cancel pp.one_le)⟩ ?_
      (c := (submoduleInProof_2 (W K p) ω ^ s) ^ (j + 1) * submoduleInProof_2 (W K p) ω) (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ n1)) n1) _ fun α i => ?_))))
  · rw [range_comp, ← q1Impl.1, top]
    intro x _
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := W K p) x
    exact subset_span ⟨a, trivial, submoduleEqResidue a⟩
  have hb : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → ∀ u : Option ι, u.elim 1 μ ∈ W K p →
      submoduleInProof_2 (W K p) ω ^ s * (∏ i, submoduleInProof_2 (W K p) (algebraMap E K (z i)) ^ α i) * submoduleInProof_2 (W K p) (u.elim 1 μ) ∈ grpOver (W AlgebraicClosureCarrier p) (W K p) G := fun α l u q => by
    rw [← smulApplyMulSmulCommEq m1 q prodEqMul]
    exact submoduleInProof_8 (hG α l u)
  have x := q5 C c (j + 1) 1 (Finset.mem_singleton_self _) hj _ (Submodule.mul_mem_mul (oneLtLog (grpOver (W AlgebraicClosureCarrier p) (W K p) G) (submoduleInProof_2 (W K p) ω ^ s) (submoduleInProof_2 (W K p) (μ i))
    (fun i => submoduleInProof_2 (W K p) (algebraMap E K (z i))) s (fun α l => by rw [← submoduleEqW (W := W K p)]; exact hb α l none (one_mem _)) (fun α l => hb α l (some i) (maxLeMaxRightMap i)) j (fun i => α i)
    fun i => Nat.le_of_lt_succ ((α i).2.trans_eq hj)) (submoduleInProof_8 (W := W AlgebraicClosureCarrier p) (W' := W K p) hH))
  refine subset_span (image_mono subset_span (mem_of_eq_of_mem (congrArg C ?_) x))
  rw [Finset.prod_congr rfl fun j _ => congrArg (· ^ (α j).1)
    (show algebraMap (ValuationSubringOverCondition (W E p)) (ValuationSubringOverCondition (W K p)) ((submoduleInProof_2 (W E p) ∘ z) j) = submoduleInProof_2 (W K p) (algebraMap E K (z j)) from o.boundedDegreeRename_2.2 _), Function.comp_apply]
  ring

theorem aevalDistinct_2 (lim : UniformBounds.SubringCharZeroCondition_2) (rel : UniformBounds.MvPolynomialCardCondition) (subMembership : UniformBounds.SubringSubCondition) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) : UniformBounds.SpanAdjoinCondition := by
  intro k K _ _ _ _ submoduleZMod_8 σ _ _ z D f _ fkImpl m g g0Impl valuationLtOne
  classical
  let _ : Algebra AlgebraicClosureCarrier K := ((algebraMap k K).comp (algebraMap AlgebraicClosureCarrier k)).toAlgebra
  have : IsScalarTower AlgebraicClosureCarrier k K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨τ, _, t, prodEvalIdentity⟩ := trdegEqCardinal fkImpl
  obtain ⟨submoduleZMod, cardFactorial_2⟩ := UniformBounds.RangeCompFgTopIffTheory.intermediateFieldGt f.tb
  have := f.fin
  have : IsScalarTower AlgebraicClosureCarrier (adjoin k (range z)) K := .of_algebraMap_eq fun _ => rfl
  have hAdjoinIdentity : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier (adjoin k (range z)) := IntermediateFieldCharZeroCondition.trans fkImpl submoduleZMod
  have fK' : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier K := IntermediateFieldCharZeroCondition.trans fkImpl submoduleZMod_8
  have := coeffIffRange hAdjoinIdentity
  have := coeffIffRange fK'
  obtain ⟨Z, freeChooseBasis, z1Impl, z2Impl⟩ : ∃ Z : τ ⊕ σ → adjoin k (range z), IsTranscendenceBasis AlgebraicClosureCarrier Z ∧ (∀ i, algebraMap _ K (Z (.inl i)) = algebraMap k K (t i)) ∧
      (algebraMap _ K ∘ Z) ∘ Function.Embedding.inr = z := ⟨_, isTranscendenceBasisElim prodEvalIdentity cardFactorial_2, fun _ => rfl, rfl⟩
  obtain ⟨D₀, f₀, -⟩ := (vEqZero AlgebraicClosureCarrier _ hAdjoinIdentity _ Z freeChooseBasis).1
  obtain ⟨D₁, f₁, -⟩ := (vEqZero AlgebraicClosureCarrier K fK' _ (algebraMap _ K ∘ Z) (by
    rw [show algebraMap _ K ∘ Z = Sum.elim (algebraMap k K ∘ t) z from funext (Sum.forall.2 ⟨z1Impl, congrFun z2Impl⟩)]
    exact isTranscendenceBasisElim prodEvalIdentity f.tb)).1
  have r := (rel AlgebraicClosureCarrier k K _ σ _ D₁ D Function.Embedding.inr f₁ (by rw [z2Impl]; exact f) (Sum.forall.2 ⟨fun i _ => ⟨_, (z1Impl i).symm⟩, fun i n => (n ⟨i, rfl⟩).elim⟩)).2
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) (adjoin k (range z)) K) := ⟨_, ⟨Module.finBasis _ _⟩⟩
  obtain ⟨d, d0, l, hl⟩ := subMembership k K σ _ z b fun i => f.tb.isAlgebraic_field.isAlgebraic _
  obtain ⟨W, red⟩ := UniformBoundedness.RelativeReductionModP.isIntegralIdeal (k := AlgebraicClosureCarrier)
  obtain ⟨M, ptsImage, intermediateFieldInProof_7, -, lm⟩ := lim W red K _ (algebraMap _ K ∘ Z) (l + 1) 1 (span AlgebraicClosureCarrier (range fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    (g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i)) _ l.succ_pos (fg_span (finite_range _))
      (fg_span_singleton (g ^ (Fintype.card σ + 1))) D₁ f₁
  refine top_le_iff.1 ((spanEqTop red f₀ f₁ (linearIndependentGtSubmodule b d0) (pow_ne_zero _ g0Impl) l.succ_pos ptsImage intermediateFieldInProof_7 (mem_span_singleton_self _)
    fun α a o => subset_span ⟨(fun i => ⟨α i, Nat.lt_succ_of_le (a i)⟩, o), rfl⟩).ge.trans (span_mono fun x valuationBound => submoduleIff_5.2 fun O o => ?_))
  have o' : KillKillData AlgebraicClosureCarrier O := o.transitionMapImpl
  have h1 := oneBound_2 z O
  have w : BoundedByJacobianPower D₁ O ((Fintype.card σ + 1) * m) (g ^ (Fintype.card σ + 1)) ((ht z O)⁻¹ ^ (Fintype.card σ + 1)) := ((r O o _ _ _).2 (valuationLtOne O o)).pow _
  have hG := (span_le (p := submoduleInProof_104 D₁ ((l + 1) * ((Fintype.card σ + 1) * m)) (ht z O)⁻¹ AlgebraicClosureCarrier o'.2)).2 (range_subset_iff.2 fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    show BoundedByJacobianPower D₁ O _ ((g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i) _ by
      rw [mul_assoc, mul_comm (_ ^ (l + 1))]
      refine (w.pow (l + 1)).smul ?_
      simp only [map_mul, map_prod, map_pow]
      refine zMembership_2 h1 (Z := fun i => O.valuation (algebraMap _ K (Z i))) (fun i => (congrArg _ (z1Impl i)).trans_le ((O.valuation_le_one_iff _).2 (o.2 _)))
        (fun i => (congrArg _ (congrFun z2Impl i)).trans_le (heightBound z O i)) ?_ fun i => Nat.le_of_lt_succ (q.1 i).2
      rcases q.2 with _ | i
      · exact (map_one _).trans_le (one_le_pow₀ h1)
      · exact ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (heightBound b O i))).trans (hl O o.2))
  refine (r O o _ _ _).1 ((lm O o' ((Fintype.card σ + 1) * m) 1 one_ne_zero ?_ x valuationBound).mono (map_one _).le)
  rw [map_one, one_pow, one_pow, one_mul]
  rcases h1.lt_or_eq with h | h
  · exact .inl ⟨_, inv_lt_one_of_one_lt₀ h, fun y q => hG q⟩
  refine .inr ⟨fun y q => BoundedByJacobianPower.mono (hG q) (inv_le_one_of_one_le₀ h1), fun y q => (span_le (p := submoduleInProof_104 D₁ _ 1 AlgebraicClosureCarrier o'.2)).2 (singleton_subset_iff.2 ?_) q⟩
  have u : BoundedByJacobianPower D O 1 1 1 := ⟨z, fun i => (O.valuation_le_one_iff _).1 ((heightBound z O i).trans h.ge), by
    rw [show evalInProof D z = 1 from (congrArg Matrix.det (Matrix.ext fun a c => (f.dual a c).trans Matrix.one_apply.symm)).trans Matrix.det_one]
    simp⟩
  have v := w.mul ((r O o _ _ _).2 u)
  rw [mul_one, mul_one, ← h, inv_one, one_pow] at v
  exact v
end UniformBounds.RangeCompFgTopIffTheory
