import P.TranscendenceValuations.ValuationIntegrality.OverValuation
import P.TranscendenceValuations.ResidueMaps.AevalDistinct
set_option autoImplicit false

namespace UniformPoints.ProdLeOneLinearOrderedCommGroupTheory
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set Filter UniformBounds UniformBounds.RangeCompFgTopIffTheory
open UniformBoundedness.ReductionModP (filterInProof submoduleInProof_2 grpOver)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition evalEqPow indFinBasis)
open UniformBoundedness.RelativeReductionModP.IntermediateFieldSubgroupEquiv (submoduleEqResidue submoduleEqW)
open UniformBounds.CoeffSuccCCurryUncurryTheory (coeffIffRange finrankIdentity nz submoduleInProof_8)
open DynamicalSetting (AlgebraicClosureCarrier)

theorem prodLeCard_17 {Γ σ τ : Type} [LinearOrderedCommGroupWithZero Γ] [Fintype σ] [Fintype τ] {h ν : Γ} (h1 : 1 ≤ h) {Z : τ ⊕ σ → Γ} (a : ∀ i, Z (.inl i) ≤ 1) (b : ∀ i, Z (.inr i) ≤ h)
    {l s : ℕ} (n : ν ≤ h ^ l) {α : τ ⊕ σ → ℕ} (c : ∀ i, α i ≤ s) : (∏ i, Z i ^ α i) * ν * 1 ≤ h ^ (s * Fintype.card σ + l) := by
  have p : ∏ i, Z i ^ α i ≤ 1 * (h ^ s) ^ Fintype.card σ := by
    rw [Fintype.prod_sum_type]
    exact mul_le_mul' (Finset.prod_le_one' fun i _ => pow_le_one' (a i) _)
      (Finset.prod_le_pow_card _ _ _ fun i _ => (pow_le_pow_left' (b i) _).trans (pow_le_pow_right' h1 (c _)))
  refine (mul_le_mul' (mul_le_mul' p n) le_rfl).trans_eq ?_
  rw [one_mul, mul_one, ← pow_mul, ← pow_add]

theorem spanEqTop_3 {W : Wf AlgebraicClosureCarrier} (red : KillingFormToSubmoduleCondition W) {E K σ ι : Type} [Field E] [Field K] [Algebra AlgebraicClosureCarrier E] [Algebra AlgebraicClosureCarrier K] [subringPadicAlgCl AlgebraicClosureCarrier E] [subringPadicAlgCl AlgebraicClosureCarrier K] [Algebra E K]
    [IsScalarTower AlgebraicClosureCarrier E K] [Fintype σ] [DecidableEq σ] [Finite ι] {z : σ → E} {D₀ : σ → Derivation AlgebraicClosureCarrier E E} {D : σ → Derivation AlgebraicClosureCarrier K K} (f₀ : subringInProof_4 z D₀)
    (f : subringInProof_4 (algebraMap E K ∘ z) D) {μ : ι → K} (top : span E (range μ) = ⊤) {ω : K} (hSubringIdentityDistinct : ω ≠ 0) {s e : ℕ} (s0 : 0 < s) {G H M : Submodule AlgebraicClosureCarrier K} (ptsImage : M.FG)
    (valuationLtOne : UniformBoundedness.RelativeReductionModP.ValuationCondition W (algebraMap E K ∘ z) s G {1} (fun _ => H) M) (hH : 1 ∈ H)
    (hG : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → ∀ o : Option ι, ω ^ e * (∏ i, algebraMap E K (z i) ^ α i) * o.elim 1 μ ∈ G) : span E (M : Set K) = ⊤ := by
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
      (c := (submoduleInProof_2 (W K p) ω ^ e) ^ (j + 1) * submoduleInProof_2 (W K p) 1) (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ n1)) ((submoduleEqW (W := W K p)).trans_ne one_ne_zero)) _ fun α i => ?_))))
  · rw [range_comp, ← q1Impl.1, top]
    intro x _
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := W K p) x
    exact subset_span ⟨a, trivial, submoduleEqResidue a⟩
  have hb : ∀ α : σ → ℕ, (∀ i, α i ≤ s) → ∀ u : Option ι, u.elim 1 μ ∈ W K p →
      submoduleInProof_2 (W K p) ω ^ e * (∏ i, submoduleInProof_2 (W K p) (algebraMap E K (z i)) ^ α i) * submoduleInProof_2 (W K p) (u.elim 1 μ) ∈ grpOver (W AlgebraicClosureCarrier p) (W K p) G := fun α l u q => by
    rw [← smulApplyMulSmulCommEq m1 q prodEqMul]
    exact submoduleInProof_8 (hG α l u)
  have x := q5 C c (j + 1) 1 (Finset.mem_singleton_self _) hj _ (Submodule.mul_mem_mul (oneLtLog (grpOver (W AlgebraicClosureCarrier p) (W K p) G) (submoduleInProof_2 (W K p) ω ^ e) (submoduleInProof_2 (W K p) (μ i))
    (fun i => submoduleInProof_2 (W K p) (algebraMap E K (z i))) s (fun α l => by rw [← submoduleEqW (W := W K p)]; exact hb α l none (one_mem _)) (fun α l => hb α l (some i) (maxLeMaxRightMap i)) j (fun i => α i)
    fun i => Nat.le_of_lt_succ ((α i).2.trans_eq hj)) (submoduleInProof_8 (W := W AlgebraicClosureCarrier p) (W' := W K p) hH))
  refine subset_span (image_mono subset_span (mem_of_eq_of_mem (congrArg C ?_) x))
  rw [Finset.prod_congr rfl fun j _ => congrArg (· ^ (α j).1)
    (show algebraMap (UniformBoundedness.ReductionModP.ValuationSubringOverCondition (W E p)) (UniformBoundedness.ReductionModP.ValuationSubringOverCondition (W K p)) ((submoduleInProof_2 (W E p) ∘ z) j) = submoduleInProof_2 (W K p) (algebraMap E K (z j)) from o.boundedDegreeRename_2.2 _), Function.comp_apply]
  ring

theorem uniformPoints_48 (lim : UniformBounds.SubringCharZeroCondition_2) (rel : UniformBounds.MvPolynomialCardCondition) (subMembership : UniformBounds.SubringSubCondition) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) : UniformPoints.CardTrdegCondition := by
  intro k K _ _ _ _ submoduleZMod_8 σ _ _ z D f _ fkImpl c c0 ne m m0
  obtain ⟨g, valuationLtOne, g0Impl⟩ := (Submodule.ne_bot_iff _).1 ne
  replace valuationLtOne := submoduleIff_5.1 valuationLtOne
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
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
  obtain ⟨s, hs⟩ : ∃ s, s = c * (l + 1) := ⟨_, rfl⟩
  have leCiSupBddAboveRangeLe : l < s := hs ▸ Nat.le_mul_of_pos_left _ c0
  obtain ⟨M, ptsImage, intermediateFieldInProof_7, -, lm⟩ := lim W red K _ (algebraMap _ K ∘ Z) s 1 (span AlgebraicClosureCarrier (range fun q : (τ ⊕ σ → Fin (s + 1)) × Option (Fin n) =>
    g ^ (a * (l + 1)) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i)) _ (Nat.zero_lt_of_lt leCiSupBddAboveRangeLe) (fg_span (finite_range _))
      (fg_span_singleton 1) D₁ f₁
  have top := spanEqTop_3 red f₀ f₁ (linearIndependentGtSubmodule b d0) g0Impl (Nat.zero_lt_of_lt leCiSupBddAboveRangeLe) ptsImage intermediateFieldInProof_7 (mem_span_singleton_self _)
    fun α a o => subset_span ⟨(fun i => ⟨α i, Nat.lt_succ_of_le (a i)⟩, o), rfl⟩
  obtain ⟨x, valuationBound, x0⟩ : ∃ x ∈ M, x ≠ 0 := by
    by_contra h
    exact bot_ne_top ((span_eq_bot.2 fun x valuationBound => by_contra fun n => h ⟨x, valuationBound, n⟩).symm.trans top)
  refine ⟨x, x0, fun O o => ?_⟩
  have o' : KillKillData AlgebraicClosureCarrier O := o.transitionMapImpl
  have h1 := oneBound_2 z O
  have w : BoundedByJacobianPower D₁ O (s * a) (g ^ (a * (l + 1))) 1 := by
    have := ((r O o _ _ _).2 (valuationLtOne O o)).pow (a * (l + 1))
    rwa [one_pow, show a * (l + 1) * c = s * a by rw [hs]; ring] at this
  have hG := (span_le (p := submoduleInProof_104 D₁ (s * a) (ht z O ^ (s * Fintype.card σ + l)) AlgebraicClosureCarrier o'.2)).2 (range_subset_iff.2 fun q : (τ ⊕ σ → Fin (s + 1)) × Option (Fin n) =>
    show BoundedByJacobianPower D₁ O _ (g ^ (a * (l + 1)) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i) _ by
      rw [mul_assoc, mul_comm (_ ^ (a * (l + 1)))]
      refine w.smul ?_
      simp only [map_mul, map_prod, map_pow]
      refine prodLeCard_17 h1 (Z := fun i => O.valuation (algebraMap _ K (Z i))) (fun i => (congrArg _ (z1Impl i)).trans_le ((O.valuation_le_one_iff _).2 (o.2 _)))
        (fun i => (congrArg _ (congrFun z2Impl i)).trans_le (heightBound z O i)) ?_ fun i => Nat.le_of_lt_succ (q.1 i).2
      rcases q.2 with _ | i
      · exact (map_one _).trans_le (one_le_pow₀ h1)
      · exact ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (heightBound b O i))).trans (hl O o.2))
  obtain ⟨β, -, hValuePos_27, hβ⟩ := valuationDistinct z O
  refine (r O o _ _ _).1 ((lm O o' a (β ^ (Fintype.card σ + 1)) (pow_ne_zero _ hValuePos_27) ?_ x valuationBound).mono (by rw [map_pow, hβ]))
  rw [map_pow, hβ, ← pow_mul, pow_one, one_mul]
  have lt : s * Fintype.card σ + l < (Fintype.card σ + 1) * s := by rw [add_mul, mul_comm s, one_mul]; exact Nat.add_lt_add_left leCiSupBddAboveRangeLe _
  rcases h1.lt_or_eq with h | h
  · exact .inl ⟨_, pow_lt_pow_right₀ h lt, fun y q => hG q⟩
  refine .inr ⟨fun y q => BoundedByJacobianPower.mono (hG q) (pow_le_pow_right' h1 lt.le), fun y q => BoundedByJacobianPower.mono ((span_le (p := submoduleInProof_104 D₁ _ 1 AlgebraicClosureCarrier o'.2)).2 (singleton_subset_iff.2 ?_) q) (one_le_pow₀ h1)⟩
  have u : BoundedByJacobianPower D O 1 1 1 := ⟨z, fun i => (O.valuation_le_one_iff _).1 ((heightBound z O i).trans h.ge), by
    rw [show evalInProof D z = 1 from (congrArg Matrix.det (Matrix.ext fun a c => (f.dual a c).trans Matrix.one_apply.symm)).trans Matrix.det_one]
    simp⟩
  have v := ((r O o _ _ _).2 u).pow (a + 1)
  rw [mul_one, one_pow, one_pow] at v
  exact v
end UniformPoints.ProdLeOneLinearOrderedCommGroupTheory
