import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.TrdegIntermediateFields.Shift
import P.TranscendenceValuations.TrdegIntermediateFields.Ext
import P.TranscendenceValuations.TrdegIntermediateFields.OneApplyLeOneValuationSubring
import P.TranscendenceValuations.TrdegIntermediateFields.FgTopIffTrdeg
set_option autoImplicit false

noncomputable section
namespace UniformPoints.RelCardinalTheory.C
open Set UniformBounds UniformPoints.C
theorem prodMemF {k F M σ τ ι ι' κ κ' : Type} [Field k] [Field F] [Field M] [Algebra k M] [Algebra F M] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {E : σ → Derivation k M M}
    {E' : τ → Derivation F M M} {Θ carrierInProof : M} {b : ι → M} {b' : ι' → M} {m : ℕ} {f : κ → M} (ε : κ' → κ) (h : ValuationMatrixCondition E' F carrierInProof b' m f) (a : ∀ O, KillKillData F O → ∀ x, BoundedByJacobianPower E' O m (x * carrierInProof ^ m) 1 → BoundedByJacobianPower E O m (x * Θ ^ m) 1)
    (c : ∀ O, KillKillData F O → (∀ i, b i ∈ O) → ∀ i, b' i ∈ O) : ValuationMatrixCondition E F Θ b m (f ∘ ε) := fun O d j l => ⟨fun π u => by
  have := (h O d (ε j) l).1 π u
  rw [mul_right_comm] at this ⊢
  exact a O d _ this, fun n => a O d _ ((h O d (ε j) l).2 (c O d n))⟩
theorem ringHomBound (flt : UniformPoints.C.CardConditionCardCondition) (hcnImpl : UniformPoints.C.AlgebraMapMatrixCondition) (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (rel : UniformBounds.MvPolynomialCardCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) : UniformPoints.C.IdealMvPolynomialCondition_3 := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E subringInProof_8 gen submoduleZMod _ μ l F _ _ _ _ algebraMapIdentity_5 _ p _ ⟨analyticAtInProof, v, g, tb, g0Impl, hg⟩ d B hp _ aevalLeMul
  have algebraMapIdentity_6 := NsmulOneIsEquivValuationValuationTheory.C.algebraMapIdentity_6 subringInProof_8 submoduleZMod
  have tr := NsmulOneIsEquivValuationValuationTheory.C.algebraicIndependentEqZero subringInProof_8 submoduleZMod
  have y0Impl := NsmulOneIsEquivValuationValuationTheory.C.y0Impl subringInProof_8 submoduleZMod
  have fieldRangeInProof_6 (w : M) (h : σ → K) : UniformBoundedness.ReductionModP.J.evalInProof E (Option.elim · w (algebraMap K M ∘ h)) = E none w * algebraMap K M (UniformBoundedness.ReductionModP.J.evalInProof D h) := by
    rw [UniformBoundedness.ReductionModP.J.evalInProof, NsmulOneIsEquivValuationValuationTheory.C.detEqSubmatrix_3 _ fun b => (algebraMapIdentity_6 none (h b)).trans (map_zero _), UniformBoundedness.ReductionModP.J.evalInProof, RingHom.map_det]
    exact congrArg (_ * Matrix.det ·) (Matrix.ext fun a b => algebraMapIdentity_6 (some a) (h b))
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨submoduleZMod_2, _, mvPolynomialEval_2⟩ := spanInProof_6 (F := F) DynamicalSetting.AlgebraicClosureCarrier algebraMapIdentity_5 submoduleZMod.fg (GT.PolynomialAevalOfTranscendentalTheory.essFiniteTypeIffIntermediateField le_top submoduleZMod.fg)
  have matrixInProof_60 (o : Option σ) : g * o.elim 1 v ∈ submoduleInProof_30 D μ l := hg _ (by cases o <;> simp)
  have kl (o : Option σ) : SubalgebraDerivationCondition D l (g * o.elim 1 v) := ((uniformPoints_9 k K subringInProof_8.fg σ z D subringInProof_8).1 μ l).2.2.1 p _ (matrixInProof_60 o)
  suffices s : ∃ (f : Fin (d + 1) → M) (m : ℕ), 0 < m ∧ m ≤ (d + 4) * B ∧ IsTranscendenceBasis F f ∧ ValuationMatrixCondition E F (y ^ 2)⁻¹ (fun o : Option σ => algebraMap K M (g * o.elim 1 v) * y ^ l) m f by
    obtain ⟨f, m, m0, le, coeffEqSign, h⟩ := s
    refine ⟨l, _, (fun o : Option σ => algebraMap K M (g * o.elim 1 v) * y ^ l) ∘ (Fintype.equivFin (Option σ)).symm, f, m, m0, le, fun i => Submodule.subset_span ⟨l, le_rfl, _, matrixInProof_60 _, rfl⟩, coeffEqSign,
      fun O o j q => ⟨(h O o j q).1, fun n => (h O o j q).2 fun i => ?_⟩⟩
    simpa using n (Fintype.equivFin (Option σ) i)
  by_cases ins : ∀ a, algebraMap F M a ∈ range (algebraMap K M)
  · obtain ⟨_, _, _⟩ := finrankBound_4 (k := k) ins
    obtain ⟨e, be⟩ := comapEqValuation (isAlgebraicAdjoin_8 (F := F) tb.isAlgebraic (IntermediateField.subset_adjoin F (range v))) (trdegEqD subringInProof_8.tb submoduleZMod.tb aevalLeMul)
    obtain ⟨v', e', isTranscendenceBasisInProof_33, q, h⟩ := ValueGroupValuationLeOneIffTheory.C.ext subringInProof_8.tb be
    have t1 : Algebra.trdeg F M = Cardinal.mk (Option (Fin d)) := aevalLeMul.trans (by simp)
    obtain ⟨J, D', E', J0Impl, f', g', a, a'⟩ := starIdentity subringInProof_8 submoduleZMod algebraMapIdentity_6 tr fieldRangeInProof_6 vEqZero rel isTranscendenceBasisInProof_33 e' (q ▸ be) h t1
    have LamAlgebraicNumbersCondition : algebraMap K M J ≠ 0 := (map_ne_zero _).2 J0Impl
    have c0 : g / J ^ l ≠ 0 := div_ne_zero g0Impl (pow_ne_zero _ J0Impl)
    have padicAlgCl_23 (o : Option (Fin d)) : SubalgebraDerivationCondition D' l (g / J ^ l * (o.map e).elim 1 v) := fun O o' π u => (a O o' _ _).1 (by
      rw [mul_right_comm, mul_right_comm (g / J ^ l), div_mul_cancel₀ _ (pow_ne_zero _ J0Impl)]
      exact kl _ O (algebraMapApplyFinrankBound o') π u)
    obtain ⟨singleMembership, mb'⟩ := (uniformPoints_9 F K f'.fg _ _ D' f').2.1 _ (fun o : Option (Fin d) => g / J ^ l * (o.map e).elim 1 v) l analyticAtInProof
    obtain ⟨m, le, m0, u, c, bu, c1, hc⟩ := hp F K f'.fg _ _ D' f' _ l mvPolynomialEval_2 False.elim (Fintype.card_fin d) (fun _ => lt_max_of_lt_left one_pos) singleMembership ⟨analyticAtInProof, v ∘ e, _, be, c0, by
      rintro _ (rfl | ⟨i, rfl⟩)
      exacts [mb' padicAlgCl_23 none, mb' padicAlgCl_23 (some i)]⟩
    refine ⟨_, m, m0, le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), (hbas bu.1 c1 ((mul_comm y _ ▸ transcendentalAlgebraMap tr J0Impl : Transcendental K (y * algebraMap K M J)).pow m0) t1).comp_equiv (finSuccEquiv d),
      prodMemF _ ((hcnImpl F K M _ _ D' _ E' f' (intermediateFieldEqTop_5 gen J0Impl) g' l analyticAtInProof).2 _ _ _ (fun o : Option (Fin d) => c * o.elim 1 u) m m0 (Function.ne_iff.2 ⟨none, mul_ne_zero c0 one_ne_zero⟩) padicAlgCl_23
        fun o => hc _ (by cases o <;> simp)) (fun O o x w => ?_) fun O _ n o => ?_⟩
    · have := (a' O o _ _).2 w
      rwa [mul_assoc, ← mul_pow, mul_pow y, mul_inv, inv_mul_cancel_right₀ (pow_ne_zero 2 LamAlgebraicNumbersCondition)] at this
    · refine mem_of_eq_of_mem ?_ (n (o.map e))
      simp only [map_mul, map_div₀, map_pow, mul_pow]
      field_simp
  obtain ⟨t, oneLtValuation⟩ := not_forall.1 ins
  have tt := injectivePolynomial gen tr oneLtValuation
  obtain ⟨e, be⟩ := comapEqValuation (Y := algebraMap K M ∘ v) (isAlgebraicAdjoin_8 (F := F) (isTranscendenceBasisElim_3 tb.1 tt submoduleZMod.tb.cardinalMk_eq_trdeg.ge).isAlgebraic
    (range_subset_iff.2 (Option.forall.2 ⟨IntermediateField.algebraMap_mem _ t, fun i => IntermediateField.subset_adjoin F _ (mem_range_self i)⟩))) aevalLeMul
  obtain ⟨D', f', -⟩ := (vEqZero F M submoduleZMod_2 _ _ be).1
  obtain ⟨c, c0, hc⟩ := (uniformPoints_9 k M submoduleZMod.fg _ _ E submoduleZMod).2.2 F _ _ D' f'
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero analyticAtInProof.ne'
  obtain ⟨W, ψ, castAddEqEval, hψ⟩ := relativeInequalityAtMembership subringInProof_8 gen submoduleZMod tr fieldRangeInProof_6 uniformBounds_2 tb tt g0Impl l fun o O d n π u => by
    have := (hcnImpl k K M σ z D y E subringInProof_8 gen submoduleZMod _ analyticAtInProof).1 _ (kl o) O d n π u
    simpa only [contDiffAtEqFderiv analyticAtInProof, Nat.add_sub_cancel] using this
  have EvalEvalCondition : algebraMap K M g ≠ 0 := (map_ne_zero _).2 g0Impl
  obtain ⟨m, m0, le, f, coeffEqSign, h⟩ := flt d B hp F M submoduleZMod_2 _ _ D' f' ((y ^ 2)⁻¹ * c) (fun o => algebraMap K M (g * (o.map e).elim 1 v) * y ^ (l + 1) * ψ) (W + 1) W.succ_pos mvPolynomialEval_2 (Fintype.card_fin _)
    (mul_ne_zero (inv_ne_zero (pow_ne_zero _ y0Impl)) c0) (fun o O d π u => by
      simp only [contDiffAtEqFderiv W.succ_pos, Nat.add_sub_cancel]
      rw [mul_pow, ← mul_assoc, mul_right_comm]
      exact (hc O d _ _ _).2 ((hψ O d).2 _ π u)) (by
      convert be using 1
      funext i
      simp only [Option.map, Option.elim, map_mul, map_one, Function.comp]
      field_simp)
  exact ⟨f, m, m0, le, coeffEqSign, prodMemF id h (fun O o x w => (hc O o _ _ _).1 (by rwa [mul_pow, ← mul_assoc] at w)) fun O o n i => mul_mem (n _) ((hψ O o).1 n)⟩
end UniformPoints.RelCardinalTheory.C
