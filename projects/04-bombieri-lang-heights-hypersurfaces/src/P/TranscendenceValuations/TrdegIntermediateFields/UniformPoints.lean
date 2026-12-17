import P.TranscendenceValuations.TrdegIntermediateFields.AddLeCard
import P.TranscendenceValuations.ResidueMaps.AevalDistinct
import P.TranscendenceValuations.TrdegIntermediateFields.TransitionMap
import P.TranscendenceValuations.TrdegIntermediateFields.UniformBounds
set_option autoImplicit false

namespace UniformPoints.IsTranscendenceBasisMulLeMulTheory.C
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set Filter UniformBounds UniformBounds.RangeCompFgTopIffTheory
open UniformBounds.CoeffSuccCCurryUncurryTheory (coeffIffRange)
open DynamicalSetting (AlgebraicClosureCarrier)

theorem spanEqTop_4 (lim : UniformBounds.SubringCharZeroCondition_2) (rel : UniformBounds.MvPolynomialCardCondition) (subMembership : UniformBounds.SubringSubCondition) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) {k K σ : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (f : subringInProof_4 z D) [Algebra AlgebraicClosureCarrier k]
    (fkImpl : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k) {μ : ValuationSubring K → ℕ} {m : ℕ} {g : K} (g0Impl : g ≠ 0)
    (valuationLtOne : subalgebraInProof_8 D μ m (fun O => (ht z O)⁻¹ ^ (Fintype.card σ + 1)) (g ^ (Fintype.card σ + 1))) :
    span (adjoin k (range z)) {x | subalgebraInProof_8 D μ (m + 1) (fun _ => 1) x} = ⊤ := by
  have submoduleZMod_8 := f.fg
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
    fun α a o => subset_span ⟨(fun i => ⟨α i, Nat.lt_succ_of_le (a i)⟩, o), rfl⟩).ge.trans (span_mono fun x valuationBound => fun O o π u => ?_))
  have o' : KillKillData AlgebraicClosureCarrier O := o.transitionMapImpl
  have h1 := oneBound_2 z O
  have p0 : ∀ e : ℕ, 0 < O.valuation π ^ e := fun e => pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 u.1)) e
  have le : m - m ⌈/⌉ μ O ≤ m + 1 - (m + 1) ⌈/⌉ μ O := by
    have := UniformBounds.SubsetAdjoinRangeSubsetIffTheory.addBound_338 m 1 (μ O)
    have := UniformBounds.SubsetAdjoinRangeSubsetIffTheory.mBound_2 1 (μ O)
    omega
  generalize m + 1 - (m + 1) ⌈/⌉ μ O = e at le ⊢
  have w := ((r O o _ _ _).2 (valuationLtOne O o π u)).smul (g' := (π ^ (m - m ⌈/⌉ μ O))⁻¹)
    (γ' := O.valuation (π ^ e)⁻¹ * (ht z O)⁻¹ ^ (Fintype.card σ + 1)) (mul_le_mul' (by
      rw [map_inv₀, map_inv₀, map_pow, map_pow]
      exact inv_anti₀ (p0 e) (pow_le_pow_of_le_one zero_le u.2.1.le le)) le_rfl)
  rw [mul_comm (_ : K)⁻¹, mul_inv_cancel_right₀ (pow_ne_zero _ u.1)] at w
  have hValuePos_27 : (π ^ e)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ u.1)
  have hG := (span_le (p := submoduleInProof_104 D₁ ((l + 1) * m) (O.valuation (π ^ e)⁻¹ ^ (l + 1) * (ht z O)⁻¹) AlgebraicClosureCarrier o'.2)).2 (range_subset_iff.2 fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    show BoundedByJacobianPower D₁ O _ ((g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i) _ by
      rw [mul_assoc, mul_comm (_ ^ (l + 1))]
      refine (w.pow (l + 1)).smul ?_
      rw [mul_pow, mul_left_comm]
      generalize O.valuation (π ^ e)⁻¹ = B
      simp only [map_mul, map_prod, map_pow]
      refine mul_le_mul' le_rfl (zMembership_2 h1 (Z := fun i => O.valuation (algebraMap _ K (Z i))) (fun i => (congrArg _ (z1Impl i)).trans_le ((O.valuation_le_one_iff _).2 (o.2 _)))
        (fun i => (congrArg _ (congrFun z2Impl i)).trans_le (heightBound z O i)) ?_ fun i => Nat.le_of_lt_succ (q.1 i).2)
      rcases q.2 with _ | i
      · exact (map_one _).trans_le (one_le_pow₀ h1)
      · exact ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (heightBound b O i))).trans (hl O o.2))
  rw [mul_comm x]
  refine (r O o _ _ _).1 ((lm O o' m _ hValuePos_27 ?_ x valuationBound).smul (by rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ u.1), map_one]))
  rw [pow_one, one_mul]
  rcases h1.lt_or_eq with h | h
  · exact .inl ⟨_, mul_lt_of_lt_one_right (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 hValuePos_27)) _) (inv_lt_one_of_one_lt₀ h), fun y q => hG q⟩
  refine .inr ⟨fun y q => BoundedByJacobianPower.mono (hG q) (mul_le_of_le_one_right' (inv_le_one_of_one_le₀ h1)), fun y q =>
    (span_le (p := submoduleInProof_104 D₁ _ _ AlgebraicClosureCarrier o'.2)).2 (singleton_subset_iff.2 ?_) q⟩
  have u' : BoundedByJacobianPower D O 1 1 1 := ⟨z, fun i => (O.valuation_le_one_iff _).1 ((heightBound z O i).trans h.ge), by
    rw [show evalInProof D z = 1 from (congrArg Matrix.det (Matrix.ext fun a c => (f.dual a c).trans Matrix.one_apply.symm)).trans Matrix.det_one]
    simp⟩
  have v := w.mul ((r O o _ _ _).2 u')
  rw [mul_one, mul_one, ← h, inv_one, one_pow, mul_one] at v
  exact v

theorem uniformPoints_44 (lim : UniformBounds.SubringCharZeroCondition_2) (rel : UniformBounds.MvPolynomialCardCondition) (subMembership : UniformBounds.SubringSubCondition) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) (uniformBounds_4 : UniformBounds.SubmoduleSubalgebraCondition) : UniformPoints.C.CardSubmoduleCondition_4 := by
  rintro k K _ _ _ _ submoduleZMod_8 σ _ _ z D f _ μ l fkImpl _ ⟨analyticAtInProof, y, g, ty, n, hg⟩ m hm
  obtain ⟨r, -, ch⟩ := uniformPoints_9 k K submoduleZMod_8 σ z D f
  obtain ⟨D', f', -⟩ := (vEqZero k K submoduleZMod_8 σ y ty).1
  obtain ⟨c, c0, hc⟩ := ch k σ y D' f'
  have eq : ∀ a w x, subalgebraInProof_8 D' μ a w (x * c ^ a) ↔ subalgebraInProof_8 D μ a w x := fun a w x =>
    forall₂_congr fun O o => forall₂_congr fun π _ => by rw [mul_right_comm, hc O o]
  have sp := spanEqTop_4 lim rel subMembership vEqZero f' fkImpl (mul_ne_zero n (pow_ne_zero l c0))
    (subalgebraGtPow uniformBounds_4 f' ((eq _ _ _).2 (low fun a q => ((r μ l).1 _).1 (hg a q))) _)
  rw [mul_comm l] at sp
  refine UniformBounds.AdjoinMapTopUniqueTheory.largeImpl (UniformPoints.C.submoduleInProof_30 D μ) (((r μ 0).1 _).2 C.g0Impl) (rangeIdentity_19 uniformPoints_9 uniformBounds_4 f μ) y (c := Fintype.card σ + 1) analyticAtInProof n
    (mul_one g ▸ hg 1 (.inl rfl)) (fun i => mul_comm g _ ▸ hg _ (.inr ⟨i, rfl⟩)) (top_le_iff.1 fun x _ => ?_)
    (le_trans (by nlinarith [Nat.zero_le (Fintype.card σ * l), Nat.zero_le (l * l)]) hm)
  have q := pow_ne_zero ((Fintype.card σ + 1) * l + 1) c0
  rw [← mul_inv_cancel_right₀ q x]
  have le : span (adjoin k (range y)) {x | subalgebraInProof_8 D' μ ((Fintype.card σ + 1) * l + 1) (fun _ => 1) x} ≤
      (span (adjoin k (range y)) (UniformPoints.C.submoduleInProof_30 D μ ((Fintype.card σ + 1) * l + 1) : Set K)).comap
        (LinearMap.mulRight (adjoin k (range y)) (c ^ ((Fintype.card σ + 1) * l + 1))⁻¹) := span_le.2 fun a s =>
    Submodule.mem_comap.2 (subset_span (((r μ _).1 (a * _)).2 ((eq _ _ _).1 ((inv_mul_cancel_right₀ q a).symm ▸ s))))
  exact Submodule.mem_comap.1 (le (sp.ge (Submodule.mem_top (x := x * c ^ ((Fintype.card σ + 1) * l + 1)))))

end UniformPoints.IsTranscendenceBasisMulLeMulTheory.C
