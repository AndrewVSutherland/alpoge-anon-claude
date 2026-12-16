import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.MulVecMulVecL
import P.SpecialClosureComplexity.Eigenspaces.PowMulPowEqOneDenseRange

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.SplitTorusWeights
open Matrix PureShimura.L PureShimura.ChevalleyGroups PureShimura.LT.A PadicFrobenius Complex Filter Topology
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {D : Dt} {l : ℕ} {𝔱 : CoeffConstantZeroCondition D.n} {H : SingleSubmoduleSpanCoprimeData D.n l} {P : FlipCondition D.n ℂ} {σ τ : valuationSubringArithmeticAction} {i j k o o' : Fin D.n} {x : MatrixMvPolynomialCondition D.n ℂ}

variable (P σ i j) in
abbrev subalgebraInProof_9 : Prop := (P⁻¹ * P.map σ) i j ≠ 0
variable (P x) in
def IsAlgebraicCondition_2 : Prop := ∀ σ : valuationSubringArithmeticAction, S σ (P *ᵥ x) = P *ᵥ x
theorem evalIdentityIdentity_41 : S σ (evalIdentity j) = evalIdentity j := funext fun i => show σ (evalIdentity j i) = _ by by_cases e : i = j <;> simp [e]
theorem hIdentity_14 (s : Std H) {ν h h'} (a : LstSubgroupCondition H ν h) (b : LstSubgroupCondition H ν h') : h = h' :=
  sub_eq_zero.1 (xEqZero_39 s (sub_mem a.1 b.1) fun i _ _ => by rw [map_sub, a.2, b.2, sub_self])
theorem coeffGtIdentity_15 (c : x ∈ MatrixConditionCondition H) : coeffGt H i (S σ x) = σ (coeffGt H i x) := smul_left_injective ℂ (evalIdentityNeZero_3 (i := i)) (by
  simp only [← evalIdentityEqCoeffGt (mapZeroMatrixIffMem σ c)]
  rw [← evalIdentityIdentity_41 (σ := σ), ← mulVecDotProductEq_2, evalIdentityEqCoeffGt c, mapMulMulVecEq])
theorem hIdentity_11 (s : Std H) {ν h} (a : LstSubgroupCondition H ν h) : S σ h = h := hIdentity_14 s ⟨mapZeroMatrixIffMem σ a.1, fun i => by rw [coeffGtIdentity_15 a.1, a.2, map_intCast]⟩ a
namespace AlgebraicNumbersMatrixIntermediate
variable (d : AlgebraicNumbersMatrixIntermediate D 𝔱 H P)
include d
theorem mapDomainEqDegree (σ x) : S σ (P *ᵥ x) = P *ᵥ (P⁻¹ * P.map σ) *ᵥ S σ x := by rw [← mulVec_mulVec, d.zMod_7, mulVecDotProductEq_5]
theorem evalIdentityNeZero_4 : P *ᵥ evalIdentity j ≠ 0 := fun z => evalIdentityNeZero_3 (by rw [← d.mvPolynomialInProof_3 (evalIdentity _), z, mulVec_zero])
theorem inj : Function.Injective P.mulVec := mulVec_injective_of_isUnit d.un
theorem subalgebraInProof_32 {c : ℂ} (e : S σ (P *ᵥ evalIdentity j) = c • P *ᵥ evalIdentity i) : subalgebraInProof_9 P σ i j := fun z => valueNeZero_22 (σ := σ) d.evalIdentityNeZero_4 (by
  have := congrFun (d.inj ((d.mapDomainEqDegree σ _).symm.trans (e.trans (mulVec_smul _ _ _).symm))) i
  rw [evalIdentityIdentity_41, mulVec_single_one, col_apply, z] at this
  rw [e, show c = 0 by simpa using this.symm, zero_smul])
theorem evalIdentityIdentity_25 (r : subalgebraInProof_9 P σ i j) (f : H.wt j ≠ 0) : S σ (P *ᵥ evalIdentity j) = (P⁻¹ * P.map σ) i j • P *ᵥ evalIdentity i := by
  rw [d.mapDomainEqDegree, evalIdentityIdentity_41, (d.sj σ).scalarColumnImage r ((d.sj σ).valueNeZero_45 r f), mulVec_smul]
theorem existsSubalgebra (σ j) : ∃ i, subalgebraInProof_9 P σ i j := by
  by_contra! f
  exact valueNeZero_22 (σ := σ) (d.evalIdentityNeZero_4 (j := j)) (by rw [d.mapDomainEqDegree, evalIdentityIdentity_41, show _ *ᵥ evalIdentity j = 0 from funext fun i => by simpa using f i, mulVec_zero])
theorem iEqK_2 (r : subalgebraInProof_9 P σ i j) (r' : subalgebraInProof_9 P σ k j) (f : H.wt j ≠ 0) : i = k := H.one _ _ ((d.sj σ).xIdentityCountableEq r r' rfl) ((d.sj σ).valueNeZero_45 r f)
theorem subalgebraInProof_79 (r : subalgebraInProof_9 P σ i j) (r' : subalgebraInProof_9 P τ j k) (f : H.wt k ≠ 0) : subalgebraInProof_9 P (τ.trans σ) i k := d.subalgebraInProof_32 (by
  rw [← symmApplyApplyApplySymmApplyEq, d.evalIdentityIdentity_25 r' f, mapMulMulVecEq, d.evalIdentityIdentity_25 r ((d.sj τ).valueNeZero_45 r' f), smul_smul])
theorem subalgebraInProof_67 (r : subalgebraInProof_9 P σ i j) (f : H.wt j ≠ 0) : subalgebraInProof_9 P σ.symm j i := d.subalgebraInProof_32 (c := (σ.symm ((P⁻¹ * P.map σ) i j))⁻¹) (by
  rw [← xIdentity_12 σ (P *ᵥ evalIdentity j), d.evalIdentityIdentity_25 r f, mapMulMulVecEq, inv_smul_smul₀ ((map_ne_zero _).2 r)])
theorem subalgebraInProof_86 (e : P.map σ = P) : subalgebraInProof_9 P σ j j := by simp [subalgebraInProof_9, e, d.natDegreeEqQ]
theorem comapIdentity_6 (a : MatrixMvPolynomialCondition D.n ℚ) : IsAlgebraicCondition_2 P (P⁻¹ *ᵥ comapIdentity (isAdicCompleteIdeal a)) := fun σ => by rw [d.zMod_7, ← LT.comapIdentityIdentity_6]; exact LT.mapRatCastApplySymmApplyEq σ a
theorem coeffGtIdentity_6 (a : IsAlgebraicCondition_2 P x) (c : x ∈ MatrixConditionCondition H) (r : subalgebraInProof_9 P σ i j) : σ (coeffGt H j x) = coeffGt H i x := by
  rw [← coeffGtIdentity_15 c, (d.sj σ).existsNeZeroInjective (mapZeroMatrixIffMem σ c) r, d.inj ((d.mapDomainEqDegree σ x).symm.trans (a σ))]
theorem evalIdentityIdentity_44 (a : IsAlgebraicCondition_2 P x) (r : subalgebraInProof_9 P σ i j) (f : H.wt j ≠ 0) : S σ (P *ᵥ (x j • evalIdentity j)) = P *ᵥ (x i • evalIdentity i) := by
  obtain ⟨V, w⟩ := (d.sj σ).sigmaInProof
  rw [mulVec_smul, mapMulMulVecEq, d.evalIdentityIdentity_25 r f, smul_smul, mulVec_smul, ← congrFun (d.inj ((d.mapDomainEqDegree σ x).symm.trans (a σ))) i, mul_comm]
  exact congrArg (· • _) (Finset.sum_eq_single (f := fun b => (P⁻¹ * P.map σ) i b * σ (x b)) j (fun b _ u => mul_eq_zero_of_left (not_not.1 fun z => u
    (H.one _ _ ((w _ _ r).trans (w _ _ z).symm) f).symm) _) fun u => (u (Finset.mem_univ _)).elim).symm
theorem starEqCoeffGt {y} (m : y ∈ submoduleInProof_2 𝔱) : star (coeffGt H j (P⁻¹ *ᵥ comapIdentity y)) = -coeffGt H j (P⁻¹ *ᵥ comapIdentity y) :=
  (LT.equivPerm_3 D.mem (injectiveComapIdentity ((comapIdentityIdentity_3 _ _).trans ((M.integralBoundEqZero_2 d.factorialBound _ (M.comapIdentityMemIntegralBound d.factorialBound.1.2.2) _ (M.comapIdentityMemIntegralBound m)).trans
    (funext fun _ => ofReal_zero.symm))))).1 d.evalIdentityNeZero_4 (by
      conv_lhs => rw [← d.zMod_7 (comapIdentity y)]
      rw [← fderivIdentityEvalEq, ← d.valGt, evalIdentityEqCoeffGt (d.caImpl (M.comapIdentityMemIntegralBound m)), mulVec_smul])
theorem subalgebraInProof_213 (f : H.wt j ≠ 0) (e : H.wt j + H.wt k = 0) : subalgebraInProof_9 P cjImpl k j := by
  obtain ⟨i, r⟩ := d.existsSubalgebra cjImpl j
  obtain ⟨y, m, -, u⟩ := idealMemAdjoin d.σ
  have := M.integralBoundLeLinearMap (W := LinearMap.eqLocus (coeffGt H k ∘ₗ P⁻¹.mulVecLin) (coeffGt H i ∘ₗ P⁻¹.mulVecLin)) (fun t b => by
    have c := d.caImpl (M.comapIdentityMemIntegralBound (submoduleMembership b))
    rw [LT.comapIdentityIdentity_6]
    exact (scaleRootsPolynomial d.σ c e).trans ((d.starEqCoeffGt (submoduleMembership b)).symm.trans (d.coeffGtIdentity_6 (d.comapIdentity_6 t) c r))) ((d.aevalIff_3 y).2 m)
  rwa [H.one _ _ (u k i (by simpa only [LinearMap.mem_eqLocus, LinearMap.comp_apply, mulVecLin_apply, d.mvPolynomialInProof_3] using this)) (Decompositions.valueNeZero_30 e f)]
theorem coeffGtNeZero : ∃ a ∈ 𝔱, ∀ o, H.wt o ≠ 0 → coeffGt H o (P⁻¹ *ᵥ comapIdentity (isAdicCompleteIdeal a)) ≠ 0 := by
  obtain ⟨y, m, u, -⟩ := idealMemAdjoin d.σ
  obtain ⟨a, b⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun o : {o // H.wt o ≠ 0} =>
    LinearMap.ker (((coeffGt H o.1 ∘ₗ P⁻¹.mulVecLin).restrictScalars ℚ) ∘ₗ LT.linearMapCompLeft _ ∘ₗ 𝔱.subtype)) fun o z => u o.1 o.2 (by
      have := M.integralBoundLeLinearMap (W := LinearMap.ker (coeffGt H o.1 ∘ₗ P⁻¹.mulVecLin)) (fun t b => LinearMap.mem_ker.2 (LinearMap.congr_fun (LinearMap.ker_eq_top.1 z) ⟨t, b⟩ :)) ((d.aevalIff_3 y).2 m)
      simpa only [LinearMap.mem_ker, LinearMap.comp_apply, mulVecLin_apply, d.mvPolynomialInProof_3] using this)
  exact ⟨a, a.2, fun o f z => b ⟨o, f⟩ (LinearMap.mem_ker.2 (show coeffGt H o (P⁻¹ *ᵥ LT.linearMapCompLeft _ a.1) = 0 by rwa [LT.comapIdentityIdentity_6]))⟩
variable {s : Finset (Fin D.n)} {op m ν h}
theorem fixedFieldMemIcc (selImpl : ∀ o, H.wt o ≠ 0 → ∃ W, IsComplToBilinCondition D.L W ∧ P *ᵥ evalIdentity o ∈ W ∧ ∀ σ, (∃ o', ∃ c : ℂ, (o' = o ∨ H.wt o + H.wt o' = 0) ∧
      S σ (P *ᵥ evalIdentity o) = c • P *ᵥ evalIdentity o') ∨ ∀ z ∈ W, B D.L (S σ (P *ᵥ evalIdentity o)) z = 0) (r : StdProjectionData H ∅ op m ν h) (f : H.wt k ≠ 0) :
    ∃ s, StdProjectionData H s op m ν h ∧ k ∈ s ∧ ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, subalgebraInProof_9 P σ a k := by
  classical
  obtain ⟨ρ, r1, r2⟩ : ∃ ρ, Decompositions.subringPadicAlgCl H ⊤ ρ ∧ 0 < H.wt k ⬝ᵥ ρ := (Decompositions.baseElim d.σ k f (AddSubgroup.mem_top _)).lt_or_gt.elim
    (fun a => ⟨_, (Decompositions.baseElim d.σ).existsCharZeroIsAlgClosed, by rwa [dotProduct_neg, neg_pos]⟩) fun a => ⟨_, Decompositions.baseElim d.σ, a⟩
  have cl : ∀ a b, (∃ σ, subalgebraInProof_9 P σ a k) → b = a ∨ b = op a → ∃ σ, subalgebraInProof_9 P σ b k := fun a b ⟨σ, u⟩ e => e.elim (fun e => ⟨σ, e ▸ u⟩) fun e =>
    have g := (d.sj σ).valueNeZero_45 u f
    ⟨_, d.subalgebraInProof_79 (d.subalgebraInProof_213 g (e ▸ (r.arithmeticActionIdentity_3 a g).topInProof)) u f⟩
  have pm : ∀ a b, H.wt a ≠ 0 → b = a ∨ b = op a → H.wt b = H.wt a ∨ H.wt b = -H.wt a := fun a b g e =>
    e.imp (congrArg _) fun e : b = op a => e ▸ (r.arithmeticActionIdentity_3 a g).existsCharZeroIsAlgClosed
  refine ⟨Finset.univ.filter fun o => (∃ σ, subalgebraInProof_9 P σ o k) ∧ 0 < H.wt o ⬝ᵥ ρ, ⟨r.σ, r.arithmeticActionIdentity_3, r.co, fun o u => Decompositions.valueNeZero_39 (Finset.mem_filter.1 u).2.2.ne',
    fun o u o' u' ne a b v singleIdentity eb' => ?_⟩, by simpa [r2] using ⟨_, d.subalgebraInProof_86 (σ := .refl ℂ) rfl⟩, fun a =>
      ⟨fun ⟨o, u, e⟩ => cl o a (Finset.mem_filter.1 u).2.1 e, fun ⟨σ, u⟩ => ?_⟩⟩
  · obtain ⟨-, u, p⟩ := Finset.mem_filter.1 u
    obtain ⟨-, u', p'⟩ := Finset.mem_filter.1 u'
    obtain ⟨σ, arithmeticActionDistBound⟩ := cl o a u singleIdentity
    obtain ⟨τ, ub⟩ := cl o' b u' eb'
    have g := (d.sj τ).valueNeZero_45 ub f
    have t := d.subalgebraInProof_79 arithmeticActionDistBound (d.subalgebraInProof_67 ub f) g
    obtain ⟨W, w1Impl, w2Impl, submoduleExpSym⟩ := selImpl b g
    rcases submoduleExpSym (τ.symm.trans σ) with ⟨c, z, e, w⟩ | w
    · obtain rfl := d.iEqK_2 t (d.subalgebraInProof_32 w) g
      have e' : H.wt a = H.wt b ∨ H.wt a = -H.wt b := e.imp (congrArg _) eq_neg_of_add_eq_zero_right
      refine (ne (H.one _ _ (Or.resolve_right (b := H.wt o = -H.wt o') ?_ fun q => ?_) (Decompositions.valueNeZero_39 p.ne'))).elim
      · rcases pm _ _ (Decompositions.valueNeZero_39 p.ne') singleIdentity with e1 | e1 <;> rcases pm _ _ (Decompositions.valueNeZero_39 p'.ne') eb' with e2 | e2 <;>
          simpa [e1, e2, neg_eq_iff_eq_neg, or_comm] using e'
      · rw [q, neg_dotProduct] at p; omega
    · have := w _ (evalEqCoeff_2 (P *ᵥ evalIdentity b) (P *ᵥ v) ▸ neg_mem (w1Impl _ _ w2Impl))
      rw [d.evalIdentityIdentity_25 t g, map_smul, LinearMap.smul_apply, ← d.valGt, ← d.valGt] at this
      exact d.inj (((smul_eq_zero.1 this).resolve_left t).trans (mulVec_zero _).symm)
  · have g := (d.sj σ).valueNeZero_45 u f
    have c := r.arithmeticActionIdentity_3 a g
    rcases (r1 a g (AddSubgroup.mem_top _)).lt_or_gt with e | e
    · exact ⟨op a, Finset.mem_filter.2 ⟨Finset.mem_univ _, cl a _ ⟨σ, u⟩ (.inr rfl), by rwa [c.existsCharZeroIsAlgClosed, neg_dotProduct, neg_pos]⟩,
        .inr (H.one _ _ (by rw [(r.arithmeticActionIdentity_3 _ c.valueNeZero_32).existsCharZeroIsAlgClosed, c.existsCharZeroIsAlgClosed, neg_neg]) g)⟩
    · exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨σ, u⟩, e⟩, .inl rfl⟩
variable (r : StdProjectionData H s op m ν h)
include r
theorem sumIdentity_78 {x₀ y : MatrixMvPolynomialCondition D.n ℂ} (a₀ : IsAlgebraicCondition_2 P x₀) (c : x₀ ∈ MatrixConditionCondition H) (a : IsAlgebraicCondition_2 P y) (u : o ∈ s) (u' : o' ∈ s) (e : subalgebraInProof_9 P σ o' o ∨ subalgebraInProof_9 P σ (op o') o) :
    S σ (P *ᵥ (coeffGt H o x₀ • h o)) = P *ᵥ (coeffGt H o' x₀ • h o') ∧
    S σ (P *ᵥ (y o • evalIdentity o + y (op o) • evalIdentity (op o))) = P *ᵥ (y o' • evalIdentity o' + y (op o') • evalIdentity (op o')) ∧
    σ (coeffGt H o x₀) ^ 2 = coeffGt H o' x₀ ^ 2 ∧ σ (m o / 2 * y o * y (op o)) = m o' / 2 * y o' * y (op o') := by
  have c0 := r.arithmeticActionIdentity_3 o (r.rtImpl o u)
  have k : ∀ {a b μ ν' h'}, EvalDistinctExpSymCondition H a b μ ν' → LstSubgroupCondition H ν' h' → subalgebraInProof_9 P σ a o → S σ (P *ᵥ (coeffGt H o x₀ • h o)) = P *ᵥ (coeffGt H a x₀ • h') ∧
      S σ (P *ᵥ (y o • evalIdentity o + y (op o) • evalIdentity (op o))) = P *ᵥ (y a • evalIdentity a + y b • evalIdentity b) ∧
      σ (coeffGt H o x₀) ^ 2 = coeffGt H a x₀ ^ 2 ∧ σ (m o / 2 * y o * y (op o)) = μ / 2 * y a * y b := fun {a' b μ ν' h'} c1 co e => by
    have k1Impl : S σ (P *ᵥ h o) = P *ᵥ h' := by rw [d.mapDomainEqDegree, hIdentity_11 d.σ (r.co o), (d.sj σ).ringHomBound_2 e c1 c0 co (r.co o)]
    have k2Impl := d.evalIdentityIdentity_44 a e c0.differentiableAtGtIntegral
    have k3 := d.evalIdentityIdentity_44 a ((d.sj σ).topInProof e c1.differentiableAtGtIntegral c1.topInProof c0.topInProof) c0.valueNeZero_32
    have k4 := mulVecDotProductEq_2 (L := D.L) σ (P *ᵥ (y o • evalIdentity o)) (P *ᵥ (y (op o) • evalIdentity (op o)))
    simp only [k2Impl, k3, ← d.valGt _ _, map_smul (B H.L), map_smul (B H.L _), LinearMap.smul_apply, r.efImpl u, evalIdentityIdentity_24 d.σ c1 co, smul_smul] at k4
    rw [mulVec_smul, mapMulMulVecEq, k1Impl, ← mulVec_smul] at k4
    have k5 := congrArg (coeffGt H a') (d.inj k4)
    rw [map_smul, map_smul, co.2, c1.two] at k5
    refine ⟨by rw [mulVec_smul, mapMulMulVecEq, k1Impl, d.coeffGtIdentity_6 a₀ c e, mulVec_smul], by rw [mulVec_add, map_add, k2Impl, k3, mulVec_add],
      by rw [d.coeffGtIdentity_6 a₀ c e], ?_⟩
    convert smul_left_injective ℂ (by norm_num) k5 using 1
    exacts [congrArg _ (by ring), by ring]
  have c1 := r.arithmeticActionIdentity_3 o' (r.rtImpl o' u')
  refine e.elim (k c1 (r.co o')) fun e => ?_
  have := k c1.symm (h' := -h o') ⟨neg_mem (r.co o').1, fun i => by rw [map_neg, (r.co o').2, dotProduct_neg, Int.cast_neg]⟩ e
  rwa [scaleRootsPolynomial d.σ c c1.topInProof, neg_smul_neg, neg_sq, add_comm (y (op o') • _), mul_right_comm _ (y (op o'))] at this
theorem isOpenMemTarget {a₀} {y : MatrixMvPolynomialCondition D.n ℂ} (m₀ : a₀ ∈ 𝔱) (n₀ : ∀ o ∈ s, coeffGt H o (P⁻¹ *ᵥ comapIdentity (isAdicCompleteIdeal a₀)) ≠ 0) (a : IsAlgebraicCondition_2 P y) : ∀ᶠ ε : ℝ in 𝓝 0,
    ∃ y₁ ∈ D.X, ∃ z : Fin D.n → ℂ, (∀ o ∈ s, z o ^ 2 = coeffGt H o (P⁻¹ *ᵥ comapIdentity (isAdicCompleteIdeal a₀)) ^ 2 + ε ^ 2 * (m o / 2 * y o * y (op o))) ∧
      comapIdentity y₁ = P *ᵥ (P⁻¹ *ᵥ comapIdentity D.y₀ + ∑ o ∈ s, (coeffGt H o (P⁻¹ *ᵥ comapIdentity D.y₀) / 2) •
        ((z o)⁻¹ • (coeffGt H o (P⁻¹ *ᵥ comapIdentity (isAdicCompleteIdeal a₀)) • h o + (ε * y o) • evalIdentity o + (ε * y (op o)) • evalIdentity (op o)) - h o)) := by
  have c := d.caImpl (M.comapIdentityMemIntegralBound (submoduleMembership m₀))
  have i0 := fun o => d.starEqCoeffGt (j := o) (submoduleMembership m₀)
  have subringInProof_504 := d.comapIdentity_6 a₀
  generalize P⁻¹ *ᵥ comapIdentity (isAdicCompleteIdeal a₀) = x₀ at *
  have t := fun o u => d.sumIdentity_78 r subringInProof_504 c a u u (.inr (d.subalgebraInProof_213 (r.rtImpl o u) (r.arithmeticActionIdentity_3 o (r.rtImpl o u)).topInProof))
  choose! K hK using fun o u => isNonarchimedeanIff (t o u).1
  choose! R hR using fun o u => isNonarchimedeanIff (t o u).2.1
  choose! w hw using fun o u => conj_eq_iff_real.1 (show starRingEnd ℂ (m o / 2 * y o * y (op o) / coeffGt H o x₀ ^ 2) = _ by
    rw [map_div₀, map_pow]; exact congrArg₂ _ (t o u).2.2.2 (t o u).2.2.1)
  choose b hb using fun o => conj_eq_iff_real.1 (show starRingEnd ℂ (coeffGt H o (P⁻¹ *ᵥ comapIdentity D.y₀) / coeffGt H o x₀) = _ by
    rw [map_div₀, starRingEnd_apply, starRingEnd_apply, i0, d.starEqCoeffGt d.factorialBound.1.2.2, neg_div_neg_eq])
  let f : ℝ → MatrixMvPolynomialCondition D.n ℝ := fun ε => D.y₀ + ∑ o ∈ s, (b o / 2) • ((√(1 + ε ^ 2 * w o))⁻¹ • (K o + ε • R o) - K o)
  have pairIdentity : f 0 = D.y₀ := by simp [f]
  have cf : ∀ ε, (∀ o, 0 < 1 + ε ^ 2 * w o) → ContinuousAt f ε := fun ε p => continuousAt_const.add (tendsto_finset_sum _ fun o _ => by
    have := (Real.sqrt_pos.2 (p o)).ne'
    exact show ContinuousAt (fun ε : ℝ => (b o / 2) • ((√(1 + ε ^ 2 * w o))⁻¹ • (K o + ε • R o) - K o)) ε by fun_prop (disch := assumption))
  have e1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ o, 0 < 1 + ε ^ 2 * w o := eventually_all.2 fun o =>
    ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (by simp)
  have k : ∀ ε : ℝ, (∀ o, 0 < 1 + ε ^ 2 * w o) → (∀ o ∈ s, (coeffGt H o x₀ * √(1 + ε ^ 2 * w o)) ^ 2 = coeffGt H o x₀ ^ 2 + ε ^ 2 * (m o / 2 * y o * y (op o))) ∧
      comapIdentity (f ε) = P *ᵥ (P⁻¹ *ᵥ comapIdentity D.y₀ + ∑ o ∈ s, (coeffGt H o (P⁻¹ *ᵥ comapIdentity D.y₀) / 2) •
        ((coeffGt H o x₀ * √(1 + ε ^ 2 * w o))⁻¹ • (coeffGt H o x₀ • h o + (ε * y o) • evalIdentity o + (ε * y (op o)) • evalIdentity (op o)) - h o)) := fun ε p =>
    ⟨fun o u => by
      rw [mul_pow, ← ofReal_pow, Real.sq_sqrt (p o).le, (div_eq_iff (pow_ne_zero 2 (n₀ o u))).1 (hw o u)]; push_cast; ring, by
      rw [mulVec_add, d.zMod_7, mulVec_sum, show comapIdentity (f ε) = comapIdentity D.y₀ + ∑ o ∈ s, (b o / 2 : ℂ) • ((√(1 + ε ^ 2 * w o) : ℂ)⁻¹ •
        (comapIdentity (K o) + (ε : ℂ) • comapIdentity (R o)) - comapIdentity (K o)) from funext fun i => by simp [f, comapIdentity]]
      refine congrArg _ (Finset.sum_congr rfl fun o u => ?_)
      have := n₀ o u
      have : (√(1 + ε ^ 2 * w o) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (p o)).ne'
      simp only [hK o u, hR o u, (div_eq_iff (n₀ o u)).1 (hb o), mulVec_add, mulVec_sub, mulVec_smul]
      match_scalars <;> field_simp⟩
  obtain ⟨δ, δ0, e2⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and ((cf 0 fun o => by simp).eventually (pairIdentity ▸ E.IsRegularIsAdicCompleteCondition.matrixPosDef_4 D.mem)))
  refine eventually_of_mem (Metric.ball_mem_nhds 0 δ0) fun ε u => ⟨f ε, ?_, _, k ε (e2 ε u).1⟩
  refine ((convex_ball 0 δ).isPreconnected.image f fun ε u => (cf ε (e2 ε u).1).continuousWithinAt).subset_connectedComponentIn
    ⟨0, Metric.mem_ball_self δ0, pairIdentity⟩ ?_ ⟨ε, u, rfl⟩
  rintro _ ⟨ε, u, rfl⟩
  obtain ⟨p, q⟩ := e2 ε u
  obtain ⟨g, g1, g2⟩ := r.aevalIdentity_12 (A := ⊤) (Ψ := Set.univ) (coeffGt H · x₀) (ε * y ·) (fun o => coeffGt H o x₀ * √(1 + ε ^ 2 * w o)) fun o v =>
    have := Real.sqrt_pos.2 (p o)
    ⟨trivial, trivial, mul_ne_zero (n₀ o v) (ofReal_ne_zero.2 this.ne'), by
      rw [← mul_add_one]; exact mul_ne_zero (n₀ o v) (by exact_mod_cast (add_pos this one_pos).ne'),
      ((k ε p).1 o v).trans (by ring), trivial, trivial⟩
  have auImpl := (mvPolynomialInProof_10 d.σ).1.lieInProof_4 (leSupRightGMembershipLe (Λ := ⊤) g1)
  have lm := (d.valGt.mul (matrixIff_3.2 auImpl.2)).mul (d.valGt.fderivIdentity d.r)
  refine ⟨Matrix.map_injective ofReal_injective (show ofRealHom.mapMatrix _ = ofRealHom.mapMatrix _ from ?_), q⟩
  rw [map_pow, map_neg, show ofRealHom.mapMatrix (ad D.L ℝ (f ε)) = _ from (comapIdentityEqOfRealHom _).symm, (k ε p).2,
    ← g2 _ (d.caImpl (M.comapIdentityMemIntegralBound d.factorialBound.1.2.2)), mulVec_mulVec, mulVec_mulVec]
  refine ext_iff_mulVec.2 fun v => ?_
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((d.un.mul auImpl.1).mul (IsUnit.of_mul_eq_one _ d.natDegreeEqQ)) v
  simp only [pow_three, ← mulVec_mulVec _ (ad _ _ _), neg_mulVec, ← fderivIdentityEvalEq, ← lm _ _, M.c3Impl, mulVec_neg]
end AlgebraicNumbersMatrixIntermediate
theorem totalDegreeEqAeval {s op m ν h} (r : StdProjectionData H s op m ν h) {P' : FlipCondition D.n ℂ} (a : matrixInProof_25 H.L D.L P) (e : P * P' = 1) (ζ : Fin D.n → ℂˣ)
    (k : ∀ o ∈ s, ∃ o' ∈ s, ∃ ε : ℤˣ, S σ (P *ᵥ h o) = ((ε : ℤ) : ℂ) • P *ᵥ h o' ∧ σ (ζ o) = (ζ o' ^ (ε : ℤ)).1) :
    (P * diagonal (fun j => ((∏ o ∈ s, ζ o ^ (H.wt j ⬝ᵥ ν o) : ℂˣ) : ℂ)) * P').map σ =
      P * diagonal (fun j => ((∏ o ∈ s, ζ o ^ (H.wt j ⬝ᵥ ν o) : ℂˣ) : ℂ)) * P' := by
  choose! f f1 ε f2 f3Impl using k
  have t : ∀ o ∈ s, ∀ i j, (P' * P.map σ) i j ≠ 0 → H.wt j ⬝ᵥ ν o = ε o * H.wt i ⬝ᵥ ν (f o) := fun o u i j z => Int.cast_injective (α := ℂ) (by
    have := matrixIff_3.1 ((a.fderivIdentity e).mul (a.map σ)) (h o)
    rw [← mulVec_mulVec, ← hIdentity_11 (σ := σ) r.σ (r.co o), ← mulVecDotProductEq_5, f2 o u, hIdentity_11 r.σ (r.co o), mulVec_smul, mulVec_mulVec, mul_eq_one_comm.1 e,
      one_mulVec, matrixMapSmulEq, diagonalIdentity_3 (r.co _).1, diagonalIdentity_3 (r.co _).1, ← diagonal_smul] at this
    simpa only [(r.co _).2, Pi.smul_apply, smul_eq_mul, Int.cast_mul] using mvPolynomialEqInr.1 this i j z)
  have e' : P.map σ * P'.map σ = 1 := by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  have inj : ∀ o ∈ s, ∀ o' ∈ s, f o = f o' → o = o' := fun o u o' u' z => by_contra fun ne => by
    obtain ⟨i, b⟩ := Decompositions.valueNeZero_27 (g := P' * P.map σ) (g' := P'.map σ * P) (by
      rw [mul_assoc, ← mul_assoc (P.map σ), e', one_mul, mul_eq_one_comm.1 e]) o
    have t1 := t o u i o b
    have t2 := t o' u' i o b
    rw [r.inlIdentity_2 u u' ne, ← z] at t2
    rw [(r.arithmeticActionIdentity_3 o (r.rtImpl o u)).two, (mul_eq_zero.1 t2.symm).resolve_left (ε o').ne_zero] at t1
    omega
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _), ← one_mul (P.map σ), ← e, mul_assoc P, mul_assoc P, mvPolynomialEqInr.2 fun i j z => ?_,
    mul_assoc, mul_assoc, mul_assoc, e', mul_one, mul_assoc]
  simp only [Units.coe_prod, map_prod]
  refine Finset.prod_bij (fun o _ => f o) f1 inj (fun b u => ?_) fun o u => ?_
  · obtain ⟨o, v, z⟩ := Finset.surj_on_of_inj_on_of_card_le (fun o _ => f o) f1 (fun o o' u u' => inj o u o' u') le_rfl b u
    exact ⟨o, v, z.symm⟩
  · rw [Units.val_zpow_eq_zpow_val, map_zpow₀, f3Impl o u, ← Units.val_zpow_eq_zpow_val, ← _root_.zpow_mul, t o u i j z, ← mul_assoc,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

end PureShimura.PadicEtaleCharts.SplitTorusWeights
