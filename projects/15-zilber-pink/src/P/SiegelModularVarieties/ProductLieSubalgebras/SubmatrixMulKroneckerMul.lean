import P.SiegelModularVarieties.ProductLieSubalgebras.Submodule
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.InrInlCondition
open Matrix Complex Filter Topology Metric SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData matrixMvPolynomial_6 matrixInProof_35)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem mapMulMulKroneckerMul : MvPolynomialSubgroupCondition_45 := by
  intro _ hValuationSubringGtPowerSeries g p _ _ R
  have e : ∀ J, matrixMvPolynomial_6 (fun a b : p × p => R.Hp a.1 b.1 * R.Hp a.2 b.2) J = matrixMvPolynomial_6 R.Hp J ⊗ₖ matrixMvPolynomial_6 R.Hp J := fun J => by
    ext a b; simp [matrixMvPolynomial_6]
  refine ⟨⟨⟨⟨fun γ => R.ρ γ ⊗ₖ R.ρ γ, by simp⟩, fun γ δ => by simp only [map_mul, mul_kronecker_mul]⟩,
    ⟨⟨fun a => R.matrixInProof_114 a ⊗ₖ 1 + 1 ⊗ₖ R.matrixInProof_114 a, fun a b => by rw [map_add, add_kronecker, kronecker_add]; abel⟩,
      fun c a => by simp [smul_kronecker, kronecker_smul]⟩, fun a b => R.Hp a.1 b.1 * R.Hp a.2 b.2,
    fun v h => e _ ▸ (R.pos v h).kronecker (R.pos v h), fun γ v h => ?_, fun v h w => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · have : (R.ρ γ ⊗ₖ R.ρ γ).map (Int.cast : ℤ → ℝ) = (R.ρ γ).map Int.cast ⊗ₖ (R.ρ γ).map Int.cast := by ext; simp
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, e, this, ← kroneckerMap_transpose, ← mul_kronecker_mul, R.inv γ v h]
  · have d : ∀ i j, DifferentiableAt ℝ (fun y => matrixMvPolynomial_6 R.Hp (castAddNatAdd y) i j) v := fun i j =>
      (AnalyticAt.aeval_mvPolynomial (fun e : nonUnitalSubalgebra g × nonUnitalSubalgebra g => (hValuationSubringGtPowerSeries g).2.1 e.1 e.2 v h) (R.Hp i j)).differentiableAt
    simp only [LinearMap.coe_mk, AddHom.coe_mk, e, mul_add, ← mul_kronecker_mul, mul_one, ← R.aevalEqPolynomial v h w]
    ext a b
    simp only [matrixInProof_35, of_apply, kroneckerMap_apply, Matrix.add_apply, fderiv_fun_mul (d _ _) (d _ _), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring

theorem submoduleIdentity_11 {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N)
    {s : Set M} {p : Submodule R N} {y : M} (hy : y ∈ Submodule.span R s) (h : ∀ x ∈ s, f x ∈ p) : f y ∈ p :=
  (Submodule.span_le (p := p.comap f)).2 h hy

theorem submatrixEqMul {p R : Type} [Fintype p] [CommRing R] (s : p ≃ p) (A B y : Matrix p p R) :
    (A ⊗ₖ Bᵀ.submatrix s s) *ᵥ (fun e => y e.1 (s e.2)) = fun e => (A * y * B) e.1 (s e.2) := by
  funext e
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right]
  rw [← s.sum_comp fun i => ∑ j, A e.1 j * y j i * B i (s e.2)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem sumBoundEquiv : MvPolynomialSubgroupCondition_49 := by
  intro sumBound ht k4 g d e _ _ h S Γ hc hH cn Λ hΛ p hp q hq
  obtain ⟨R, r1, r2⟩ := sumBound g
  obtain ⟨R', t1, t2⟩ := ht g _ R
  let s := Equiv.prodComm (nonUnitalSubalgebra g) (nonUnitalSubalgebra g)
  replace r1 : ∀ γ, R.ρ γ = kroneckerMapCast_2 γ := fun γ => ext_iff_mulVec.2 fun x =>
    (r1 γ (of (Function.curry x))).trans (submatrixEqMul (.refl _) _ _ _).symm
  replace r2 : ∀ a, R.matrixInProof_114 a = kroneckerMapCast a := fun a => ext_iff_mulVec.2 fun x => (r2 a (of (Function.curry x))).trans (by
    have u := submatrixEqMul (.refl _) a 1 (of (Function.curry x))
    have v := submatrixEqMul (.refl _) 1 a (of (Function.curry x))
    rw [transpose_one, mul_one] at u
    rw [one_mul] at v
    exact ((sub_mulVec _ _ _).trans (congrArg₂ _ u v)).symm)
  let Φ : ((nonUnitalSubalgebra g × nonUnitalSubalgebra g) × nonUnitalSubalgebra g × nonUnitalSubalgebra g → ℝ) →ₗ[ℝ] DerivationConstLinOrdCases g ℝ := ⟨⟨fun t => of fun a b => t (a, s b), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine fun y hy => submoduleIdentity_11 _ hy ?_
  rintro _ ⟨y, hy, rfl⟩
  have k := k4 g d e h S Γ hc cn g ⟨id, Γ.subtype, fun p a => ⟨analyticAt_id, hH p a⟩, fun _ _ _ => rfl⟩ _ R'
    (.span ℤ ((fun (y : DerivationConstLinOrdCases g ℤ) e => y e.1 (s e.2)) '' Λ)) (fun γ b hb => submoduleIdentity_11 (mulVecLin (R'.ρ γ.1)) hb (by
      rintro _ ⟨y, hy, rfl⟩
      refine Submodule.subset_span ⟨_, hΛ γ γ.2 y hy, (submatrixEqMul s _ _ y).symm.trans ?_⟩
      rw [mulVecLin_apply, t1, r1]
      congr 2
      ext a b
      simp [kroneckerMapCast_2, s, mul_comm])) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  replace k := submoduleIdentity_11 (p := submoduleInProof_67 Λ) Φ k (by
    rintro _ ⟨b, hb, rfl⟩
    change (Φ.toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft _)) b ∈ submoduleInProof_67 Λ
    induction hb using Submodule.span_induction with
    | mem x a => obtain ⟨y, hy, rfl⟩ := a; exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ u v => rw [map_add]; exact add_mem u v
    | smul c a _ u => rw [map_zsmul]; exact zsmul_mem u c)
  rw [t2, r2] at k
  simp only [id] at k
  generalize castAddNatAdd p.2.1 - castAddNatAdd q.2.1 = a at k ⊢
  have u := submatrixEqMul s (kroneckerMapCast a) 1 (spanInsert y)
  have v := submatrixEqMul s 1 (-kroneckerMapCast a) (spanInsert y)
  rw [transpose_one, submatrix_one_equiv, mul_one] at u
  rw [show (-kroneckerMapCast a)ᵀ.submatrix s s = kroneckerMapCast a by ext x z; simp [kroneckerMapCast, s, Matrix.one_apply, eq_comm], one_mul, mul_neg] at v
  erw [add_mulVec, u, v] at k
  exact (sub_eq_add_neg (kroneckerMapCast a * spanInsert y) (spanInsert y * kroneckerMapCast a)).symm.subst (motive := (· ∈ submoduleInProof_67 Λ)) k

section
variable (R : Type) [CommRing R]
theorem castMatrixIdentity (γ δ : submoduleAddSubmonoid g) : castMatrix R (γ * δ) = castMatrix R γ * castMatrix R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem castMatrixEqOne : castMatrix R (1 : submoduleAddSubmonoid g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem castMatrixIdentity_2 (γ : submoduleAddSubmonoid g) : castMatrix R γ⁻¹ * castMatrix R γ = 1 := by rw [← castMatrixIdentity, inv_mul_cancel, castMatrixEqOne]
def ofLinearMapLinearMap (γ : submoduleAddSubmonoid g) : matrixSymplecticGroup g R →ₐ[R] matrixSymplecticGroup g R :=
  .ofLinearMap (LinearMap.mulRight R (castMatrix R γ⁻¹) ∘ₗ LinearMap.mulLeft R (castMatrix R γ)) (by simpa using castMatrixIdentity_2 R γ⁻¹)
    fun a b => by simp [mul_assoc, ← mul_assoc (castMatrix R γ⁻¹), castMatrixIdentity_2]
theorem aIdentity_81 (γ : submoduleAddSubmonoid g) (a : matrixSymplecticGroup g R) : ofLinearMapLinearMap R γ⁻¹ (ofLinearMapLinearMap R γ a) = a := by
  simp [ofLinearMapLinearMap, mul_assoc, ← mul_assoc (castMatrix R γ⁻¹), castMatrixIdentity_2]
end
theorem submoduleMembership_101 (γ : submoduleAddSubmonoid g) {U U' : Set (matrixSymplecticGroup g ℚ)} (h : ∀ a ∈ U, ofLinearMapLinearMap ℚ γ a ∈ U') {Y : matrixSymplecticGroup g ℝ} (hY : Y ∈ submoduleInProof_81 U) :
    ofLinearMapLinearMap ℝ γ Y ∈ submoduleInProof_81 U' := submoduleIdentity_11 (ofLinearMapLinearMap ℝ γ).toLinearMap hY (by
  rintro _ ⟨a, ha, rfl⟩
  exact Submodule.subset_span ⟨_, h a ha, by ext; simp [ofLinearMapLinearMap, castMatrix, Matrix.mul_apply]⟩)

theorem traceIdentity_34 (γ : submoduleAddSubmonoid g) (a b : matrixSymplecticGroup g ℝ) : (ofLinearMapLinearMap ℝ γ a * b).trace = (a * ofLinearMapLinearMap ℝ γ⁻¹ b).trace := by
  change (castMatrix ℝ γ * a * castMatrix ℝ γ⁻¹ * b).trace = (a * (castMatrix ℝ γ⁻¹ * b * castMatrix ℝ γ⁻¹⁻¹)).trace
  rw [inv_inv, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc]
theorem gramEqDet {Γ : Subgroup (submoduleAddSubmonoid g)} {U : Set (matrixSymplecticGroup g ℚ)} (h : ∀ a ∈ U, SequenceOfBlowupsCondition.CastCondition ℝ Γ a) {Y : matrixSymplecticGroup g ℝ} (hY : Y ∈ submoduleInProof_81 U) :
    SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_43 Γ Y := by
  let Ψ : matrixSymplecticGroup g ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ → matrixSymplecticGroup g ℝ := .pi fun b => LinearMap.mulRight ℝ b - LinearMap.mulLeft ℝ b
  obtain ⟨l, l1, l2Impl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1
    (submoduleIdentity_11 (p := .span ℝ (castMatrixMatrix ℝ '' (Γ : Set (submoduleAddSubmonoid g)))) Ψ hY (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨s, c, u, v⟩ := h a ha
      have : Ψ (a.map Rat.cast) = ∑ γ ∈ s, (c γ : ℝ) • (castMatrixMatrix ℝ γ - castMatrixMatrix ℝ 1) := funext fun b =>
        (v b).trans (by simp [castMatrixMatrix, castMatrixEqOne, Finset.sum_apply])
      beta_reduce
      rw [this]
      exact sum_mem fun γ x => Submodule.smul_mem _ _ (sub_mem
        (Submodule.subset_span ⟨γ, u γ x, rfl⟩) (Submodule.subset_span ⟨1, Γ.one_mem, rfl⟩))))
  exact ⟨l.support, l, l1, fun b => (congrFun l2Impl b).symm.trans (by simp [Finsupp.linearCombination_apply, Finsupp.sum])⟩

theorem monAddBound : SymMvPolynomialCondition := by
  intro hValuationSubringGtPowerSeries mon coreInProof_8 addBound_3 g d e _ _ h S Γ hc hH cn
  obtain ⟨𝔫, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := mon g d e h S Γ hc cn g ⟨id, Γ.subtype, fun p a => ⟨analyticAt_id, hH p a⟩, fun _ _ _ => rfl⟩
  obtain ⟨p, hp⟩ := cn.1
  obtain ⟨-, nd, -, -, ⟨A, a1, a2⟩, -⟩ := addBound_3 g 𝔫 (sym p.2.1)
    ⟨hH p hp, n1, fun a ha => powBoundInProof_3 p.2.1 ⟨p, hp, rfl⟩ (toR a) (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  rw [show ofRealIdentity (sym p.2.1) = castAddNatAdd p.2.1 from rfl] at a2
  simp only [Subgroup.range_subtype] at addLePow
  replace n2Impl : ∀ q ∈ S, ∀ q' ∈ S, castAddNatAdd q.2.1 - castAddNatAdd q'.2.1 ∈ submoduleInProof_2 𝔫 := fun q a q' b => n2Impl q.2.1 ⟨q, a, rfl⟩ q'.2.1 ⟨q', b, rfl⟩
  have mv : ∀ γ, ∀ q ∈ S, castAddNatAdd (inrIdentity γ q.2).1 = ofLinearMapLinearMap ℝ γ (castAddNatAdd q.2.1) := fun γ q a => ((hValuationSubringGtPowerSeries g).2.2 γ).2 _ (hH q a)
  have st : ∀ γ ∈ Γ, ∀ Y ∈ submoduleInProof_2 𝔫, ofLinearMapLinearMap ℝ γ Y ∈ submoduleInProof_2 𝔫 := fun γ a Y => submoduleMembership_101 γ fun x hx => by
    refine toNNRealSubmodule (𝔫.comap (ofLinearMapLinearMap ℚ γ).toLieHom) ?_ hx
    rintro _ ⟨q, b, rfl⟩ _ ⟨q', c, rfl⟩
    have := submoduleMembership_101 γ⁻¹ (U' := {x | ofLinearMapLinearMap ℚ γ x ∈ 𝔫}) (fun x hx => by
      have := aIdentity_81 ℚ γ⁻¹ x
      rw [inv_inv] at this
      exact this.symm.subst (motive := (· ∈ 𝔫)) hx) (n2Impl _ (hc.intermediateFieldAlgebraicNumbers γ a q b) _ (hc.intermediateFieldAlgebraicNumbers γ a q' c))
    rw [mv γ q b, mv γ q' c, ← map_sub, aIdentity_81] at this
    exact this
  refine ⟨castAddNatAdd p.2.1 - A, fun γ a => sub_eq_zero.1 (nd (ofLinearMapLinearMap ℝ γ (castAddNatAdd p.2.1 - A) - (castAddNatAdd p.2.1 - A)) ?_ fun W w => ?_),
    fun q hq => gramEqDet (fun a ha => ((coreInProof_8 g Γ).2 a (addLePow a ha)).1) ?_⟩
  · rw [map_sub, sub_sub_sub_comm, ← mv γ p hp]
    exact sub_mem (n2Impl _ (hc.intermediateFieldAlgebraicNumbers γ a p hp) p hp) (sub_mem (st γ a A a1) a1)
  · rw [sub_mul, trace_sub, traceIdentity_34, (a2 W w).2, (a2 _ (st γ⁻¹ (Γ.inv_mem a) W w)).2, sub_zero]
  · rw [← sub_add]; exact add_mem (n2Impl q hq p hp) a1

def evalFinrankIdentity {m n R : Type} [Zero R] (f : m → n) (A : Matrix n n R) (a : Matrix m m R) : Prop :=
  A.submatrix f f = a ∧ ∀ p r, r ∉ Set.range f → A (f p) r = 0 ∧ A r (f p) = 0
section
variable {m n k k' R : Type} [CommRing R] {f : m → n} {A B : Matrix n n R} {a b : Matrix m m R}
theorem evalFinrankIdentity.submatrixIdentity [Fintype m] [Fintype n] (h : evalFinrankIdentity f A a) (hf : Function.Injective f) (Y : Matrix n k R) (t : k' → k) :
    (A * Y).submatrix f t = a * Y.submatrix f t := by
  ext p q
  exact (Fintype.sum_of_injective f hf _ _ (fun r x => mul_eq_zero_of_left (h.2 p r x).1 _) fun _ => h.1 ▸ rfl).symm
theorem evalFinrankIdentity.r [Fintype m] [Fintype n] (h : evalFinrankIdentity f A a) (hf : Function.Injective f) (Y : Matrix k n R) (t : k' → k) :
    (Y * A).submatrix t f = Y.submatrix t f * a := by
  ext p q
  exact (Fintype.sum_of_injective f hf _ _ (fun r x => mul_eq_zero_of_right _ (h.2 q r x).2) fun _ => h.1 ▸ rfl).symm
theorem evalFinrankIdentity.T (h : evalFinrankIdentity f A a) : evalFinrankIdentity f Aᵀ aᵀ := ⟨congrArg transpose h.1, fun p r x => (h.2 p r x).symm⟩
theorem evalFinrankIdentity.intermediateFieldGt (h : evalFinrankIdentity f A a) (h' : evalFinrankIdentity f B b) : evalFinrankIdentity f (A - B) (a - b) :=
  ⟨congrArg₂ (· - ·) h.1 h'.1, fun p r x => by simp [h.2 p r x, h'.2 p r x]⟩
theorem evalFinrankIdentity.kroneckerMapEqTrace (h : evalFinrankIdentity f A a) (h' : evalFinrankIdentity f B b) : evalFinrankIdentity (Prod.map f f) (A ⊗ₖ B) (a ⊗ₖ b) :=
  ⟨h.1 ▸ h'.1 ▸ rfl, fun p r x => by
    rw [Set.range_prodMap, Set.mem_prod, not_and_or] at x
    rcases x with x | x
    exacts [by simp [h.2 p.1 _ x], by simp [h'.2 p.2 _ x]]⟩
theorem matrixInProof_569 (c : Bool → matrixSymplecticGroup g R) (j : Bool) : evalFinrankIdentity (matrixInProof_73 j) (fromBlocksSubmatrix c) (c j) :=
  ⟨by ext; simp [matrixIdentity_429], fun p r x => by
    obtain ⟨i, q, rfl⟩ := xEqMatrix_2 r
    have : i ≠ j := fun e => x ⟨q, e ▸ rfl⟩
    simp [matrixIdentity_429, this, this.symm]⟩
end

theorem arithmeticActionEqSym (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (γ : submoduleAddSubmonoid g) {v : submoduleInProof_9 g} (h : v ∈ submoduleInProof_11 g) : arithmeticActionImpl γ.1 (sym v) = sym (submoduleInProof_13 γ v) := by
  obtain ⟨a, -, b, -⟩ := (j2Impl g).2.2.2 γ v h
  rw [← fromBlocks_toBlocks (castMatrix ℂ γ), fromBlocks_mul_fromRows, fromRows_mul, mul_one] at b
  exact (congrArg (· * _) (fromRows_inj b).1).trans (mul_nonsing_inv_cancel_right _ _ a.isUnit)

theorem injectiveMatrix_14 : SymCondition_3 := by
  intro j2Impl _ dbImpl k1Impl oneLtLog g d e _ _ h S Γ ρ hc hH cn fromBlocksIdentity f4
  obtain ⟨b1Impl, -, b2Impl, b⟩ := dbImpl g
  choose π hπ using b1Impl
  have ijImpl : ∀ j, Function.Injective (matrixInProof_73 j : nonUnitalSubalgebra g → _) := fun j =>
    Sum.map_injective.2 ⟨fun _ _ e => (supIdentityIff.1 e).2, fun _ _ e => (supIdentityIff.1 e).2⟩
  have idealSpan : ∀ p ∈ S, p.2.1 = fromBlocksSym fun j => symSubmatrix j p.2.1 := fun p a => by
    obtain ⟨v, x⟩ := fromBlocksIdentity.1 p a; simp only [x, (b v).1]
  have B := fun p a => (b _).2 fun j => b2Impl j (hH p a)
  have rangeInProof_5 : ∀ p ∈ S, ∀ j, evalFinrankIdentity (matrixInProof_73 j) (castAddNatAdd p.2.1) (ofRealIdentity (sym (symSubmatrix j p.2.1))) := fun p a j =>
    ((congrArg castAddNatAdd (idealSpan p a)).trans (B p a).2.1).symm ▸ matrixInProof_569 (fun j => castAddNatAdd (symSubmatrix j p.2.1)) j
  have hMatrixIdentity_67 : ∀ (γ : Γ) j, evalFinrankIdentity (matrixInProof_73 j) γ.1.1 (ρ j γ).1 := fun γ j => (fromBlocksIdentity.2 γ).symm ▸ matrixInProof_569 _ j
  have bi : ∀ (γ : Γ) j, evalFinrankIdentity (matrixInProof_73 j) (γ.1⁻¹).1 ((ρ j γ)⁻¹).1 := fun γ j => map_inv (ρ j) γ ▸ hMatrixIdentity_67 γ⁻¹ j
  have hAckBound : ∀ (γ : Γ) j, evalFinrankIdentity (matrixInProof_73 j) (castMatrix ℝ γ.1) (castMatrix ℝ (ρ j γ)) := fun γ j => by
    rw [castMatrix, fromBlocksIdentity.2 γ, matrixMapApplyGt Int.cast Int.cast_zero]; exact matrixInProof_569 _ j
  have bAImpl : ∀ (γ : Γ) j Z, (castMatrixMatrix ℝ γ.1 Z).submatrix (matrixInProof_73 j) (matrixInProof_73 j) = castMatrixMatrix ℝ (ρ j γ) (Z.submatrix (matrixInProof_73 j) (matrixInProof_73 j)) := fun γ j Z => by
    rw [castMatrixMatrix, castMatrixMatrix, ← map_inv, ← (hAckBound γ j).submatrixIdentity (ijImpl j), ← (hAckBound γ⁻¹ j).r (ijImpl j)]; rfl
  have b1Impl : ∀ j, evalFinrankIdentity (matrixInProof_73 j) (1 : matrixSymplecticGroup (g + g) ℝ) 1 := fun j => (ofLinearMapToFun g ℝ).map_one ▸ matrixInProof_569 1 j
  refine ⟨?_, ?_, cn.2.image _ (continuous_pi fun j => ?_).continuousOn, fun j γ p q => ?_, fun i j Λ hΛ => ?_, fun j => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ j; exact b2Impl j (hH p a)
  · rintro γ _ ⟨p, a, rfl⟩
    refine ⟨_, hc.intermediateFieldAlgebraicNumbers γ γ.2 p a, funext fun j => Eq.trans (congrArg sym ?_) (arithmeticActionEqSym j2Impl _ (b2Impl j (hH p a))).symm⟩
    exact (congrArg (symSubmatrix j) ((congrArg _ (idealSpan p a)).trans ((B p a).2.2.1 _ _ (fromBlocksIdentity.2 γ)))).trans ((b _).1 j)
  · simp only [← hπ]
    exact (submoduleInProof_100 g).continuous_of_finiteDimensional.comp (by fun_prop)
  · simpa [← (hMatrixIdentity_67 γ j).1, Matrix.one_apply, (ijImpl j).eq_iff] using f4 γ γ.2 (matrixInProof_73 j p) (matrixInProof_73 j q)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have i2Impl := fun j => (ijImpl j).prodMap (ijImpl j)
    have boundedDegreePolynomial := fun j => ((((rangeInProof_5 p hp j).intermediateFieldGt (rangeInProof_5 q hq j)).kroneckerMapEqTrace (b1Impl j)).intermediateFieldGt ((b1Impl j).kroneckerMapEqTrace ((rangeInProof_5 p hp j).intermediateFieldGt (rangeInProof_5 q hq j)).T))
    let Ψ : DerivationConstLinOrdCases (g + g) ℝ →ₗ[ℝ] DerivationConstLinOrdCases g ℝ :=
      ⟨⟨fun t => t.submatrix (Prod.map (matrixInProof_73 j) (matrixInProof_73 j)) (Prod.map (matrixInProof_73 i) (matrixInProof_73 i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine fun y hy => submoduleIdentity_11 _ hy ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y' : DerivationConstLinOrdCases (g + g) ℤ, y'.submatrix (Prod.map (matrixInProof_73 j) (matrixInProof_73 j)) (Prod.map (matrixInProof_73 i) (matrixInProof_73 i)) = y :=
      ⟨of fun a b => Function.extend (Prod.map (Prod.map (matrixInProof_73 j) (matrixInProof_73 j)) (Prod.map (matrixInProof_73 i) (matrixInProof_73 i))) (fun x => y x.1 x.2) (fun _ => 0) (a, b),
        Matrix.ext fun a b => ((i2Impl j).prodMap (i2Impl i)).extend_apply (fun x => y x.1 x.2) (fun _ => 0) (a, b)⟩
    have k := (Submodule.span_le (p := (submoduleInProof_67 Λ).comap Ψ)).2 (by rintro _ ⟨y, a, rfl⟩; exact Submodule.subset_span ⟨_, a, rfl⟩)
      (k1Impl _ d e h S Γ hc hH cn {y | y.submatrix (Prod.map (matrixInProof_73 j) (matrixInProof_73 j)) (Prod.map (matrixInProof_73 i) (matrixInProof_73 i)) ∈ Λ} (fun γ a y c => by
        have := hΛ ⟨γ, a⟩ _ c
        rw [← map_inv, kroneckerMapCast_2, kroneckerMapCast_2, ← ((hMatrixIdentity_67 _ j).kroneckerMapEqTrace (bi _ j).T).submatrixIdentity (i2Impl j), ← ((hMatrixIdentity_67 _ i).kroneckerMapEqTrace (bi _ i).T).r (i2Impl i)] at this
        exact this) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩))
    exact (congrArg₂ (· - ·) ((boundedDegreePolynomial j).submatrixIdentity (i2Impl j) _ _) ((boundedDegreePolynomial i).r (i2Impl i) _ _)).subst (motive := (· ∈ submoduleInProof_67 Λ)) k
  · obtain ⟨Z, z1Impl, z2Impl⟩ := oneLtLog _ d e h S Γ hc hH cn
    refine ⟨Z.submatrix (matrixInProof_73 j) (matrixInProof_73 j), fun γ => by rw [← bAImpl, z1Impl _ γ.2], ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := z2Impl p hp
    let Ψ : matrixSymplecticGroup (g + g) ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ := ⟨⟨fun t => t.submatrix (matrixInProof_73 j) (matrixInProof_73 j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have t := matrixInProof_569 (fun _ => x) j
    have k : Ψ _ ∈ U := (v (fromBlocksSubmatrix fun _ => x)).symm ▸ sum_mem (S := U.comap Ψ) fun γ a => Submodule.smul_mem _ _
      (((bAImpl ⟨γ, u γ a⟩ j _).trans (congrArg _ t.1)).symm.subst (motive := (· ∈ U)) (hU _ x hx))
    rw [← (rangeInProof_5 p hp j).1]
    exact (congrArg₂ (· - ·) (t.r (ijImpl j) _ _) (t.submatrixIdentity (ijImpl j) _ _)).subst (motive := (· ∈ U)) k

end SiegelModularVarieties.InrInlCondition
