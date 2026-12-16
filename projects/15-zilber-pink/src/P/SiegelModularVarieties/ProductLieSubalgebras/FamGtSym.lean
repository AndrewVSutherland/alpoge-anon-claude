import P.SiegelModularVarieties.ProductLieSubalgebras.SubmatrixMulKroneckerMul
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof)
open MvPolynomial (eval)
open SiegelModularVarieties.InrInlCondition
open SiegelModularVarieties.SequenceOfBlowupsCondition (PderivGtCondition)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (inrIdentitySubmodule G d e)} {Γ : Subgroup (submoduleAddSubmonoid G)}

theorem stabMembership_3 (sumBound : SequenceOfBlowupsCondition.MatrixIdealConditionCondition) (ht : KroneckerMapMatrixCondition) (k4 : SequenceOfBlowupsCondition.IntermediateFieldSubgroupEquiv) (hc : MvPolynomialSubgroupMemZeroLocusData h S Γ) (cn : IsConnected S) (X : PderivGtCondition S Γ g)
    (Λ : Set (DerivationConstLinOrdCases g ℤ)) (hΛ : ∀ γ : Γ, ∀ y ∈ Λ, kroneckerMapCast_2 (X.π γ) * y * kroneckerMapCast_2 (X.π γ)⁻¹ ∈ Λ) : ∀ p ∈ S, ∀ q ∈ S,
      Stab (Dd (castAddNatAdd (X.pr p.2.1) - castAddNatAdd (X.pr q.2.1)) (castAddNatAdd (X.pr p.2.1) - castAddNatAdd (X.pr q.2.1))) Λ := by
  intro p hp q hq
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
  have k := k4 G d e h S Γ hc cn g X _ R'
    (.span ℤ ((fun (y : DerivationConstLinOrdCases g ℤ) e => y e.1 (s e.2)) '' Λ)) (fun γ b hb => submoduleIdentity_11 (mulVecLin (R'.ρ (X.π γ))) hb (by
      rintro _ ⟨y, hy, rfl⟩
      have hγ := hΛ γ y hy
      generalize X.π γ = δ at hγ ⊢
      refine Submodule.subset_span ⟨_, hγ, (submatrixEqMul s _ _ y).symm.trans ?_⟩
      rw [mulVecLin_apply, t1, r1]
      congr 2
      ext a b
      simp [kroneckerMapCast_2, s, mul_comm])) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  generalize X.pr p.2.1 = v₁ at k ⊢
  generalize X.pr q.2.1 = v₂ at k ⊢
  replace k := submoduleIdentity_11 (p := submoduleInProof_67 Λ) Φ k (by
    rintro _ ⟨b, hb, rfl⟩
    change (Φ.toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft _)) b ∈ submoduleInProof_67 Λ
    induction hb using Submodule.span_induction with
    | mem x a => obtain ⟨y, hy, rfl⟩ := a; exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ u v => rw [map_add]; exact add_mem u v
    | smul c a _ u => rw [map_zsmul]; exact zsmul_mem u c)
  rw [t2, r2] at k
  generalize castAddNatAdd v₁ - castAddNatAdd v₂ = a at k ⊢
  have u := submatrixEqMul s (kroneckerMapCast a) 1 (spanInsert y)
  have v := submatrixEqMul s 1 (-kroneckerMapCast a) (spanInsert y)
  rw [transpose_one, submatrix_one_equiv, mul_one] at u
  rw [show (-kroneckerMapCast a)ᵀ.submatrix s s = kroneckerMapCast a by ext x z; simp [kroneckerMapCast, s, Matrix.one_apply, eq_comm], one_mul, mul_neg] at v
  erw [add_mulVec, u, v] at k
  exact (sub_eq_add_neg (kroneckerMapCast a * spanInsert y) (spanInsert y * kroneckerMapCast a)).symm.subst (motive := (· ∈ submoduleInProof_67 Λ)) k

theorem rangeMembership_16 (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (mon : SequenceOfBlowupsCondition.SubmoduleCondition_7) (coreInProof_8 : SequenceOfBlowupsCondition.SubgroupLieSubalgebraCondition) (addBound_3 : LieSubmoduleCondition) (hc : MvPolynomialSubgroupMemZeroLocusData h S Γ) (cn : IsConnected S)
    (X : PderivGtCondition S Γ g) : ∃ Z : matrixSymplecticGroup g ℝ, (∀ γ : Γ, castMatrixMatrix ℝ (X.π γ) Z = Z) ∧
      ∀ p ∈ S, SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_43 X.π.range (castAddNatAdd (X.pr p.2.1) - Z) := by
  have hH : ∀ p ∈ S, X.pr p.2.1 ∈ submoduleInProof_11 g := fun p a => (X.analyticAtGtPolynomial p a).2
  obtain ⟨𝔫, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := mon G d e h S Γ hc cn g X
  obtain ⟨p, hp⟩ := cn.1
  obtain ⟨-, nd, -, -, ⟨A, a1, a2⟩, -⟩ := addBound_3 g 𝔫 (sym (X.pr p.2.1))
    ⟨hH p hp, n1, fun a ha => powBoundInProof_3 _ ⟨p, hp, rfl⟩ (toR a) (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  rw [show ofRealIdentity (sym (X.pr p.2.1)) = castAddNatAdd (X.pr p.2.1) from rfl] at a2
  replace n2Impl : ∀ q ∈ S, ∀ q' ∈ S, castAddNatAdd (X.pr q.2.1) - castAddNatAdd (X.pr q'.2.1) ∈ submoduleInProof_2 𝔫 := fun q a q' b => n2Impl _ ⟨q, a, rfl⟩ _ ⟨q', b, rfl⟩
  have mv : ∀ γ : Γ, ∀ q ∈ S, castAddNatAdd (X.pr (inrIdentity γ.1 q.2).1) = ofLinearMapLinearMap ℝ (X.π γ) (castAddNatAdd (X.pr q.2.1)) := fun γ q a =>
    (congrArg castAddNatAdd (X.zMod_5 γ q a)).trans (((hValuationSubringGtPowerSeries g).2.2 _).2 _ (hH q a))
  have st : ∀ γ : Γ, ∀ Y ∈ submoduleInProof_2 𝔫, ofLinearMapLinearMap ℝ (X.π γ) Y ∈ submoduleInProof_2 𝔫 := fun γ Y => submoduleMembership_101 (X.π γ) fun x hx => by
    refine toNNRealSubmodule (𝔫.comap (ofLinearMapLinearMap ℚ (X.π γ)).toLieHom) ?_ hx
    rintro _ ⟨q, b, rfl⟩ _ ⟨q', c, rfl⟩
    have := submoduleMembership_101 (X.π γ)⁻¹ (U' := {x | ofLinearMapLinearMap ℚ (X.π γ) x ∈ 𝔫}) (fun x hx => by
      have := aIdentity_81 ℚ (X.π γ)⁻¹ x
      rw [inv_inv] at this
      exact this.symm.subst (motive := (· ∈ 𝔫)) hx) (n2Impl _ (hc.intermediateFieldAlgebraicNumbers γ.1 γ.2 q b) _ (hc.intermediateFieldAlgebraicNumbers γ.1 γ.2 q' c))
    rw [mv γ q b, mv γ q' c, ← map_sub, aIdentity_81] at this
    exact this
  refine ⟨castAddNatAdd (X.pr p.2.1) - A, fun γ => sub_eq_zero.1 (nd (ofLinearMapLinearMap ℝ (X.π γ) (castAddNatAdd (X.pr p.2.1) - A) - (castAddNatAdd (X.pr p.2.1) - A)) ?_ fun W w => ?_),
    fun q hq => gramEqDet (fun a ha => ((coreInProof_8 g _).2 a (addLePow a ha)).1) ?_⟩
  · rw [map_sub, sub_sub_sub_comm, ← mv γ p hp]
    exact sub_mem (n2Impl _ (hc.intermediateFieldAlgebraicNumbers γ.1 γ.2 p hp) p hp) (sub_mem (st γ A a1) a1)
  · rw [sub_mul, trace_sub, traceIdentity_34, (a2 W w).2, ← map_inv, (a2 _ (st γ⁻¹ W w)).2, sub_zero]
  · rw [← sub_add]; exact add_mem (n2Impl q hq p hp) a1

theorem famGtSym (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (dbImpl : MapsToCondition) (sumBound : SequenceOfBlowupsCondition.MatrixIdealConditionCondition) (ht : KroneckerMapMatrixCondition) (k4 : SequenceOfBlowupsCondition.IntermediateFieldSubgroupEquiv) (mon : SequenceOfBlowupsCondition.SubmoduleCondition_7)
    (coreInProof_8 : SequenceOfBlowupsCondition.SubgroupLieSubalgebraCondition) (addBound_3 : LieSubmoduleCondition) (hc : MvPolynomialSubgroupMemZeroLocusData h S Γ) (cn : IsConnected S) (X : PderivGtCondition S Γ (g + g)) (ρ : Bool → Γ →* submoduleAddSubmonoid g)
    (fromBlocksIdentity : (∀ p ∈ S, ∃ v, X.pr p.2.1 = fromBlocksSym v) ∧ ∀ γ : Γ, (X.π γ).1 = fromBlocksSubmatrix fun j => (ρ j γ).1)
    (f4 : ∀ γ : Γ, CoreCondition 4 (X.π γ).1 1) : FamImpl ρ ((fun p j => sym (symSubmatrix j (X.pr p.2.1))) '' S) := by
  have hH : ∀ p ∈ S, X.pr p.2.1 ∈ submoduleInProof_11 (g + g) := fun p a => (X.analyticAtGtPolynomial p a).2
  obtain ⟨b1Impl, -, b2Impl, b⟩ := dbImpl g
  choose π hπ using b1Impl
  have ijImpl : ∀ j, Function.Injective (matrixInProof_73 j : nonUnitalSubalgebra g → _) := fun j =>
    Sum.map_injective.2 ⟨fun _ _ e => (supIdentityIff.1 e).2, fun _ _ e => (supIdentityIff.1 e).2⟩
  have idealSpan : ∀ p ∈ S, (X.pr p.2.1) = fromBlocksSym fun j => symSubmatrix j (X.pr p.2.1) := fun p a => by
    obtain ⟨v, x⟩ := fromBlocksIdentity.1 p a; simp only [x, (b v).1]
  have B := fun p a => (b _).2 fun j => b2Impl j (hH p a)
  have rangeInProof_5 : ∀ p ∈ S, ∀ j, evalFinrankIdentity (matrixInProof_73 j) (castAddNatAdd (X.pr p.2.1)) (ofRealIdentity (sym (symSubmatrix j (X.pr p.2.1)))) := fun p a j =>
    ((congrArg castAddNatAdd (idealSpan p a)).trans (B p a).2.1).symm ▸ matrixInProof_569 (fun j => castAddNatAdd (symSubmatrix j (X.pr p.2.1))) j
  have hMatrixIdentity_67 : ∀ (γ : Γ) j, evalFinrankIdentity (matrixInProof_73 j) (X.π γ).1 (ρ j γ).1 := fun γ j => (fromBlocksIdentity.2 γ).symm ▸ matrixInProof_569 _ j
  have bi : ∀ (γ : Γ) j, evalFinrankIdentity (matrixInProof_73 j) ((X.π γ)⁻¹).1 ((ρ j γ)⁻¹).1 := fun γ j => by
    rw [← map_inv, ← map_inv]; exact hMatrixIdentity_67 γ⁻¹ j
  have hAckBound : ∀ (γ : Γ) j, evalFinrankIdentity (matrixInProof_73 j) (castMatrix ℝ (X.π γ)) (castMatrix ℝ (ρ j γ)) := fun γ j => by
    rw [castMatrix, fromBlocksIdentity.2 γ, matrixMapApplyGt Int.cast Int.cast_zero]; exact matrixInProof_569 _ j
  have bAImpl : ∀ (γ : Γ) j Z, (castMatrixMatrix ℝ (X.π γ) Z).submatrix (matrixInProof_73 j) (matrixInProof_73 j) = castMatrixMatrix ℝ (ρ j γ) (Z.submatrix (matrixInProof_73 j) (matrixInProof_73 j)) := fun γ j Z => by
    rw [castMatrixMatrix, castMatrixMatrix, ← map_inv, ← map_inv, ← (hAckBound γ j).submatrixIdentity (ijImpl j), ← (hAckBound γ⁻¹ j).r (ijImpl j)]
  have b1Impl : ∀ j, evalFinrankIdentity (matrixInProof_73 j) (1 : matrixSymplecticGroup (g + g) ℝ) 1 := fun j => (ofLinearMapToFun g ℝ).map_one ▸ matrixInProof_569 1 j
  refine ⟨?_, ?_, cn.2.image _ (continuousOn_pi.2 fun j => ?_), fun j γ p q => ?_, fun i j Λ hΛ => ?_, fun j => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ j; exact b2Impl j (hH p a)
  · rintro γ _ ⟨p, a, rfl⟩
    refine ⟨_, hc.intermediateFieldAlgebraicNumbers γ γ.2 p a, funext fun j => Eq.trans (congrArg sym ?_) (arithmeticActionEqSym j2Impl _ (b2Impl j (hH p a))).symm⟩
    exact (congrArg (symSubmatrix j) ((X.zMod_5 γ p a).trans ((congrArg _ (idealSpan p a)).trans ((B p a).2.2.1 _ _ (fromBlocksIdentity.2 γ))))).trans ((b _).1 j)
  · simp only [← hπ]
    exact ((submoduleInProof_100 g).continuous_of_finiteDimensional.comp (π j).continuous).comp_continuousOn fun p a =>
      (ContinuousAt.comp (f := fun p : inrIdentitySubmodule G d e => p.2.1) (X.analyticAtGtPolynomial p a).1.continuousAt (by fun_prop)).continuousWithinAt
  · simpa [← (hMatrixIdentity_67 γ j).1, Matrix.one_apply, (ijImpl j).eq_iff] using f4 γ (matrixInProof_73 j p) (matrixInProof_73 j q)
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
      (stabMembership_3 sumBound ht k4 hc cn X {y | y.submatrix (Prod.map (matrixInProof_73 j) (matrixInProof_73 j)) (Prod.map (matrixInProof_73 i) (matrixInProof_73 i)) ∈ Λ} (fun γ y c => by
        have := hΛ γ _ c
        rw [← map_inv, kroneckerMapCast_2, kroneckerMapCast_2, ← ((hMatrixIdentity_67 _ j).kroneckerMapEqTrace (bi _ j).T).submatrixIdentity (i2Impl j), ← ((hMatrixIdentity_67 _ i).kroneckerMapEqTrace (bi _ i).T).r (i2Impl i)] at this
        rw [← map_inv]
        exact this) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩))
    exact (congrArg₂ (· - ·) ((boundedDegreePolynomial j).submatrixIdentity (i2Impl j) _ _) ((boundedDegreePolynomial i).r (i2Impl i) _ _)).subst (motive := (· ∈ submoduleInProof_67 Λ)) k
  · obtain ⟨Z, z1Impl, z2Impl⟩ := rangeMembership_16 hValuationSubringGtPowerSeries mon coreInProof_8 addBound_3 hc cn X
    refine ⟨Z.submatrix (matrixInProof_73 j) (matrixInProof_73 j), fun γ => by rw [← bAImpl, z1Impl γ], ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := z2Impl p hp
    let Ψ : matrixSymplecticGroup (g + g) ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ := ⟨⟨fun t => t.submatrix (matrixInProof_73 j) (matrixInProof_73 j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have t := matrixInProof_569 (fun _ => x) j
    have k : Ψ _ ∈ U := (v (fromBlocksSubmatrix fun _ => x)).symm ▸ sum_mem (S := U.comap Ψ) fun γ a => Submodule.smul_mem _ _ (by
      obtain ⟨δ, rfl⟩ := u γ a
      exact ((bAImpl δ j _).trans (congrArg _ t.1)).symm.subst (motive := (· ∈ U)) (hU _ x hx))
    rw [← (rangeInProof_5 p hp j).1]
    exact (congrArg₂ (· - ·) (t.r (ijImpl j) _ _) (t.submatrixIdentity (ijImpl j) _ _)).subst (motive := (· ∈ U)) k

end OptimalSubvarieties.ThetaGaloisOrbits
