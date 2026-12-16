import P.IntegralShimuraModels.FrobeniusCongruences.StatementEqProofType
import P.IntegralShimuraModels.FrobeniusCongruences.FixedFieldMemIcc
import P.PureShimuraVarieties.HermitianSymmetricDomains.EvalIff
import P.IntegralShimuraModels.FrobeniusCongruences.ReprConsVal

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusCongruences.addSubgroupLam
open Matrix PureShimura.GradedRingModels PureShimura.HeckeFrobenius PureShimura.L
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv ContainsSpecialLinearImpl isAlgebraicIff idealEqFinrank algebraicIndependentEqZero DimFinrankCondition)
open PureShimura.IntegralExpansions

section
variable {P Q : ∀ p, valuationSubringInProof p → Prop} {a : ℂ}
theorem impMulPos (h : expAevalIdentity P) (k : ∀ p v, p.Prime → P p v → Q p v) : expAevalIdentity Q :=
  h.imp fun _ a => ⟨a.1, fun p c d V l l' => k p _ c (a.2 p c d V l l')⟩
theorem maxGt_2 (h : expAevalIdentity P) (k : expAevalIdentity Q) : expAevalIdentity fun p v => P p v ∧ Q p v :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l l' => ⟨b p i (mt (·.mul_right N) j) V l l', d p i (mt (·.mul_left M) j) V l l'⟩⟩
theorem factorialPosNotLeLt (N : ℕ) : expAevalIdentity fun p _ => N < p := ⟨_, N.factorial_pos, fun _ c d _ _ _ => not_le.1 (mt c.dvd_factorial.2 d)⟩
theorem ofFiniteProdPosGt {ι : Type} [Finite ι] {P : ι → ∀ p, valuationSubringInProof p → Prop} (h : ∀ i, expAevalIdentity (P i)) : expAevalIdentity fun p v => ∀ i, P i p v := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l l' i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l l'⟩
theorem isFractionRingIsAlgebraicIffMem_3 (h : a ∈ AlgebraicNumbersImpl) : expAevalIdentity fun _ v => a ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 h)).exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p a b V _ l => ?_⟩
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  have := le1Impl (v := ⟨V, l⟩) (show algebraMap V ℂ y ∈ V from y.2)
  rw [e, zsmul_eq_mul, map_mul, valuationEqOne_37 a (mt Int.natCast_dvd.1 b), one_mul] at this
  exact xMembership_8 this
theorem toSubringGt {l m : Type} [Finite l] [Finite m] {A : Matrix l m ℂ} (h : ColDetAbsoluteValueColData AlgebraicNumbersImpl.toSubalgebra.toSubring A) : expAevalIdentity fun _ v => ColDetAbsoluteValueColData v.V.toSubring A :=
  ofFiniteProdPosGt fun i => ofFiniteProdPosGt fun j => isFractionRingIsAlgebraicIffMem_3 (h i j)
theorem toSubringInProof_9 {n : ℕ} {S : Set (FlipCondition n ℚ)} {X} (h : X ∈ Submodule.span ℚ S) : expAevalIdentity fun _ v => ∀ A B : FlipCondition n ℂ,
    (∀ s ∈ S, ColDetAbsoluteValueColData v.V.toSubring (A * idealEqFinrank s * B)) → ColDetAbsoluteValueColData v.V.toSubring (A * idealEqFinrank X * B) := by
  induction h using Submodule.span_induction with
  | mem x m => exact impMulPos (factorialPosNotLeLt 0) fun _ _ _ _ _ _ k => k x m
  | zero => exact impMulPos (factorialPosNotLeLt 0) fun _ _ _ _ _ _ _ _ _ => by simp
  | add x y _ _ a b =>
    refine impMulPos (maxGt_2 a b) fun _ _ _ c A B k => ?_
    rw [show idealEqFinrank (x + y) = idealEqFinrank x + idealEqFinrank y from map_add (Rat.castHom ℂ).mapMatrix x y, mul_add, add_mul]
    exact (c.1 A B k).add (c.2 A B k)
  | smul t x _ a =>
    refine impMulPos (maxGt_2 a (isFractionRingIsAlgebraicIffMem_3 (SubfieldClass.ratCast_mem AlgebraicNumbersImpl t))) fun _ _ _ c A B k => ?_
    rw [show idealEqFinrank (t • x) = (t : ℂ) • idealEqFinrank x from Matrix.ext fun _ _ => Rat.cast_mul _ _, mul_smul_comm, smul_mul_assoc]
    exact (c.1 A B k).smul c.2
end

theorem xMemW_4 {n p : ℕ} [Fact p.Prime] {F : Type} [Field F] [DecidableEq F] (ι : ZMod p →+* F) {ω K : FlipCondition n (ZMod p)} {E E' : FlipCondition n F}
    {a : Fin n → F} (s : F) (i : E' * E = 1) (e : ω.map ι = E * diagonal a * E') (c : Fintype.card {j // a j = s} ≤ 3)
    (subIsSymm : ωᵀ * K = K * ω) (k : K.det ≠ 0) : ∃ W : Submodule (ZMod p) (MatrixMvPolynomialCondition n (ZMod p)), Module.finrank (ZMod p) W ≤ 3 ∧
      (∀ x ∈ W, (∀ y ∈ W, x ⬝ᵥ K *ᵥ y = 0) → x = 0) ∧ ∀ x, ι ∘ (ω *ᵥ x) = s • ι ∘ x → x ∈ W := by
  by_cases h : s ∈ ι.fieldRange
  swap
  · refine ⟨⊥, by simp, fun x m _ => m, fun x q => funext fun j => by_contra fun n => h ⟨(ω *ᵥ x) j / x j, ?_⟩⟩
    rw [map_div₀, div_eq_iff ((map_ne_zero ι).2 n)]
    exact congrFun q j
  obtain ⟨t, rfl⟩ := h
  have i' := mul_eq_one_comm.1 i
  have m : ∀ d d' : Fin n → F, E * diagonal d * E' * (E * diagonal d' * E') = E * diagonal (fun j => d j * d' j) * E' := fun d d' => by
    rw [← diagonal_mul_diagonal]; simp only [mul_assoc]; rw [← mul_assoc E', i, one_mul]
  have o : (ω - t • 1).map ι = E * diagonal (fun j => a j - ι t) * E' := by
    rw [← diagonal_sub, mul_sub, sub_mul, ← e, ← smul_one_eq_diagonal, mul_smul_comm, smul_mul_assoc, mul_one, i']
    ext x y; simp [one_apply, apply_ite ι]
  have pr : ∀ {l : Type} (X : Matrix (Fin n) l (ZMod p)), (ω - t • 1) * X = 0 →
      E * diagonal (fun j => if a j = ι t then 1 else 0) * E' * X.map ι = X.map ι := fun X z => by
    have := congrArg (fun Y : Matrix _ _ _ => (E * diagonal (fun j => (a j - ι t)⁻¹) * E' : Matrix _ _ _) * (Y.map ι : Matrix _ _ F)) z
    simp only [Matrix.map_mul, o, ← Matrix.mul_assoc _ _ (X.map ι), m, Matrix.map_zero _ (map_zero ι), Matrix.mul_zero] at this
    rw [← add_zero (_ * X.map ι), ← this, ← Matrix.add_mul, ← add_mul, ← mul_add, diagonal_add, show diagonal _ = 1 from congrArg _
      (funext fun j => by by_cases q : a j = ι t <;> simp [q, sub_eq_zero]), mul_one, i', Matrix.one_mul]
  refine ⟨LinearMap.ker (ω - t • 1).mulVecLin, ?_, fun x hx q => ?_, fun x q => ?_⟩
  · set W := LinearMap.ker (ω - t • 1).mulVecLin
    let b := Module.finBasis (ZMod p) W
    obtain ⟨g, r⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
    have u := congrArg (fun f => (LinearMap.toMatrix b b f).map ι) r
    simp only [LinearMap.toMatrix_comp b (Pi.basisFun _ _) b, LinearMap.toMatrix_id, Matrix.map_mul, Matrix.map_one _ (map_zero ι) (map_one ι)] at u
    rw [← pr (LinearMap.toMatrix b _ W.subtype) (Matrix.ext fun x y => by
      simpa [mul_apply, LinearMap.toMatrix_apply, mulVec, dotProduct] using congrFun (show (ω - t • 1) *ᵥ _ = 0 from (b y).2) x)] at u
    have := congrArg rank u
    rw [rank_one, Fintype.card_fin] at this
    refine this ▸ (rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)))
    simpa [rank_diagonal] using c
  · have d : LinearMap.ker (ω - t • 1).mulVecLin ⊔ LinearMap.range (ω - t • 1).mulVecLin = ⊤ :=
      Submodule.eq_top_of_disjoint _ _ ((add_comm _ _).trans (LinearMap.finrank_range_add_finrank_ker _)).ge (Submodule.disjoint_def.2 (by
        rintro _ z ⟨y, rfl⟩
        have := pr ((ω - t • 1) * replicateCol Unit y) (by
          rw [← replicateCol_mulVec, ← replicateCol_mulVec]; exact (congrArg _ z).trans replicateCol_zero)
        rw [Matrix.map_mul, ← Matrix.mul_assoc, congrArg (_ * ·) o, m, show diagonal _ = 0 from (congrArg _ (funext fun j => by
          by_cases q : a j = ι t <;> simp [q])).trans diagonal_zero, mul_zero, zero_mul, Matrix.zero_mul, ← Matrix.map_mul] at this
        exact funext fun j => ι.injective ((congrFun₂ this j ()).symm.trans (map_zero ι).symm)))
    refine eq_zero_of_vecMul_eq_zero k (dotProduct_eq_zero _ fun y => ?_)
    obtain ⟨w, hw, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (d.ge (Submodule.mem_top (x := y)))
    rw [← dotProduct_mulVec, mulVec_add, dotProduct_add, q w hw, zero_add, mulVecLin_apply, mulVec_mulVec,
      show K * (ω - t • 1) = (ω - t • 1)ᵀ * K by simp [mul_sub, sub_mul, subIsSymm], ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      show (ω - t • 1) *ᵥ x = 0 from hx, zero_dotProduct]
  · exact funext fun j => ι.injective (by simpa [sub_mulVec, smul_mulVec, sub_eq_zero] using congrFun q j)

variable {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} {ρ : SubmoduleMatrixCondition D 𝔱} {p M d : ℕ} {v : valuationSubringInProof p} {σ : Fin ρ.r} {β β' δ : FlipCondition D.n ℚ} {γ : memPts D.n}
theorem mulIdentity_1134 {R : Type} [CommRing R] {z : FlipCondition D.n R} (h : ∀ t, z * ad D.L R t = ad D.L R t * z) : zᵀ * isKillingDistinct D.L R = isKillingDistinct D.L R * z := by
  have e : ∀ t, ad D.L R (z *ᵥ t) = z * ad D.L R t := fun t => ext_iff_mulVec.2 fun w => by
    rw [mulVecDotProductEq, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductEq t, mulVec_neg]
  exact mvPolynomialIdentity_4 fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, traceIdentity, traceIdentity, e, e, h a, mul_assoc]
theorem castIdentity_12 (ρ : SubmoduleMatrixCondition D 𝔱) (R : Type) [CommRing R] : (ρ.ω.map Int.cast)ᵀ * isKillingDistinct D.L R = isKillingDistinct D.L R * ρ.ω.map Int.cast := by
  have := congrArg (Int.castRingHom R).mapMatrix (mulIdentity_1134 ρ.cenImpl.2.1)
  rw [map_mul, map_mul] at this
  exact this
open AdelicGaloisAction.CastAddHomCompLeftTheory in
theorem mulIdentity_85 (f3Impl : AdelicGaloisAction.hscalarImpl) (d : 3 ∣ M) (h : γ ∈ D.subMembership M) {z : FlipCondition D.n ℤ} (c : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) : γ.1 * z = z * γ.1 := by
  obtain ⟨a, b⟩ := ((canonicalHeights D M).1 γ).1 h
  have k : ∀ z, ElimZeroCondition (fun _ => γ.1) z (γ.1 * z * γ⁻¹.1) := fun z N _ => by rw [← map_mul, ← map_mul, mul_assoc _ _ γ.1, γ.inv_mul, mul_one]
  have := intermediateFieldAdjoinSimpleLeIffEq f3Impl (matrixPosDef D.mem) (u' := fun _ => γ⁻¹.1) (fun _ _ _ _ => AdelicGaloisAction.expSym_3) (fun _ _ => γ.mul_inv ▸ AdelicGaloisAction.expSym_3) (AdelicGaloisAction.expSym_4 d b)
    {z | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z} (fun z c => ⟨matrixIdentity_191 (cardIdentityIdentity_5 c) _, _, fun x => ?_, k z⟩) z c _ (k z)
  · conv_rhs => rw [← this, mul_assoc, γ.inv_mul, mul_one]
  · rw [mul_assoc, L.MvPolynomialIsHomogeneousCondition.fderivIdentity a.1 γ.mul_inv x, ← mul_assoc, mul_assoc _ z, c, ← mul_assoc, a.1, mulVec_mulVec, γ.mul_inv, one_mulVec,
      mul_assoc _ _ z, mul_assoc]
theorem invEqRightInvSubMembershipEq (γ : memPts D.n) : (isAlgebraicIff γ.1)⁻¹ = isAlgebraicIff γ⁻¹.1 := inv_eq_right_inv (idealIdentityIdentity γ).1
theorem subMembershipAddIff (h : γ ∈ D.subMembership M) : DenEqvCondition D D 1 (isAlgebraicIff γ.1) := by
  have k : ∀ γ ∈ D.subMembership M, D.Hom D (isAlgebraicIff γ.1) := fun γ h => ((canonicalHeights D M).2 γ (((canonicalHeights D M).1 γ).1 h).1).2.2
  rw [addIff_2, invEqRightInvSubMembershipEq, Nat.cast_one, one_smul, one_smul]
  exact ⟨one_pos, (idealIdentityIdentity γ).1, k γ h, k _ (inv_mem h), ⟨_, rfl⟩, _, rfl⟩
theorem castIdentity {n : ℕ} (A : FlipCondition n ℤ) : idealEqFinrank (isAlgebraicIff A) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem castInProof_12 {n : ℕ} {S : Subring ℂ} (A : FlipCondition n ℤ) : ColDetAbsoluteValueColData S (idealEqFinrank (isAlgebraicIff A)) := castIdentity A ▸ fun _ _ => intCast_mem S _
theorem eqvIff : β ∈ ρ.H v.V p M σ ↔ DenEqvCondition D D p β ∧ Eqv p M β 1 ∧ Commute β (isAlgebraicIff ρ.ω) ∧
    ColDetAbsoluteValueColData v.V.toSubring ((ρ.ω.map Int.cast - ρ.a σ • 1) * idealEqFinrank β) ∧ ¬ ColDetAbsoluteValueColData v.V.toSubring (idealEqFinrank β) := by
  simp only [ColDetAbsoluteValueColData, not_forall]; rfl
theorem castIdentity_7 (h : Commute β (isAlgebraicIff ρ.ω)) : (ρ.ω.map Int.cast - ρ.a σ • 1) * idealEqFinrank β = idealEqFinrank β * (ρ.ω.map Int.cast - ρ.a σ • 1) := by
  rw [← castIdentity, sub_mul, mul_sub, ← castEqMatrix, ← castEqMatrix, h.eq, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
theorem completionEqU (h : DenEqvCondition D D d β) {z} (c : Commute β z) : Commute β⁻¹ z := show β⁻¹ * z = z * β⁻¹ by
  linear_combination (norm := noncomm_ring) mulEqOne_2 h * z * β⁻¹ - β⁻¹ * z * mulEqOne_3 h - β⁻¹ * c.eq * β⁻¹
theorem mulIdentity_83 (h : DenEqvCondition D D d β) : isKillingDistinct D.L ℂ * idealEqFinrank β⁻¹ = (idealEqFinrank β)ᵀ * isKillingDistinct D.L ℂ := by
  conv_lhs => rw [← (matrixSingle_2 h).isKillingDistinct (mulEqOne_7 h), mul_assoc, mulEqOne_7 h, mul_one]
theorem intCastMemDet {S : Subring ℂ} : ColDetAbsoluteValueColData S (isKillingDistinct D.L ℂ) := fun _ _ => intCast_mem _ _
section
variable (k : (isKillingDistinct D.L ℂ).det⁻¹ ∈ v.V)
include k
theorem toSubringInProof {X : FlipCondition D.n ℂ} (h : ColDetAbsoluteValueColData v.V.toSubring (isKillingDistinct D.L ℂ * X)) : ColDetAbsoluteValueColData v.V.toSubring X := fun i j =>
  intCastMemDet.bindEqAdd (x := fun i => X i j) k (inv_mul_cancel₀ (detNeZero D.mem)) (fun i => h i j) i
theorem eqvIffEqvMem (h : β ∈ ρ.H v.V p M σ) : β⁻¹ ∈ ρ.H v.V p M σ := by
  obtain ⟨a, b, c, e, n⟩ := eqvIff.1 h
  refine eqvIff.2 ⟨addIff a, eqvInProof ?_, completionEqU a c, toSubringInProof k ?_, fun m => n (toSubringInProof k ?_)⟩
  · have := eqvInProof_18 (j := 1) ((pow_one p).symm ▸ (addIff_2.1 a).2.2.2.2.2) b
    rwa [mulEqOne_2 a, mul_one] at this
  · rw [castIdentity_7 (completionEqU a c), ← mul_assoc, mulIdentity_83 a, mul_assoc, show isKillingDistinct D.L ℂ * (ρ.ω.map Int.cast - ρ.a σ • 1) =
      (ρ.ω.map Int.cast - ρ.a σ • 1)ᵀ * isKillingDistinct D.L ℂ by simp [mul_sub, sub_mul, castIdentity_12], ← mul_assoc, ← transpose_mul]
    exact ColDetAbsoluteValueColData.mul (fun i j => e j i) intCastMemDet
  · rw [← invEqRightInvAddIffEq a, mulIdentity_83 (addIff a)]
    exact ColDetAbsoluteValueColData.mul (fun i j => m j i) intCastMemDet
theorem eqvIffToSubring (h : β ∈ ρ.H v.V p M σ) (m : ∀ i, ColDetAbsoluteValueColData v.V.toSubring (idealEqFinrank β⁻¹ * idealEqFinrank (ad D.L ℚ (Pi.single i 1)) * idealEqFinrank β)) : False := by
  refine (eqvIff.1 (eqvIffEqvMem k h)).2.2.2.2 (toSubringInProof k fun i j => ?_)
  have e := m j
  rw [show idealEqFinrank (ad D.L ℚ _) = _ from algebraMapIdentity_2 (Rat.castHom ℂ) _, ← (matrixSingle_2 (addIff h.1)).singleIdentity_3 (mulEqOne_15 h.1),
    show Rat.castHom ℂ ∘ Pi.single j 1 = Pi.single j 1 from funext fun a => by simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]] at e
  rw [show (isKillingDistinct D.L ℂ * idealEqFinrank β⁻¹) i j = Pi.single i 1 ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ idealEqFinrank β⁻¹ *ᵥ Pi.single j 1 by simp [mul_apply, mulVec, dotProduct, Pi.single_apply], traceIdentity]
  refine sum_mem fun y _ => (ColDetAbsoluteValueColData.ad fun z => ?_).mul e y y
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
end
theorem mulMembership_6 (f3Impl : AdelicGaloisAction.hscalarImpl) (d : 3 ∣ M) (g : γ ∈ D.subMembership M) (h : β ∈ ρ.H v.V p M σ) : isAlgebraicIff γ.1 * β ∈ ρ.H v.V p M σ := by
  obtain ⟨a, b, c, e, n⟩ := eqvIff.1 h
  have o : Commute (isAlgebraicIff γ.1) (isAlgebraicIff ρ.ω) := (mulIdentity_7 ..).symm.trans ((congrArg isAlgebraicIff (mulIdentity_85 f3Impl d g ρ.cenImpl.2.1)).trans (mulIdentity_7 ..))
  refine eqvIff.2 ⟨one_mul p ▸ mulApplyOfRealAdd (subMembershipAddIff g) a, eqvE ?_ b, o.mul_left c, ?_, fun m => n ?_⟩
  · simpa only [matrixEqOne_5, one_mul] using eqvInProof_29 (j := 1) ((pow_one p).symm ▸ (addIff_2.1 a).2.2.2.2.1) (eqvInProof_9 (((canonicalHeights D M).1 γ).1 g).2)
  · rw [castEqMatrix, ← mul_assoc, castIdentity_7 o, mul_assoc]; exact (castInProof_12 _).mul e
  · simpa only [← castEqMatrix, ← mul_assoc, ← invEqRightInvSubMembershipEq, mulEqOne_2 (subMembershipAddIff g), one_mul] using (castInProof_12 γ⁻¹.1).mul m
theorem xEqDiagonal (ρ : SubmoduleMatrixCondition D 𝔱) : ∃ (E E' : FlipCondition D.n ℂ) (t : Fin D.n ≃ Fin ρ.r × Fin 3), E' * E = 1 ∧ ColDetAbsoluteValueColData AlgebraicNumbersImpl.toSubalgebra.toSubring E ∧
    ColDetAbsoluteValueColData AlgebraicNumbersImpl.toSubalgebra.toSubring E' ∧ (∀ i j, E i j = ρ.e (t j) i) ∧
      ∀ (X : FlipCondition D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ ρ.e i = l i • ρ.e i) → X = E * diagonal (l ∘ t) * E' := by
  let t := (Pi.basisFun ℂ (Fin D.n)).indexEquiv ρ.e
  let e := ρ.e.reindex t.symm
  let E : FlipCondition D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have r : ∀ j, e j = ρ.e (t j) := ρ.e.reindex_apply _
  have q : ColDetAbsoluteValueColData AlgebraicNumbersImpl.toSubalgebra.toSubring E := fun i j => mem_algebraicClosure_iff.2 (show IsAlgebraic ℚ (e j i) from r j ▸ ρ.alg _ i)
  refine ⟨E, _, t, i, q, fun a j => q.bindEqAdd (x := fun a => e.toMatrix (Pi.basisFun ℂ _) a j) (AlgebraicNumbersImpl.inv_mem q.det)
    (inv_mul_cancel₀ (det_ne_zero_of_left_inverse i)) (fun a => (i' ▸ ColDetAbsoluteValueColData.ackMembership : ColDetAbsoluteValueColData _ (E * _)) a j) a, fun a j => congrFun (r j) a, fun X l h => ?_⟩
  rw [show E * diagonal (l ∘ t) = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans
    (congrFun (show X *ᵥ e j = l (t j) • e j from r j ▸ h _) a).symm), mul_assoc, i', mul_one]
theorem diagonalIff {S : Subring ℂ} {E E' : FlipCondition D.n ℂ} (i : E' * E = 1) (a : ColDetAbsoluteValueColData S E) (a' : ColDetAbsoluteValueColData S E') {l : Fin D.n → ℂ} :
    ColDetAbsoluteValueColData S (E * diagonal l * E') ↔ ∀ j, l j ∈ S := by
  refine ⟨fun h j => ?_, fun h => (a.mul fun x y => ?_).mul a'⟩
  · simpa only [← mul_assoc, i, one_mul, mul_assoc _ E' E, mul_one, diagonal_apply_eq] using (a'.mul h).mul a j j
  · rw [diagonal_apply]; split_ifs; exacts [h x, zero_mem _]

open IsLocalRing in
theorem subgroupEquivEval (f3Impl : AdelicGaloisAction.hscalarImpl) (topSubmodule : ValuationPrimesSubmoduleCondition) (topEquivFin : ZModPrimeCondition) (c3Impl : PrimeZModCondition_9) : mulIdentityEqMatrix := fun D 𝔱 ρ M M0 M3Impl tiImpl => by
  classical
  obtain ⟨E, E', t, i, rangeNatDegree_23, hTor, -, dg⟩ := xEqDiagonal ρ
  have hCastEqDiagonal := dg _ _ ρ.cenImpl.2.2
  have am : ∀ {S : Subring ℂ}, ColDetAbsoluteValueColData S E → ColDetAbsoluteValueColData S E' → ∀ σ, ρ.a σ ∈ S := fun a a' σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (diagonalIff i a a').1 (hCastEqDiagonal ▸ castIdentity ρ.ω ▸ castInProof_12 ρ.ω) _
    rwa [t.apply_symm_apply] at this
  obtain ⟨N, inlInr_2, H⟩ := maxGt_2 (maxGt_2 (factorialPosNotLeLt M) (maxGt_2 (toSubringGt rangeNatDegree_23) (toSubringGt hTor))) (maxGt_2 (maxGt_2 (isFractionRingIsAlgebraicIffMem_3 (AlgebraicNumbersImpl.inv_mem (intCastMemDet (D := D) (S := AlgebraicNumbersImpl.toSubalgebra.toSubring)).det))
    (ofFiniteProdPosGt fun σ => ofFiniteProdPosGt fun τ => isFractionRingIsAlgebraicIffMem_3 (AlgebraicNumbersImpl.inv_mem (AlgebraicNumbersImpl.sub_mem (am rangeNatDegree_23 hTor σ) (am rangeNatDegree_23 hTor τ)))))
      (ofFiniteProdPosGt fun j => toSubringInProof_9 (topSubmodule D M M0 M3Impl tiImpl (Pi.single j 1))))
  refine ⟨N, inlInr_2, fun p hp d V l σ => ?_⟩
  obtain ⟨⟨factorialBound, a, a'⟩, ⟨k, u⟩, sp⟩ := H p hp d V l l
  obtain ⟨v, rfl⟩ : ∃ v : valuationSubringInProof p, v.V = V := ⟨⟨V, l⟩, rfl⟩
  have := Nat.le_of_dvd M0 M3Impl
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using smImpl m h
  refine ⟨fun G _ μ Γ g r => ?_, fun _ d η η' δ co h e c ⟨⟨j, hk⟩, f, q, w⟩ => ?_⟩
  · have auxTerm : ∀ g, μ g⁻¹ = (μ g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
    refine ⟨fun β h => ⟨Set.mem_preimage.2 (auxTerm β ▸ eqvIffEqvMem k h), fun γ m => ?_, by_contra fun n => eqvIffToSubring k h fun j => sp j _ _ ?_⟩, ?_⟩
    · obtain ⟨γ', b, e⟩ := (g γ).1 m
      exact Set.mem_preimage.2 (by rw [map_mul, e]; exact mulMembership_6 f3Impl M3Impl b h)
    · rintro _ ⟨γ, m, rfl⟩
      obtain ⟨x, e⟩ := r γ m
      obtain ⟨γ', -, b⟩ := (g _).1 (by_contra fun o => n ⟨x, (g x).2 ⟨γ, m, e⟩, o⟩)
      rw [map_mul, map_mul, auxTerm, e] at b
      rw [← castEqMatrix, ← castEqMatrix]
      exact (congrArg (fun X => ColDetAbsoluteValueColData _ (idealEqFinrank X)) b).mpr (castInProof_12 _)
    have := Fact.mk hp
    have := charPIsLocalRing (v := v) hp
    let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
    let a₀ := fun τ => (⟨_, am a a' τ⟩ : v.V)
    let E₀ : FlipCondition D.n v.V := of fun x y => ⟨_, a x y⟩
    let E₁ : FlipCondition D.n v.V := of fun x y => ⟨_, a' x y⟩
    have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
    have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
    have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (hCastEqDiagonal.trans (by
      simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
    have detBound : ∀ (R : Type) [CommRing R], (isKillingDistinct D.L R).det = (isKillingDistinct D.L ℤ).det := fun R _ => (Int.cast_det _).symm
    obtain ⟨W, w1Impl, w2Impl, submoduleExpSym⟩ := xMemW_4 ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
      (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
      (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
      ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
        have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
          nu (sub_ne_zero.2 (ρ.cenImpl.1.ne n)) (u _ _) ((isLocalRingIffValuation (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
        exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
      (castIdentity_12 ρ _) (fun z => nu (detNeZero D.mem) k (by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((detBound _).symm.trans z)
        rw [detBound, e, Int.cast_mul, Int.cast_natCast]; exact smImpl (intCast_mem _ m) l))
    obtain ⟨ln, S, s1, s2⟩ := c3Impl _ p _ W (by omega) matrixCastEq w1Impl w2Impl
    have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have matrixInProof_58 : ∀ {B B' : FlipCondition D.n ℤ} {β β'}, isAlgebraicIff B = (p : ℚ) • β → isAlgebraicIff B' = (p : ℚ) • β' → isAlgebraicIff (Bᵀ * isKillingDistinct D.L ℤ * B') = (p ^ 2 : ℚ) • (βᵀ * isKillingDistinct D.L ℚ * β') :=
      fun {B B' β β'} e e' => by
        rw [mulIdentity_7, mulIdentity_7, show isAlgebraicIff Bᵀ = (isAlgebraicIff B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, pow_two]; rfl
    let subalgebraInProof_5 := fun β s => μ β ∈ ρ.H v.V p M σ ∧ ∃ B, isAlgebraicIff B = (p : ℚ) • μ β ∧ expSym (p ^ 2) (Bᵀ * isKillingDistinct D.L ℤ * B) 0 ∧
      ∃ u : MatrixMvPolynomialCondition D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u
    have A : ∀ β, μ β ∈ ρ.H v.V p M σ → ∃ s ∈ S, subalgebraInProof_5 β s := fun β h => by
      obtain ⟨b, -, -, e, n⟩ := eqvIff.1 h
      obtain ⟨-, b1Impl, b2Impl, -, ⟨B, eB⟩, -⟩ := addIff_2.1 b
      have o : Bᵀ * isKillingDistinct D.L ℤ * B = (p : ℤ) ^ 2 • isKillingDistinct D.L ℤ := injectiveInProof_5 (by rw [matrixInProof_58 eB eB, L.MvPolynomialIsHomogeneousCondition.isKillingDistinct b2Impl.1 b1Impl, matrixMapInjectiveEq]; push_cast; rfl)
      let x := fun j i => (B i j : ZMod p)
      have x0 : ∀ j j', x j ⬝ᵥ isKillingDistinct D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
        simpa [mul_apply, mulVec, dotProduct, isKillingDistinct, x, -zsmul_eq_mul] using congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
      have eCImpl : B.map Int.cast = (p : ℂ) • idealEqFinrank (μ β) := (castIdentity B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp)
      have cardSubmodule : ∀ j, x j ∈ W := fun j => submoduleExpSym _ (funext fun y => by
        have := (isLocalRingIffValuation ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
          have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : FlipCondition D.n ℂ) =
              (p : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * idealEqFinrank (μ β) : FlipCondition D.n ℂ) := by
            rw [← mul_smul_comm, ← eCImpl, sub_mul, smul_mul_assoc, one_mul]
          simpa [mul_apply, a₀] using congrFun₂ this y j)) (smImpl (e y j) l))
        simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
      obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
        rw [← mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * idealEqFinrank (μ β) y j by simpa [e] using congrFun₂ eCImpl y j)]
        exact intCast_mem _ _
      obtain ⟨s, m, c, e⟩ := s2 _ (cardSubmodule j) (x0 j j) x1
      choose c' e' using fun j' => ln _ (cardSubmodule j) _ (cardSubmodule j') x1 (x0 j j) (x0 j j') (x0 j' j')
      have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      exact ⟨s, m, h, B, eB, fun y y' => ⟨isKillingDistinct D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
        fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
    have B : ∀ β β' s, subalgebraInProof_5 β s → subalgebraInProof_5 β' s → ColDetAbsoluteValueColData v.V.toSubring (idealEqFinrank ((μ β)⁻¹ * μ β')) := by
      rintro β β' s ⟨h, B, e, b⟩ ⟨-, B', e', b'⟩
      choose Z z using topEquivFin _ p _ B B' s hp (by omega) matrixCastEq (by rintro _ (rfl | rfl); exacts [b, b'])
      have o : isAlgebraicIff (of Z) = (μ β)ᵀ * isKillingDistinct D.L ℚ * μ β' := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
        simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (matrixInProof_58 e e') x y))
      refine toSubringInProof k ?_
      have := castInProof_12 (S := v.V.toSubring) (of Z)
      rwa [o, castEqMatrix, castEqMatrix, show idealEqFinrank (isKillingDistinct D.L ℚ) = isKillingDistinct D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
        show idealEqFinrank (μ β)ᵀ = (idealEqFinrank (μ β))ᵀ from rfl, ← mulIdentity_83 h.1, mul_assoc, ← castEqMatrix] at this
    choose! y hy using fun s (h : ∃ β, subalgebraInProof_5 β s) => h
    refine ⟨S.image y, Finset.card_image_le.trans s1, fun β h => ?_⟩
    obtain ⟨s, m, c⟩ := A β h
    have c' := hy s ⟨β, c⟩
    obtain ⟨γ, b, e⟩ := ratLog hp (Nat.coprime_of_lt_prime M0.ne' factorialBound hp).symm (j := 1) (j' := 1) ((pow_one p).symm ▸ c'.1.1)
      ((pow_one p).symm ▸ h.1) (eqvE c'.1.2.1 (eqvInProof h.2.1)) (B _ _ s c' c) (B _ _ s c c')
    exact ⟨_, Finset.mem_image_of_mem y m, (g _).2 ⟨γ, b, by rw [map_mul, auxTerm, e, ← mul_assoc, mulEqOne_2 c'.1.1, one_mul]⟩⟩
  obtain rfl := inv_eq_right_inv e
  choose x hx using valuationSubringArithmeticAction.existsEqOrNeOneSmul ρ.wt (matrixSingle_2 hk) fun τ => (Submodule.span_le (p := LinearMap.eqLocus (idealEqFinrank δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (comapIdentityIdentity_7 δ _).symm.trans (congrArg comapIdentity ((matrixIdentity_8 δ a).trans (congrArg isAdicCompleteIdeal (f a m))))) (ρ.tor τ)
  have hPowEqDivDiv := dg _ _ hx
  have valuationLtOne_9 : ∀ j, v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) := fun j =>
    w _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (hx j)
  obtain ⟨c1, c2, -⟩ := conj i (w := fun j => if σ = (t j).1 then 1 - ((t j).2.1 : ℤ) else 0) (fun j => by
    have := (t j).2.2
    split_ifs <;> omega) rfl hp a a' hk hPowEqDivDiv fun j => valuationLtOne_9 _
  obtain ⟨-, h1, h2, h3, -⟩ := addIff_2.1 hk
  have q' := eqvInProof_25 (show Eqv p (M * d * d) δ 1 by rwa [mul_assoc, ← pow_two]) (addIff_2.1 h).2.2.2.2.1.choose_spec (addIff_2.1 h).2.2.2.2.2.choose_spec
  rw [mul_one, e] at q'
  have r := (subringInProof_76 (v := v) hp co h).le subringLeToSubring_2
  have r' := (subringInProof_76 (v := v) hp co (addIff h)).le subringLeToSubring_2
  refine eqvIff.2 ⟨powIdentityToSubring hp v co h (addIff h) (addIff_2.2 ⟨hp.pos, h1, h2, h3, addIffPosOfMulPosLeft hp hk c1, addIffPosOfMulPosLeft hp (addIff hk) c2⟩) (matrixEqOne_5.symm ▸ q'), q',
    (c.mul_left ?_).mul_left (completionEqU h c), ?_, fun m => ?_⟩
  · refine Matrix.map_injective (f := (Rat.cast : ℚ → ℂ)) Rat.cast_injective ((castEqMatrix ..).trans (Eq.trans ?_ (castEqMatrix ..).symm))
    exact valuationSubringArithmeticAction.aEqB_2 ρ.e fun j => by simp only [castIdentity, ← mulVec_mulVec, ρ.cenImpl.2.2, hx, mulVec_smul, smul_smul, mul_comm]
  · rw [castEqMatrix, castEqMatrix, ← mul_assoc, ← mul_assoc, castIdentity_7 c, mul_assoc (idealEqFinrank η), dg (_ * idealEqFinrank δ) (fun j => x j * (ρ.a j.1 - ρ.a σ)) fun j => by
      simp only [← mulVec_mulVec, hx, mulVec_smul, sub_mulVec, ρ.cenImpl.2.2, smul_mulVec, one_mulVec, ← sub_smul, smul_smul]]
    refine (r.mul ((diagonalIff i a a').2 fun j => ?_)).mul r'
    by_cases o : σ = (t j).1
    · simp [o]
    · exact mul_mem (xMembership_8 (by simp [valuationLtOne_9, o])) (sub_mem (am a a' _) (am a a' _))
  · have := (r'.mul m).mul r
    rw [← castEqMatrix, ← castEqMatrix, mul_assoc, mul_assoc, mulEqOne_2 h, mul_one, ← mul_assoc, mulEqOne_2 h, one_mul, hPowEqDivDiv, diagonalIff i a a'] at this
    refine nu (Nat.cast_ne_zero.2 hp.ne_zero) (xMembership_8 ?_) l
    simpa [valuationLtOne_9] using le1Impl (this (t.symm (σ, 2)))

end PureShimura.FrobeniusCongruences.addSubgroupLam
