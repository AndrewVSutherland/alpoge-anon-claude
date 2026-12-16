import P.SpecialClosureComplexity.AdicGaloisRepresentations.CommuteTor

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.GaloisRepresentations.subgroupInProof_6
open Matrix PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition Module Filter NumberField
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast canonicalHeights_3 CoreConditionGeneralPosition EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (valuationSubringInProof subringInProof_5)
open InvariantKernel (matrixInProof_8)
open A (normIff normBoundInProof_3 adjugateMatrixIffNorm adjoinLeSubmodule normalizerIffMul iffAndCongrLeftMulVecMulVec submatrixIdentity_3 addLeMax_4)
open B (matrixIff_2 existsNumberFieldFinrank)
variable {l : ℕ} [Fact l.Prime] {D : Dt} {𝔱 V : CoeffConstantZeroCondition D.n} {N d : ℕ} {z : MatrixMvPolynomialCondition D.n ℤ} {f : Polynomial ℤ}

theorem valuationEqOne_17 (h : ¬ l ∣ N) : ‖(N : ℚ_[l])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Fact.out : l.Prime).coprime_iff_not_dvd.2 h)
theorem submoduleInProof_36 (h : EvalPderivCondition D 𝔱 N z f d) (n : ¬ l ∣ d) : ComapIdentitySubmoduleCondition_2 D.L (submoduleMatrixProjectiveVarieties (zeroLocusGt z) : MatrixMvPolynomialCondition D.n ℚ_[l]) := by
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simpa [submoduleMatrixProjectiveVarieties, zeroLocusGt] using Padic.norm_int_le_one (z i), ?_, f, h.mNePolynomial.1, ?_, ?_⟩
  · rw [leAntisymmKerEq h]
    exact powBoundInProof_125 (S := (Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] (submoduleMatrixProjectiveVarieties (zeroLocusGt z))}).toSubmodule.comap (matrixInProof_14 D.L ℚ_[l])) fun x m => by
      show ad D.L ℚ_[l] (submoduleMatrixProjectiveVarieties x) ∈ Algebra.adjoin _ _
      rw [addGt_7, addGt_7]; exact GaloisRepresentations.B.kMembership (Rat.castHom ℚ_[l]) ((h.ker x).2 m)
  · rw [show ad D.L ℚ_[l] (submoduleMatrixProjectiveVarieties (zeroLocusGt z)) = (adjoinEqA ℚ_[l]).toIntAlgHom (ad D.L ℤ z) from
      ((algebraMapIdentity_2 (Int.castRingHom ℚ_[l]) z).trans (congrArg _ (funext fun i => (Rat.cast_intCast _).symm))).symm,
      Polynomial.aeval_algHom_apply, h.mNePolynomial.2.2.2.1, map_zero]
  · obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.1 h.valuationBound_5.2.2
    refine ⟨Polynomial.C (d : ZMod l)⁻¹ * u.map (Int.castRingHom _), Polynomial.C (d : ZMod l)⁻¹ * v.map (Int.castRingHom _), ?_⟩
    rw [Polynomial.derivative_map, mul_assoc, mul_assoc, ← mul_add, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, e,
      Polynomial.map_natCast, ← Polynomial.C_eq_natCast, ← map_mul, inv_mul_cancel₀ (mt (ZMod.natCast_eq_zero_iff _ _).1 n), map_one]
theorem addGtSubMem {x : MatrixMvPolynomialCondition D.n ℚ} (h : ∀ b ∈ V, ad D.L ℚ x *ᵥ b ∈ V) : submoduleMatrixProjectiveVarieties x ∈ inlEqMvPolynomial D.L (flipCondition l V) := normalizerIffMul.2 (addGt_7 (l := l) x ▸ canonicalHeightsMembership h)
theorem inlGtInr (s : D.Sub V) (h : D.MatrixSubmoduleCondition V N) (n : ¬ l ∣ N) : ∃ π, diagonalFMembership D.L π (flipCondition l V) := by
  obtain ⟨P, p⟩ := AdelicGaloisAction.existsSingleMatrixIff h
  have inlInr_2 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p.1.ne'
  obtain ⟨π, e⟩ : ∃ π, π = (N : ℚ)⁻¹ • isAlgebraicIff P := ⟨_, rfl⟩
  have a : ∀ x, π *ᵥ x ∈ V ∧ x - π *ᵥ x ∈ AdelicGaloisAction.matrixInProof_78 D V := fun x => let ⟨u, v⟩ := (AdelicGaloisAction.matrixIff_13.1 p).2 ((N : ℚ)⁻¹ • x)
    ⟨by rwa [e, smul_mulVec, ← mulVec_smul], by
      rwa [sub_mulVec, smul_mulVec, one_mulVec, smul_inv_smul₀ inlInr_2, mulVec_smul, ← smul_mulVec, show _ • AdelicGaloisAction.isAlgebraicIff P = π from e.symm] at v⟩
  have b : ∀ x ∈ V, π *ᵥ x = x := fun x m => (sub_eq_zero.1 (AdelicGaloisAction.matrixLeBot p ⟨sub_mem m (a x).1, (a x).2⟩)).symm
  have c : ∀ x y, x ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ π *ᵥ y = (π *ᵥ x) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ π *ᵥ y := fun x y => by
    have := AdelicGaloisAction.matrixIff_16.1 (a x).2 _ (a y).1
    rwa [AdelicGaloisAction.lamNeZero_2, sub_dotProduct, sub_eq_zero] at this
  refine ⟨idealEqFinrank ℚ_[l] π, (normIff zero_le_one).2 ?_, (map_mul _ _ _).symm.trans (congrArg _ (ext_iff_mulVec.2 fun x =>
    (mulVec_mulVec _ _ _).symm.trans (b _ (a x).1))), ?_, le_antisymm ?_ (powBoundInProof_125 fun x m => ⟨submoduleMatrixProjectiveVarieties x, (canonicalHeightsIdentity π x).trans (congrArg _ (b x m))⟩),
    fun x m => normalizerIffMul.1 (powBoundInProof_125 (fun x m => addGtSubMem (s x m)) m)⟩
  · rw [e, matrixSubIdentityEq, norm_smul, Rat.cast_inv, Rat.cast_natCast, norm_inv, valuationEqOne_17 n, inv_one, one_mul]; exact instMaxInProof_2 P
  · rw [← mapMatrixIdentity_6 (Rat.castHom ℚ_[l]), ← invPowEq, ← map_mul, ← map_mul]
    refine congrArg _ (mvPolynomialIdentity_4 fun x y => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, c, traceIdentityTraceMulCommEq, c, traceIdentityTraceMulCommEq]
  · rintro _ ⟨x, rfl⟩
    exact iffSubmoduleSubsetSpan.2 fun φ => (E7.castHomIdentity_2 φ π x).symm ▸ (a _).1
theorem finiteDimensionalLeNatDegree (m : f.Monic) (S : Finset ℂ) (h : ∀ z ∈ S, Polynomial.aeval z f = 0) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set ℂ)) ∧
    finrank ℚ (IntermediateField.adjoin ℚ (S : Set ℂ)) ≤ f.natDegree ^ S.card := by
  have i : ∀ z, Polynomial.aeval z f = 0 → IsIntegral ℚ (z : ℂ) := fun z p => IsIntegral.tower_top (R := ℤ) ⟨f, m, p⟩
  refine ⟨IntermediateField.finiteDimensional_adjoin fun z p => i z (h z p), ?_⟩
  induction S using Finset.cons_induction with
  | empty => rw [Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot]; simp
  | cons z S n ih =>
    rw [Finset.coe_cons, Set.insert_eq, IntermediateField.adjoin_union, Finset.card_cons, pow_succ']
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ (ih fun x p => h x (by simp [p])))
    rw [IntermediateField.adjoin.finrank (i z (h z (by simp)))]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ z (m.map (algebraMap ℤ ℚ)) (by
      rw [Polynomial.aeval_map_algebraMap]; exact h z (by simp)))).trans Polynomial.natDegree_map_le
theorem detIdentity_2 (h : EvalPderivCondition D 𝔱 N z f d) : let F := IntermediateField.adjoin ℚ (f.rootSet ℂ)
    FiniteDimensional ℚ F ∧ finrank ℚ F ≤ (D.n + 1) ^ (D.n + 1) ∧ (∀ σ : valuationSubringArithmeticAction, ∀ x ∈ f.rootSet ℂ, σ x ∈ f.rootSet ℂ) ∧ ∀ σ : valuationSubringArithmeticAction, ∀ x ∈ F, σ x ∈ F := by
  obtain ⟨a, b⟩ := finiteDimensionalLeNatDegree h.mNePolynomial.1 (f.rootSet_finite ℂ).toFinset fun z p => Polynomial.aeval_eq_zero_of_mem_rootSet (by simpa using p)
  rw [Set.Finite.coe_toFinset] at a b
  have r : ∀ σ : valuationSubringArithmeticAction, ∀ x ∈ f.rootSet ℂ, σ x ∈ f.rootSet ℂ := fun σ x p => Polynomial.rootSet_mapsTo σ.toRingHom.toIntAlgHom p
  refine ⟨a, b.trans ((Nat.pow_le_pow_left h.mNePolynomial.2.1 _).trans (Nat.pow_le_pow_right (by omega) ?_)), r, fun σ =>
    (IntermediateField.adjoin_le_iff (T := .comap σ.toRingHom.toRatAlgHom (.adjoin ℚ (f.rootSet ℂ)))).2 fun x p =>
      show σ x ∈ IntermediateField.adjoin ℚ _ from IntermediateField.subset_adjoin ℚ _ (r σ x p)⟩
  exact (Set.ncard_eq_toFinset_card _ _).ge.trans ((f.ncard_rootSet_le ℂ).trans h.mNePolynomial.2.1)
theorem powIdentity_19 {C : D.BaseBaseIsAlgebraicYData} {y t p} {v : MatrixSubmoduleArithmeticAction p} {E x w δ₀} (st : ValuationConditionLieCondition) (G : subgroupInProof_4 D y V t N) (h : SubAevalIdentityCondition C y V t v E x w 𝔱 δ₀) :
    𝔱 ⊔ aevalIdentity_2 D V = aevalIdentity_2 D V ⊔ algebraMapIdentity_3 D V t ∧ ∀ a ∈ 𝔱, ∀ b ∈ aevalIdentity_2 D V, ad D.L ℚ a *ᵥ b ∈ aevalIdentity_2 D V := by
  obtain ⟨-, _, _, _, _, _, -, k, u⟩ := h
  obtain ⟨s1, s2, -⟩ := st D V y G.evalInProof_2.1.1
  refine ⟨le_antisymm (sup_le u.2.1 le_sup_left) (sup_le le_sup_right (le_sup_of_le_left fun c m => (k.tor.2.1 c).2 fun a i => ?_)),
    fun a i b j => ?_⟩ <;> obtain ⟨s, p, c', q, rfl⟩ := Submodule.mem_sup.1 (u.2.1 i) <;> rw [addIdentity_2, add_mulVec]
  · rw [cenIff.1 (s2.ge m.1) s p, G.fullEqSingle.2.2 c' q c m.2, add_zero]
  · rw [mulVecDotProductEq c', cenIff.1 (s2.ge q.1) b j, neg_zero, add_zero]; exact s1.1.2.1 s p b j

end PureShimura.GaloisRepresentations.subgroupInProof_6
