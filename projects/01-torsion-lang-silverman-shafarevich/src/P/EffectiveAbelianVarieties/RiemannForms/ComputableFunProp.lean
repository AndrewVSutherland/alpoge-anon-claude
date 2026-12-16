import P.EffectiveAbelianVarieties.RiemannForms.CEqOne
import P.EffectiveAbelianVarieties.RiemannForms.ComputableMatrixConditionCondition
import P.EffectiveAbelianVarieties.RiemannForms.FactorialComputableFactorial

namespace ExplicitAbelianVarieties

open Matrix

section
variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ} {j' : Matrix κ' κ' ℝ}
  {E : Matrix κ κ ℤ} {g h d k t : ℕ} {P : Matrix (Fin g) κ ℂ} {P' : Matrix (Fin h) κ' ℂ}

omit [DecidableEq κ] in
private theorem BijectiveCondition.xEqY_23 (p : BijectiveCondition P j) {ι : Type} {X Y : Matrix κ ι ℤ}
    (e : P * X.map ((↑) : ℤ → ℂ) = P * Y.map ((↑) : ℤ → ℂ)) : X = Y :=
  Matrix.map_injective (Int.cast_injective (α := ℝ)) (p.equivEqZero (by
    change _ * Matrix.map (Matrix.map _ _) _ = _ * Matrix.map (Matrix.map _ _) _
    rwa [altEq, altEq]))

omit [DecidableEq κ'] in
private theorem BijectiveCondition.isUnitEqFinsupp (p : BijectiveCondition P j) (p' : BijectiveCondition P' j') {T : Matrix (Fin h) (Fin g) ℂ}
    (hT : ∀ m : κ → ℤ, ∃ m' : κ' → ℤ, P' *ᵥ (fun i => (m' i : ℂ)) = T *ᵥ P *ᵥ fun i => (m i : ℂ)) :
    ∃ a : Matrix κ' κ ℤ, P' * a.map ((↑) : ℤ → ℂ) = T * P ∧ a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ) := by
  choose m hm using fun a => hT (Pi.single a 1)
  have he : P' * (Matrix.of fun a b => m b a).map ((↑) : ℤ → ℂ) = T * P := by
    ext a b
    have := congrFun (hm b) a
    rw [mulVec_mulVec] at this
    simpa [mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply] using this
  refine ⟨_, he, p'.equivEqZero ?_⟩
  rw [ofRealIdentity_12, ofRealIdentity_12, altEq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, p'.1,
    Matrix.smul_mul, he, Matrix.mul_assoc, p.1, Matrix.mul_smul]

private theorem MatrixTraceCondition_2.actionInProof (H : MatrixTraceCondition_2 j d) (e : d ∣ k) : MatrixTraceCondition_2 j k := fun φ => by
  obtain ⟨c, rfl⟩ := e
  obtain ⟨b, hb⟩ := H (c • φ)
  exact ⟨b, fun a => by rw [hb]; simp [mul_assoc]⟩

private theorem MatrixAlternatingPosDefComplexData.actionInProof (H : MatrixAlternatingPosDefComplexData j E d) (e : d ∣ k) : MatrixAlternatingPosDefComplexData j E k := by
  obtain ⟨c, rfl⟩ := e
  obtain ⟨E', hE⟩ := H.exponent
  exact ⟨H.alternating, H.positive, c • E', by rw [smul_mul_assoc, hE, smul_smul, mul_comm]⟩

private theorem MatrixSquareAlternatingBlockData.adjointNorm (hE : MatrixSquareAlternatingBlockData j E) (hκ : Fintype.card κ ≤ t) (hS : SubringMatrixAddSubgroupCondition j E t) :
    MatrixTraceCondition_2 j (RealInnerProductSpaceRealInnerSmulTheory.factorialInProof_25 (t * t)) := fun φ => by
  obtain ⟨F, adjoint, norm⟩ := hE.adjointEqAdj
  have submoduleMvPolynomial_4 : F.MatrixCondition_6 (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀, (AddSubgroup.mem_map_iff_mem (f := (subringMatrix j).subtype.toAddMonoidHom) Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_), rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨χ, hχ⟩ := submoduleMvPolynomial_4.isIntegralDistinct_2 (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) φ
  refine ⟨F.adjoint χ, fun a => ?_⟩
  have inv : (E⁻¹)ᵀ = -E⁻¹ := by
    rw [transpose_nonsing_inv, hE.alternating]
    exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ hE.hMulIdentity_2])
  have symm : ((χ : Matrix κ κ ℤ) * (E⁻¹ * (a : Matrix κ κ ℤ)ᵀ * E)).trace =
      ((a : Matrix κ κ ℤ) * (E⁻¹ * (χ : Matrix κ κ ℤ)ᵀ * E)).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, inv, hE.alternating,
      mul_neg, neg_mul_neg, mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  have polar := norm_add_sq_real (F.embed a) (F.embed χ)
  rw [← map_add, norm, norm, norm, hχ] at polar
  simp only [traceInProof_2, Subring.coe_add, transpose_add, mul_add, add_mul, trace_add, symm] at polar
  rw [adjoint]
  refine Int.cast_injective (α := ℝ) ?_
  push_cast at polar ⊢
  linarith

private theorem MatrixTraceCondition_2.downCastIdentity (H : MatrixTraceCondition_2 j' d) {A : Matrix κ κ' ℤ} {B : Matrix κ' κ ℤ} (AB : A * B = 1)
    (hA : A.map ((↑) : ℤ → ℝ) * j' = j * A.map ((↑) : ℤ → ℝ)) (hB : B.map ((↑) : ℤ → ℝ) * j = j' * B.map ((↑) : ℤ → ℝ)) :
    MatrixTraceCondition_2 j d := fun φ => by
  have down : ∀ x : subringMatrix j', A * x.1 * B ∈ subringMatrix j := fun x => iffSubringMemComap.1 <| by
    rw [ComplexCondition_2, castIdentity_2, castIdentity_2, Matrix.mul_assoc, hB, Matrix.mul_assoc, ← Matrix.mul_assoc _ j',
      iffSubringMemComap.2 x.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA]
    simp only [Matrix.mul_assoc]
  have up : ∀ x : subringMatrix j, B * x.1 * A ∈ subringMatrix j' := fun x => iffSubringMemComap.1 <| by
    rw [ComplexCondition_2, castIdentity_2, castIdentity_2, Matrix.mul_assoc, hA, Matrix.mul_assoc, ← Matrix.mul_assoc _ j,
      iffSubringMemComap.2 x.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB]
    simp only [Matrix.mul_assoc]
  obtain ⟨b, hb⟩ := H (φ.comp (AddMonoidHom.mk' (fun x => ⟨_, down x⟩) fun x y =>
    Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])))
  refine ⟨⟨_, down b⟩, fun a => ?_⟩
  have e : (⟨_, down ⟨_, up a⟩⟩ : subringMatrix j) = a := Subtype.ext <| by
    simp only [Matrix.mul_assoc, AB, Matrix.mul_one]
    rw [← Matrix.mul_assoc, AB, Matrix.one_mul]
  refine Eq.trans ?_ ((hb ⟨_, up a⟩).trans (congrArg (fun x => (d : ℤ) * φ x) e))
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm B]
  simp only [Matrix.mul_assoc]

private theorem MatrixSquareAlternatingBlockData.preimageImpl {j' : Matrix κ κ ℝ} (hE : MatrixSquareAlternatingBlockData j' E) {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0)
    (ElimCardValuationSubringCondition : D * C = k • 1) (InlPolynomialCondition : C * D = k • 1) (hC : C.map (↑) * j = j' * C.map (↑)) :
    MatrixAlternatingPosDefComplexData j (Cᵀ * E * C) (k * k) := by
  refine ⟨?_, ?_, D * E⁻¹ * Dᵀ, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hE.alternating, neg_mul, mul_neg, mul_assoc]
  · have inj : Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y e => by
      have e' := congrArg (D.map ((↑) : ℤ → ℝ) *ᵥ ·) e
      have c : (k • (1 : Matrix κ κ ℤ)).map ((↑) : ℤ → ℝ) = k • 1 :=
        (map_nsmul (Int.castRingHom ℝ).mapMatrix k 1).trans (by rw [map_one])
      simp only [mulVec_mulVec, ← castIdentity_2, ElimCardValuationSubringCondition, c, smul_mulVec, one_mulVec] at e'
      exact nsmul_right_injective k₀ e'
    have := hE.positive.conjTranspose_mul_mul_same inj
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← hC, transpose_mul, ← transpose_map,
      mul_assoc, mul_assoc, ← castIdentity_2, ← castIdentity_2, ← mul_assoc] at this
  · rw [mul_assoc Cᵀ, mul_assoc _ Dᵀ, ← mul_assoc Dᵀ, ← transpose_mul, InlPolynomialCondition, transpose_smul, transpose_one, smul_one_mul,
      mul_smul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ hE.hMulIdentity_2, ElimCardValuationSubringCondition, smul_smul]

private theorem MatrixAddSubgroupCondition.adjointNorm {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ} (f : MatrixAddSubgroupCondition Λ Ω)
    (p : BijectiveCondition P j) (weierstrassPIdentity : ∀ z, z ∈ Λ ↔ ∃ m : κ → ℤ, z = P *ᵥ fun i => (m i : ℂ)) {j'}
    (p' : BijectiveCondition (matrixInProof_84 Ω) j') (H : MatrixTraceCondition_2 j' d) : MatrixTraceCondition_2 j d := by
  obtain ⟨-, N, Q, hMulIdentity_112, hQ, hN⟩ := f
  obtain ⟨A, hA, submoduleSubfield_3⟩ := p'.isUnitEqFinsupp p (T := Q) fun m =>
    ((weierstrassPIdentity _).1 (hQ _ (latticeIff.2 ⟨m, rfl⟩))).imp fun _ => Eq.symm
  obtain ⟨B, hB, linearIndependentInProof_56⟩ := p.isUnitEqFinsupp p' (T := N) fun m => latticeIff.1 ((hN _).1 ((weierstrassPIdentity _).2 ⟨m, rfl⟩))
  refine H.downCastIdentity (p.xEqY_23 ?_) submoduleSubfield_3 linearIndependentInProof_56
  rw [castIdentity_2, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hMulIdentity_112,
    Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mul, Matrix.mul_one]

private theorem MatrixDetCondition_5.existsIsUnitDet {Λ : AddSubgroup (Fin g → ℂ)} (c : MatrixDetCondition_5 Λ k) (k₀ : k ≠ 0)
    {P : Matrix (Fin g) (ComplexCarrier g) ℂ} {j} (p : BijectiveCondition P j)
    (weierstrassPIdentity : ∀ z, z ∈ Λ ↔ ∃ m : ComplexCarrier g → ℤ, z = P *ᵥ fun i => (m i : ℂ)) : ∃ E, MatrixAlternatingPosDefComplexData j E (k * k) := by
  obtain ⟨Ω, N, mvPowerSeriesPderiv, N₀, h₁, h₂⟩ := c
  obtain ⟨j', p', pr⟩ := existsMatrixOfReal mvPowerSeriesPderiv
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨C, hC, hLinearMapEqInfLeLeft⟩ := p.isUnitEqFinsupp p' (T := N⁻¹) fun m => latticeIff.1 (h₁ _ ((weierstrassPIdentity _).2
    ⟨m, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩))
  obtain ⟨D, hD, -⟩ := p'.isUnitEqFinsupp p (T := k • N) fun m =>
    ((weierstrassPIdentity _).1 (h₂ _ (latticeIff.2 ⟨m, rfl⟩))).imp fun _ e => e.symm.trans (smul_mulVec _ _ _).symm
  have c : (k • (1 : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ)).map ((↑) : ℤ → ℂ) = k • 1 :=
    (map_nsmul (Int.castRingHom ℂ).mapMatrix k 1).trans (by rw [map_one])
  refine ⟨_, pr.preimageImpl (D := D) k₀ (p.xEqY_23 ?_) (p'.xEqY_23 ?_) hLinearMapEqInfLeLeft⟩
  · rw [castIdentity_2, ← Matrix.mul_assoc, hD, Matrix.mul_assoc, hC, c, Matrix.smul_mul,
      mul_nonsing_inv_cancel_left _ _ u, Matrix.mul_smul, Matrix.mul_one]
  · rw [castIdentity_2, ← Matrix.mul_assoc, hC, Matrix.mul_assoc, hD, c, Matrix.smul_mul, Matrix.mul_smul,
      nonsing_inv_mul_cancel_left _ _ u, Matrix.mul_smul, Matrix.mul_one]

end

theorem computableFunProp {β : ℕ → ℕ} (hβ : Computable β) (s : ComputableMatrixCondition_2 β) : ComputableComplexCondition β := by
  obtain ⟨S, hS, s⟩ := s
  obtain ⟨H, hH, f⟩ := mulEqFactorial
  let t : ℕ → ℕ := fun n => S n + 16 * β n
  have ht : Computable t := by fun_prop
  have hs : Computable fun n => t n * t n := ComputableAlgebraicNumbers.affineHeightIdeal.mul ht ht
  have hk : Computable fun n => (H (t n)).factorial := ComputableAlgebraicNumbers.affineHeightIdeal.instFactorialMax (hH.comp ht)
  refine ⟨fun n => (t n * t n).factorial * (t n * t n * (t n * t n) + 1) ^ (t n * t n) +
    (H (t n)).factorial * (H (t n)).factorial, ComputableAlgebraicNumbers.affineHeightIdeal.add (ComputableAlgebraicNumbers.affineHeightIdeal.mul (ComputableAlgebraicNumbers.affineHeightIdeal.instFactorialMax hs)
      (ComputableAlgebraicNumbers.affineHeightIdeal.pow (ComputableAlgebraicNumbers.affineHeightIdeal.add (ComputableAlgebraicNumbers.affineHeightIdeal.mul hs hs) (.const 1)) hs)) (ComputableAlgebraicNumbers.affineHeightIdeal.mul hk hk),
    fun n K _ A e g F hb hd hK good => ?_⟩
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, mapsToIdentity, span⟩ := s n K A _ _ _ _ hb hd hK good F.parameterExp
  obtain ⟨j', powEqU, pr⟩ := existsMatrixOfReal fac.1
  obtain rfl : j = j' := mapsToIdentity.equivEqZero (mapsToIdentity.1.trans powEqU.1.symm)
  have card : Fintype.card (Fin (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A) ⊕ Fin (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A)) ≤ t n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact le_add_left (by omega)
  replace span : SubringMatrixAddSubgroupCondition j (-J _ ℤ) (t n) := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (Nat.le_add_right _ _)))) h.2⟩
  exact ⟨(fac.adjointNorm F.periodComplex F.kernel mapsToIdentity (pr.adjointNorm card span)).actionInProof
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)),
    ((fac.altPos mapsToIdentity (Nat.factorial_ne_zero _) (f _ j _ _ card pr span)).existsIsUnitDet
      (Nat.factorial_ne_zero _) F.periodComplex F.kernel).imp
      fun E h => h.actionInProof (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

end ExplicitAbelianVarieties
