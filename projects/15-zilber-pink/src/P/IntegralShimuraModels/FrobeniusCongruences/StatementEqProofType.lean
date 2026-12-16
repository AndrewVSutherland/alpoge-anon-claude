import P.IntegralShimuraModels.IntegralExpansions.Count

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusCongruences.addSubgroupLam
open Matrix PureShimura.GradedRingModels PureShimura.HeckeFrobenius PureShimura.L
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv ContainsSpecialLinearImpl isAlgebraicIff idealEqFinrank algebraicIndependentEqZero DimFinrankCondition)

theorem mulIdentityEquivPerm {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H k k' : 𝔸} (h : H * H * H = H) (e : k' * k = 1)
    (r : H * (k * H * k') - k * H * k' * H = H - k * H * k') : L.intermediateFieldAlgebraicClosure H k ∧ L.intermediateFieldAlgebraicClosure H k' := by
  obtain ⟨a, b⟩ := linearMapIff h r
  obtain ⟨a', b'⟩ := linearMapIff (mulIdentity_499 e h) (equivPerm r)
  rw [mulIdentity_148 e] at a a'
  rw [mulIdentity_119 e] at b b'
  generalize hq : noncommRing_2 H = q at *
  generalize hr : noncommRing H = s at *
  simp only [L.intermediateFieldAlgebraicClosure, hq, hr]
  exact ⟨⟨by linear_combination (norm := noncomm_ring) q * k * q * e - a * k,
    by linear_combination (norm := noncomm_ring) s * k * s * e - k * s * e - b' * k⟩,
    by linear_combination (norm := noncomm_ring) e * q * k' * q - e * q * k' - k' * a',
    by linear_combination (norm := noncomm_ring) e * s * k' * s - k' * b⟩
def submoduleInProof_6 {n : ℕ} (L : LieLattice n) {A : Type} [CommRing A] (t : A) (q a : FlipCondition n A) (ξ : MatrixMvPolynomialCondition n A) : A :=
  (q * (1 + ad L A (-ξ) + t • ad L A (-ξ) ^ 2) * a * q + (1 - q) * a * (1 - q)).det
theorem nilConsEq_3 {n : ℕ} (L : LieLattice n) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t q a ξ) :
    f (submoduleInProof_6 L t q a ξ) = submoduleInProof_6 L (f t) (q.map f) (a.map f) (f ∘ ξ) := by
  have e : ∀ X : FlipCondition n A, f.mapMatrix (t • X) = f t • f.mapMatrix X := fun X => Matrix.ext fun i j => map_mul f _ _
  simp only [submoduleInProof_6, f.map_det, map_add, map_mul, map_sub, map_one, e, map_pow, matrixMapNegEq, map_neg]
  simp only [RingHom.mapMatrix_apply, algebraMapIdentity_2]
theorem ackMembershipPowTwo {n : ℕ} {L : LieLattice n} {A : Type} [CommRing A] {S : Subring A} {t : A} {ξ} (h : t ∈ S) (x : vanishingIdealMvPolynomial S ξ) :
    ColDetAbsoluteValueColData S (1 + ad L A ξ + t • ad L A ξ ^ 2) := (ColDetAbsoluteValueColData.ackMembership.add (.ad x)).add (pow_two (ad L A ξ) ▸ ((ColDetAbsoluteValueColData.ad x).mul (.ad x)).smul h)

variable {D : Dt} {c : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n} {p d d' d'' : ℕ} {v : valuationSubringInProof p} {g g' δ : FlipCondition D.n ℚ} {ξ finiteIndexInProof : MatrixMvPolynomialCondition D.n ℂ}
variable (c) in
def xiImpl (g : FlipCondition D.n ℚ) : MatrixMvPolynomialCondition D.n ℂ := D.co c (algebraicIndependentEqZero g c)
theorem cbImpl (m : c ∈ D.X) : MvPolynomialValuationCondition D.L (comapIdentity c) := comapIdentity_5 (connectedComponentIn_subset _ _ m)
theorem singleEqAdd (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : homogeneousComponentEqBind D.L (comapIdentity c) *ᵥ ξ = ξ := by
  conv_lhs => rw [← h, mulVec_mulVec, comapIdentityIdentity_5, mulIdentity_212 (cbImpl m), ← comapIdentityIdentity_5, h]
theorem expIdentity (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : ad D.L ℂ ξ ^ 3 = 0 := ((comapIdentityConnectedComponentIn D).2.2 c m).2.1 ξ h
theorem mulEqOne_11 (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : D.e2 ξ * D.e2 (-ξ) = 1 := by
  rw [Dt.e2, Dt.e2, matrixMapNegEq]; exact mulEqOne_20 (expIdentity m h)
theorem addEqMul_10 (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) (h' : D.pm c *ᵥ finiteIndexInProof = finiteIndexInProof) : D.e2 (ξ + finiteIndexInProof) = D.e2 ξ * D.e2 finiteIndexInProof := by
  have k := congrArg (· *ᵥ finiteIndexInProof) (mulIdentity_152 (L := D.L) (comapIdentity c) ξ)
  simp only [sub_mulVec, ← mulVec_mulVec, singleEqAdd m h, singleEqAdd m h', eq_sub_iff_add_eq] at k
  have u := congrArg (· *ᵥ ad D.L ℂ ξ *ᵥ finiteIndexInProof) (cbImpl m)
  simp only [← mulVec_mulVec, ← k, mulVec_add] at u
  have z : ad D.L ℂ ξ *ᵥ finiteIndexInProof = 0 := by linear_combination (norm := module) (6 : ℂ)⁻¹ • u
  have s := mulIdentity_3 (L := D.L) ξ finiteIndexInProof
  rw [z, valueEqZero, eq_comm, sub_eq_zero] at s
  have a := expIdentity (ξ := ξ + finiteIndexInProof) m (by rw [mulVec_add, h, h'])
  have b := expIdentity (ξ := ξ - finiteIndexInProof) m (by rw [mulVec_sub, h, h'])
  have a1 := expIdentity m h
  have b1Impl := expIdentity m h'
  rw [addIdentity_2] at a
  rw [subIdentity] at b
  rw [Dt.e2, Dt.e2, Dt.e2, addIdentity_2]
  generalize ad D.L ℂ ξ = A at *
  generalize ad D.L ℂ finiteIndexInProof = B at *
  have t1 : (6 : ℤ) • (A * B * B) = 0 := by
    linear_combination (norm := noncomm_ring) a + b - 2 * a1 + 4 * s * B + 2 * B * s
  have t2 : (6 : ℤ) • (A * A * B) = 0 := by
    linear_combination (norm := noncomm_ring) a - b - 2 * b1Impl + 4 * A * s + 2 * s * A
  exact addEqMul_5 s (by linear_combination (norm := module) (6 : ℂ)⁻¹ • t1) (by linear_combination (norm := module) (6 : ℂ)⁻¹ • t2)
theorem aMemIntermediateField (ch : N.EqvSymCondition) (m : c ∈ D.X) (h : DenEqvCondition D D d g) : D.pm c *ᵥ xiImpl c g = xiImpl c g ∧
    (L.intermediateFieldAlgebraicClosure (homogeneousComponentEqBind D.L (comapIdentity c)) (idealEqFinrank g⁻¹ * D.e2 (xiImpl c g)) ∧ L.intermediateFieldAlgebraicClosure (homogeneousComponentEqBind D.L (comapIdentity c)) (D.e2 (-xiImpl c g) * idealEqFinrank g)) ∧
    (D.pm c * idealEqFinrank g⁻¹) *ᵥ xiImpl c g = (D.pm c * idealEqFinrank g⁻¹) *ᵥ (Complex.I • comapIdentity c) ∧ submoduleInProof_6 D.L 2⁻¹ (D.pm c) (idealEqFinrank g⁻¹) 0 ≠ 0 := by
  obtain ⟨a, ⟨-, b⟩, e, -⟩ := ((ch D).1 c m).2 (algebraicIndependentEqZero g c) (h.2.1.2 c m)
  change D.pm c *ᵥ xiImpl c g = xiImpl c g at a
  rw [comapIdentityIdentity_2, comapIdentityIdentity_7] at b
  rw [comapIdentityIdentity_5 D (algebraicIndependentEqZero g c), comapIdentityIdentity_7, (matrixSingle_2 h).homogeneousComponentEqBind (mulEqOne_7 h), mulIdentity_148 (mulEqOne_15 h), ← comapIdentityIdentity_5] at e
  have u := (matrixSingle_2 (addIff h)).up (mulEqOne_15 h) b
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulEqOne_15 h, one_mulVec] at u
  have i : idealEqFinrank g⁻¹ * D.e2 (xiImpl c g) * (D.e2 (-xiImpl c g) * idealEqFinrank g) = 1 := by
    rw [mul_assoc, ← mul_assoc (D.e2 _), mulEqOne_11 m a, one_mul, mulEqOne_15 h]
  have r := u.rel (cbImpl m)
  rw [show homogeneousComponentEqBind D.L ((idealEqFinrank g⁻¹ * D.e2 (D.co c (algebraicIndependentEqZero g c))) *ᵥ comapIdentity c) = _ from ((matrixSingle_2 (addIff h)).mul (powThreeMulVecMulVec (expIdentity m a))).homogeneousComponentEqBind i _] at r
  have k := mulIdentityEquivPerm (cbImpl m) (mul_eq_one_comm.1 i) r
  refine ⟨a, k, ?_, fun z => e ?_⟩
  · have s := congrArg (· *ᵥ comapIdentity c) k.1.1
    have w := singleEqAdd m a
    rw [homogeneousComponentEqBind, smul_mulVec, mulVecDotProductEq] at w
    have w' : ad D.L ℂ (xiImpl c g) *ᵥ comapIdentity c = Complex.I • xiImpl c g := by
      conv_rhs => rw [← w, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    have z : D.pm c *ᵥ comapIdentity c = 0 := by simp [comapIdentityIdentity_5, noncommRing_2, homogeneousComponentEqBind, smul_mulVec, add_mulVec, ← mulVec_mulVec, valueEqZero_5]
    simp only [← mulVec_mulVec, sub_mulVec, z, sub_zero, one_mulVec, Dt.e2, add_mulVec, smul_mulVec, pow_two, w', mulVec_smul,
      valueEqZero_5, smul_zero, add_zero, zero_mulVec, mulVec_add, ← comapIdentityIdentity_5] at s ⊢
    rw [eq_neg_of_add_eq_zero_left s, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · have := congrArg ((idealEqFinrank g).det * ·) z
    simp only [submoduleInProof_6, neg_zero, valueEqZero, ← det_mul, mul_zero] at this
    rw [← this]
    refine congrArg _ ?_
    simp only [pow_two, mul_zero, smul_zero, add_zero, mul_one]
    linear_combination (norm := noncomm_ring) -(mulEqOne_7 h * (1 - D.pm c))
theorem solve (hp : p.Prime) {T Y q : FlipCondition D.n ℂ} (t : ColDetAbsoluteValueColData (subringInProof_27 v) T) (y : ColDetAbsoluteValueColData (subringInProof_27 v) Y) (r : ColDetAbsoluteValueColData (subringInProof_27 v) q) (h : vanishingIdealMvPolynomial (subringInProof_27 v) finiteIndexInProof)
    (a : q *ᵥ ξ = ξ) (e : T *ᵥ ξ = T *ᵥ finiteIndexInProof) (n : ¬ v.V.valuation (T * q + Y * (1 - q)).det < 1) : vanishingIdealMvPolynomial (subringInProof_27 v) ξ := by
  have i := (t.mul r).add (y.mul (ColDetAbsoluteValueColData.ackMembership.intermediateFieldGt r))
  have u := (le1Impl (subringLeToSubring_2 i.det)).eq_of_not_lt n
  refine i.bindEqAdd (subringMembership_23 hp i.det u) (inv_mul_cancel₀ fun z => by simp [z] at u) ?_
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, a, one_mulVec, sub_self, mulVec_zero, add_zero, e]
  exact t.inlIdentity h
theorem existsMvPolynomialAeval (ch : N.EqvSymCondition) (m : c ∈ D.X) (hp : p.Prime) (h : DenEqvCondition D D d g) (h' : DenEqvCondition D D d' g') (r : ColDetAbsoluteValueColData (subringInProof_27 v) (D.pm c))
    (i : vanishingIdealMvPolynomial (subringInProof_27 v) (Complex.I • comapIdentity c)) (t : 2⁻¹ ∈ subringInProof_27 v) (a : ColDetAbsoluteValueColData (subringInProof_27 v) (idealEqFinrank g')) (x : vanishingIdealMvPolynomial (subringInProof_27 v) (xiImpl c (g' * g)))
    (n : ¬ v.V.valuation (submoduleInProof_6 D.L 2⁻¹ (D.pm c) (idealEqFinrank g') (xiImpl c (g' * g))) < 1) : vanishingIdealMvPolynomial (subringInProof_27 v) (xiImpl c g) := by
  obtain ⟨b, -, e, -⟩ := aMemIntermediateField ch m h
  have k := (aMemIntermediateField ch m (mulApplyOfRealAdd h' h)).2.1.2.1
  refine solve hp ((r.mul (ackMembershipPowTwo t fun i => neg_mem (x i))).mul a) ((ColDetAbsoluteValueColData.ackMembership.intermediateFieldGt r).mul a) r i b ?_ n
  rw [← comapIdentityIdentity_5, castEqMatrix] at k
  have : D.pm c * D.e2 (-xiImpl c (g' * g)) * idealEqFinrank g' = D.pm c * D.e2 (-xiImpl c (g' * g)) * idealEqFinrank g' * idealEqFinrank g * (D.pm c * idealEqFinrank g⁻¹) := by
    linear_combination (norm := noncomm_ring) k * idealEqFinrank g⁻¹ - D.pm c * D.e2 (-xiImpl c (g' * g)) * idealEqFinrank g' * mulEqOne_7 h
  change (D.pm c * D.e2 (-xiImpl c (g' * g)) * idealEqFinrank g') *ᵥ _ = (D.pm c * D.e2 (-xiImpl c (g' * g)) * idealEqFinrank g') *ᵥ _
  rw [this, ← mulVec_mulVec, e, mulVec_mulVec]
theorem statement_eq_proof_type (ch : N.EqvSymCondition) (m : c ∈ D.X) {S : Subring ℂ} (h : DenEqvCondition D D d g) (h' : DenEqvCondition D D d' g') (u : DenEqvCondition D D d'' δ) (t : 2⁻¹ ∈ S)
    (k : ∀ k, ColDetAbsoluteValueColData S k → L.intermediateFieldAlgebraicClosure (homogeneousComponentEqBind D.L (comapIdentity c)) k → ColDetAbsoluteValueColData S (idealEqFinrank δ⁻¹ * k * idealEqFinrank δ)) (a : ColDetAbsoluteValueColData S (idealEqFinrank g⁻¹)) (a' : ColDetAbsoluteValueColData S (idealEqFinrank g'))
    (x : vanishingIdealMvPolynomial S (xiImpl c g)) (x' : vanishingIdealMvPolynomial S (xiImpl c g')) (z : vanishingIdealMvPolynomial S (idealEqFinrank δ⁻¹ *ᵥ (-xiImpl c g + xiImpl c g'))) : ColDetAbsoluteValueColData S (idealEqFinrank (δ⁻¹ * (g⁻¹ * g') * δ)) := by
  obtain ⟨b, ⟨e, -⟩, -⟩ := aMemIntermediateField ch m h
  obtain ⟨b', ⟨-, e'⟩, -⟩ := aMemIntermediateField ch m h'
  have := ((k _ (a.mul (ackMembershipPowTwo t x)) e).mul (ackMembershipPowTwo (L := D.L) t z)).mul (k _ ((ackMembershipPowTwo t fun i => neg_mem (x' i)).mul a') e')
  have s : D.e2 (idealEqFinrank δ⁻¹ *ᵥ (-xiImpl c g + xiImpl c g')) = idealEqFinrank δ⁻¹ * (D.e2 (-xiImpl c g) * D.e2 (xiImpl c g')) * idealEqFinrank δ := by
    rw [← addEqMul_10 m (by rw [mulVec_neg, b]) b', Dt.e2, Dt.e2, (matrixSingle_2 (addIff u)).singleIdentity_3 (mulEqOne_15 u)]
    simp only [mul_add, add_mul, mul_one, mulEqOne_15 u, pow_two, mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [← mul_assoc (idealEqFinrank δ), mulEqOne_7 u, one_mul]
  change ColDetAbsoluteValueColData S (idealEqFinrank δ⁻¹ * (idealEqFinrank g⁻¹ * D.e2 _) * idealEqFinrank δ * D.e2 _ * (idealEqFinrank δ⁻¹ * (D.e2 (-xiImpl c g') * idealEqFinrank g') * idealEqFinrank δ)) at this
  have l : ∀ {A B : FlipCondition D.n ℂ}, A * B = 1 → ∀ X : FlipCondition D.n ℂ, A * (B * X) = X := fun e X => by rw [← mul_assoc, e, one_mul]
  simpa only [s, castEqMatrix, mul_assoc, l (mulEqOne_7 u), l (mulEqOne_11 m b), l (mulEqOne_11 m b')] using this

theorem split (pderivGt : matrixInProof_72) (b : ContainsSpecialLinearImpl D c 𝔱) : ∃ (E E' : FlipCondition D.n ℂ) (w : Fin D.n → ℤ), E' * E = 1 ∧ ColDetAbsoluteValueColData AlgebraicNumbersImpl.toSubalgebra.toSubring E ∧
    ColDetAbsoluteValueColData AlgebraicNumbersImpl.toSubalgebra.toSubring E' ∧ (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ homogeneousComponentEqBind D.L (comapIdentity c) = E * diagonal (fun i => (w i : ℂ)) * E' ∧
    ∀ p (v : valuationSubringInProof p) δ, PrimrecPrimrecRelCondition v c 𝔱 δ → ∃ l : _ → ℂ, idealEqFinrank δ = E * diagonal l * E' ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i := by
  obtain ⟨-, -, e, al, k⟩ := pderivGt D c 𝔱 b
  let E : FlipCondition D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have dg : ∀ (X : FlipCondition D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ e i = l i • e i) → X = E * diagonal l * e.toMatrix (Pi.basisFun ℂ _) := fun X l h => by
    rw [show E * diagonal l = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans (congrFun (h j) a).symm),
      mul_assoc, i', mul_one]
  have q : ColDetAbsoluteValueColData AlgebraicNumbersImpl.toSubalgebra.toSubring E := fun i j => mem_algebraicClosure_iff.2 (al j i)
  have wt : ∀ i, ∃ w : ℤ, (w = -1 ∨ w = 0 ∨ w = 1) ∧ homogeneousComponentEqBind D.L (comapIdentity c) *ᵥ e i = (w : ℂ) • e i := fun i => by
    obtain ⟨l, h⟩ := (k i).1 (Complex.I • comapIdentity c) (Submodule.smul_mem _ _ (toCMemIntegralBound.2 fun φ =>
      toRMemSubmodule.1 b.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    rw [matrixMapSmulEq, ← homogeneousComponentEqBind] at h
    have u := congrArg (· *ᵥ e i) (cbImpl b.1.1)
    simp only [← mulVec_mulVec, h, mulVec_smul, smul_smul] at u
    have : (l - -1) * (l * (l - 1)) = 0 := by linear_combination smul_left_injective ℂ (e.ne_zero i) u
    simp only [mul_eq_zero, sub_eq_zero] at this
    rcases this with rfl | rfl | rfl
    exacts [⟨-1, by simp, by simpa using h⟩, ⟨0, by simp, by simpa using h⟩, ⟨1, by simp, by simpa using h⟩]
  choose w w1Impl w2Impl using wt
  refine ⟨E, _, w, i, q, fun a j => q.bindEqAdd (x := fun a => e.toMatrix (Pi.basisFun ℂ _) a j) (AlgebraicNumbersImpl.inv_mem q.det)
    (inv_mul_cancel₀ (det_ne_zero_of_left_inverse i)) (fun a => ?_) a, w1Impl, dg _ _ w2Impl, fun p v δ ⟨⟨_, h⟩, f, _, t⟩ => ?_⟩
  · exact (i' ▸ ColDetAbsoluteValueColData.ackMembership : ColDetAbsoluteValueColData _ (E * _)) a j
  choose l h' using fun i => (k i).2 _ (matrixSingle_2 h) fun x m => (Submodule.span_le (p := LinearMap.eqLocus (idealEqFinrank δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (comapIdentityIdentity_7 δ _).symm.trans (congrArg comapIdentity ((matrixIdentity_8 δ a).trans (congrArg isAdicCompleteIdeal (f a m))))) m
  exact ⟨l, dg _ _ h', fun i => t _ _ _ (e.ne_zero i) (by rw [matrixMapSmulEq]; exact w2Impl i) (h' i)⟩
section
variable {E E' : FlipCondition D.n ℂ} {w : Fin D.n → ℤ} (i : E' * E = 1) (w1Impl : ∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1)
  (e : homogeneousComponentEqBind D.L (comapIdentity c) = E * diagonal (fun i => (w i : ℂ)) * E')
include i w1Impl e
theorem cardEqAlgebraMap (m : c ∈ D.X) : ∃ (k : ℕ) (ε : Fin k → Fin D.n), k ≤ complexDimension D.L D.y₀ ∧ E.submatrix id ε * E'.submatrix ε id = D.pm c := by
  let ε := (Fintype.equivFin {i // w i = 1}).symm
  have q : E.submatrix id (ε ·) * E'.submatrix (ε ·) id = D.pm c := by
    rw [comapIdentityIdentity_5, e, mulIdentity_148 i, noncommRing_2, diagonal_mul_diagonal, diagonal_add, ← diagonal_smul]
    ext a b
    simp only [mul_apply (N := E'), mul_apply (N := submatrix _ _ _), mul_diagonal, submatrix_apply, id]
    rw [ε.sum_comp fun s => E a s * E' s b, ← Finset.sum_subtype (Finset.univ.filter (w · = 1)) (by simp) fun s => E a s * E' s b,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases w1Impl s with r | r | r <;> norm_num [r]
  refine ⟨_, _, ?_, q⟩
  have n : ∀ y ∈ D.X, D.SubSubmoduleCondition ⊤ y := fun y a => ⟨a, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩
  have r : (D.pm c).rank ≤ complexDimension D.L D.y₀ := by
    refine ((Submodule.finrank_mono (le_inf (fun _ _ => toCMemIntegralBound.2 fun _ => Submodule.mem_top) le_rfl)).trans_eq (finrankEqMinpolyIdentity_2 (n c m))).trans
      ((minpolyIdentityBound_2 (n _ (mem_connectedComponentIn D.mem)) m).trans (Nat.div_le_div_right (Submodule.finrank_mono inf_le_right)))
  have o : E'.submatrix (ε ·) id * E.submatrix id (ε ·) = 1 := by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, i]
    exact submatrix_one _ (Subtype.val_injective.comp ε.injective)
  refine le_trans ?_ ((rank_mul_le_left _ (E.submatrix id (ε ·))).trans ((rank_mul_le_right (E'.submatrix (ε ·) id) _).trans r))
  rw [← q, ← Matrix.mul_assoc, o, Matrix.one_mul, o, rank_one, Fintype.card_fin]
omit e in
theorem conj {H : FlipCondition D.n ℂ} (e : H = E * diagonal (fun i => (w i : ℂ)) * E') (hp : p.Prime) (a : ColDetAbsoluteValueColData v.V.toSubring E) (a' : ColDetAbsoluteValueColData v.V.toSubring E') (h : DenEqvCondition D D d δ) {l : _ → ℂ}
    (f : idealEqFinrank δ = E * diagonal l * E') (u : ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i) :
    ColDetAbsoluteValueColData v.V.toSubring ((p : ℂ) • idealEqFinrank δ) ∧ ColDetAbsoluteValueColData v.V.toSubring ((p : ℂ) • idealEqFinrank δ⁻¹) ∧
      ∀ k, ColDetAbsoluteValueColData v.V.toSubring k → L.intermediateFieldAlgebraicClosure H k → ColDetAbsoluteValueColData v.V.toSubring (idealEqFinrank δ⁻¹ * k * idealEqFinrank δ) := by
  have p0 : v.V.valuation p ≠ 0 := by simp [hp.ne_zero]
  have z : ∀ {x : ℂ} (k : ℤ), 0 ≤ k → v.V.valuation x = v.V.valuation p ^ k → x ∈ v.V := fun k o s =>
    xMembership_8 (s.trans_le (zpow_le_one₀ (zero_lt_iff.2 p0) v.lt.le o))
  have f' : idealEqFinrank δ⁻¹ = E * diagonal (fun i => (l i)⁻¹) * E' := left_inv_eq_right_inv (mulEqOne_15 h) (by
    rw [f, mul_assoc, mul_assoc E (diagonal fun i => (l i)⁻¹), ← mul_assoc E', i, one_mul, mul_assoc, ← mul_assoc (diagonal l), diagonal_mul_diagonal,
      show (fun i => l i * (l i)⁻¹) = fun _ => 1 from funext fun i => mul_inv_cancel₀ fun o => zpow_ne_zero _ p0 (by rw [← u, o, map_zero]),
      diagonal_one, one_mul, mul_eq_one_comm.1 i])
  have dg : ∀ l : Fin D.n → ℂ, (∀ i, p * l i ∈ v.V) → ColDetAbsoluteValueColData v.V.toSubring ((p : ℂ) • (E * diagonal l * E')) := fun l s => by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    refine (a.mul fun x y => ?_).mul a'
    rw [diagonal_apply]; split_ifs; exacts [s x, zero_mem _]
  refine ⟨f ▸ dg _ fun x => z (1 + w x) (by have := w1Impl x; omega) (by rw [map_mul, u, zpow_one_add₀ p0]),
    f' ▸ dg _ fun x => z (1 + -w x) (by have := w1Impl x; omega) (by rw [map_mul, map_inv₀, u, zpow_one_add₀ p0, _root_.zpow_neg]), fun k s t => ?_⟩
  rw [e, mulIff_19 i (mul_eq_one_comm.1 i), L.intermediateFieldAlgebraicClosure, noncommRing_2, noncommRing, diagonal_mul_diagonal, diagonal_add, diagonal_sub, ← diagonal_smul,
    ← diagonal_smul, ← diagonal_one, diagonal_sub, diagonal_sub] at t
  rw [show idealEqFinrank δ⁻¹ * k * idealEqFinrank δ = E * (diagonal (fun i => (l i)⁻¹) * (E' * k * E) * diagonal l) * E' by simp only [f, f', mul_assoc]]
  refine (a.mul fun x y => ?_).mul a'
  rw [mul_diagonal, diagonal_mul, mul_right_comm]
  by_cases o : w x ≤ w y
  · exact mul_mem (z (-w x + w y) (by omega) (by rw [map_mul, map_inv₀, u, u, zpow_add₀ p0, _root_.zpow_neg])) ((a'.mul s).mul a x y)
  have t1 := congrFun₂ t.1 x y
  have t2 := congrFun₂ t.2 x y
  rw [mul_diagonal, diagonal_mul] at t1 t2
  rw [show (E' * k * E) x y = 0 by
    rcases w1Impl x with r | r | r <;> rcases w1Impl y with r' | r' | r' <;> first | omega | simpa [r, r'] using t1 | simpa [r, r'] using t2, mul_zero]
  exact zero_mem _
end

theorem submoduleMemS {n : ℕ} {L : LieLattice n} {A : Type} [CommRing A] {S : Subring A} {t : A} {q a ξ} (h : t ∈ S) (r : ColDetAbsoluteValueColData S q) (b : ColDetAbsoluteValueColData S a)
    (x : vanishingIdealMvPolynomial S ξ) : submoduleInProof_6 L t q a ξ ∈ S :=
  ((((r.mul (ackMembershipPowTwo h fun i => neg_mem (x i))).mul b).mul r).add (((ColDetAbsoluteValueColData.ackMembership.intermediateFieldGt r).mul b).mul (ColDetAbsoluteValueColData.ackMembership.intermediateFieldGt r))).det
theorem oneLeValuation (ch : N.EqvSymCondition) (m : c ∈ D.X) (hp : p.Prime) {J : Type} [Fintype J] {a : J → FlipCondition D.n ℚ} (ha : ∀ j, ∃ d, DenEqvCondition D D d (a j))
    {t : J → ℚ} (h : DenEqvCondition D D d g) (e : ∀ f : _ → _ × _, ∏ i : Fin D.n, g (f i).1 (f i).2 = ∑ j, t j * ∏ i, a j (f i).1 (f i).2)
    (l : ∀ j, (t j : ℂ) ∈ v.V) (r : ColDetAbsoluteValueColData (subringInProof_27 v) (D.pm c)) (i : vanishingIdealMvPolynomial (subringInProof_27 v) (Complex.I • comapIdentity c)) (aevalMemSubmodule : ∀ j, ColDetAbsoluteValueColData (subringInProof_27 v) (idealEqFinrank (a j)))
    (coeffIffRange : ColDetAbsoluteValueColData (subringInProof_27 v) (idealEqFinrank g⁻¹)) : ∃ j, vanishingIdealMvPolynomial (subringInProof_27 v) (xiImpl c ((a j)⁻¹ * g)) := by_contra fun n => by
  obtain ⟨κ, k⟩ := detEqSum (D.pm c * idealEqFinrank g⁻¹) (D.pm c) ((1 - D.pm c) * idealEqFinrank g⁻¹) (1 - D.pm c)
  have s := v.V.valuation.map_sum_lt one_ne_zero (s := .univ) fun j _ => smImpl (l j) (by_contra fun o => n ⟨j, by
    obtain ⟨_, hj⟩ := ha j
    obtain ⟨b, -, e, -⟩ := aMemIntermediateField ch m (mulApplyOfRealAdd (addIff hj) h)
    rw [Matrix.mul_inv_rev, invEqRightInvAddIffEq hj, castEqMatrix, ← mul_assoc] at e
    exact solve hp ((r.mul coeffIffRange).mul (aevalMemSubmodule j)) (((ColDetAbsoluteValueColData.ackMembership.intermediateFieldGt r).mul coeffIffRange).mul (aevalMemSubmodule j)) r i b e o⟩ :
      v.V.valuation (D.pm c * idealEqFinrank g⁻¹ * idealEqFinrank (a j) * D.pm c + (1 - D.pm c) * idealEqFinrank g⁻¹ * idealEqFinrank (a j) * (1 - D.pm c)).det < 1)
  have o := k (idealEqFinrank g)
  rw [mul_assoc _ _ (idealEqFinrank g), mul_assoc _ _ (idealEqFinrank g), mulEqOne_15 h, show D.pm c * 1 * D.pm c + (1 - D.pm c) * 1 * (1 - D.pm c) = 1 by
    linear_combination (norm := noncomm_ring) 2 * (mulIdentity_159 m).1, det_one] at o
  refine s.ne (Eq.trans (congrArg _ (Eq.trans ?_ o.symm)) (map_one _))
  simp only [k, Finset.sum_mul, map_apply, ← Rat.cast_prod, e, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

open MvPolynomial IsLocalRing in
theorem torPderivGt : MatrixContainsSpecialLinearCondition_3 := fun ch tor pderivGt t1 D c 𝔱 M b M0 M3Impl => by
  classical
  have m : c ∈ D.X := b.1.1
  obtain ⟨E, E', w, i, rangeNatDegree_23, hTor, w1Impl, e, hδ⟩ := split pderivGt b
  obtain ⟨k, ε, detBound, f⟩ := cardEqAlgebraMap i w1Impl e m
  obtain ⟨J, _, a, Λ, comapIffValuation⟩ := valuationIdentity_6 fun (y : {α // ∃ d, DenEqvCondition D D d α}) (f : Fin D.n → Fin D.n × Fin D.n) => ∏ i, y.1 (f i).1 (f i).2
  have constantCoeffEqAdd : ∀ {S : Subring ℂ}, ColDetAbsoluteValueColData S E → ColDetAbsoluteValueColData S E' → ColDetAbsoluteValueColData S (E.submatrix id ε) ∧ ColDetAbsoluteValueColData S (E'.submatrix ε id) ∧ ColDetAbsoluteValueColData S (D.pm c) := fun r r' =>
    ⟨fun _ _ => r _ _, fun _ _ => r' _ _, f ▸ ColDetAbsoluteValueColData.mul (fun _ _ => r _ _) fun _ _ => r' _ _⟩
  generalize E.submatrix id ε = Ξ at *
  generalize E'.submatrix ε id = G at *
  let Q : J → MvPolynomial (Fin k) ℂ := fun j => submoduleInProof_6 D.L (C 2⁻¹) ((D.pm c).map C) ((idealEqFinrank (a j).1⁻¹).map C) (Ξ.map C *ᵥ X)
  have ev : ∀ j u, eval u (Q j) = submoduleInProof_6 D.L 2⁻¹ (D.pm c) (idealEqFinrank (a j).1⁻¹) (Ξ *ᵥ u) := fun j u => by
    rw [nilConsEq_3]
    congr 1 <;> [simp; (ext; simp); (ext; simp); (ext; simp [mulVec, dotProduct])]
  have q2Impl : (2 : ℂ)⁻¹ ∈ AlgebraicNumbersImpl := AlgebraicNumbersImpl.inv_mem (natCast_mem _ 2)
  have idealSpan_3 : ColDetAbsoluteValueColData AlgebraicNumbersImpl.toSubalgebra.toSubring (isKillingDistinct D.L ℂ) := fun _ _ => intCast_mem _ _
  have subringMonomial : vanishingIdealMvPolynomial AlgebraicNumbersImpl.toSubalgebra.toSubring (Complex.I • comapIdentity c) := idealSpan_3.bindEqAdd (AlgebraicNumbersImpl.inv_mem idealSpan_3.det) (inv_mul_cancel₀ (detNeZero D.mem)) fun x => by
    rw [← single_one_dotProduct x (_ *ᵥ _), traceIdentity, matrixMapSmulEq, ← homogeneousComponentEqBind, e]
    refine sum_mem fun y _ => (ColDetAbsoluteValueColData.ad fun z => ?_).mul ((rangeNatDegree_23.mul fun s t => ?_).mul hTor) y y
    · rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    · rw [diagonal_apply]; split_ifs; exacts [intCast_mem _ _, zero_mem _]
  refine impValuationSubring (maxGt (maxGt (tor D c 𝔱 M b M0) (impPrimeFactorialPosLt (M + Fintype.card J * Finset.univ.sup fun j => (Q j).totalDegree)))
    (maxGt (maxGt (maxGt (subringGt_20 rangeNatDegree_23) (subringGt_20 hTor)) (maxGt (maxGtLeISup fun x => subringGt_5 (mem_algebraicClosure_iff.1 (subringMonomial x)))
      (maxGt (subringGt_5 (mem_algebraicClosure_iff.1 q2Impl)) (subringGt_20 (algebraicNumbersToSubalgebra Λ))))) (maxGtLeISup fun j => maxGt (maxGt (subringGt_20 (algebraicNumbersToSubalgebra (a j).1))
        (subringGt_20 (algebraicNumbersToSubalgebra (a j).1⁻¹))) (valuationEqOne_83 (mem_algebraicClosure_iff.1 (submoduleMemS q2Impl (constantCoeffEqAdd rangeNatDegree_23 hTor).2.2 (algebraicNumbersToSubalgebra _) fun _ => zero_mem _))
          (aMemIntermediateField ch m (a j).2.choose_spec).2.2.2)))) fun p v hp ⟨⟨T, factorialBound⟩, ⟨⟨matrixZModEqEval, hSubringIdentity_19⟩, comapInProof_2, r2, factorialBoundComap⟩, aevalMemSubmodule⟩ δ ty => ?_
  obtain ⟨hAevalIff_4, hSubmoduleIff, aevalIff_2⟩ := constantCoeffEqAdd matrixZModEqEval hSubringIdentity_19
  obtain ⟨l, fl, ul⟩ := hδ p v δ ty
  obtain ⟨j₀, hk⟩ := ty.1
  obtain ⟨c1, c2, mvPolynomialIff⟩ := conj i w1Impl e hp (matrixZModEqEval.le subringLeToSubring_2) (hSubringIdentity_19.le subringLeToSubring_2) hk fl ul
  have := Nat.le_of_dvd M0 M3Impl
  refine ⟨⟨?_, ?_, 1, 1, 1, p.coprime_one_left, mulOneMatrix one_pos, mulOneMatrix one_pos, by simp⟩, ?_⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := addIff_2.1 hk
    exact addIff_2.2 ⟨hp.pos, h1, h2, h3, addIffPosOfMulPosLeft hp hk c1, addIffPosOfMulPosLeft hp (addIff hk) c2⟩
  · obtain ⟨o, u⟩ := t1 D c 𝔱 b
    obtain ⟨δ', t⟩ := T _ o
    exact (u p v 3 _ _ δ δ' hp (by omega) o o ty ⟨t.1, t.2.1, eqvInProof_21 M3Impl t.2.2.1, t.2.2.2⟩).2 dvd_rfl rfl ▸ t.2.2.1
  have := Fact.mk hp
  have := charPIsLocalRing (v := v) hp
  have cm : ∀ {x}, x ∈ subringInProof_27 v → C x ∈ (MvPolynomial.map (σ := Fin k) v.V.subtype).range := fun h => ⟨C ⟨_, subringLeToSubring_2 h⟩, map_C ..⟩
  choose Q' hQ using fun j => show Q j ∈ (MvPolynomial.map v.V.subtype).range from
    submoduleMemS (cm r2) (fun _ _ => cm (aevalIff_2 _ _)) (fun _ _ => cm ((aevalMemSubmodule j).1.2 _ _)) (ColDetAbsoluteValueColData.inlIdentity (fun _ _ => cm (hAevalIff_4 _ _)) fun x => ⟨X x, map_X ..⟩)
  have grpOverEqSpan : ∀ j u, eval (residue v.V ∘ u) (MvPolynomial.map (residue v.V) (Q' j)) = 0 ↔
      v.V.valuation (submoduleInProof_6 D.L 2⁻¹ (D.pm c) (idealEqFinrank (a j).1⁻¹) (Ξ *ᵥ (v.V.subtype ∘ u))) < 1 := fun j u => by
    rw [← map_eval, isLocalRingIffValuation, ← ev, ← hQ, ← map_eval]; rfl
  have cd : (Finset.univ.image (ZMod.castHom (dvd_refl p) (ResidueField v.V))).card = p := by
    rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
  obtain ⟨Z, z1Impl, z2Impl⟩ := countImpl (Finset.univ.image (ZMod.castHom (dvd_refl p) _)) (fun j => MvPolynomial.map (residue v.V) (Q' j))
    (fun j o => by
      have := (grpOverEqSpan j 0).1 (by rw [o, map_zero])
      rw [show v.V.subtype ∘ (0 : Fin k → _) = 0 from rfl, mulVec_zero] at this
      exact this.ne (aevalMemSubmodule j).2)
    (d := Finset.univ.sup fun j => (Q j).totalDegree) (fun j => le_trans (by
      rw [← hQ]
      exact Finset.sup_mono ((support_map_subset ..).trans_eq (support_map_of_injective _ Subtype.val_injective).symm))
      (Finset.le_sup (f := fun j => (Q j).totalDegree) (Finset.mem_univ j))) (by omega)
  let a' : Option J → FlipCondition D.n ℚ := fun o => o.elim 1 fun j => (a j).1⁻¹
  have ha : ∀ o, (∃ d, DenEqvCondition D D d (a' o)) ∧ ColDetAbsoluteValueColData (subringInProof_27 v) (idealEqFinrank (a' o)) ∧ ColDetAbsoluteValueColData (subringInProof_27 v) (idealEqFinrank (a' o)⁻¹) := by
    rintro (_ | j)
    · exact ⟨⟨1, mulOneMatrix one_pos⟩, subringInProof_76 hp p.coprime_one_left (mulOneMatrix one_pos), subringInProof_76 hp p.coprime_one_left (addIff (mulOneMatrix one_pos))⟩
    · obtain ⟨_, h⟩ := (a j).2
      exact ⟨⟨_, addIff h⟩, (aevalMemSubmodule j).1.2, (invEqRightInvAddIffEq h).symm ▸ (aevalMemSubmodule j).1.1⟩
  let u := fun {ξ} (x : vanishingIdealMvPolynomial (subringInProof_27 v) ξ) y => (⟨_, subringLeToSubring_2 (hSubmoduleIff.inlIdentity x y)⟩ : v.V)
  let subalgebraInProof_5 := fun β (z : Option J × _) => β ∈ LieSubmoduleSubmoduleCondition_2.submoduleInProof_44 D p M δ ∧ ∃ d η η', Nat.Coprime d p ∧ DenEqvCondition D D d η ∧ DenEqvCondition D D d η' ∧ β * η = η' * δ ∧
    ∃ x : vanishingIdealMvPolynomial (subringInProof_27 v) (xiImpl c (a' z.1 * η')), residue v.V ∘ u x = z.2
  have A : ∀ β ∈ LieSubmoduleSubmoduleCondition_2.submoduleInProof_44 D p M δ, ∃ z ∈ Z, subalgebraInProof_5 β z := fun β hβ => by
    obtain ⟨d, η, η', o, h, h', s⟩ := hβ.2.2
    have powMemAddSubmonoid := fun {ξ} (x : vanishingIdealMvPolynomial (subringInProof_27 v) ξ) => z2Impl (residue v.V ∘ u x) fun y => by
      obtain ⟨n, t, t', r⟩ := hSubmoduleIff.inlIdentity x y
      refine Finset.mem_image.2 ⟨n, Finset.mem_univ _, Eq.symm ?_⟩
      rw [map_intCast, ← map_intCast (residue v.V), Function.comp, ← sub_eq_zero, ← map_sub, isLocalRingIffValuation]
      exact Eq.trans_lt (congrArg _ (sub_eq_of_eq_add' r)) (smImpl t' v.lt)
    by_cases x : vanishingIdealMvPolynomial (subringInProof_27 v) (xiImpl c (1 * η'))
    · exact ⟨_, (powMemAddSubmonoid x).1, hβ, d, η, η', o, h, h', s, x, rfl⟩
    obtain ⟨j, y⟩ := oneLeValuation ch m hp (fun j => (a j).2) h' (fun f => (congrFun (comapIffValuation ⟨η', d, h'⟩) f).trans (Finset.sum_apply ..)) (fun j => subringLeToSubring_2 (by
      simp only [mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
      exact sum_mem fun f _ => mul_mem (factorialBoundComap j f) (prod_mem fun _ _ => subringInProof_76 hp o h' _ _))) aevalIff_2 comapInProof_2 (fun j => (aevalMemSubmodule j).1.1) (subringInProof_76 hp o (addIff h'))
    obtain ⟨⟨_, r⟩, -⟩ := ha (some j)
    refine ⟨_, (powMemAddSubmonoid y).2 j ((grpOverEqSpan j _).2 (by_contra fun n => x ?_)), hβ, d, η, η', o, h, h', s, y, rfl⟩
    rw [show v.V.subtype ∘ u y = G *ᵥ _ from rfl, mulVec_mulVec, f, show D.pm c *ᵥ xiImpl c ((a j).1⁻¹ * η') = _ from (aMemIntermediateField ch m (mulApplyOfRealAdd r h')).1] at n
    exact (one_mul η').symm ▸ existsMvPolynomialAeval ch m hp h' r aevalIff_2 comapInProof_2 r2 (aevalMemSubmodule j).1.2 y n
  have B : ∀ β β' z, subalgebraInProof_5 β z → subalgebraInProof_5 β' z → ColDetAbsoluteValueColData v.V.toSubring (idealEqFinrank (β⁻¹ * β')) := by
    rintro β β' z ⟨hβ, d, η, θ, o, h, g, s, x, y⟩ ⟨-, d', η', θ', o', h', g', s', x', y'⟩
    obtain ⟨⟨_, r⟩, r1, hOfRealEqDet⟩ := ha z.1
    choose t t1 t2 using fun n => xEqMul_2 hp (sub_mem (hSubmoduleIff.inlIdentity x' n) (hSubmoduleIff.inlIdentity x n)) ((isLocalRingIffValuation (u x' n - u x n)).1 (by
      rw [map_sub, sub_eq_zero]; exact congrFun (y'.trans y.symm) n))
    have := statement_eq_proof_type ch m (mulApplyOfRealAdd r g) (mulApplyOfRealAdd r g') hk (subringLeToSubring_2 r2) mvPolynomialIff (by
      rw [Matrix.mul_inv_rev, castEqMatrix]; exact ((subringInProof_76 hp o (addIff g)).mul hOfRealEqDet).le subringLeToSubring_2) (castEqMatrix .. ▸ (r1.mul (subringInProof_76 hp o' g')).le subringLeToSubring_2)
      (fun n => subringLeToSubring_2 (x n)) (fun n => subringLeToSubring_2 (x' n)) (by
        rw [neg_add_eq_sub, ← (aMemIntermediateField ch m (mulApplyOfRealAdd r g)).1, ← (aMemIntermediateField ch m (mulApplyOfRealAdd r g')).1, ← f, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub,
          show G *ᵥ _ - G *ᵥ _ = (p : ℂ) • t from funext t2, mulVec_smul, mulVec_smul, ← smul_mulVec]
        exact c2.inlIdentity ((hAevalIff_4.le subringLeToSubring_2).inlIdentity t1))
    have := (((subringInProof_76 hp o h).le subringLeToSubring_2).mul this).mul ((subringInProof_76 hp o' (addIff h')).le subringLeToSubring_2)
    rwa [← castEqMatrix, ← castEqMatrix, Matrix.mul_inv_rev, mul_assoc θ⁻¹, ← mul_assoc _ (a' _), mulEqOne_2 r, one_mul, mul_assoc δ⁻¹, mul_assoc θ⁻¹, ← s',
      ← mul_assoc δ⁻¹, ← Matrix.mul_inv_rev, ← s, Matrix.mul_inv_rev, ← mul_assoc η, ← mul_assoc η, mulEqOne_3 h, one_mul, mul_assoc, mul_assoc,
      mulEqOne_3 h', mul_one] at this
  choose! t ht using fun z (h : ∃ β, subalgebraInProof_5 β z) => h
  refine ⟨Z.image t, Finset.card_image_le.trans_lt (z1Impl.trans_le ?_), fun β hβ => ?_⟩
  · rw [cd]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos detBound)
  obtain ⟨z, o, s⟩ := A β hβ
  have r := ht z ⟨β, s⟩
  exact ⟨_, Finset.mem_image_of_mem t o, r.1, ratLog hp (Nat.coprime_of_lt_prime M0.ne' (by omega) hp).symm (j := 1) (j' := 1)
    ((pow_one p).symm ▸ r.1.1) ((pow_one p).symm ▸ hβ.1) (eqvE r.1.2.1 (eqvInProof hβ.2.1)) (B _ _ z r s) (B _ _ z s r)⟩

end PureShimura.FrobeniusCongruences.addSubgroupLam
