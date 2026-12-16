import P.PadicFrobeniusMethod.WeightSupportedMatrices.CoprimeInvEqRightInv
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SelAddBound

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.A
open Matrix Dt K
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank submoduleAddSubmonoid MvPolynomialIsHomogeneousCondition_4 EtaleCoordinates)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p M M' d d' : ℕ} {y y' y'' z z' : MatrixMvPolynomialCondition D.n ℝ} {α β : FlipCondition D.n ℚ} {γ γ' : memPts D.n}
  {a a' a'' b k k' η : FlipCondition D.n (expAevalIdentity p)}
def MatrixExistsSingleCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ d α, DenEqvCondition D D d α → matrixInProof_10 p α ∈ existsSingle D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.subringInProof_3 x y E →
  ∃ g ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring ℂ), E * idealEqFinrank α = g * E
theorem expSym_3 : SubfieldCoprimeCondition M a a := normIff_2.2 fun _ => haPowZero (norm_nonneg _)
theorem isSymmInProof (h : SubfieldCoprimeCondition M a b) : SubfieldCoprimeCondition M b a := normIff_2.2 fun q => (normIff_2.1 h q).symm
theorem expSym_2 (h : SubfieldCoprimeCondition M a b) (h' : SubfieldCoprimeCondition M b k) : SubfieldCoprimeCondition M a k := normIff_2.2 fun q => (normIff_2.1 h q).trans (normIff_2.1 h' q)
theorem monoOneDivisibility (l : M ∣ M') (h : SubfieldCoprimeCondition M' a b) : SubfieldCoprimeCondition M a b := normIff_2.2 fun q => (normIff_2.1 h q).mono (oneDivisibility q l)
theorem mulSubZeroLeOne (i : ∀ q, PosLinMonLinData q 1 k) (h : SubfieldCoprimeCondition M a b) : SubfieldCoprimeCondition M (k * a) (k * b) := normIff_2.2 fun q => by
  rw [← mul_sub]; exact ((i q).mul (normIff_2.1 h q) zero_le_one (norm_nonneg _)).mono (one_mul _).le
theorem expSym_7 (i : ∀ q, PosLinMonLinData q 1 k) (h : SubfieldCoprimeCondition M a b) : SubfieldCoprimeCondition M (a * k) (b * k) := normIff_2.2 fun q => by
  rw [← sub_mul]; exact ((normIff_2.1 h q).mul (i q) (norm_nonneg _) zero_le_one).mono (mul_one _).le
theorem valuePosNe (d0 : 0 < d) (d1 : 0 < d') (i : ∀ q : primesSubringMonomial p, PosLinMonLinData q ‖(d : ℚ_[q.1.1])‖⁻¹ k) (j : ∀ q : primesSubringMonomial p, PosLinMonLinData q ‖(d' : ℚ_[q.1.1])‖⁻¹ η)
    (h : SubfieldCoprimeCondition (M * (d * d')) a b) : SubfieldCoprimeCondition M (k * (a * η)) (k * (b * η)) := normIff_2.2 fun q => by
  have := (valuePos_20 q d0).ne'
  have := (valuePos_20 q d1).ne'
  rw [← mul_sub, ← sub_mul]
  exact ((i q).mul ((normIff_2.1 h q).mul (j q) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).mono
    (le_of_eq (by rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul]; field_simp))
theorem arithmeticActionIdentity (γ γ' : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction (γ * γ') y = arithmeticAction γ (arithmeticAction γ' y) := by
  rw [← arithmeticActionMulIdentity, ← arithmeticActionMulIdentity, ← arithmeticActionMulIdentity, mulIdentity_35, mulIdentity_6]
theorem mulEqOne_14 : algebraMapIffMul (1 : memPts D.n) = 1 := L.idealIdentityEqOne
theorem arithmeticActionEqEval (y : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction (1 : memPts D.n) y = y := by rw [← arithmeticActionMulIdentity, mulEqOne_14, adjoinIff]
theorem arithmeticActionIdentity_2 (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := by rw [← arithmeticActionIdentity, inv_mul_cancel, arithmeticActionEqEval]
theorem matrixEqA_2 (γ : memPts D.n) (a : FlipCondition D.n (expAevalIdentity p)) : matrixInProof_10 p (algebraMapIffMul γ⁻¹) * (matrixInProof_10 p (algebraMapIffMul γ) * a) = a := by
  rw [← mul_assoc, ← matrixIdentity_17, ← mulIdentity_35, inv_mul_cancel, mulEqOne_14, matrixIdentity_22, one_mul]
theorem mulEqOne_7 (h : DenEqvCondition D D d α) : idealEqFinrank α * idealEqFinrank α⁻¹ = 1 := by rw [← castEqMatrix, mulEqOne_3 h, singleIdentity_4]
theorem mulEqOne_15 (h : DenEqvCondition D D d α) : idealEqFinrank α⁻¹ * idealEqFinrank α = 1 := by rw [← castEqMatrix, mulEqOne_2 h, singleIdentity_4]
def SubmoduleSubalgebraMonoConditionData (y : MatrixMvPolynomialCondition D.n ℝ) (a : FlipCondition D.n (expAevalIdentity p)) (y' : MatrixMvPolynomialCondition D.n ℝ) (a' : FlipCondition D.n (expAevalIdentity p)) : Prop :=
  ∃ d α, Nat.Coprime d p ∧ DenEqvCondition D D d α ∧ y' = algebraicIndependentEqZero α y ∧ a' = matrixInProof_10 p α * a
theorem SubmoduleSubalgebraMonoConditionData.reflImpl : SubmoduleSubalgebraMonoConditionData y a y a := ⟨1, 1, Nat.coprime_one_left p, botLtIdentity, (adjoinIff y).symm, by rw [matrixIdentity_22, one_mul]⟩
theorem SubmoduleSubalgebraMonoConditionData.symm (h : SubmoduleSubalgebraMonoConditionData y a y' a') : SubmoduleSubalgebraMonoConditionData y' a' y a := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  exact ⟨d, α⁻¹, c, addIff h, by rw [← mulIdentity_6, mulEqOne_2 h, adjoinIff], by rw [← mul_assoc, matrixEqOne_8 h, one_mul]⟩
theorem SubmoduleSubalgebraMonoConditionData.trans (h : SubmoduleSubalgebraMonoConditionData y a y' a') (h' : SubmoduleSubalgebraMonoConditionData y' a' y'' a'') : SubmoduleSubalgebraMonoConditionData y a y'' a'' := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  obtain ⟨d', β, c', h', rfl, rfl⟩ := h'
  exact ⟨_, _, c'.mul_left c, mulApplyOfRealAdd h' h, (mulIdentity_6 _ _ _).symm, by rw [matrixIdentity_17, mul_assoc]⟩
theorem SubmoduleSubalgebraMonoConditionData.existsDetNatAbs (h : SubmoduleSubalgebraMonoConditionData y a y' a') (η) : SubmoduleSubalgebraMonoConditionData y (a * η) y' (a' * η) :=
  let ⟨d, α, c, h, u, w⟩ := h; ⟨d, α, c, h, u, by rw [w, mul_assoc]⟩
section
variable {v : matrixInProof_3.valuationSubringInProof p}
theorem matrixInProof_272 (h : MvPolynomialIsHomogeneousCondition_4 v C y) : submoduleAddSubmonoid v C M 0 y y :=
  let ⟨i, h⟩ := h; ⟨i, h, h, fun _ _ _ => by rw [sub_self, map_zero]; exact zero_lt_one⟩
theorem matrixInProof_187 (h : submoduleAddSubmonoid v C M 0 y y') : submoduleAddSubmonoid v C M 0 y' y :=
  let ⟨i, a, b, h⟩ := h; ⟨i, b, a, fun f u w => by rw [Valuation.map_sub_swap]; exact h f u w⟩
theorem powZeroInProof (h : submoduleAddSubmonoid v C M 0 y y') : MvPolynomialIsHomogeneousCondition_4 v C y := let ⟨i, a, _⟩ := h; ⟨i, a⟩
theorem yMembership_3 (h : MvPolynomialIsHomogeneousCondition_4 v C y) : y ∈ D.X := let ⟨_, a⟩ := h; a.1
theorem impGcongrSubset (h3 : 3 ∣ M) (l : M ∣ M') (m : 0 < M') (h : submoduleAddSubmonoid v C M' 0 y y') : submoduleAddSubmonoid v C M 0 y y' := by
  obtain ⟨i, a, b, h⟩ := h
  refine ⟨i, a, b, fun f u w => h f ?_ fun γ g => w γ ⟨subMembershipLePow l g.1, g.2⟩⟩
  rw [pow_zero, mul_one] at u ⊢
  obtain ⟨k, -, hk⟩ := (C.base M (Nat.pos_of_dvd_of_pos l m) h3).1.full
  obtain ⟨k', k1Impl, hk'⟩ := (C.base M' m (h3.trans l)).1.full
  have t : ∀ j (P : MvPolynomial (Fin (C.r M)) ℂ), P.IsHomogeneous (j * k') → ∃ P' : MvPolynomial (Fin (C.r M')) ℂ,
      P'.IsHomogeneous (k * j) ∧ ∀ y ∈ D.X, MvPolynomial.eval (C.θ M y) P = MvPolynomial.eval (C.θ M' y) P' := fun j P hP => by
    have := (hk _ fun y => MvPolynomial.eval (C.θ M y) P).2 ⟨P, hP, fun _ _ => rfl⟩
    refine (hk' _ _).1 ⟨this.1, fun γ g y hy => (this.2 γ (subMembershipLePow l g) y hy).trans ?_⟩
    rw [show k * (j * k') = k' * (k * j) by ring]
  refine ⟨u.1, fun y₀ h₀ n₀ => ?_⟩
  obtain ⟨j, P, Q, hP, hQ, nz, e⟩ := u.2 y₀ h₀ n₀
  obtain ⟨k'', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero k1Impl.ne'
  obtain ⟨P', p1, p2⟩ := t j (Q ^ k'' * P) (by rw [mul_add, mul_one]; exact (hQ.pow k'').mul hP)
  obtain ⟨Q', q1Impl, q2Impl⟩ := t j (Q ^ (k'' + 1)) (hQ.pow _)
  exact ⟨_, P', Q', p1, q1Impl, by rw [← q2Impl _ h₀, map_pow]; exact pow_ne_zero _ nz, fun y hy n => by
    rw [← q2Impl y hy, ← p2 y hy, map_mul, map_pow, map_pow, ← e y hy n]; ring⟩
def rangeIoiDivisorsImage_2 {R : Type} [CommRing R] (x x' : R →+* v.V) : Prop := ∀ f, v.V.valuation (x f - x' f : ℂ) < 1
variable {R : Type} [CommRing R] {x x' x'' : R →+* v.V} in
theorem rangeIoiDivisorsImage_2.euclideanSpace_2 (h : rangeIoiDivisorsImage_2 x x') (h' : rangeIoiDivisorsImage_2 x x'') : rangeIoiDivisorsImage_2 x' x'' := fun f => by
  rw [← sub_sub_sub_cancel_left _ _ (x f : ℂ)]; exact Valuation.map_sub_lt _ (h' f) (h f)
variable {R : Type} [CommRing R] {x : R →+* v.V} in
theorem rangeIoiDivisorsImage_2.reflImpl : rangeIoiDivisorsImage_2 x x := fun _ => by rw [sub_self, map_zero]; exact zero_lt_one
variable [Fact p.Prime] {s : matrixInProof_3.DepTauCardDepData} {c : EtaleCoordinates v C s M} {x x' : c.R →+* v.V} {E E' : Matrix (Fin s.N) (Fin D.n) ℂ}
theorem subringMatrix_2 (h : c.subringInProof_3 x y E) : MvPolynomialIsHomogeneousCondition_4 v C y := (c.fr _ _ _ h).1
theorem aMemSpectrum (h : c.subringInProof_3 x y E) (h' : c.subringInProof_3 x' y' E') (n : rangeIoiDivisorsImage_2 x x') : submoduleAddSubmonoid v C M 0 y y' :=
  (c.metricStrictBound x y E h y').2 ⟨x', ⟨⟨E', h'⟩, n⟩, fun _ u =>
    ((c.metricStrictBound x' y' E' h' y').1 (matrixInProof_272 (subringMatrix_2 h'))).unique ⟨u.1, n.euclideanSpace_2 u.2⟩ ⟨⟨E', h'⟩, rangeIoiDivisorsImage_2.reflImpl⟩⟩
theorem existsSubring_2 (h : c.subringInProof_3 x y E) (n : submoduleAddSubmonoid v C M 0 y y') : ∃ x' E', c.subringInProof_3 x' y' E' ∧ rangeIoiDivisorsImage_2 x x' :=
  let ⟨x', ⟨⟨E', a⟩, b⟩, _⟩ := (c.metricStrictBound x y E h y').1 n; ⟨x', E', a, b⟩
theorem subringInProof_75 (g : γ ∈ D.subMembership M) (h : c.subringInProof_3 x (arithmeticAction γ y) E) : c.subringInProof_3 x y (E * idealEqFinrank (algebraMapIffMul γ)) :=
  ((c.fr _ _ _ h).2.2 _ _).2 ⟨γ⁻¹, inv_mem g, (arithmeticActionIdentity_2 γ y).symm, by
    rw [← castInProof_4, ← invEqRightInvMemPtsEq, Matrix.mul_assoc, mulEqOne_7 (subMembershipAddIff g), Matrix.mul_one]⟩
theorem subringArithmeticAction (g : γ ∈ D.subMembership M) (h : c.subringInProof_3 x y E) : c.subringInProof_3 x (arithmeticAction γ y) (E * idealEqFinrank (algebraMapIffMul γ⁻¹)) :=
  subringInProof_75 (inv_mem g) ((arithmeticActionIdentity_2 γ y).symm ▸ h)
theorem gIdentity (h : c.subringInProof_3 x y E) {g g' : FlipCondition s.N ℂ} (u : g * E = g' * E) : g = g' := mulVec_injective (funext fun z => by
  obtain ⟨z', rfl⟩ : z ∈ LinearMap.range E.mulVecLin := by
    rw [Submodule.eq_top_of_finrank_eq ((c.fr _ _ _ h).2.1.1.trans (Module.finrank_fin_fun ℂ).symm)]
    trivial
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, u])
variable (v) in
def ValuationSubmonoidCondition (E E' : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop := ∃ k : FlipCondition s.N v.V, IsUnit k ∧ matrixInProof_3.AddSubgroupMonoEqZeroOfNegEqZeroOf k ∧ E' = k.map v.V.subtype * E
omit [Fact p.Prime] in
theorem ValuationSubmonoidCondition.euclideanSpace_2 {E''} (h : ValuationSubmonoidCondition v E E') (h' : ValuationSubmonoidCondition v E E'') : ValuationSubmonoidCondition v E' E'' := by
  obtain ⟨k, u, f, rfl⟩ := h
  obtain ⟨k', u', f', rfl⟩ := h'
  have i := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u)
  letI := u.invertible
  exact ⟨k' * k⁻¹, u'.mul (.of_mul_eq_one _ i), fun i j l => BlockTriangular.mul (b := fun i => OrderDual.toDual (s.w i))
    (fun i j l => f' i j l) (blockTriangular_inv_of_blockTriangular fun i j l => f i j l) l, by
      rw [← Matrix.mul_assoc, ← Matrix.map_mul, mul_assoc, i, mul_one]⟩
omit [Fact p.Prime] in
theorem ValuationSubmonoidCondition.symm (h : ValuationSubmonoidCondition v E E') : ValuationSubmonoidCondition v E' E := h.euclideanSpace_2 ⟨1, isUnit_one, fun i j l => one_apply_ne fun u => l.ne (u ▸ rfl), by
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]⟩
end
variable [Fact p.Prime] (e : padicAlgCl D C p)
theorem yInProof_3 (c : M.Coprime p) (h : submoduleAddSubmonoid e.w C (3 * M) 0 y y') (h' : submoduleAddSubmonoid e.w C (3 * M) 0 y' y'') : submoduleAddSubmonoid e.w C (3 * M) 0 y y'' := by
  obtain ⟨a, -, x, E, o⟩ := e.matrixInProof_50.cover M y' c (powZeroInProof h')
  obtain ⟨_, _, oneMemPow, n1⟩ := existsSubring_2 o (matrixInProof_187 h)
  obtain ⟨_, _, powBoundInProof, n2Impl⟩ := existsSubring_2 o h'
  exact aMemSpectrum oneMemPow powBoundInProof (n1.euclideanSpace_2 n2Impl)
theorem arithmeticActionInProof (c : M.Coprime p) (g : γ ∈ D.subMembership 3) (h : submoduleAddSubmonoid e.w C (3 * M) 0 y y') : submoduleAddSubmonoid e.w C (3 * M) 0 (arithmeticAction γ y) (arithmeticAction γ y') := by
  rw [← arithmeticActionMulIdentity, ← arithmeticActionMulIdentity]
  exact (e.oneLtLog.towerImpl M 0 c).2.2 1 (Nat.coprime_one_left p) _ y y' (subMembershipAddIff g) (by rwa [one_pow, mul_one])
theorem powDvdIdeal (c : M.Coprime p) (g : γ ∈ D.subMembership 3) (g' : γ' ∈ D.subMembership 3) (h : submoduleAddSubmonoid e.w C (3 * M) 0 (arithmeticAction γ y) (arithmeticAction γ' y)) :
    SubfieldCoprimeCondition (3 * M) (matrixInProof_10 p (algebraMapIffMul γ)) (matrixInProof_10 p (algebraMapIffMul γ')) := by
  have := arithmeticActionInProof e c (inv_mem g') h
  rw [arithmeticActionIdentity_2, ← arithmeticActionIdentity] at this
  have := mulSubZeroLeOne (fun _ => matrixInProof_127 γ') (matrixInProof_200 (((e.oneLtLog.towerImpl M 0 c).1 y y (matrixInProof_272 (powZeroInProof (matrixInProof_187 this)))).2 _
    (mul_mem (inv_mem g') g) this).1 (mvPolynomialIsHomogeneous (p := p)))
  rwa [← matrixIdentity_17, ← mulIdentity_35, mul_inv_cancel_left, mul_one] at this
def intermediateFieldFrame (y : MatrixMvPolynomialCondition D.n ℝ) (a : FlipCondition D.n (expAevalIdentity p)) (y' : MatrixMvPolynomialCondition D.n ℝ) (a' : FlipCondition D.n (expAevalIdentity p)) : Prop := ∀ M, 0 < M → M.Coprime p →
  ∃ γ ∈ D.subMembership 3, submoduleAddSubmonoid e.w C (3 * M) 0 (arithmeticAction γ y) y' ∧ SubfieldCoprimeCondition (3 * M) (matrixInProof_10 p (algebraMapIffMul γ) * a) a'
variable {e}
theorem intermediateFieldFrame.reflImpl (h : MvPolynomialIsHomogeneousCondition_4 e.w C y) : intermediateFieldFrame e y a y a := fun _ _ _ =>
  ⟨1, one_mem _, by rw [arithmeticActionEqEval]; exact matrixInProof_272 h, by rw [mulEqOne_14, matrixIdentity_22, one_mul]; exact expSym_3⟩
theorem intermediateFieldFrame.symm (h : intermediateFieldFrame e y a y' a') : intermediateFieldFrame e y' a' y a := fun M m c => by
  obtain ⟨γ, g, s, u⟩ := h M m c
  exact ⟨γ⁻¹, inv_mem g, by simpa only [arithmeticActionIdentity_2] using arithmeticActionInProof e c (inv_mem g) (matrixInProof_187 s),
    by simpa only [matrixEqA_2] using mulSubZeroLeOne (fun _ => matrixInProof_127 γ⁻¹) (isSymmInProof u)⟩
theorem intermediateFieldFrame.trans (h : intermediateFieldFrame e y a y' a') (h' : intermediateFieldFrame e y' a' y'' a'') : intermediateFieldFrame e y a y'' a'' := fun M m c => by
  obtain ⟨γ, g, s, u⟩ := h M m c
  obtain ⟨γ', g', s', u'⟩ := h' M m c
  exact ⟨γ' * γ, mul_mem g' g, by rw [arithmeticActionIdentity]; exact yInProof_3 e c (arithmeticActionInProof e c g' s) s',
    by rw [mulIdentity_35, matrixIdentity_17, mul_assoc]; exact expSym_2 (mulSubZeroLeOne (fun _ => matrixInProof_127 γ') u) u'⟩
theorem SubmoduleSubalgebraMonoConditionData.integrableGt (h : SubmoduleSubalgebraMonoConditionData y a y' a') (i : MvPolynomialIsHomogeneousCondition_4 e.w C y) : MvPolynomialIsHomogeneousCondition_4 e.w C y' := let ⟨d, α, _, h, u, _⟩ := h; u ▸ e.valuationLePow d α y h i
theorem SubmoduleSubalgebraMonoConditionData.adjugateEqDet (h : SubmoduleSubalgebraMonoConditionData y a y' a') (i : a ∈ subgroupZMod D p) : a' ∈ subgroupZMod D p := let ⟨_, _, _, h, _, u⟩ := h; u ▸ mulMemSubgroupZMod (matrixMemSubgroupZMod h) i
variable (h3 : 3 < p)
include h3
theorem aEqB_24 (h : ∀ M, 0 < M → M.Coprime p → SubfieldCoprimeCondition (3 * M) a b) : a = b :=
  aEqB_6 mvPolynomialIsHomogeneous h3 fun M l => monoOneDivisibility (Dvd.intro_left 3 rfl) (h M l.1 l.2.2)
theorem bMemExistsSingle (u : a ∈ existsSingle D p 3) (u' : b * a ∈ existsSingle D p 3) : b ∈ existsSingle D p 3 := by
  simpa only [mul_assoc, mulEqOne_4 h3 u.1, mul_one] using mulMemExistsSingle u' (existsSingleMembership h3 u)
theorem aEqB_35 (u : k ∈ subgroupZMod D p) (h : a * k = b * k) : a = b := by
  simpa only [mul_assoc, mulEqOne_4 h3 u, mul_one] using congrArg (· * k⁻¹) h
theorem SubmoduleSubalgebraMonoConditionData.subMembership (h : SubmoduleSubalgebraMonoConditionData y a y' a') (u : a ∈ existsSingle D p 3) (u' : a' ∈ existsSingle D p 3) : ∃ γ ∈ D.subMembership 3, y' = arithmeticAction γ y ∧ a' = matrixInProof_10 p (algebraMapIffMul γ) * a := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  obtain ⟨γ, g, rfl⟩ := ratLog h c three_pos (c3Impl h3) (bMemExistsSingle h3 u u')
  exact ⟨γ, g, arithmeticActionMulIdentity γ y, rfl⟩
theorem intermediateFieldFrame.isNonarchimedeanFactorial (h : intermediateFieldFrame e y a y' a') (u : a ∈ existsSingle D p 3) : a' ∈ existsSingle D p 3 := by
  have : a' * a⁻¹ ∈ submoduleResidueField D p := fun M m c => let ⟨γ, g, _, w⟩ := h M m c; ⟨γ, g, by
    simpa only [mul_assoc, mulEqOne_4 h3 u.1, mul_one] using expSym_7 (iffSubZeroCastOne.1 u.2.2) (monoOneDivisibility (Dvd.intro_left 3 rfl) w)⟩
  simpa only [mul_assoc, mulEqOne_5 h3 u.1, mul_one] using mulMemExistsSingle (kMemExistsSingle h3 this) u
theorem adjugateMatrix_2 (g : b ∈ subgroupZMod D p) (u : k ∈ existsSingle D p 3) (u' : k' ∈ existsSingle D p 3) (h : SubfieldCoprimeCondition 3 (b * k) k') (h' : SubfieldCoprimeCondition 1 (b⁻¹ * k') k) :
    b ∈ existsSingle D p 3 := by
  have := expSym_7 (iffSubZeroCastOne.1 u.2.2) h
  have t := expSym_7 (iffSubZeroCastOne.1 u'.2.2) h'
  rw [mul_assoc, mulEqOne_4 h3 u.1, mul_one] at this
  rw [mul_assoc, mulEqOne_4 h3 u'.1, mul_one] at t
  exact ⟨g, expSym_2 this (mulMemExistsSingle u' (existsSingleMembership h3 u)).2.1, expSym_2 t (iffSubZeroCastOne.2 fun _ => existsSingleNormNonneg (mulMemExistsSingle u (existsSingleMembership h3 u')))⟩
theorem intermediateFieldFrame.existsDetNatAbs (h : intermediateFieldFrame e y a y' a') (u : a ∈ existsSingle D p 3) (h1 : SubmoduleSubalgebraMonoConditionData y (a * η) z k) (h2 : SubmoduleSubalgebraMonoConditionData y' (a' * η) z' k') (v : k ∈ existsSingle D p 3)
    (v' : k' ∈ existsSingle D p 3) : intermediateFieldFrame e z k z' k' := fun M m c => by
  obtain ⟨d, α, c1, h1, rfl, rfl⟩ := h1
  obtain ⟨d', β, c2, h2, rfl, rfl⟩ := h2
  have := h1.1
  have := h2.1
  obtain ⟨γ, g, s, w⟩ := h (M * (d * d') ^ 2) (by positivity) (c.mul_left ((c1.mul_left c2).pow_left 2))
  have i : ∀ q : primesSubringMonomial p, PosLinMonLinData q ‖(d : ℚ_[q.1.1])‖⁻¹ η := fun q => by
    have := (iffSubZeroCastOne.1 u.2.2 q).mul ((matrixInProof_229 (addIff h1)).mul (existsSingleNormNonneg v) (by positivity) zero_le_one) zero_le_one (by positivity)
    rwa [one_mul, mul_one, ← mul_assoc (matrixInProof_10 p _), matrixEqOne_8 h1, one_mul, ← mul_assoc, mulEqOne_5 h3 u.1, one_mul] at this
  have hk := mulApplyOfRealAdd (mulApplyOfRealAdd h2 (subMembershipAddIff g)) (addIff h1)
  have A : SubfieldCoprimeCondition (3 * M) (matrixInProof_10 p (β * algebraMapIffMul γ * α⁻¹) * (matrixInProof_10 p α * (a * η))) (matrixInProof_10 p β * (a' * η)) := by
    rw [matrixIdentity_17, mul_assoc, ← mul_assoc (matrixInProof_10 p α⁻¹), matrixEqOne_8 h1, one_mul, matrixIdentity_17, mul_assoc, ← mul_assoc _ a]
    exact valuePosNe h2.1 h1.1 (fun _ => matrixInProof_229 h2) i (monoOneDivisibility ⟨d * d', by ring⟩ w)
  have B : SubfieldCoprimeCondition 1 ((matrixInProof_10 p (β * algebraMapIffMul γ * α⁻¹))⁻¹ * (matrixInProof_10 p β * (a' * η))) (matrixInProof_10 p α * (a * η)) := by
    rw [matrixIdentity_45 hk, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (mulEqOne_3 h1), invEqRightInvMemPtsEq, matrixIdentity_17, matrixIdentity_17, mul_assoc, mul_assoc,
      ← mul_assoc (matrixInProof_10 p β⁻¹), matrixEqOne_8 h2, one_mul, ← mul_assoc _ a']
    exact valuePosNe h1.1 h1.1 (fun _ => matrixInProof_229 h1) i (monoOneDivisibility ⟨3 * M * d' ^ 2, by ring⟩ (matrixEqA_2 γ a ▸ mulSubZeroLeOne (fun _ => matrixInProof_127 γ⁻¹) (isSymmInProof w) :
      SubfieldCoprimeCondition (3 * (M * (d * d') ^ 2)) _ _))
  obtain ⟨γ', g', t⟩ := ratLog hk ((c2.mul_left (Nat.coprime_one_left p)).mul_left c1) three_pos (c3Impl h3)
    (adjugateMatrix_2 h3 (matrixMemSubgroupZMod hk) v v' (monoOneDivisibility (Dvd.intro M rfl) A) B)
  refine ⟨γ', g', ?_, t ▸ A⟩
  rw [← arithmeticActionMulIdentity, ← t, ← mulIdentity_6, mul_assoc, mulEqOne_2 h1, mul_one, mulIdentity_6, arithmeticActionMulIdentity]
  exact (e.oneLtLog.towerImpl M 0 c).2.2 d' c2 _ _ _ h2 (impGcongrSubset ⟨M * d' ^ 2, by ring⟩ ⟨d ^ 2, by ring⟩ (by positivity) s)
theorem existsCoprimeTower (s : submoduleAddSubmonoid e.w C 3 0 y y') (u : a ∈ existsSingle D p 3) : ∃ a', intermediateFieldFrame e y a y' a' := by
  choose! γ g t using fun M (c : Nat.Coprime M p) => ((e.oneLtLog.towerImpl M 0 c).1 y y' s).1
  have k : ∀ M M', 0 < M' → M'.Coprime p → M ∣ M' → SubfieldCoprimeCondition (3 * M) (matrixInProof_10 p (algebraMapIffMul (γ M)) * a) (matrixInProof_10 p (algebraMapIffMul (γ M')) * a) := fun M M' m c l =>
    have c' := c.coprime_dvd_left l
    expSym_7 (fun _ => existsSingleNormNonneg u) (powDvdIdeal e c' (g M c') (g M' c) (yInProof_3 e c' (t M c')
      (matrixInProof_187 (impGcongrSubset (Dvd.intro M rfl) (mul_dvd_mul_left 3 l) (by positivity) (t M' c)))))
  obtain ⟨a', h⟩ := mvPolynomialIffHyperfilter mvPolynomialIsHomogeneous (fun M => matrixInProof_10 p (algebraMapIffMul (γ M)) * a) fun M M' m c l => monoOneDivisibility (Dvd.intro_left 3 rfl) (k M M' m c l)
  exact ⟨a', fun M m c => have c' := (c3Impl h3).mul_left c
    ⟨γ M, g M c, t M c, expSym_2 (k M _ (by positivity) c' (Dvd.intro_left 3 rfl)) (h (3 * M) (by positivity) c')⟩⟩
theorem eIdentity_3 (l : 3 ∣ M) {c : EtaleCoordinates e.w C e.s M} {x E E'} (h : c.subringInProof_3 x y E) (h' : c.subringInProof_3 x y E') : E = E' := by
  obtain ⟨γ, g, u, rfl⟩ := ((c.fr _ _ _ h).2.2 _ _).1 h'
  rw [← castInProof_4, matrixIdentity_52 (aEqB_24 h3 fun N _ c => powDvdIdeal e c (subMembershipLePow l g) (one_mem _) (by
    rw [← u, arithmeticActionEqEval]; exact matrixInProof_272 (subringMatrix_2 h'))), mulEqOne_14, singleIdentity_4, Matrix.mul_one]
theorem eIdentityCastOne (l : 3 ∣ M) (l' : 3 ∣ M') {c : EtaleCoordinates e.w C e.s M} {c' : EtaleCoordinates e.w C e.s M'} {φ g x E E'} (o : matrixInProof_3.Over c c' φ g α)
    (h : c.subringInProof_3 x y E) (h' : c'.subringInProof_3 (x.comp φ) (algebraicIndependentEqZero α y) E') : ValuationSubmonoidCondition e.w E (E' * idealEqFinrank α) := by
  obtain ⟨F, F', u, u', w⟩ := o.2.2.2 x y E h
  rw [eIdentity_3 h3 l u h, eIdentity_3 h3 l' u' h', Nat.cast_one, one_smul] at w
  exact ⟨g.1.map x, g.isUnit.map x.mapMatrix, fun i j t => (congrArg x (o.2.1 i j t)).trans (map_zero x), w⟩
theorem yMembershipSubringMatrix {c c' : EtaleCoordinates e.w C e.s 3} (m : c ∈ e.𝒜 3) (m' : c' ∈ e.𝒜 3) {x x' E E'} (cd : d.Coprime p) (hk : DenEqvCondition D D d α)
    (h : c.subringInProof_3 x y E) (h' : c'.subringInProof_3 x' (algebraicIndependentEqZero α y) E') : ValuationSubmonoidCondition e.w E (E' * idealEqFinrank α) := by
  have X := yMembership_3 (subringMatrix_2 h)
  have o := Nat.coprime_one_left p
  have l : 3 ∣ 3 * 1 * d ^ 2 := ⟨d ^ 2, by ring⟩
  have t := adjoinIff y
  obtain ⟨a, measureInProof_2, ξ, φ, g, ⟨F, u⟩, rfl, w⟩ := e.matrixInProof_50.subringEqOver 1 d α y c' m' x' E' o cd hk X h'
  obtain ⟨b, submoduleInProof_8, finiteIndexInProof, φ', g', ⟨F', u'⟩, rfl, w'⟩ := e.matrixInProof_50.subringEqOver 1 d 1 y c m x E o cd (mulOneMatrix hk.1) X (t.symm ▸ h)
  obtain ⟨f, -, ψ, ψ', j, j', ζ, v, v', rfl, rfl, F'', u''⟩ := e.matrixInProof_50.meet _ a measureInProof_2 b submoduleInProof_8 ξ finiteIndexInProof y F F' u u'
  have A := eIdentityCastOne h3 l l v u'' (t.symm ▸ u)
  have B := eIdentityCastOne h3 l l v' u'' (t.symm ▸ u')
  have B' := eIdentityCastOne h3 l dvd_rfl w' u' (t.symm ▸ h)
  rw [singleIdentity_4, Matrix.mul_one] at A B B'
  exact ((B.euclideanSpace_2 A).euclideanSpace_2 B').euclideanSpace_2 (eIdentityCastOne h3 l dvd_rfl w u h')

end PureShimura.PadicFrobenius.A
