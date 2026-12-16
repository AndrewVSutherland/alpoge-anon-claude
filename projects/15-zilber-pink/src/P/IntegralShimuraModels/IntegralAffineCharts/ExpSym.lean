import P.PureShimuraVarieties.LieLattices.ContainsSpecialLinear
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts
open Matrix Dt
open L (idealIdentityIdentity_2 idealIdentityIdentity idealIdentityEqOne)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank isAlgebraicIff)
variable {D : Dt} {d d' M n : ℕ} {α β : FlipCondition D.n ℚ}
theorem mulIdentity_7 (A B : FlipCondition n ℤ) : isAlgebraicIff (A * B) = isAlgebraicIff A * isAlgebraicIff B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem mulIdentity_6 (α β : FlipCondition D.n ℚ) (y : MatrixMvPolynomialCondition D.n ℝ) : algebraicIndependentEqZero (D' := D) (α * β) y = algebraicIndependentEqZero (D := D) α (algebraicIndependentEqZero β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem adjoinIff (y : MatrixMvPolynomialCondition D.n ℝ) : algebraicIndependentEqZero (D' := D) 1 y = y := (congrArg (· *ᵥ y) (map_one (Rat.castHom ℝ).mapMatrix)).trans (one_mulVec y)
theorem mvPowerSeriesIdentity_3 : D.Hom D 1 := ⟨by simp, fun y hy => (congrArg (· ∈ D.X) (adjoinIff y)).mpr hy⟩
theorem mulEqAntidiagonal (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) :=
  ⟨fun x => by rw [mul_assoc, h'.1, ← mul_assoc, h.1, mul_assoc, mulVec_mulVec], fun y m => (congrArg (· ∈ D.X) (mulIdentity_6 α β y)).mpr (h.2 _ (h'.2 y m))⟩
theorem isIntegralIffPolynomial {α : FlipCondition n ℚ} : (∀ i j, (d * α i j).den = 1) ↔ ∃ A, isAlgebraicIff A = (d : ℚ) • α :=
  ⟨fun h => ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨A, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast (A i j))⟩
theorem addIff_2 : DenEqvCondition D D d α ↔ 0 < d ∧ α * α⁻¹ = 1 ∧ D.Hom D α ∧ D.Hom D α⁻¹ ∧ (∃ A, isAlgebraicIff A = (d : ℚ) • α) ∧
    ∃ A, isAlgebraicIff A = (d : ℚ) • α⁻¹ := by
  refine ⟨fun ⟨h0, h1, β, h2, _, h3, h4⟩ => ?_, fun ⟨h0, h1, h2, h3, h4, h5⟩ =>
    ⟨h0, h2, _, h3, mul_eq_one_comm.1 h1, h1, fun i j => ⟨isIntegralIffPolynomial.2 h4 i j, isIntegralIffPolynomial.2 h5 j i⟩⟩⟩
  obtain rfl := inv_eq_right_inv h3
  exact ⟨h0, h3, h1, h2, isIntegralIffPolynomial.1 fun i j => (h4 i j).1, isIntegralIffPolynomial.1 fun i j => (h4 j i).2⟩
theorem mulEqOne_3 (h : DenEqvCondition D D d α) : α * α⁻¹ = 1 := (addIff_2.1 h).2.1
theorem mulEqOne_2 (h : DenEqvCondition D D d α) : α⁻¹ * α = 1 := mul_eq_one_comm.1 (mulEqOne_3 h)
theorem addIff (h : DenEqvCondition D D d α) : DenEqvCondition D D d α⁻¹ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := addIff_2.1 h
  exact ⟨h0, h3, _, h2, h1, mulEqOne_2 h, fun i j => ⟨isIntegralIffPolynomial.2 h5 i j, isIntegralIffPolynomial.2 h4 j i⟩⟩
theorem mulApplyOfRealAdd (h : DenEqvCondition D D d α) (h' : DenEqvCondition D D d' β) : DenEqvCondition D D (d * d') (α * β) := by
  obtain ⟨h0, h1, h2, h3, ⟨A, h4⟩, B, h5⟩ := addIff_2.1 h
  obtain ⟨g0Impl, g1, g2, continuousLinearMapInProof, ⟨A', subgroupInProof_2⟩, B', decayLog⟩ := addIff_2.1 h'
  rw [addIff_2, Matrix.mul_inv_rev]
  exact ⟨mul_pos h0 g0Impl, by rw [mul_assoc, ← mul_assoc β, g1, one_mul, h1], mulEqAntidiagonal h2 g2, mulEqAntidiagonal continuousLinearMapInProof h3,
    ⟨A * A', by rw [mulIdentity_7, h4, subgroupInProof_2, smul_mul_smul_comm, Nat.cast_mul]⟩,
    B' * B, by rw [mulIdentity_7, h5, decayLog, smul_mul_smul_comm, Nat.cast_mul, mul_comm (d : ℚ)]⟩
theorem mulOneMatrix (h : 0 < d) : DenEqvCondition D D d 1 := ⟨h, mvPowerSeriesIdentity_3, 1, mvPowerSeriesIdentity_3, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem subMembershipIff {γ : memPts D.n} : γ ∈ D.subMembership M ↔ ArithmeticActionCondition_2 D.L D.y₀ γ ∧ expSym M γ.1 1 := (L.canonicalHeights D M).1 γ
theorem mulIdentity_35 (γ δ : memPts n) : isAlgebraicIff (γ * δ).1 = isAlgebraicIff γ.1 * isAlgebraicIff δ.1 := idealIdentityIdentity_2 γ δ
theorem invEqRightInvMemPtsEq (γ : memPts n) : (isAlgebraicIff γ.1)⁻¹ = isAlgebraicIff γ⁻¹.1 := inv_eq_right_inv (idealIdentityIdentity γ).1
theorem arithmeticActionMulIdentity (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : algebraicIndependentEqZero (isAlgebraicIff γ.1) y = arithmeticAction γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem castInProof_4 (γ : memPts n) : idealEqFinrank (isAlgebraicIff γ.1) = γ.1.map (Int.cast : ℤ → ℂ) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem castEqMatrix (α β : FlipCondition n ℚ) : idealEqFinrank (α * β) = idealEqFinrank α * idealEqFinrank β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem singleIdentity_4 : idealEqFinrank (1 : FlipCondition n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem subMembershipAddIff {γ : memPts D.n} (h : γ ∈ D.subMembership M) : DenEqvCondition D D 1 (isAlgebraicIff γ.1) := by
  have k : ∀ γ ∈ D.subMembership M, D.Hom D (isAlgebraicIff γ.1) := fun γ h => ((L.canonicalHeights D M).2 γ (subMembershipIff.1 h).1).2.2
  rw [addIff_2, invEqRightInvMemPtsEq, Nat.cast_one, one_smul, one_smul]
  exact ⟨one_pos, (idealIdentityIdentity γ).1, k γ h, k _ (inv_mem h), ⟨_, rfl⟩, _, rfl⟩
theorem subMembershipLePow {M' : ℕ} (h : M ∣ M') : D.subMembership M' ≤ D.subMembership M := fun _ u =>
  subMembershipIff.2 ⟨(subMembershipIff.1 u).1, fun i j => (Int.natCast_dvd_natCast.2 h).trans ((subMembershipIff.1 u).2 i j)⟩
theorem injectiveInProof_5 : Function.Injective (isAlgebraicIff : FlipCondition n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem matrixEqOne_5 : isAlgebraicIff (1 : FlipCondition n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
theorem invMemNonunitsIff (h : DenEqvCondition D D d α) {A B : FlipCondition D.n ℤ} (e : isAlgebraicIff A = α) (e' : isAlgebraicIff B = α⁻¹) : ∃ γ, ArithmeticActionCondition_2 D.L D.y₀ γ ∧ γ.1 = A := by
  obtain ⟨-, h1, h2, h3, -⟩ := addIff_2.1 h
  have i : A * B = 1 := injectiveInProof_5 (by rw [mulIdentity_7, e, e', h1, matrixEqOne_5])
  let γ : memPts D.n := ⟨A, B, i, mul_eq_one_comm.1 i⟩
  have t : ∀ y, arithmeticAction γ y = algebraicIndependentEqZero α y := fun y => e ▸ (arithmeticActionMulIdentity γ y).symm
  have z : ∀ x, isAlgebraicIff (ad D.L ℤ x) = ad D.L ℚ (zeroLocusGt x) := fun x => by
    ext i j; simp [isAlgebraicIff, ad, zeroLocusGt, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨γ, ⟨fun x => injectiveInProof_5 ?_, Set.Subset.antisymm (Set.forall_mem_image.2 fun y m => t y ▸ h2.2 y m) fun y m =>
    ⟨_, h3.2 y m, (t _).trans ((mulIdentity_6 _ _ y).symm.trans (by rw [h1, adjoinIff]))⟩⟩, rfl⟩
  rw [mulIdentity_7, mulIdentity_7, z, z, e, h2.1, ← e]
  exact congrArg (fun y => ad D.L ℚ y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec A x i).symm)
theorem mulIdentity_362 (h : DenEqvCondition D D d α) {δ : memPts D.n} (u : δ ∈ D.subMembership (M * d ^ 2)) : ∃ γ ∈ D.subMembership M, isAlgebraicIff γ.1 = α⁻¹ * isAlgebraicIff δ.1 * α := by
  obtain ⟨-, h1, -, -, ⟨A, h4⟩, B, h5⟩ := addIff_2.1 h
  have k : ∀ δ ∈ D.subMembership (M * d ^ 2), ∃ Z : FlipCondition D.n ℤ, isAlgebraicIff (1 + (M : ℤ) • Z) = α⁻¹ * isAlgebraicIff δ.1 * α := fun δ u => by
    choose Z hZImpl using (subMembershipIff.1 u).2
    have e : isAlgebraicIff δ.1 = 1 + ((M : ℚ) * d ^ 2) • isAlgebraicIff (of Z) := Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (hZImpl i j)
      rw [← matrixEqOne_5]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, isAlgebraicIff, map_apply, of_apply, smul_eq_mul] at this ⊢
      push_cast at this
      linear_combination this
    refine ⟨B * of Z * A, (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_⟩
    rw [map_one, map_zsmul, map_mul, map_mul, e, mul_add, add_mul, mul_one, mulEqOne_2 h, ← Int.cast_smul_eq_zsmul ℚ]
    change 1 + _ • (isAlgebraicIff B * isAlgebraicIff (of Z) * isAlgebraicIff A) = _
    simp only [h4, h5, smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_natCast, pow_two]
  obtain ⟨Z, e⟩ := k δ u
  obtain ⟨Z', e'⟩ := k _ (inv_mem u)
  obtain ⟨γ, g1, g2⟩ := invMemNonunitsIff (mulApplyOfRealAdd (mulApplyOfRealAdd (addIff h) (subMembershipAddIff u)) h) e (e'.trans (by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, invEqRightInvMemPtsEq, inv_eq_left_inv h1, mul_assoc]))
  exact ⟨γ, subMembershipIff.2 ⟨g1, fun i j => by rw [g2, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, (congrArg isAlgebraicIff g2).trans e⟩

theorem botLtIdentity : DenEqvCondition D D 1 1 := mulOneMatrix one_pos
theorem memPtsSubMembershipMem (h : DenEqvCondition D D d α) {y : MatrixMvPolynomialCondition D.n ℝ} (m : y ∈ D.X) : algebraicIndependentEqZero α y ∈ D.X := h.2.1.2 y m
theorem arithmeticActionMembership {γ : memPts D.n} (h : γ ∈ D.subMembership M) {y : MatrixMvPolynomialCondition D.n ℝ} (m : y ∈ D.X) : arithmeticAction γ y ∈ D.X := arithmeticActionMulIdentity γ y ▸ memPtsSubMembershipMem (subMembershipAddIff h) m
theorem arithmeticActionIdentity (γ δ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction (γ * δ) y = arithmeticAction γ (arithmeticAction δ y) := by rw [← arithmeticActionMulIdentity, ← arithmeticActionMulIdentity, ← arithmeticActionMulIdentity, mulIdentity_35, mulIdentity_6]
theorem arithmeticActionEqEval (y : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction 1 y = y := by rw [← arithmeticActionMulIdentity, Units.val_one, matrixEqOne_5, adjoinIff]
theorem mulIdentity_275 (h : DenEqvCondition D D d α) {δ : memPts D.n} (u : δ ∈ D.subMembership (M * d ^ 2)) : ∃ γ ∈ D.subMembership M, α * isAlgebraicIff δ.1 = isAlgebraicIff γ.1 * α := by
  obtain ⟨γ, m, e⟩ := mulIdentity_362 (addIff h) u
  exact ⟨γ, m, by rw [e, inv_eq_left_inv (mulEqOne_3 h), mul_assoc, mulEqOne_2 h, mul_one]⟩
section
variable {A B E : FlipCondition n ℤ}
theorem expSym_3 : expSym M A A := fun _ _ => by simp
theorem isSymmInProof (h : expSym M A B) : expSym M B A := fun i j => by simpa using (h i j).neg_right
theorem expSym_2 (h : expSym M A B) (h' : expSym M B E) : expSym M A E := fun i j => by simpa using (h i j).add (h' i j)
theorem expSym_4 {M' : ℕ} (l : M' ∣ M) (h : expSym M A B) : expSym M' A B := fun i j => (Int.natCast_dvd_natCast.2 l).trans (h i j)
theorem expSym_8 {A' B' : FlipCondition n ℤ} (h : expSym M A B) (h' : expSym M A' B') : expSym M (A * A') (B * B') := fun i j => by
  rw [show A * A' - B * B' = (A - B) * A' + B * (A' - B') by rw [sub_mul, mul_sub, sub_add_sub_cancel], Matrix.add_apply,
    Matrix.mul_apply, Matrix.mul_apply]
  exact (Finset.dvd_sum fun k _ => (h i k).mul_right _).add (Finset.dvd_sum fun k _ => (h' k j).mul_left _)
end
variable {C : D.BaseBaseIsAlgebraicYData} {σ : ℂ ≃+* ℂ} {y y' : MatrixMvPolynomialCondition D.n ℝ} {u : ℕ → FlipCondition D.n ℤ}
theorem reflGt {γ : memPts D.n} (h : γ ∈ D.subMembership 3) (m : y ∈ D.X) : C.SrcTgtCoreConditionToRData (.refl ℂ) y (arithmeticAction γ y) fun _ => γ.1 :=
  (C.one y m _ _).2 ⟨γ, h, rfl, fun _ _ => expSym_3⟩
theorem arithmeticActionGtMul_2 (h : C.SrcTgtCoreConditionToRData σ y y' u) {γ : memPts D.n} (m : γ ∈ D.subMembership 3) : C.SrcTgtCoreConditionToRData σ y (arithmeticAction γ y') fun N => γ.1 * u N :=
  C.mul σ (.refl ℂ) _ _ _ _ _ h (reflGt m (C.wf _ _ _ _ h).2.1)
theorem mulGt_31 {γ : memPts D.n} (h : C.SrcTgtCoreConditionToRData σ (arithmeticAction γ y) y' u) (m : γ ∈ D.subMembership 3) (k : y ∈ D.X) : C.SrcTgtCoreConditionToRData σ y y' fun N => u N * γ.1 :=
  C.mul (.refl ℂ) σ _ _ _ _ _ (reflGt m k) h
theorem existsSubMembershipY {y'' u'} (h : C.SrcTgtCoreConditionToRData σ y y' u) (h' : C.SrcTgtCoreConditionToRData σ y y'' u') :
    ∃ γ ∈ D.subMembership 3, y'' = arithmeticAction γ y' ∧ ∀ N, 0 < N → expSym N (u' N) (γ.1 * u N) := by
  obtain ⟨w, a, b⟩ := C.inv _ _ _ _ h
  have k := C.mul _ _ _ _ _ _ _ a h'
  rw [RingEquiv.symm_trans_self] at k
  obtain ⟨γ, m, e, c⟩ := (C.one y' (C.wf _ _ _ _ h).2.1 _ _).1 k
  exact ⟨γ, m, e, fun N n => expSym_2 (by simpa only [mul_one, mul_assoc] using expSym_8 (expSym_3 (A := u' N)) (isSymmInProof (b N n)))
    (expSym_8 (c N n) expSym_3)⟩
theorem existsExpSym (h : C.SrcTgtCoreConditionToRData σ y y' u) (m : 0 < M) (m' : 3 ∣ M) {x : MatrixMvPolynomialCondition D.n ℝ} (k : x ∈ D.X) : ∃ x' w, C.SrcTgtCoreConditionToRData σ x x' w ∧ expSym M (w M) (u M) :=
  let ⟨_, _, a⟩ := C.lin M σ y y' u m m' h; (a x k).1
theorem expSym_10 (h : C.SrcTgtCoreConditionToRData σ y y' u) {M' : ℕ} (m : 0 < M) (l : M' ∣ M) : expSym M' (u M') (u M) := (C.wf _ _ _ _ h).2.2.2.1 M' M m l

end PureShimura.IntegralAffineCharts
