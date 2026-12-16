import P.IntegralShimuraModels.IntegralAffineCharts.UY
import P.IntegralShimuraModels.IntegralAffineCharts.ExpSym
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts
open Matrix PureShimura.matrixInProof_3
open L (MvPolynomialIsHomogeneousCondition detNeZero)
namespace injectiveNeSubmatrix
variable {D : Dt} {d M n : ℕ} {α β : FlipCondition D.n ℚ}
theorem expSymIffAdd {A B : FlipCondition n ℤ} : expSym M A B ↔ ∃ X : FlipCondition n ℤ, A = B + (M : ℤ) • X :=
  ⟨fun h => by
    choose X e using h
    exact ⟨of X, Matrix.ext fun i j => sub_eq_iff_eq_add'.1 (e i j)⟩, fun ⟨X, e⟩ i j => ⟨X i j, sub_eq_iff_eq_add'.2 (congrFun₂ e i j)⟩⟩
theorem matrixCastMulEq_4 (e : ℕ) (A : FlipCondition n ℤ) : isAlgebraicIff ((e : ℤ) • A) = (e : ℚ) • isAlgebraicIff A :=
  Matrix.ext fun _ _ => (Int.cast_mul _ _).trans (congrArg (· * _) (Int.cast_natCast e))
theorem addIdentity_75 (A B : FlipCondition n ℤ) : isAlgebraicIff (A + B) = isAlgebraicIff A + isAlgebraicIff B := Matrix.ext fun _ _ => Int.cast_add _ _
theorem overEqLift {e : ℕ} (p : 0 < e) {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {a b : V}
    (h : (e : K) • a = (e : K) • b) : a = b := smul_right_injective _ (Nat.cast_ne_zero.2 p.ne' : (e : K) ≠ 0) h
theorem ratLog (h : DenEqvCondition D D d α) {A : FlipCondition D.n ℤ} (e : isAlgebraicIff A = α) (c : expSym M A 1) : ∃ γ ∈ D.subMembership M, γ.1 = A := by
  have k := congrArg det (MvPolynomialIsHomogeneousCondition.isKillingDistinct (L := D.L) h.2.1.1 (mulEqOne_3 h))
  rw [det_mul, det_mul, det_transpose, ← e, show (isAlgebraicIff A).det = (A.det : ℚ) from (Int.cast_det A).symm] at k
  have u : IsUnit A.det := isUnit_iff_exists_inv.2 ⟨A.det, by
    exact_mod_cast mul_right_cancel₀ (detNeZero (R := ℚ) D.mem)
      (show (A.det : ℚ) * A.det * (isKillingDistinct D.L ℚ).det = 1 * (isKillingDistinct D.L ℚ).det by linear_combination k)⟩
  obtain ⟨γ, a, rfl⟩ := invMemNonunitsIff h e (B := A⁻¹) (inv_eq_right_inv (by rw [← e, ← mulIdentity_7, mul_nonsing_inv _ u, matrixEqOne_5])).symm
  exact ⟨γ, subMembershipIff.2 ⟨a, c⟩, rfl⟩
theorem adjoinRootMaximalIdeal (h' : DenEqvCondition D D d β) {A B W : FlipCondition D.n ℤ} (a : isAlgebraicIff A = (d : ℚ) • α) (b : isAlgebraicIff B = (d : ℚ) • β) (c : expSym (M * d ^ 2) A (W * B)) :
    ∃ G, isAlgebraicIff G = α * β⁻¹ ∧ expSym M G W := by
  obtain ⟨B', b'⟩ := (addIff_2.1 h').2.2.2.2.2
  obtain ⟨X, e⟩ := expSymIffAdd.1 c
  refine ⟨W + (M : ℤ) • (X * B'), overEqLift (K := ℚ) h'.1 ?_, expSymIffAdd.2 ⟨_, rfl⟩⟩
  rw [← smul_mul_assoc (d : ℚ) α, ← a, e, addIdentity_75, addIdentity_75, matrixCastMulEq_4, matrixCastMulEq_4, mulIdentity_7, mulIdentity_7, b, b', add_mul, mul_assoc]
  simp only [smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, mulEqOne_3 h', mul_one]
  congr 2
  push_cast
  ring
theorem topEqAlg (h : DenEqvCondition D D d α) : D.subsemiringDep D α :=
  ⟨(rank_of_isUnit α (isUnit_iff_exists.2 ⟨_, mulEqOne_3 h, mulEqOne_2 h⟩)).trans (Fintype.card_fin _), rfl, h.2.1⟩
end injectiveNeSubmatrix
open injectiveNeSubmatrix
theorem hkbImpl : SubMembershipExpSymCondition := fun D => by
  refine ⟨fun M γ m => ⟨subMembershipAddIff m, (subMembershipIff.1 m).2, arithmeticActionMulIdentity γ, fun M' c => subMembershipIff.2 ⟨(subMembershipIff.1 m).1, c⟩⟩, fun d α h =>
    ⟨isUnit_iff_exists.2 ⟨_, mulEqOne_3 h, mulEqOne_2 h⟩, addIff h, fun _ _ => mulApplyOfRealAdd h, fun _ _ => mulIdentity_275 h⟩, fun d M l => ?_,
    fun d α h a b => ext_iff_mulVec.2 fun x => sub_eq_zero.1 (by_contra fun z => ?_)⟩
  · obtain rfl | p := d.eq_zero_or_pos
    · exact ⟨∅, fun α h => h.1.false.elim⟩
    have : NeZero (M * d ^ 2) := ⟨(mul_pos l.1 (pow_pos p 2)).ne'⟩
    let z : FlipCondition D.n ℚ → FlipCondition D.n ℤ := fun α => of fun i j => (d * α i j).num
    let f : FlipCondition D.n ℚ → FlipCondition D.n (ZMod (M * d ^ 2)) := fun α => (z α).map Int.cast
    have k : ∀ α, DenEqvCondition D D d α → isAlgebraicIff (z α) = (d : ℚ) • α := fun α h => Matrix.ext fun i j =>
      Rat.coe_int_num_of_den_eq_one (h.2.2.choose_spec.2.2.2 i j).1
    refine ⟨(Set.finite_range (Function.invFunOn f {α | DenEqvCondition D D d α})).toFinset, fun α h =>
      ⟨_, (Set.Finite.mem_toFinset _).2 ⟨f α, rfl⟩, ?_⟩⟩
    have h' : DenEqvCondition D D d _ := Function.invFunOn_apply_mem (f := f) (s := {α | DenEqvCondition D D d α}) h
    have e := Function.invFunOn_apply_eq (f := f) (s := {α | DenEqvCondition D D d α}) h
    obtain ⟨G, g, c⟩ := adjoinRootMaximalIdeal (M := M) (W := 1) h' (k _ h) (k _ h') fun i j => by
      rw [one_mul]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)
    obtain ⟨γ, m, rfl⟩ := ratLog (mulApplyOfRealAdd h (addIff h')) g c
    exact ⟨γ, m, by rw [g, mul_assoc, mulEqOne_2 h', mul_one]⟩
  · rw [← sub_mulVec] at z
    have e : ((α - 1) *ᵥ x) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ (α - 1) *ᵥ x = 0 := by
      have k := b _ (a x)
      generalize hc : (α - 1) *ᵥ x = c at k
      conv_lhs => enter [1]; rw [← hc]
      rw [sub_mulVec, one_mulVec, sub_dotProduct, sub_eq_zero]
      conv_lhs => rw [← k, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
        MvPolynomialIsHomogeneousCondition.isKillingDistinct (L := D.L) h.2.1.1 (mulEqOne_3 h)]
    have y := a x D.y₀ (mem_connectedComponentIn D.mem)
    generalize (α - 1) *ᵥ x = c at z e y
    have p := D.mem.2.dotProduct_mulVec_pos (x := isAdicCompleteIdeal c) fun q => z (funext fun i => Rat.cast_eq_zero.1 (congrFun q i))
    rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, show ad D.L ℝ D.y₀ *ᵥ isAdicCompleteIdeal c = 0 from y,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, star_trivial, show isAdicCompleteIdeal c ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ isAdicCompleteIdeal c =
        ((c ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ c : ℚ) : ℝ) by simp [isKillingDistinct, isAdicCompleteIdeal, mulVec, dotProduct], e] at p
    simp at p
end PureShimura.IntegralAffineCharts
