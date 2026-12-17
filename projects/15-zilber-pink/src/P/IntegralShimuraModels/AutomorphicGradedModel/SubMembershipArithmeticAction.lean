import P.IntegralShimuraModels.AutomorphicGradedModel.DynamicalSetting
import P.IntegralShimuraModels.AutomorphicGradedModel.SpecIdentity
import P.IntegralShimuraModels.AutomorphicGradedModel.MatrixEqCard
import P.PureShimuraVarieties.HermitianSymmetricDomains.TraceDivisibility
import P.PureShimuraVarieties.HermitianSymmetricDomains.OneSymmTransSelf

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.HeckeFrobenius.Q
open Matrix PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.ShimuraDatumOperations PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof
open PureShimura.matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero ActValidCondition)
open PureShimura.AdelicGaloisAction.CountGeneralPositionCondition (mulDivMulLeftMulNeZeroIffLeftEq)
variable {D D' E : Dt} {α : PrimrecConstCondition D'.n D.n ℚ} {β : PrimrecConstCondition D.n D'.n ℚ} {d M N Q p : ℕ} {y y' : MatrixMvPolynomialCondition D.n ℝ} {γ : memPts D.n}

def SubMembershipArithmeticAction_3 : Prop := ∀ (D : Dt), ∀ γ ∈ D.subMembership 3, ∀ y ∈ D.X, arithmeticAction γ y = y → γ = 1
theorem mulIdentity_6 (β : PrimrecConstCondition E.n D'.n ℚ) (α : PrimrecConstCondition D'.n D.n ℚ) (y : MatrixMvPolynomialCondition D.n ℝ) : algebraicIndependentEqZero (β * α) y = algebraicIndependentEqZero β (algebraicIndependentEqZero α y) :=
  (congrArg (· *ᵥ y) (mulIdentity_4 β α)).trans (mulVec_mulVec _ _ _).symm
theorem adjoinIff (y : MatrixMvPolynomialCondition D.n ℝ) : algebraicIndependentEqZero (D' := D) 1 y = y := (congrArg (· *ᵥ y) matrixEqOne).trans (one_mulVec y)
theorem arithmeticActionMulIdentity (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : algebraicIndependentEqZero (D' := D) (isAlgebraicIff γ.1) y = arithmeticAction γ y := congrFun (TorCondition.matrixEqArithmeticAction γ) y
theorem mulEqAntidiagonal {β : PrimrecConstCondition E.n D'.n ℚ} (h : D.Hom D' α) (h' : D'.Hom E β) : D.Hom E (β * α) :=
  ⟨mulLeAdd_4 h.1 h'.1, fun y m => (mulIdentity_6 β α y).symm.subst (motive := (· ∈ E.X)) (h'.2 _ (h.2 y m))⟩
theorem denIffCastRingHom {m n : ℕ} {A : PrimrecConstCondition m n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B, isAlgebraicIff B = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => by rw [show d * A i j = B i j from (congrFun₂ e i j).symm, Rat.den_intCast]⟩
theorem lamDvdS {x : ℚ} (h : (d * x).den = 1) (c : d ∣ N) : (N * x).den = 1 := by
  obtain ⟨c, rfl⟩ := c
  rw [Nat.cast_mul, mul_right_comm, ← Rat.coe_int_num_of_den_eq_one h, ← Int.cast_natCast c, ← Int.cast_mul, Rat.den_intCast]
theorem impInProof_7 (h : DenEqvCondition D D' d α) (p : 0 < N) (c : d ∣ N) : DenEqvCondition D D' N α :=
  ⟨p, h.2.1, h.2.2.imp fun _ ⟨a, b, e, f⟩ => ⟨a, b, e, fun i j => ⟨lamDvdS (f i j).1 c, lamDvdS (f i j).2 c⟩⟩⟩
theorem existsImp (h : D.Hom D' α) (h' : D'.Hom D β) (a : β * α = 1) (b : α * β = 1) : ∃ d, DenEqvCondition D D' d α :=
  let ⟨d, A, B, p, e, e'⟩ := existsElimInl_2 α βᵀ
  ⟨d, p, h, β, h', a, b, fun i j => ⟨denIffCastRingHom.2 ⟨A, e⟩ i j, denIffCastRingHom.2 ⟨B, e'⟩ i j⟩⟩
theorem mulIdentity_101 (h : DenEqvCondition D D' d α) : ∃ β, DenEqvCondition D' D d β ∧ β * α = 1 ∧ α * β = 1 :=
  h.2.2.imp fun _ ⟨a, b, e, f⟩ => ⟨⟨h.1, a, α, h.2.1, e, b, fun i j => (f j i).symm⟩, b, e⟩
theorem existsMulIdentityExistsImp (h : DenEqvCondition D D' d α) : ∃ A, isAlgebraicIff A = (d : ℚ) • α := denIffCastRingHom.1 fun i j => (h.2.2.choose_spec.2.2.2 i j).1
theorem mulApplyOfRealAdd {β : PrimrecConstCondition E.n D'.n ℚ} (h : DenEqvCondition D D' d α) (h' : DenEqvCondition D' E N β) : ∃ d, DenEqvCondition D E d (β * α) :=
  let ⟨α', a, b, c⟩ := mulIdentity_101 h; let ⟨β', a', b', c'⟩ := mulIdentity_101 h'
  existsImp (mulEqAntidiagonal h.2.1 h'.2.1) (mulEqAntidiagonal a'.2.1 a.2.1) (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc β', b', Matrix.one_mul, b])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc α, c, Matrix.one_mul, c'])
theorem subsemiringDep_5 (h : DenEqvCondition D D' d α) : D.subsemiringDep D' α := by
  obtain ⟨β, -, a, b⟩ := mulIdentity_101 h
  have e := rank_mul_le_right β α
  have e' := rank_mul_le_left α β
  rw [a, rank_one, Fintype.card_fin] at e
  rw [b, rank_one, Fintype.card_fin] at e'
  exact ⟨α.rank_le_width.antisymm e, (e.trans α.rank_le_height).antisymm (e'.trans α.rank_le_width), h.2.1⟩
theorem existsExistsImpMulIdentity (h : D.subsemiringDep D' α) : ∃ d, DenEqvCondition D D' d α := by
  obtain ⟨β, a, b⟩ := subsemiringDepEqMul h.1 h.2.1
  refine existsImp h.2.2 ⟨mulVecMulVecOneMulVec h.2.2.1 a b, fun y m => ?_⟩ b a
  obtain ⟨x, k, rfl⟩ := (bijectiveSubsetMatrix h).2 m
  exact ((mulIdentity_6 β α x).symm.trans (by rw [b, adjoinIff])).symm.subst (motive := (· ∈ D.X)) k
theorem zModEqOne (h : γ ∈ D.subMembership M) : expSym M γ.1 1 := (((canonicalHeights D M).1 γ).1 h).2
theorem subMembershipMembership_2 (h : γ ∈ D.subMembership N) (c : expSym M γ.1 1) : γ ∈ D.subMembership M := Subgroup.subset_closure ⟨(((canonicalHeights D N).1 γ).1 h).1, c⟩
theorem existsRatLogSubsemiringDep (h : γ ∈ D.subMembership M) : ∃ d, DenEqvCondition D D d (isAlgebraicIff γ.1) := existsExistsImpMulIdentity ((canonicalHeights D M).2 γ (((canonicalHeights D M).1 γ).1 h).1)
theorem ratLog {B : FlipCondition D.n ℤ} (h : D.subsemiringDep D (isAlgebraicIff B)) (c : expSym M B 1) : ∃ γ ∈ D.subMembership M, γ.1 = B := by
  obtain ⟨β, a, -⟩ := subsemiringDepEqMul h.1 rfl
  have k := congrArg det (MvPolynomialIsHomogeneousCondition.isKillingDistinct h.2.2.1 a)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (detNeZero D.mem), ← Int.cast_det, ← Int.cast_mul] at k
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det B).2 (.of_mul_eq_one _ (Int.cast_eq_one.1 k))
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => injectiveInProof_5 ?_, ?_⟩, c⟩, rfl⟩
  · rw [mulIdentity_7, mulIdentity_7, castRingHomEq_3, castRingHomEq_3, castInProof]; exact h.2.2.1 _
  · rw [← TorCondition.matrixEqArithmeticAction]; exact (specIdentity_2 D D _ h).1
theorem expSym_16 {n : ℕ} {A B U : FlipCondition n ℤ} (e : A * B = 1) (c : expSym M U 1) : expSym M (A * (U * B)) 1 := by
  simpa [e] using expSym_5 (expSym_3 (A := A)) (expSym_5 c (expSym_3 (A := B)))
theorem expSym_14 {n : ℕ} {A : FlipCondition n ℤ} (c : expSym M A 1) (e : ℕ) : expSym M (A ^ e) 1 := by
  induction e with
  | zero => rw [pow_zero]; exact expSym_3
  | succ e a => simpa [pow_succ] using expSym_5 a c
theorem expSym_15 {n : ℕ} {A B : FlipCondition n ℤ} (a : expSym M A 1) (c : expSym M (A * B) 1) : expSym M B 1 := by
  simpa using expSym_2 (isSymmInProof (expSym_5 a (expSym_3 (A := B)))) c
theorem subringCard_2 {n : ℕ} (a : M ∈ ActValidCondition n p) (b : N ∈ ActValidCondition n p) : M * N ∈ ActValidCondition n p :=
  ⟨Nat.mul_pos a.1 b.1, fun l h d => (h.dvd_mul.1 d).elim (a.2 l h) (b.2 l h)⟩
theorem powMembership_2 {n : ℕ} (a : M ∈ ActValidCondition n p) (j : ℕ) : M ^ j ∈ ActValidCondition n p := ⟨pow_pos a.1 j, fun l h d => a.2 l h (h.dvd_of_dvd_pow d)⟩
theorem primeFactorsCardMem (n : ℕ) (h : 0 < Q) : PrimeValuationSubringCondition fun p _ => Q ∈ ActValidCondition n p :=
  ⟨∏ l ∈ Q.primeFactors, l * Nat.card (GL (Fin n) (ZMod l)), Finset.prod_pos fun l m =>
    haveI := Fact.mk (Nat.prime_of_mem_primeFactors m); Nat.mul_pos (NeZero.pos l) Nat.card_pos,
    fun _ _ k _ _ => ⟨h, fun l a b c => k (c.trans (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨a, b, h.ne'⟩)))⟩⟩
theorem valuationIdentity {n : ℕ} (hp : p.Prime) (a : M ∈ ActValidCondition n p) {A B : FlipCondition n ℤ} (c : expSym M (A * B) 1) : ∃ e, ¬ p ∣ e ∧ expSym M (A ^ e) 1 := by
  induction M using induction_on_primes with
  | zero => exact absurd a.1 (lt_irrefl 0)
  | one => exact ⟨1, hp.not_dvd_one, fun _ _ => one_dvd _⟩
  | prime_mul l M lp ih =>
    obtain ⟨e, e1, e2⟩ := ih ⟨Nat.pos_of_mul_pos_left a.1, fun q h d => a.2 q h (d.mul_left l)⟩ (expSym_4 (Dvd.intro_left _ rfl) c)
    have c' := expSymIffCastRingHom.1 (expSym_4 (Dvd.intro _ rfl) c)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at c'
    have e3Impl : expSym l (A ^ Nat.card (GL (Fin n) (ZMod l))) 1 := expSymIffCastRingHom.2 ((map_pow (Int.castRingHom (ZMod l)).mapMatrix A _).trans
      ((congrArg Units.val (pow_card_eq_one' (x := Units.mkOfMulEqOne _ _ c'))).trans (map_one (Int.castRingHom (ZMod l)).mapMatrix).symm))
    by_cases q : l ∣ M
    · refine ⟨e * l, fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_right _), fun i j => ?_⟩
      rw [pow_mul, ← mul_geom_sum, mul_comm l, Nat.cast_mul, mul_apply]
      refine Finset.dvd_sum fun k _ => mul_dvd_mul (e2 i k) ?_
      simpa [Matrix.sum_apply] using dvd_add (Finset.dvd_sum fun t (_ : t ∈ Finset.range l) => expSym_14 (expSym_4 q e2) t k j)
        (dvd_mul_right (l : ℤ) ((1 : FlipCondition n ℤ) k j))
    · refine ⟨e * Nat.card (GL (Fin n) (ZMod l)), fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_left _),
        fun i j => ?_⟩
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.2 (lp.coprime_iff_not_dvd.2 q)).mul_dvd (by rw [pow_mul']; exact expSym_14 e3Impl e i j)
        (by rw [pow_mul]; exact expSym_14 e2 _ i j)
theorem polynomialDvdP {x : ℤ} (d : ℕ) : 0 < d → (M : ℤ) ^ (d + 1) ∣ d * x → (M : ℤ) ∣ x := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro p h
    by_cases c : M.Coprime d
    · exact (Nat.isCoprime_iff_coprime.2 c).dvd_of_dvd_mul_left ((dvd_pow_self _ d.succ_ne_zero).trans h)
    obtain ⟨l, lp, a, e, rfl⟩ := Nat.Prime.not_coprime_iff_dvd.1 c
    have e0 := Nat.pos_of_mul_pos_left p
    have lt : e < l * e := (Nat.lt_mul_iff_one_lt_left e0).2 lp.one_lt
    refine ih e lt e0 ((pow_dvd_pow _ lt).trans ((mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 lp.ne_zero)).1 ?_))
    rw [← mul_assoc, ← Nat.cast_mul]
    exact (pow_succ' (M : ℤ) _ ▸ mul_dvd_mul_right (Int.natCast_dvd_natCast.2 a) _).trans h

variable {C : D.BaseBaseIsAlgebraicYData} {C' : D'.BaseBaseIsAlgebraicYData} {σ : ℂ ≃+* ℂ} {u u' : ℕ → FlipCondition D.n ℤ}
theorem zModIdentity (m : C.SrcTgtCoreConditionToRData σ y y' u) : ExpSymMatrixCondition u := (C.wf _ _ _ _ m).2.2.2.1
theorem expSymIff_2 {n : ℕ} {u : ℕ → FlipCondition n ℤ} (c : ExpSymMatrixCondition u) (p : 0 < N) (d : M ∣ N) : expSym M (u M) 1 ↔ expSym M (u N) 1 :=
  ⟨expSym_2 (isSymmInProof (c M N p d)), expSym_2 (c M N p d)⟩
theorem arithmeticActionGtMul (m : C.SrcTgtCoreConditionToRData σ y y' u) (h : γ ∈ D.subMembership 3) : C.SrcTgtCoreConditionToRData σ y (arithmeticAction γ y') fun N => γ.1 * u N := ((matrixEqZero_4 D (linExpSym C) σ y y' u m).2.2.1 γ h).1
theorem existsSubMembershipY {z : MatrixMvPolynomialCondition D.n ℝ} (m : C.SrcTgtCoreConditionToRData σ y y' u) (m' : C.SrcTgtCoreConditionToRData σ y z u') :
    ∃ β ∈ D.subMembership 3, z = arithmeticAction β y' ∧ ∀ N, 0 < N → expSym N (u' N) (β.1 * u N) := by
  simpa using (matrixEqZero_4 D (linExpSym C) σ y y' u m).2.1 1 (one_mem _) z u' ((TorCondition.arithmeticActionEqEval y).symm ▸ m')
theorem finsuppEqS (f : SubMembershipArithmeticAction_3) (m : C.SrcTgtCoreConditionToRData σ y y' u) (m' : C.SrcTgtCoreConditionToRData σ y y' u') (p : 0 < N) : expSym N (u' N) (u N) := by
  obtain ⟨β, a, b, c⟩ := existsSubMembershipY m m'
  simpa [f D β a _ (C.wf _ _ _ _ m).2.1 b.symm] using c N p
theorem mapDivExpSymEq (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (m : C.SrcTgtCoreConditionToRData σ y y' u) (c : expSym M (u M) 1) (i j) :
    σ (C.θ M y i / C.θ M y j) = C.θ M y' i / C.θ M y' j :=
  (map_div₀ σ _ _).trans (mulDivMulLeftMulNeZeroIffLeftEq ((C.ex M σ p d z).2 _ _ _ m c).2.2 i j).symm
theorem existsExpSym_2 (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (h : y ∈ D.X)
    (f : ∀ i j, σ (C.θ M y i / C.θ M y j) = C.θ M y i / C.θ M y j) : ∃ u, C.SrcTgtCoreConditionToRData σ y y u ∧ expSym M (u M) 1 := by
  obtain ⟨y', u, m, c⟩ := (C.ex M σ p d z).1 y h
  have h' := (C.wf _ _ _ _ m).2.1
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C.base M p d).1.model.ne y h)
  have e := fun i => (f i j).symm.trans (mapDivExpSymEq p d z m c i j)
  have n' : C.θ M y' j ≠ 0 := fun q => by simpa [q, show C.θ M y j ≠ 0 from n] using e j
  obtain ⟨γ, a, b⟩ := ((C.base M p d).1.sep y' h' y h).1 ⟨_, div_ne_zero n n', funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← e, div_mul_cancel₀ _ n]⟩
  exact ⟨_, by simpa only [← b] using arithmeticActionGtMul m (subMembershipLePow d a), by simpa using expSym_5 (zModEqOne a) c⟩
end PureShimura.HeckeFrobenius.Q
