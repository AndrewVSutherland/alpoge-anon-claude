import P.IntegralShimuraModels.AutomorphicGradedModel.EtLe
import P.IntegralShimuraModels.AutomorphicGradedModel.SpecIdentity
import P.IntegralShimuraModels.AutomorphicGradedModel.MatrixEqCard
import P.PureShimuraVarieties.HermitianSymmetricDomains.TraceDivisibility
import P.PureShimuraVarieties.HermitianSymmetricDomains.OneSymmTransSelf

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MBImpl
open PureShimura.AdelicGaloisAction hiding k
open Matrix PureShimura.L PureShimura.AdelicGaloisAction.ShimuraDatumOperations PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof
open PureShimura.matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero ActValidCondition)
open PureShimura.AdelicGaloisAction.CountGeneralPositionCondition (mulDivMulLeftMulNeZeroIffLeftEq)
variable {D D' E : Dt} {α : PrimrecConstCondition D'.n D.n ℚ} {β : PrimrecConstCondition D.n D'.n ℚ} {d M N Q p : ℕ} {y y' : MatrixMvPolynomialCondition D.n ℝ} {γ : memPts D.n}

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
theorem matrixCastMulEq_5 {n : ℕ} (c : ℤ) (A : FlipCondition n ℤ) : isAlgebraicIff (c • A) = (c : ℚ) • isAlgebraicIff A := Matrix.ext fun _ _ => Int.cast_mul _ _
theorem addIdentity_75 {n : ℕ} (A B : FlipCondition n ℤ) : isAlgebraicIff (A + B) = isAlgebraicIff A + isAlgebraicIff B := Matrix.ext fun _ _ => Int.cast_add _ _
theorem oneIdentity_124 {n : ℕ} : isAlgebraicIff (1 : FlipCondition n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem mulEqPow_76 {A : PrimrecConstCondition D'.n D.n ℤ} {B : PrimrecConstCondition D.n D'.n ℤ} (a : isAlgebraicIff A = (d : ℚ) • α) (b : isAlgebraicIff B = (d : ℚ) • β) (e : α * β = 1) :
    A * B = ((d ^ 2 : ℕ) : ℤ) • (1 : FlipCondition D'.n ℤ) := injectiveInProof_5 (by
  rw [mulIdentity_7, a, b, Matrix.smul_mul, Matrix.mul_smul, e, matrixCastMulEq_5, oneIdentity_124, smul_smul, Int.cast_natCast, pow_two, Nat.cast_mul])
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
theorem isAlgebraicAdjoin_2 (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) {x : ℂ} {S : Set ℂ} (c : S.Countable) (h : ∀ σ : ℂ ≃+* ℂ, (∀ a, IsAlgebraic ℚ a → σ a = a) → σ x ∈ S) :
    IsAlgebraic ℚ x := IsAlgebraic.restrictScalars ℚ (show IsAlgebraic AlgebraicNumbersImpl x from (auImpl SiegelModularVarieties.F.AlgebraicNumbersImpl ((Algebraic.countable ℚ ℂ).mono fun _ a =>
  mem_algebraicClosure_iff.1 a).to_subtype).2.1 x (c.mono fun _ ⟨σ, s, e⟩ => e ▸ h σ fun a k => s a (mem_algebraicClosure_iff.2 k)))
theorem isAlgebraicInProof_89 (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (p : 0 < M) (d : 3 ∣ M) (h : AlgImpl C y) (i j) : IsAlgebraic ℚ (C.θ M y i / C.θ M y j) :=
  haveI : Countable (FlipCondition D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  haveI : Countable (memPts D.n) := Units.val_injective.countable
  isAlgebraicAdjoin_2 auImpl (Set.countable_range fun γ : memPts D.n => C.θ M (arithmeticAction γ y) i / C.θ M (arithmeticAction γ y) j) fun σ s => by
    obtain ⟨u, m, -⟩ := existsExpSym_2 three_pos dvd_rfl (s _ (C.base 3 three_pos dvd_rfl).2) h.1 fun i j => s _ (h.2 i j)
    obtain ⟨y', v, m', c⟩ := (C.ex M σ p d (s _ (C.base M p d).2)).1 y h.1
    obtain ⟨β, -, rfl, -⟩ := existsSubMembershipY m m'
    exact ⟨β, (mapDivExpSymEq p d (s _ (C.base M p d).2) m' c i j).symm⟩

theorem valuationStrictBound (fn : YUCondition) {α₁ : PrimrecConstCondition D'.n D.n ℚ} {u₀ : ℕ → FlipCondition D.n ℤ} {v v₀ v₁ : ℕ → FlipCondition D'.n ℤ} {z : MatrixMvPolynomialCondition D'.n ℝ} (h : DenEqvCondition D D' d α)
    (h₁ : DenEqvCondition D D' N α₁) (p : 0 < M) (t : 3 ∣ M) (c₀ : ExpSymMatrixCondition u₀) (c₁ : ExpSymMatrixCondition v₁) (i : mvPolynomialIsHomogeneous_2 v₀ * mvPolynomialIsHomogeneous_2 v₁ = 1) (l : mvPolynomialIsHomogeneous_2 v₀ * idealSpan_2 α = idealSpan_2 α₁ * mvPolynomialIsHomogeneous_2 u₀)
    (m : C.SrcTgtCoreConditionToRData σ y y' u) (m' : C'.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α y) z v) (a : expSym (M * d ^ 2) (u (M * d ^ 2)) (u₀ (M * d ^ 2))) (b : expSym M (v M * v₁ M) 1) :
    ∃ w, C'.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α y) (algebraicIndependentEqZero α₁ y') w ∧ SrcSubMembershipConstSrcData u w α α₁ ∧ expSym M (w M) (v M) := by
  obtain ⟨β, hb, li, rfl⟩ := fn D D' C C' σ α y y' z u v h.2.1 m m'
  obtain ⟨u', w, -⟩ := (matrixEqZero_4 D (linExpSym C) σ _ _ u m).1
  obtain ⟨v', w', -⟩ := (matrixEqZero_4 D' (linExpSym C') σ _ _ v m').1
  obtain ⟨α', k, -, k2Impl⟩ := mulIdentity_101 h
  obtain ⟨β₁, j, j1Impl, -⟩ := mulIdentity_101 h₁
  obtain ⟨A, eA⟩ := existsMulIdentityExistsImp h
  obtain ⟨B, eB⟩ := existsMulIdentityExistsImp k
  obtain ⟨_, hc⟩ := mulApplyOfRealAdd j (existsExistsImpMulIdentity ⟨((traceDivisibility_2 D D' u u' v v' α w w').1 β li).1.trans (subsemiringDep_5 h).1, (subsemiringDep_5 h).2.1, hb⟩).choose_spec
  rw [idealSpanIff w.c w'.c] at li
  have q := Nat.mul_pos p (pow_pos h.1 2)
  have co := (w'.c.mul (((ExpSymMatrixCondition.const A).mul (w.symm.c.mul c₀)).mul (.const B))).mul c₁
  have e1 : idealSpan_2 β = mvPolynomialIsHomogeneous_2 v * (idealSpan_2 α * mvPolynomialIsHomogeneous_2 u') := by rw [← Matrix.mul_assoc, li, Matrix.mul_assoc, w.i, Matrix.mul_one]
  have e2 : idealSpan_2 β₁ = mvPolynomialIsHomogeneous_2 u₀ * (idealSpan_2 α' * mvPolynomialIsHomogeneous_2 v₁) := by
    rw [← Matrix.one_mul (mvPolynomialIsHomogeneous_2 u₀), ← idealSpanEqOne, ← j1Impl, idealSpanIdentity, Matrix.mul_assoc (idealSpan_2 β₁), ← l, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (idealSpan_2 α), ← idealSpanIdentity, k2Impl, idealSpanEqOne, Matrix.one_mul, i, Matrix.mul_one]
  have e3Impl : mvPolynomialIsHomogeneous_2 (fun N => v N * (A * (u' N * u₀ N) * B) * v₁ N) = idealSpan_2 (((d ^ 2 : ℕ) : ℚ) • (β * β₁)) := by
    simp only [mulEqSurjective, ofRealHomInProof, eA, eB, map_smul, idealSpanIdentity, e1, e2, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_two,
      Nat.cast_mul]
  obtain ⟨G, hDLeG⟩ := existsNumMatrix co e3Impl
  have differentiableOnIdentity : A * (1 : FlipCondition D.n ℤ) * B = ((d ^ 2 : ℕ) : ℤ) • (1 : FlipCondition D'.n ℤ) := by rw [Matrix.mul_one, mulEqPow_76 eA eB k2Impl]
  have g := expSym_2 (isSymmInProof ((subalgebraIffIdeal co (.const G)).2 (by rw [e3Impl, hDLeG, ofRealHomInProof]) _ q)) (expSym_5 (expSym_5 expSym_3 (expSym_5 (expSym_5 expSym_3
    (expSym_2 (expSym_5 expSym_3 (isSymmInProof a)) (w.inv _ q).1)) expSym_3)) expSym_3)
  rw [differentiableOnIdentity, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at g
  choose Z hZImpl using g
  have e4 : isAlgebraicIff (v (M * d ^ 2) * v₁ (M * d ^ 2) + (M : ℤ) • of Z) = β * β₁ := (overEqLift (pow_pos h.1 2)).1 (by
    rw [hDLeG]; ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hZImpl i j)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.add_apply, of_apply] at this ⊢
    push_cast at this ⊢; linear_combination -this)
  obtain ⟨γ, g1, g2⟩ := ratLog (M := M) (e4 ▸ subsemiringDep_5 hc) (expSym_2 (fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl)
    (expSym_2 (isSymmInProof ((w'.c.mul c₁) M _ q (Dvd.intro _ rfl))) b))
  have e5 : isAlgebraicIff γ⁻¹.1 * β = α₁ := by
    rw [← Matrix.mul_one β, ← j1Impl, ← Matrix.mul_assoc β, ← e4, ← g2, ← Matrix.mul_assoc, (idealIdentityIdentity γ).2, Matrix.one_mul]
  have n := arithmeticActionGtMul m' (inv_mem (subMembershipLePow t g1))
  rw [← arithmeticActionMulIdentity] at n
  refine ⟨_, (e5 ▸ mulIdentity_6 _ β y' :).symm ▸ n, (idealSpanIff w.c (zModIdentity n)).2 ?_, by simpa using expSym_5 (zModEqOne (inv_mem g1)) expSym_3⟩
  rw [mulEqSurjective, ofRealHomInProof, Matrix.mul_assoc, li, ← Matrix.mul_assoc, ← idealSpanIdentity, e5]
theorem move (fn : YUCondition) : IsAlgClosedCharZeroCondition_3 := by
  intro D D' C C' σ d α y y' u h z m c
  obtain ⟨_, v, m', c'⟩ := (C'.ex 3 σ three_pos dvd_rfl z).1 _ (h.2.1.2 y (C.wf _ _ _ _ m).1)
  obtain ⟨w, a, l, -⟩ := valuationStrictBound fn (v₀ := fun _ => 1) h h three_pos dvd_rfl (.const 1) (.const 1) (by simp [submonoidDepCondition]) (by simp [submonoidDepCondition]) m m' c
    (by simpa using c')
  refine ⟨w, a, l, fun Q q k j => ?_⟩
  obtain ⟨β, b, -, b2Impl⟩ := mulIdentity_101 h
  obtain ⟨A, eA⟩ := existsMulIdentityExistsImp h
  obtain ⟨B, eB⟩ := existsMulIdentityExistsImp b
  rw [idealSpanIff (zModIdentity m) (zModIdentity a)] at l
  have t := pow_pos q (j * (d ^ 2 + 1))
  have e := expSym_2 ((expSymIffIdealSpan (zModIdentity m) (zModIdentity a)).2 (by rw [eA, map_smul, Matrix.mul_smul, Matrix.smul_mul, l]) _ t) (expSym_5 expSym_3 (k _))
  refine (expSymIff_2 (zModIdentity a) t (pow_dvd_pow _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))).2 fun r s => polynomialDvdP _ (pow_pos h.1 2) ?_
  have := expSym_5 e (expSym_3 (A := B)) r s
  rwa [Matrix.mul_one, Matrix.mul_assoc, ← sub_one_mul, mulEqPow_76 eA eB b2Impl,
    Matrix.mul_smul, Matrix.mul_one, Nat.cast_pow, pow_mul, ← Nat.cast_pow] at this

variable {V : ValuationSubring ℂ} {s : Finset ℂ}
theorem matrixBound_15 {s' : Finset ℂ} (l : s ⊆ s') (h : subfieldInProof_2 V C Q s y) : subfieldInProof_2 V C Q s' y := ⟨h.1, fun σ i k => h.2 σ i fun a m => k a (l m)⟩
theorem subfieldInProof_23 (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (finsuppAntidiagIffDegree : IsAlgClosedCharZeroCondition_3) (h : DenEqvCondition D D' d α) (q : 0 < Q) (z : C'.ζ 3 ∈ s) (n : subfieldInProof_2 V C Q s y)
    (k : ∀ σ u, (∀ a ∈ s, IsAlgebraic ℚ a → σ a = a) → C.SrcTgtCoreConditionToRData σ y y u → (∀ j, expSym (Q ^ j) (u (Q ^ j)) 1) → expSym (3 * d ^ 2) (u (3 * d ^ 2)) 1) :
    subfieldInProof_2 V C' Q s (algebraicIndependentEqZero α y) := by
  have p := Nat.mul_pos three_pos (pow_pos h.1 2)
  have z' := (C'.base 3 three_pos dvd_rfl).2
  refine ⟨⟨h.2.1.2 y n.1.1, fun i j => isAlgebraicAdjoin_2 auImpl (Set.countable_singleton (C'.θ 3 (algebraicIndependentEqZero α y) i / C'.θ 3 (algebraicIndependentEqZero α y) j)) fun σ f => ?_⟩, fun σ i f => ?_⟩
  · obtain ⟨u, m, c⟩ := existsExpSym_2 p (Dvd.intro _ rfl) (f _ (C.base _ p (Dvd.intro _ rfl)).2) n.1.1 fun i j =>
      f _ (isAlgebraicInProof_89 auImpl p (Dvd.intro _ rfl) n.1 i j)
    obtain ⟨v, m', -⟩ := finsuppAntidiagIffDegree D D' C C' σ d α y y u h (f _ z') m c
    exact mapDivExpSymEq three_pos dvd_rfl (f _ z') m' (C'.wf _ _ _ _ m').2.2.1 i j
  · obtain ⟨u, m, c⟩ := n.2 σ i f
    obtain ⟨v, m', -, e⟩ := finsuppAntidiagIffDegree D D' C C' σ d α y y u h (f _ z z') m (k σ u f m c)
    exact ⟨v, m', e Q q c⟩
open Classical in
def topEqLam (C : D.BaseBaseIsAlgebraicYData) (M : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ) : Finset ℂ :=
  insert (C.ζ M) (Finset.univ.image fun a : _ × _ => C.θ M y a.1 / C.θ M y a.2)
theorem existsExpSym_3 (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (p : 0 < M) (d : 3 ∣ M) (h : AlgImpl C y) (f : ∀ a ∈ topEqLam C M y, IsAlgebraic ℚ a → σ a = a) :
    ∃ u, C.SrcTgtCoreConditionToRData σ y y u ∧ expSym M (u M) 1 := by
  classical
  exact existsExpSym_2 p d (f _ (by simp [topEqLam]) (C.base M p d).2) h.1 fun i j => f _ (by simp [topEqLam]) (isAlgebraicInProof_89 auImpl p d h i j)

end PureShimura.MBImpl
