import P.InvariantKernelsAndNorms.TraceFormEmbeddings.ToLinAlgEquivMulVecInjective
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MatrixMulContinuousConst
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MvPolynomialIdentity
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.SignIsIntegralOne

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.Ab
open Matrix Complex PureShimura.L PureShimura.InvariantKernel PureShimura.AutomorphicForms.P PureShimura.FixedLocusForms.Bc
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 SecNilIsNilpotentSecData submoduleAddSubmonoid subgroupRingAut subgroupInProof_4 CardCondition PowLePowRightOneLeTwoCondition)
open AutomorphicForms (adjoinEqA)
open SiegelModularVarieties (Pt matrixSymplecticGroup PrimesPminLogPminData)
open NormedSpace (exp)

theorem traceLePow (P : Polynomial ℕ) : ∃ c, ∀ t, P.eval t ≤ (t + 2) ^ c := by
  induction P using Polynomial.induction_on' with
  | add P Q a b =>
    obtain ⟨⟨c, a⟩, d, b⟩ := a, b
    refine ⟨c + d + 1, fun t => ?_⟩
    have := (a t).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c d))
    have := (b t).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left d c))
    rw [Polynomial.eval_add, pow_succ]
    nlinarith [Nat.zero_le ((t + 2) ^ (c + d) * t)]
  | monomial n a => exact ⟨a + n, fun t => by
      rw [Polynomial.eval_monomial, pow_add]; exact Nat.mul_le_mul (bLePow_2 a t) (Nat.pow_le_pow_left (by omega) n)⟩
theorem logHeightLeFinrank_2 {x y z t e c c' : ℕ} (a : x ≤ (t + 2) ^ e) (b : y ≤ (t + 2) ^ e) (d : z ≤ t) (l : (e + 2) * c ≤ c') :
    ((x : ℝ) + y + z + 2) ^ c ≤ ((t + 2 : ℕ) : ℝ) ^ c' := by
  have : 1 ≤ (t + 2) ^ e := Nat.one_le_pow _ _ (by omega)
  have : x + y + z + 2 ≤ (t + 2) ^ (e + 2) := by rw [pow_add]; nlinarith [Nat.zero_le ((t + 2) ^ e * t ^ 2), Nat.mul_le_mul_right t this]
  exact_mod_cast (Nat.pow_le_pow_left this c).trans ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) l))
theorem dvdMulRightDvdMulLeftGt {P Q : ℕ → Prop} (a : PrimesPminLogPminData P) (b : PrimesPminLogPminData Q) : PrimesPminLogPminData fun M => P M ∧ Q M :=
  let ⟨_, p, a⟩ := a; let ⟨_, q, b⟩ := b
  ⟨_, mul_pos p q, fun M m d => ⟨a M m ((dvd_mul_right _ _).trans d), b M m ((dvd_mul_left _ _).trans d)⟩⟩
section
variable {κ κ' : Type} {β β' : ℝ} {x : κ → ℂ} {x' : κ' → ℂ}
theorem cardCondition_8 (h : CardCondition β x) (k : ℕ) (l : k * β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j ^ k) : CardCondition β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨n, s ^ k, pow_ne_zero _ s0, fun i => (e i).elim fun j q => by rw [q, ← mul_pow]; exact W.ConsInjectiveIffLinearIndependentTheory.mono (W.ConsInjectiveIffLinearIndependentTheory.pow (a j) k) l⟩
theorem cardCondition_5 (h : CardCondition β x) (l : β ≤ β') {x' : κ → ℂ} {c c' : ℂ} (c0 : c ≠ 0) (c1 : c' ≠ 0) (e : ∀ i, c * x i = c' * x' i) : CardCondition β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨fun z => h.1 (funext fun i => (mul_eq_zero.1 ((e i).trans (by simp [z]))).resolve_left c0), s / c * c',
    mul_ne_zero (div_ne_zero s0 c0) c1, fun i => by rw [mul_assoc, ← e, ← mul_assoc, div_mul_cancel₀ _ c0]; exact W.ConsInjectiveIffLinearIndependentTheory.mono (a i) l⟩
end
theorem existsDifferentiableOnMetric {a b : ℕ} (Λ : Matrix (Fin a) (Fin b) ℚ) (z : MatrixMvPolynomialCondition a ℝ) (C : ℝ) (j : ℕ) :
    ∃ C' : ℝ, ∀ y, C * (1 + ‖aevalIff_2 Λ y + z‖) ^ j ≤ C' * (1 + ‖y‖) ^ j := by
  obtain ⟨A, p, e⟩ := (matrixInProof_4 Λ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨|C| * (1 + A + ‖z‖) ^ j, fun y => ?_⟩
  have : ‖aevalIff_2 Λ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by
    nlinarith [norm_nonneg y, norm_nonneg z, norm_add_le (aevalIff_2 Λ y) z, mul_nonneg (norm_nonneg y) (norm_nonneg z)]) j)
      (by positivity) (abs_nonneg C)
theorem powIdentityIdentity {a : ℕ} (y : MatrixMvPolynomialCondition a ℝ) : aevalIff_2 1 y = y := (congrArg (· *ᵥ y) matrixEqOne).trans (one_mulVec y)
open scoped Matrix.Norms.Operator in
theorem totalDegreeEqElim {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Λ : FlipCondition n ℝ →ₗ[ℝ] V) {A : FlipCondition n ℝ}
    (h : ∀ s : ℝ, Λ (exp (s • A)) = 0) : Λ A = 0 := by
  have := ((LinearMap.toContinuousLinearMap Λ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const' A (0 : ℝ))).unique
    ((hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq (.of_forall h))
  rwa [zero_smul, NormedSpace.exp_zero, mul_one] at this

variable {D H : Dt} {l l' : FlipCondition D.n ℚ} {y z : MatrixMvPolynomialCondition D.n ℝ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : memPts D.n}
  {t : FlipCondition D.n ℚ} {B B' : ℕ}
theorem aIdentity_5 : subgroupRingAut D (matrixInProof_6 1) = D.X := Set.ext fun y => and_iff_left (powIdentityIdentity y)
theorem subgroupEquiv_2 (h : γ ∈ D.subMembership 3) : ArithmeticActionCondition_2 D.L D.y₀ γ := (((canonicalHeights D 3).1 γ).1 h).1
theorem existsEqNegOfNatSmul (h : γ ∈ D.subMembership 3) : D.subsemiringDep D (isAlgebraicIff γ) := (canonicalHeights D 3).2 γ (subgroupEquiv_2 h)
theorem aevalIffEqArithmeticAction (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : aevalIff_2 (isAlgebraicIff γ) y = arithmeticAction γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem invEqRightInvSubMembershipEq (γ : memPts D.n) : isAlgebraicIff γ * isAlgebraicIff γ⁻¹ = 1 ∧ isAlgebraicIff γ⁻¹ * isAlgebraicIff γ = 1 := idealIdentityIdentity γ
theorem aevalIffIdentity {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : MatrixMvPolynomialCondition c ℝ) : aevalIff_2 (α * β) y = aevalIff_2 α (aevalIff_2 β y) :=
  (congrArg (· *ᵥ y) (mulIdentity_4 α β)).trans (mulVec_mulVec y _ _).symm
theorem arithmeticActionMemMatrix (h : γ ∈ D.subMembership 3) (m : y ∈ subgroupRingAut D (matrixInProof_6 l)) : arithmeticAction γ y ∈ subgroupRingAut D (matrixInProof_6 (isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹)) := ⟨arithmeticActionMembership (subgroupEquiv_2 h) m.1, by
  change aevalIff_2 _ _ = _
  rw [← aevalIffEqArithmeticAction, ← aevalIffIdentity, mul_assoc, (invEqRightInvSubMembershipEq γ).2, mul_one, aevalIffIdentity, show aevalIff_2 l y = y from m.2]⟩
theorem arithmeticActionInProof (h : γ ∈ D.subMembership 3) (m : submoduleAddSubmonoid D B y) : submoduleAddSubmonoid D B (arithmeticAction γ y) := by
  simpa only [one_pow, mul_one, aevalIffEqArithmeticAction] using aevalIff_21 (existsEqNegOfNatSmul h) (mvPolynomialMemCastRingHom _) ((congrArg (DenMatrixCondition 1) (inv_eq_right_inv (invEqRightInvSubMembershipEq γ).1)).mpr (mvPolynomialMemCastRingHom γ⁻¹.1)) m
theorem matrixMulIdentity (gp : IsHomogeneousAevalCondition) (withLpEqStar : SubsemiringDepCoprimeCondition) (s : IsStarProjectionCondition D) (h : γ ∈ D.subMembership 3) (m : KInProof D B t l) : KInProof D B t (isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹) := by
  obtain ⟨α, ⟨a1, a2, a3⟩, e⟩ := m
  choose A hA using (((canonicalHeights D 3).1 γ).1 h).2
  have := withLpEqStar D _ 1 s (existsEqNegOfNatSmul h) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [isAlgebraicIff, Matrix.one_apply, this])
  exact ⟨isAlgebraicIff γ * α, ⟨subsemiringDep_2 (existsEqNegOfNatSmul h) a1, (congrArg (· ∈ subgroupInProof_4 D) (mulIdentity_4 (isAlgebraicIff γ) α)).mpr (((gp D).2.2.1 _ this).2.2 _ a2),
     one_mul B ▸ denIdentity (mvPolynomialMemCastRingHom _) a3⟩, by
    rw [mul_assoc, ← mul_assoc (isAlgebraicIff γ⁻¹), (invEqRightInvSubMembershipEq γ).2, one_mul, mul_assoc, e, mul_assoc]⟩
theorem infLeInfFilterIdentityLe (m : KInProof D B t l) (h : B ≤ B') : KInProof D B' t l := m.imp fun _ a => ⟨⟨a.1.1, a.1.2.1, impDenIdentity a.1.2.2 h⟩, a.2⟩
theorem arithmeticActionIff {Γ k f} : mvPowerSeries_2 D Γ 1 k f ↔ f ∈ D.castGtDet ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * f y := by
  simp only [mvPowerSeries_2, InvariantKernel.distLeAdd, aIdentity_5, mul_one, one_mul, forall_const]; rfl
theorem submonoidEnd_6 {g r τ q} (h : submonoidEnd_2 (g := g) D l r τ B q) (a : B ≤ B') : submonoidEnd_2 D l r τ B' q :=
  ⟨⟨h.inv.1, h.inv.2.1, impDenIdentity h.inv.2.2.1 a, fun k => (h.inv.2.2.2.1 k).imp fun _ b => ⟨b.1, b.2.1.trans a, b.2.2⟩,
    h.inv.2.2.2.2⟩, h.lie, h.cenImpl.imp fun _ => Exists.imp fun _ b => ⟨b.1, fun A m => (b.2.1 A m).imp_left (le_trans' (Nat.cast_le.2 a)),
    b.2.2⟩, fun y m v e => (h.totalDegreeEqTrace y m v e).imp_right fun b z => (b z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 a) (valueNonneg_24 m.1 v))⟩
theorem impOfNatLe_3 (h : PrimeMatrixCondition H D φ B B) (a : B ≤ B') : PrimeMatrixCondition H D φ B' B' :=
  ⟨impDenIdentity h.1 a, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Nat.cast_le.2 a), h.2.2.2.2.2⟩
theorem hfMulApply {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (a : D.OpensDifferentiableAtToMulData f) (b : D.OpensDifferentiableAtToMulData g) (k : ℕ) : D.OpensDifferentiableAtToMulData fun y => f y * g y ^ k :=
  let ⟨u, a, a'⟩ := a; let ⟨v, b, b'⟩ := b
  ⟨fun x => u x * v x ^ k, a.mul (b.pow k), fun y m => congrArg₂ (· * · ^ k) (a' y m) (b' y m)⟩
theorem valuationLeFinrank (s : IsStarProjectionCondition D) : MatrixRankEvalDistinctSpanData D 1 D 1 0 := ⟨⟨s, by simp, fun x => by simp [valueEqZero]⟩, by simp [powIdentityIdentity, aIdentity_5],
  ⟨fun ω m => ⟨ω, m, by simp⟩, fun ω m => ⟨ω, m, by simp⟩⟩, 1, one_pos, by simp⟩
theorem mulEqOne_8 (s : MatrixRankEvalDistinctSpanData D l H φ z) : ∃ ψ : Matrix (Fin H.n) (Fin D.n) ℚ, ∀ y, aevalIff_2 ψ (aevalIff_2 φ y + z) + -aevalIff_2 ψ z = y := by
  obtain ⟨q, q0, e⟩ := s.isKillingDistinct
  refine ⟨q⁻¹ • ((isKillingDistinct H.L ℚ)⁻¹ * (φᵀ * isKillingDistinct D.L ℚ)), fun y => ((congrArg (· + _) (mulVec_add _ _ _)).trans (add_neg_cancel_right _ _)).trans
    ((aevalIffIdentity _ _ _).symm.trans ?_)⟩
  rw [Matrix.smul_mul, Matrix.mul_assoc, e, Matrix.mul_smul, inv_smul_smul₀ q0.ne', nonsing_inv_mul _ (detNeZero H.mem).isUnit, powIdentityIdentity]
theorem factorialBound (s : IsStarProjectionCondition D) (b : ContainsSpecialLinearImpl D) (u : MatrixRankEvalDistinctSpanData D l H φ z) : ContainsSpecialLinearImpl H := by
  obtain ⟨ω, m, n⟩ := b
  obtain ⟨ω', m', e⟩ := u.cenImpl.1 ω m
  obtain ⟨ψ, i⟩ := mulEqOne_8 u
  refine ⟨ω', m', fun q k => (s.2 (LinearMap.ker (ω - q • 1).mulVecLin) fun x v h => ?_).elim (fun h => u.hom.1.1 ?_) fun h =>
    n q (sub_eq_zero.1 (ext_iff_mulVec.2 fun v => (h.ge trivial : v ∈ _).trans (zero_mulVec v).symm))⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply] at h ⊢
    rw [mulVec_mulVec, (Commute.sub_left (m x) ((Commute.one_left _).smul_left q)).eq, ← mulVec_mulVec, h, mulVec_zero]
  · obtain rfl : φ = 0 := ext_iff_mulVec.2 fun v => (h.le (show (ω - q • 1) *ᵥ φ *ᵥ v = 0 by
      rw [mulVec_mulVec, Matrix.sub_mul, e, k]; simp) : φ *ᵥ v = 0).trans (zero_mulVec v).symm
    simpa [aevalIff_2] using (i _).symm
open scoped Matrix.Norms.Operator in
theorem mulMemOfReal (a : D.subsemiringDep D l) (b : l * l = 1) (e : subgroupRingAut D (matrixInProof_6 l) ⊆ subgroupRingAut D (matrixInProof_6 l')) (m : y ∈ subgroupRingAut D (matrixInProof_6 l)) :
    matrixInProof_4 l' * (ad D.L ℝ y * (1 + matrixInProof_4 l)) = ad D.L ℝ y * (1 + matrixInProof_4 l) ∧ matrixInProof_4 l * matrixInProof_4 l = 1 ∧ (matrixInProof_4 l)ᵀ * isKillingDistinct D.L ℝ = isKillingDistinct D.L ℝ * matrixInProof_4 l ∧
      Commute (matrixInProof_4 l) (ad D.L ℝ y) := by
  have q : matrixInProof_4 l * matrixInProof_4 l = 1 := (mulIdentity_4 l l).symm.trans ((congrArg matrixInProof_4 b).trans matrixEqOne)
  have c : ∀ v, matrixInProof_4 l *ᵥ v = v → Commute (matrixInProof_4 l) (ad D.L ℝ v) := fun v h => (matrixIdentity_14 a.2.2 v).trans (by rw [h])
  refine ⟨ext_iff_mulVec.2 fun u => ?_, q, by rw [← mul_one (_ * _), ← q, ← mul_assoc, (secEqProd a).isKillingDistinct], c y m.2⟩
  have k := c ((1 + matrixInProof_4 l) *ᵥ u) (by rw [mulVec_mulVec, mul_add, q, mul_one, add_comm])
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductEq y, mulVec_neg, neg_inj, ← sub_eq_zero]
  generalize (1 + matrixInProof_4 l) *ᵥ u = v at k
  refine totalDegreeEqElim (((matrixInProof_4 l').mulVecLin - LinearMap.id) ∘ₗ (mulVecBilin ℝ ℝ).flip y) fun s => sub_eq_zero.2 (e ⟨?_, ?_⟩).2
  · exact matrixMapSmulEq (L := D.L) s v ▸ (expMembership_2 D (s • v)).2 y m.1
  · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) (k.smul_right s).exp_right.eq).trans
      ((mulVec_mulVec _ _ _).symm.trans (congrArg _ m.2)))
open scoped Matrix.Norms.Operator in
theorem statement_eq_proof_type (s : IsStarProjectionCondition D) (a : D.subsemiringDep D l) (a' : D.subsemiringDep D l') (b : l * l = 1) (b' : l' * l' = 1) (e : subgroupRingAut D (matrixInProof_6 l) ⊆ subgroupRingAut D (matrixInProof_6 l'))
    (e' : subgroupRingAut D (matrixInProof_6 l') ⊆ subgroupRingAut D (matrixInProof_6 l)) (m : y ∈ subgroupRingAut D (matrixInProof_6 l)) : l = l' := by
  obtain ⟨p, q, k, c⟩ := mulMemOfReal a b e m
  obtain ⟨p', -, k', c'⟩ := mulMemOfReal a' b' e' (e m)
  have u := (isUnit_iff_isUnit_det _).2 (detNeZero (R := ℝ) D.mem).isUnit
  have sk := fun x => eq_neg_of_add_eq_zero_left (addEqZero (L := D.L) (R := ℝ) x)
  have t : matrixInProof_4 l * (matrixInProof_4 l' * ad D.L ℝ y) = ad D.L ℝ y := by
    have h := congrArg (·ᵀ * isKillingDistinct D.L ℝ) p
    simp only [transpose_mul, transpose_add, transpose_one, mul_assoc, k'] at h
    simp only [← mul_assoc _ (isKillingDistinct D.L ℝ), sk, neg_mul, mul_neg, neg_inj, add_mul, one_mul, k] at h
    simp only [← mul_assoc, k] at h
    simp only [mul_assoc, ← mul_add] at h
    replace h := u.mul_left_cancel h
    simp only [mul_add, mul_one] at p'
    rw [c'.eq, show ad D.L ℝ y * matrixInProof_4 l' = matrixInProof_4 l * ad D.L ℝ y from smul_right_injective _ (two_ne_zero' ℝ) (by
      linear_combination (norm := module) h - p'), ← mul_assoc, q, one_mul]
  have f : ∀ x ∈ D.X, matrixInProof_4 l' *ᵥ x = matrixInProof_4 l *ᵥ x := fun x o => by
    obtain ⟨_, ⟨v, rfl⟩, rfl, -⟩ := ((A.mvPolynomialIdentity_8 D).2.2.2.2 y m.1).2.2.1 x o
    have : Commute (matrixInProof_4 l * matrixInProof_4 l') (ad D.L ℝ (ad D.L ℝ y *ᵥ v)) := (((secEqProd a').mul (secEqProd a)).h _).trans (by rw [mulVec_mulVec, mul_assoc, t])
    rw [← one_mulVec (matrixInProof_4 l' *ᵥ _), ← q, ← mulVec_mulVec, mulVec_mulVec _ (matrixInProof_4 l) (matrixInProof_4 l'), mulVec_mulVec y, mulVecLin_apply, this.exp_right.eq,
      ← mulVec_mulVec, ← mulVec_mulVec, show matrixInProof_4 l' *ᵥ y = y from (e m).2, show matrixInProof_4 l *ᵥ y = y from m.2]
  let U : CoeffConstantZeroCondition D.n :=
    { carrier := {w | ∀ x ∈ D.X, isAdicCompleteIdeal w ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x = 0}
      zero_mem' x _ := by simp [isAdicCompleteIdeal, dotProduct]
      add_mem' := fun {v w} g h x o => by
        rw [show isAdicCompleteIdeal (v + w) = isAdicCompleteIdeal v + isAdicCompleteIdeal w from funext fun _ => Rat.cast_add _ _, add_dotProduct, g x o, h x o, add_zero]
      smul_mem' r w h x o := by rw [mapZsmulCastSmulEqZsmulEq, smul_dotProduct, h x o, smul_zero] }
  refine (s.2 U fun v w h x o => ?_).elim (fun h => ext_iff_mulVec.2 fun v => sub_eq_zero.1 (h.le fun x o => ?_)) fun h =>
    (s.1 (eq_zero_of_mulVec_eq_zero (detNeZero D.mem) (funext fun i => ?_))).elim
  · rw [← matrixIdentityMapNegEq_2, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, sk, neg_mulVec, dotProduct_neg, neg_eq_zero, ← mulVec_mulVec]
    exact totalDegreeEqElim (dotProductBilin ℝ ℝ (isAdicCompleteIdeal w) ∘ₗ (isKillingDistinct D.L ℝ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip x) fun r =>
      h _ (matrixMapSmulEq (L := D.L) r (isAdicCompleteIdeal v) ▸ (expMembership_2 D (r • isAdicCompleteIdeal v)).2 x o)
  · rw [show isAdicCompleteIdeal (l *ᵥ v - l' *ᵥ v) = isAdicCompleteIdeal (l *ᵥ v) - isAdicCompleteIdeal (l' *ᵥ v) from funext fun _ => Rat.cast_sub _ _, ← matrixIdentity_8, ← matrixIdentity_8, sub_dotProduct,
      ← vecMul_transpose, ← vecMul_transpose (matrixInProof_4 l'), ← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, k, k',
      ← mulVec_mulVec, ← mulVec_mulVec, f x o, sub_self]
  · simpa [isAdicCompleteIdeal, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)] using (h.ge trivial : Pi.single i 1 ∈ U) _ mvPolynomialEqSum
theorem ofRealIdentity_8 (h : isAlgebraicIff γ * l = l * isAlgebraicIff γ) : isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹ = l := by rw [h, mul_assoc, (invEqRightInvSubMembershipEq γ).1, mul_one]
theorem mvPolynomialNeAeval (s : IsStarProjectionCondition D) (a : D.subsemiringDep D l) (b : l * l = 1) (h : γ ∈ D.subMembership 3) (e : arithmeticAction γ '' subgroupRingAut D (matrixInProof_6 l) = subgroupRingAut D (matrixInProof_6 l)) (m : y ∈ subgroupRingAut D (matrixInProof_6 l)) :
    isAlgebraicIff γ * l = l * isAlgebraicIff γ := by
  have c : ∀ A, isAlgebraicIff γ⁻¹ * (isAlgebraicIff γ * A) = A := fun A => by rw [← mul_assoc, (invEqRightInvSubMembershipEq γ).2, one_mul]
  have := statement_eq_proof_type s a (subsemiringDep_2 (subsemiringDep_2 (existsEqNegOfNatSmul h) a) (existsEqNegOfNatSmul (inv_mem h))) b (by
    rw [mul_assoc, mul_assoc, mul_assoc, c, ← mul_assoc l, b, one_mul, (invEqRightInvSubMembershipEq γ).1])
      (e.ge.trans (Set.image_subset_iff.2 fun x o => arithmeticActionMemMatrix h o)) (fun x o => e.le ⟨_, by
        simpa only [mul_assoc, c, inv_inv, (invEqRightInvSubMembershipEq γ).2, mul_one] using arithmeticActionMemMatrix (inv_mem h) o, by
          rw [← AutomorphicForms.P.arithmeticActionIdentity, mul_inv_cancel, AutomorphicForms.P.arithmeticActionEqEval]⟩) m
  rw [← mul_one (_ * l), ← (invEqRightInvSubMembershipEq γ).2, ← mul_assoc, ← this]
theorem subMembershipLePow {M N : ℕ} (d : M ∣ N) : D.subMembership N ≤ D.subMembership M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem maxIdentity {M : ℕ} (p : 0 < M) (d : 3 ∣ M) : MatrixZModCondition D (D.subMembership M) (M ^ D.n ^ 2) := by
  have : NeZero M := ⟨p.ne'⟩
  have e : D.subMembership M = (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker ⊓ D.subMembership 3 := Subgroup.ext fun γ => by
    have : expSym M γ.1 1 ↔ γ ∈ (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker := by
      rw [MonoidHom.mem_ker, Units.ext_iff, ← Matrix.ext_iff]
      refine forall₂_congr fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans (eq_comm.trans (Eq.congr_right ?_))
      simp [one_apply]
    exact ⟨fun h => ⟨this.1 (((canonicalHeights D M).1 γ).1 h).2, subMembershipLePow d h⟩, fun h => ((canonicalHeights D M).1 γ).2 ⟨subgroupEquiv_2 h.2, this.2 h.1⟩⟩
  rw [MatrixZModCondition, e, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
  refine ⟨inf_le_right, Nat.card_pos, (Nat.card_le_card_of_injective (β := Fin D.n → Fin D.n → ZMod M) (fun g => g.1.1)
    fun _ _ h => Subtype.ext (Units.ext h)).trans_eq ?_⟩
  simp [← pow_mul, sq]

end PureShimura.FixedLocusForms.Ab
