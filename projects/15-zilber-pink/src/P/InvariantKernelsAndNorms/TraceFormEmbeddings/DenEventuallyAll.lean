import P.InvariantKernelsAndNorms.TraceFormEmbeddings.CommuteSelfMemAdjoinSingleton
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.ScalarEvalCharpoly
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.AevalEqPolynomial
import P.PureShimuraBounds.ZariskiClosureBounds.Range
import P.PureShimuraBounds.ZariskiClosureBounds.DenIsIntegral

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.W.ContainsSpecialLinearCondition_4
open Matrix Finset PureShimura PureShimura.L AckLeAckLtAckRightTheory PureShimura.FixedLocusForms PureShimura.FixedLocusForms.sourceInProof PureShimura.FixedLocusForms.SubmoduleSystem Filter
open PureShimuraBounds.SizeBounds (Sc Zd pNeNatDegree_3 denLeNum submoduleIff_6)
open PureShimura.W (aevalIff_2 matrixInProof_6 Pair)
open PureShimura.InvariantKernel (CardSubMembershipCondition)
section
variable {K a b c : Type} [Field K] {R i k : ℕ} {x y : K} {M M' : Matrix a b K}
def Z (R k : ℕ) (x : K) : Prop := IsAlgebraicSubringCondition (finrankEqSubmodule^[4 * k] R) x
def subringInProof_33 (R k : ℕ) (M : Matrix a b K) : Prop := ∀ i j, Z R k (M i j)
theorem mulEqDiagonal (h : IsAlgebraicSubringCondition (finrankEqSubmodule^[4] (finrankEqSubmodule^[4 * k] R)) x) : Z R (k + 1) x := by rwa [← Function.iterate_add_apply, add_comm] at h
theorem Z.up (h : Z R i x) (e : i ≤ k := by omega) : Z R k x := subringMono h (powBoundInProof_27 (by omega) R)
theorem subringInProof_33.up (h : subringInProof_33 R i M) (e : i ≤ k := by omega) : subringInProof_33 R k M := fun u v => (h u v).up e
theorem Z.mprInProof {s : Finset a} {f : a → K} (n : #s ≤ R) (h : ∀ j, Z R k (f j)) : Z R (k + 1) (∑ j ∈ s, f j) :=
  mulEqDiagonal (sumMembership_3 (n.trans (xLePow_2 _ R)) fun j _ => h j)
theorem subringInProof_33.mprInProof {s : Finset c} {f : c → Matrix a b K} (n : #s ≤ R) (h : ∀ j, subringInProof_33 R k (f j)) : subringInProof_33 R (k + 1) (∑ j ∈ s, f j) := fun u v =>
  Matrix.sum_apply u v s f ▸ Z.mprInProof n fun j => h j u v
theorem subringMatrix_14 {m : ℕ} {M : FlipCondition m ℚ} (h : (SizeBounds.subringInProof_5 M).p R) : subringInProof_33 R k (matrixInProof_6 M) := fun u v => Z.up (i := 0) (_root_.PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory.algebraMapIff_2 (Rat.castHom ℝ) (pNeNatDegree_3 (h u v)))
variable (g : ContainsSpecialLinearImpl R)
include g
theorem starIdentity (k : ℕ) : 2 ≤ finrankEqSubmodule^[k] R := le_trans (le_trans (by norm_num) g) (xLePow_2 k R)
theorem mvPolynomialPolynomial_3 {z : ℤ} (h : |z| ≤ 2) : Z R k (z : K) := have := starIdentity g (4 * k); subringInProof_14 (by omega) (by omega)
theorem Z.add (h : Z R k x) (h' : Z R k y) : Z R (k + 1) (x + y) := mulEqDiagonal (subringCard_3 h h' (starIdentity g _))
theorem Z.mul (h : Z R k x) (h' : Z R k y) : Z R (k + 1) (x * y) := mulEqDiagonal (subringCard_2 h h' (starIdentity g _))
theorem subringInProof_33.add (h : subringInProof_33 R k M) (h' : subringInProof_33 R k M') : subringInProof_33 R (k + 1) (M + M') := fun u v => (h u v).add g (h' u v)
theorem subringInProof_33.smul (h : Z R k x) (h' : subringInProof_33 R k M) : subringInProof_33 R (k + 1) (x • M) := fun u v => h.mul g (h' u v)
theorem subringInProof_33.ackMembership [DecidableEq a] : subringInProof_33 R k (1 : Matrix a a K) := fun u v => by
  rw [one_apply]
  split_ifs
  exacts [by simpa using mvPolynomialPolynomial_3 (K := K) g (z := 1) (by simp), by simpa using mvPolynomialPolynomial_3 (K := K) g (z := 0) (by simp)]
variable {n : ℕ} (l : n ≤ R)
include l
theorem inlIdentity_2 {u v : Fin n → K} (p : ∀ j, Z R k (u j)) (r : ∀ j, Z R k (v j)) : Z R (k + 2) (∑ j, u j * v j) :=
  Z.mprInProof ((card_fin n).trans_le l) fun j => (p j).mul g (r j)
theorem subringInProof_33.mul {A : Matrix a (Fin n) K} {C : Matrix (Fin n) c K} (h : subringInProof_33 R k A) (h' : subringInProof_33 R k C) : subringInProof_33 R (k + 2) (A * C) :=
  fun u v => inlIdentity_2 g l (h u) (h' · v)
theorem subringInProof_33.det {A : FlipCondition n K} (h : subringInProof_33 R k A) : Z R (k + 3) A.det := by
  rw [det_apply']
  refine mulEqDiagonal (sumMembership_3 ?_ fun σ _ => Z.mul g (mvPolynomialPolynomial_3 g (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; simp))
    (mulEqDiagonal (prodIffFilter (((card_fin n).trans_le l).trans (xLePow_2 _ R)) fun j _ => h _ j)))
  rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  exact ((Nat.factorial_le l).trans (isUnitFactorial R)).trans (powBoundInProof_27 (k := 1) (by omega) R)
theorem subringInProof_33.fderivIdentity {A : FlipCondition n K} (h : subringInProof_33 R k A) : subringInProof_33 R (k + 4) A⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  refine subringInProof_33.smul g (subringFderivIdentity (h.det g l)) fun x y => adjugate_apply A x y ▸ subringInProof_33.det g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using mvPolynomialPolynomial_3 (K := K) g (z := 1) (by simp), by simpa using mvPolynomialPolynomial_3 (K := K) g (z := 0) (by simp), h u v]
omit l
variable {L : LieLattice n} (s : MatrixDerivationCondition L R)
include s
theorem subringCastLe_2 (u v w) : Z R k (L.c u v w : K) := subringInProof_14 ((s.2 u v w).trans (Nat.cast_le.2 (xLePow_2 _ R))) (one_le_two.trans (starIdentity g _))
theorem subringInProof_438 {v : MatrixMvPolynomialCondition n K} (h : ∀ j, Z R k (v j)) : subringInProof_33 R (k + 2) (ad L K v) := fun x y => by
  simpa [ad, Matrix.sum_apply] using inlIdentity_2 g s.1 h fun j => subringCastLe_2 g s j x y
theorem subringInProof_378 : subringInProof_33 R 3 (isKillingDistinct L K) := fun u v => by
  simpa [isKillingDistinct, trace, mul_apply] using Z.mprInProof (s := univ) ((card_fin n).trans_le s.1) fun x => inlIdentity_2 (K := K) (k := 0) g s.1 (subringCastLe_2 g s u x) (subringCastLe_2 g s v · x)
end

theorem powLeMul_8 {n : ℕ} {M : FlipCondition n ℝ} (h : M.PosDef) (x : MatrixMvPolynomialCondition n ℝ) (i : Fin n) : x i ^ 2 ≤ M⁻¹ i i * (x ⬝ᵥ M *ᵥ x) := by
  have e : M *ᵥ M⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (M⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ M *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Mᵀ = M from h.1, e, single_one_dotProduct]
  rw [show M⁻¹ i i = (M⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize M⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ M *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    exact this.trans_eq (by ring)
  rw [discrim] at this
  linarith
theorem toBilinLeNorm {m R : ℕ} (g : ContainsSpecialLinearImpl R) (l : m ≤ R) {Q b : FlipCondition m ℝ} (h : Q.PosDef) (p : subringInProof_33 R 20 Q) (r : subringInProof_33 R 20 b) :
    ∃ C : ℕ, C ≤ A 1 R ∧ ∀ u, |u ⬝ᵥ b *ᵥ u| ≤ C * (u ⬝ᵥ Q *ᵥ u) := by
  have differentiableOnIdentity : ∀ x : ℝ, Z R 24 x → |x| ≤ (finrankEqSubmodule^[96] R + 1 : ℕ) := fun x e => by
    rw [Nat.cast_succ, ← Real.norm_eq_abs, ← Complex.norm_real]
    exact (_root_.PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory.denIsIntegral _ _ (_root_.PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory.algebraMapIff_2 Complex.ofRealHom e)).1
  have t := starIdentity g 96
  have l' := l.trans (xLePow_2 96 R)
  refine ⟨(finrankEqSubmodule^[96] R + 1) ^ 4, (derivIdealSheafIterate_pow_le (x := finrankEqSubmodule^[96] R) (by omega) (by omega)).trans
    ((Function.iterate_succ_apply' _ _ _).ge.trans (powBoundUnfold g (k := 97))), fun u => ?_⟩
  have q0 : 0 ≤ u ⬝ᵥ Q *ᵥ u := h.posSemidef.dotProduct_mulVec_nonneg u
  have k := fun i => (powLeMul_8 h u i).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (differentiableOnIdentity _ (p.fderivIdentity g l i i))) q0)
  replace r := fun i j => differentiableOnIdentity _ ((r i j).up (k := 24))
  replace l' : (m : ℝ) ≤ (finrankEqSubmodule^[96] R + 1 : ℕ) := Nat.cast_le.2 (by omega)
  rw [Nat.cast_pow]
  have powerSeries : (0 : ℝ) ≤ (finrankEqSubmodule^[96] R + 1 : ℕ) := Nat.cast_nonneg _
  clear differentiableOnIdentity t p
  generalize ((finrankEqSubmodule^[96] R + 1 : ℕ) : ℝ) = T, u ⬝ᵥ Q *ᵥ u = S at *
  have s : ∀ (f : Fin m → ℝ) (c : ℝ), 0 ≤ c → (∀ i, |f i| ≤ c) → |∑ i, f i| ≤ T * c := fun f c c0 e =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => e i).trans (by
      rw [card_fin, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right l' c0))
  refine (s _ (T * (T * (T * S))) (by positivity) fun i => ?_).trans_eq (by ring)
  rw [mulVec, dotProduct, mul_sum]
  refine s _ _ (by positivity) fun j => ?_
  rw [mul_left_comm, abs_mul]
  exact mul_le_mul (r i j) (abs_le.2 ⟨by linarith [k i, k j, sq_nonneg (u i + u j), add_sq (u i) (u j)],
    by linarith [k i, k j, sq_nonneg (u i - u j), sub_sq (u i) (u j)]⟩) (abs_nonneg _) powerSeries
theorem evalEqDivX {b : ℕ} (A : FlipCondition b ℚ) : ∀ᶠ N : ℕ in atTop, ∀ u v, (A u v).den ∣ N.factorial :=
  eventually_all.2 fun u => eventually_all.2 fun v => (eventually_ge_atTop _).mono fun _ => Nat.dvd_factorial (A u v).den_pos
theorem cardEqT {n m : ℕ} {ρ B : Fin n → FlipCondition m ℚ} (h : ∑ k, ρ k * B k = 1) : ∑ k, ρ k * ((ρ k)ᵀ * (∑ k, ρ k * (ρ k)ᵀ)⁻¹) = 1 := by
  simp only [← Matrix.mul_assoc]
  rw [← sum_mul]
  refine mul_nonsing_inv _ (Ne.isUnit fun z => ?_)
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  have := congrArg (v ⬝ᵥ ·) e
  simp only [sum_mulVec, dotProduct_sum, ← mulVec_mulVec, dotProduct_zero, mulVec_transpose, dotProduct_mulVec] at this
  have k := (sum_eq_zero_iff_of_nonneg fun k _ => sum_nonneg fun j _ => mul_self_nonneg ((v ᵥ* ρ k) j)).1 this
  refine v0 ((vecMul_one v).symm.trans ?_)
  rw [← h, vecMul_sum]
  exact sum_eq_zero fun j m => by rw [← vecMul_vecMul, dotProduct_self_eq_zero.1 (k j m), zero_vecMul]

variable [Sc] {D : Dt} {m : ℕ} {ρ : Fin D.n → FlipCondition m ℚ} {ψ a : FlipCondition m ℚ} {z : FlipCondition m ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {e : Fin 2 → FlipCondition m ℚ} {y : MatrixMvPolynomialCondition D.n ℝ}
theorem ackBound (M : ℕ) : SizeBounds.RelativeInequalityAt (SizeBounds.subringInProof_5 M) (SizeBounds.subringInProof_5 ((M.factorial + 1 + (M + 1) * M) * 20 + (M + M + M + M * M * M.factorial ^ 2 * M * M))) 99 :=
  inferInstance
theorem den (ψ a y z t e) {B : Fin D.n → FlipCondition m ℚ} (h : ∑ k, ρ k * B k = 1) : SizeBounds.matrixInProof_7 (Zd ρ ψ a y z t e) 3 SizeBounds.subringInProof_5 fun N : ℕ => ∃ B : Fin D.n → FlipCondition m ℚ, ∑ k, ρ k * B k = 1 ∧
    (((∀ k u v, (ρ k u v).den ∣ N.factorial) ∧ ∀ k u v, (B k u v).den ∣ N.factorial) ∧ (∀ k u v, (e k u v).den ∣ N.factorial) ∧
      ∀ u v, (ψ u v).den ∣ N.factorial) ∧ (∀ u v, (ψ⁻¹ u v).den ∣ N.factorial) ∧ (∀ u v, (a u v).den ∣ N.factorial) ∧
        ∀ u v, ((isKillingDistinct D.L ℚ)⁻¹ u v).den ∣ N.factorial :=
  .langSilvermanConjectureArithmetic (j := 1) (((((eventually_all.2 fun k => evalEqDivX (ρ k)).and (eventually_all.2 fun k => evalEqDivX (B k))).and
    ((eventually_all.2 fun k => evalEqDivX (e k)).and (evalEqDivX ψ))).and ((evalEqDivX ψ⁻¹).and ((evalEqDivX a).and (evalEqDivX (isKillingDistinct D.L ℚ)⁻¹)))).exists.imp
      fun _ k => ⟨B, h, k⟩) fun R g s => by
    have d := (submoduleIff_6.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have o : ∀ {n} {M : FlipCondition n ℚ}, subringInProof_33 R 9 M → ∀ u v, (M u v).den ∣ (A 1 R).factorial := fun h u v =>
      Nat.dvd_factorial (Rat.den_pos _) (denLeNum (subringMono (h u v) (powBoundUnfold g))).2
    have q : ∀ {M : FlipCondition m ℚ}, (SizeBounds.subringInProof_5 M).p R → subringInProof_33 R 0 M := fun h u v => pNeNatDegree_3 (h u v)
    have r := fun k => q (s.2.2.1 k)
    have r' : ∀ k, subringInProof_33 R 0 (ρ k)ᵀ := fun k u v => r k v u
    exact ⟨_, le_rfl, _, cardEqT h, ⟨⟨fun k => o (r k).up, fun k => o (subringInProof_33.mul g l (r' k).up ((subringInProof_33.mprInProof ((card_fin _).trans_le d.1) fun k =>
      (r k).mul g l (r' k)).fderivIdentity g l))⟩, fun k => o (q (s.2.2.2.2.2.2 k)).up, o (q s.2.2.2.1).up⟩, o ((q s.2.2.2.1).fderivIdentity g l).up,
      o (q s.2.2.2.2.1).up, o ((subringInProof_378 g d).fderivIdentity g d.1).up⟩
theorem matrixGt_56 (ρ : Fin D.n → FlipCondition m ℚ) (ψ a z t e) (h : y ∈ D.X) : SizeBounds.matrixInProof_7 (Zd ρ ψ a y z t e) 3 SizeBounds.subringInProof_5 fun C : ℕ => ∀ u,
    |u ⬝ᵥ (of fun k l => (matrixInProof_6 (ρ k) * matrixInProof_6 (ρ l)).trace) *ᵥ u| ≤ C * (u ⬝ᵥ D.summableGtExp y *ᵥ u) :=
  .langSilvermanConjectureArithmetic (j := 1) (singleIdentity_8 (SiegelModularVarieties.ThetaGaloisAction.sumBound_22 (TorCondition.posDefInProof h)) _) fun R g s => by
    have d := (submoduleIff_6.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have u := subringInProof_438 (k := 0) g d s.1.2.1
    refine toBilinLeNorm g d.1 (TorCondition.posDefInProof h) ?_ fun k j => Z.up (Z.mprInProof ((card_fin _).trans_le l) fun i =>
      subringInProof_33.mul (k := 0) g l (subringMatrix_14 (s.2.2.1 k)) (subringMatrix_14 (s.2.2.1 j)) i i)
    have := subringInProof_33.smul g (mvPolynomialPolynomial_3 g (z := -1) (by simp)) (subringInProof_33.mul g d.1 ((subringInProof_378 g d).up (k := 6)) ((subringInProof_33.ackMembership g).add g
      (subringInProof_33.smul g (mvPolynomialPolynomial_3 g (z := 2) (by simp)) (u.mul g d.1 u))))
    rw [Int.cast_neg, Int.cast_one, neg_one_smul, Int.cast_ofNat, ← sq] at this
    exact this.up
theorem matrixGt_63 (ρ : Fin D.n → FlipCondition m ℚ) (ψ a y z t e) : SizeBounds.matrixInProof_7 (Zd ρ ψ a y z t e) 3 SizeBounds.subringInProof_5 fun C : ℕ => ∀ u,
    |u ⬝ᵥ (matrixInProof_6 a * matrixInProof_6 a) *ᵥ u| ≤ C * (u ⬝ᵥ (1 : FlipCondition m ℝ) *ᵥ u) :=
  .langSilvermanConjectureArithmetic (j := 1) (singleIdentity_8 (SiegelModularVarieties.ThetaGaloisAction.sumBound_22 .one) _) fun _ g s =>
    toBilinLeNorm g s.2.1 .one (subringInProof_33.ackMembership g) (subringInProof_33.mul (k := 18) g s.2.1 (subringMatrix_14 s.2.2.2.2.1) (subringMatrix_14 s.2.2.2.2.1))
theorem matrixInProof_4 (p : Pair D m ρ ψ a z t e) (hy : y ∈ D.X) (f : ∀ i, aevalIff_2 (t i) y = y) : SizeBounds.matrixInProof_7 (Zd ρ ψ a y z t e) 3 SizeBounds.subringInProof_5 fun q : ℚ => 0 < q ∧
    ∀ i, ∀ v ∈ D.pp y, aevalIff_2 (t i) v = v → (elimCard_3 ρ v ^ 2 * matrixInProof_6 (e i)).trace = q * (v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) :=
  .langSilvermanConjectureArithmetic (j := 1) (aevalIffEqElimCard p hy f) fun R g s => by
    by_cases o : ∀ i, ∀ v ∈ D.pp y, aevalIff_2 (t i) v = v → v = 0
    · have := one_le_two.trans ((starIdentity g 0).trans (powBoundUnfold g))
      exact ⟨1, ⟨this, this⟩, one_pos, fun i v a b => by simp [o i v a b, elimCard_3]⟩
    push Not at o
    obtain ⟨i, _, ⟨w, rfl⟩, b0Impl, c0⟩ := o
    refine (aevalIffEqElimCard p hy f).imp fun q h => ⟨denLeNum ?_, h⟩
    have d := (submoduleIff_6.1 s.1.1.1).2.1
    have l : m ≤ R := s.2.1
    have c : matrixInProof_6 (t i) * ad D.L ℝ y = ad D.L ℝ y * matrixInProof_6 (t i) :=
      (matrixIdentity_14 (p.inv i).1.2.2 y).trans (congrArg (ad D.L ℝ · * _) (f i))
    have tt : matrixInProof_6 (t i) * matrixInProof_6 (t i) = 1 := ((Rat.castHom ℝ).mapMatrix.map_mul _ _).symm.trans (by rw [(p.inv i).2.1, map_one])
    have wittVectorLow := subringInProof_33.mul g d.1 (subringInProof_438 (k := 0) g d s.1.2.1) ((subringInProof_33.ackMembership g).add g (subringMatrix_14 (s.1.2.2 i)))
    have fx : matrixInProof_6 (t i) * (ad D.L ℝ y * (1 + matrixInProof_6 (t i))) = ad D.L ℝ y * (1 + matrixInProof_6 (t i)) := by
      rw [← mul_assoc, c, mul_assoc, mul_add, mul_one, tt, add_comm]
    obtain ⟨k, n⟩ : ∃ k, (ad D.L ℝ y * (1 + matrixInProof_6 (t i))) *ᵥ Pi.single k 1 ≠ 0 := by
      by_contra! z
      have := congrArg (· *ᵥ w) (show ad D.L ℝ y * (1 + matrixInProof_6 (t i)) = 0 from Matrix.ext fun u v =>
        congrFun ((mulVec_single_one _ v).symm.trans (z v)) u)
      simp only [mul_add, mul_one, ← c, add_mulVec, ← mulVec_mulVec, zero_mulVec] at this
      exact c0 (funext fun j => add_self_eq_zero.1 (congrFun ((congrArg (ad D.L ℝ y *ᵥ w + ·) b0Impl.symm).trans this) j))
    have mv : (ad D.L ℝ y * (1 + matrixInProof_6 (t i))) *ᵥ Pi.single k 1 ∈ D.pp y := ⟨_, (mulVecLin_apply _ _).trans (mulVec_mulVec _ _ _)⟩
    have toSubmoduleInProof : ∀ j, Z R 4 (((ad D.L ℝ y * (1 + matrixInProof_6 (t i))) *ᵥ Pi.single k 1) j) := fun j => by rw [mulVec_single_one]; exact wittVectorLow j k
    have e1 := h.2 i _ mv ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) fx))
    generalize (ad D.L ℝ y * (1 + matrixInProof_6 (t i))) *ᵥ Pi.single k 1 = v at n mv toSubmoduleInProof e1
    have mvPolynomialInProof : v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v ≠ 0 := (traceIdentityMulVecNegEq ((iffMulVecNegNegEqIffEqNeg hy).1 mv) v).symm.trans_ne ((TorCondition.posDefInProof hy).dotProduct_mulVec_pos n).ne'
    have cardIdentity_2 : subringInProof_33 R 6 (elimCard_3 ρ v) := subringInProof_33.mprInProof ((card_fin _).trans_le d.1) fun j => subringInProof_33.smul g (toSubmoduleInProof j) (subringMatrix_14 (s.2.2.1 j))
    have z1Impl : Z R 11 (elimCard_3 ρ v ^ 2 * matrixInProof_6 (e i)).trace := sq (elimCard_3 ρ v) ▸ Z.mprInProof ((card_fin _).trans_le l) fun j =>
      subringInProof_33.mul g l (cardIdentity_2.mul g l cardIdentity_2) (subringMatrix_14 (s.2.2.2.2.2.2 i)) j j
    have z2Impl : Z R 11 (v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) := Z.up (inlIdentity_2 (k := 6) g d.1 (fun j => (toSubmoduleInProof j).up) fun j =>
      inlIdentity_2 g d.1 (fun u => (subringInProof_378 g d j u).up) toSubmoduleInProof)
    obtain ⟨P, p0, p1, p2, p3Impl⟩ := subringMono (z1Impl.mul g (subringFderivIdentity z2Impl)) (powBoundUnfold g)
    rw [e1, mul_inv_cancel_right₀ mvPolynomialInProof] at p3Impl
    exact ⟨P, p0, p1, p2, (Rat.castHom ℝ).injective (((Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom q P).symm.trans p3Impl).trans
      (map_zero _).symm)⟩
open SizeBounds (RelativeInequalityAt ValuationSubringValuationCondition) in
theorem fin {n N zeroLocusGt caImpl C₁ C₂ i j j' k : ℕ} {addBound_2 : Fin 2 → ℕ} (bN : RelativeInequalityAt (Zd ρ ψ a y z t e) (SizeBounds.subringInProof_5 N) 3) (b1Impl : RelativeInequalityAt (Zd ρ ψ a y z t e) (SizeBounds.subringInProof_5 C₁) 3)
    (b2Impl : RelativeInequalityAt (Zd ρ ψ a y z t e) (SizeBounds.subringInProof_5 C₂) 3) (elimInProof_5 : RelativeInequalityAt ((SizeBounds.subringInProof_5 n).depGt .top) (SizeBounds.subringInProof_5 zeroLocusGt) i) (boundedDegreePolynomial : RelativeInequalityAt (SizeBounds.subringInProof_5 (n * n)) (SizeBounds.subringInProof_5 caImpl) j)
    (prodEvalIdentity : ∀ u, RelativeInequalityAt ((SizeBounds.subringInProof_5 D).depGt (SizeBounds.subringInProof_5 (t u))) (SizeBounds.subringInProof_5 (addBound_2 u)) j') (l : 99 + (i + j + j' + 3) ≤ k) :
    RelativeInequalityAt ((Zd ρ ψ a y z t e).depGt (SizeBounds.subringInProof_5 n))
      (SizeBounds.subringInProof_5 ((N.factorial + 1 + (zeroLocusGt + 1) * caImpl) * 20 + (addBound_2 0 + addBound_2 1 + C₁ + n * n * N.factorial ^ 2 * C₂ * m))) k := ⟨fun R s => by
  have u : ∀ {x h : ℕ}, x ≤ ValuationSubringValuationCondition h R → h ≤ i + j + j' + 3 → x ≤ ValuationSubringValuationCondition (i + j + j' + 3) R := fun p q => p.trans (SizeBounds.monotoneInProof_5 q le_rfl)
  have h1 := u (bN.le R s.1) (by omega)
  have h2 := u (b1Impl.le R s.1) (by omega)
  have h3 := u (b2Impl.le R s.1) (by omega)
  have h4 := u (elimInProof_5.le R ⟨s.2, trivial⟩) (by omega)
  have h5 := u (le_trans (boundedDegreePolynomial.le _ (((Nat.mul_le_mul s.2 s.2).trans (SizeBounds.finrankEqSubmodule R).2.1).trans (SizeBounds.factorialBound R).1)) (SizeBounds.addIdentity_45 j 1 R).ge) (by omega)
  have h6Impl := fun v => u ((prodEvalIdentity v).le R ⟨s.1.1.1.1, s.1.1.2.2 v⟩) (by omega)
  have h7 := u (h := 0) s.2 (by omega)
  have h8Impl := u (h := 0) s.1.2.1 (by omega)
  refine le_trans ?_ ((SizeBounds.addIdentity_45 _ _ R).ge.trans (SizeBounds.monotoneInProof_5 l le_rfl))
  generalize ValuationSubringValuationCondition (i + j + j' + 3) R = M at h1 h2 h3 h4 h5 h6Impl h7 h8Impl
  refine le_trans ?_ ((ackBound M).le M le_rfl)
  have := Nat.factorial_le h1
  have := h6Impl 0
  have := h6Impl 1
  show _ ≤ _
  gcongr⟩

end PureShimuraBounds.W.ContainsSpecialLinearCondition_4
