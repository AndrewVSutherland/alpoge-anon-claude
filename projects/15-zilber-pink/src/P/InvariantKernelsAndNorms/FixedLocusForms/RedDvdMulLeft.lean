import P.InvariantKernelsAndNorms.WeightFiltrations.MulVecMulVecInvMem
import P.InvariantKernelsAndNorms.FixedLocusForms.SubMembershipSubringCondition
import P.InvariantKernelsAndNorms.FixedLocusForms.DetSubMembershipCondition
import P.InvariantKernelsAndNorms.FixedLocusForms.EvalAlgHomNoZeroDivisors
import P.PureShimuraVarieties.HermitianSymmetricDomains.LogDetEqMax
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.FintypeLinearCombinationInjectiveHasDerivAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.MatrixPosDefCondition
open Matrix Complex PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.A
open W (subgroupInProof_4 IsStarProjectionCondition PrimeMatrixCondition aevalIff_2 RankMatrixCondition Int)
open AutomorphicForms (BasisAevalIdentityCondition adjoinEqA SubmoduleCondition)
open AutomorphicForms.P (mvPolynomialEqSum)
open N (IsUnitCondition ComapIdentitySubmoduleCondition)
open Z.submonoidCondition (idealIdentity_7 ofRealInProof ofRealInProof_2)

theorem mulBoundInProof_21 {A κ : Type} [Fintype κ] {Y : Set A} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} (h : Int Y Set.univ k a b) :
    ∃ C : ℝ, ∀ y ∈ Y, ‖a y‖ ≤ C * ‖b y‖ ^ k := by
  obtain ⟨P, m, p, e⟩ := h
  let c := 1 + ∑ i ∈ Finset.range P.natDegree, ∑ μ ∈ (P.coeff i).support, ‖(P.coeff i).coeff μ‖
  have c1 : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  refine ⟨_ * c, fun y hy => (W.NsmulLeNsmulLeftAddNsmulTheory.pNeNatDegree (Finset.range P.natDegree) id (fun i => MvPolynomial.eval (b y) (P.coeff i)) P.natDegree
    (c * ‖b y‖ ^ k) (a y) (by positivity) (fun _ => Finset.mem_range.1) (fun i hi => ?_) ?_).trans_eq (mul_assoc _ _ _).symm⟩
  · rw [MvPolynomial.eval_eq, mul_pow, ← pow_mul']
    refine (norm_sum_le_of_le _ (n := fun μ => ‖(P.coeff i).coeff μ‖ * ‖b y‖ ^ ((P.natDegree - i) * k)) fun μ t => ?_).trans ?_
    · rw [norm_mul, norm_prod, ← (p i).1 (MvPolynomial.mem_support_iff.1 t), Finsupp.weight_apply, Finsupp.sum,
        ← Finset.prod_pow_eq_pow_sum]
      gcongr with j
      simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (b y) j) _
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (((Finset.single_le_sum (f := fun i => ∑ μ ∈ (P.coeff i).support, ‖(P.coeff i).coeff μ‖)
        (fun _ _ => by positivity) hi).trans (le_add_of_nonneg_left zero_le_one)).trans
          (le_self_pow₀ c1 (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)))) (by positivity)
  · rw [← e y hy, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_comm]; rfl
variable {H D : Dt} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {N X : ℕ}
theorem subringExtIdentity_3 (a : D.IsCompactIndLinearIndependentYData) (t : ℂ) (z : Fin a.m → ℂ) : a.subringExt (t • z) = t • a.subringExt z := by
  simp only [Dt.IsCompactIndLinearIndependentYData.subringExt, Finset.smul_sum, Pi.smul_apply, smul_assoc]
theorem subringExtGt (a : D.IsCompactIndLinearIndependentYData) (z : Fin a.m → ℂ) : Dv (fun t => D.e2 (a.subringExt ((t : ℂ) • z))) (ad D.L ℂ (a.subringExt z)) :=
  ⟨by simp [subringExtIdentity_3, AutomorphicForms.Y.oneIdentity_12, -zero_smul, zero_smul ℂ (a.subringExt z)], fun s t => by simp only [ofReal_add, add_smul, subringExtIdentity_2], fun l => by
    convert (((hasDerivAt_id (0 : ℝ)).smul_const (l (ad D.L ℂ (a.subringExt z)))).const_add (l 1)).add ((hasDerivAt_pow 2 (0 : ℝ)).smul_const
      (l ((2 : ℂ)⁻¹ • ad D.L ℂ (a.subringExt z) ^ 2))) using 1
    · funext t
      dsimp only
      rw [subringExtIdentity_3, Dt.e2, matrixMapSmulEq, coe_smul, smul_pow, smul_comm, map_add, map_add, map_smul, map_smul]; rfl
    · simp⟩
abbrev mulVecLinMatrixIdentity (φ : Matrix (Fin D.n) (Fin H.n) ℚ) : CoeffConstantZeroCondition D.n := (⊤ : CoeffConstantZeroCondition H.n).map φ.mulVecLin
variable (s' : IsStarProjectionCondition H) (s : IsStarProjectionCondition D) (b : PrimeMatrixCondition H D φ N X)
include s' s b
theorem matrixIdentity_28 : D.SubSubmoduleCondition (mulVecLinMatrixIdentity φ) (matrixInProof_4 φ *ᵥ H.y₀) ∧ D.submoduleSubmodule (mulVecLinMatrixIdentity φ) (matrixInProof_4 φ *ᵥ H.y₀) = (matrixInProof_4 φ).mulVec '' H.X := by
  obtain ⟨h, e, -⟩ := aEqZero_8 s' s b
  refine ⟨submoduleSpanInduction ⟨b.2.2.2.1 _ mvPolynomialEqSum, by rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩; exact ⟨_, trivial, (mulVecMulVecCharZeroEq (b.2.2.1 u).symm v).symm⟩,
    submoduleIdentity_3 φ ▸ ⟨_, yMemSubmodule, rfl⟩⟩, Set.ext fun x => ⟨fun ⟨m, k⟩ => ?_, ?_⟩⟩
  · obtain ⟨v, -, k⟩ := (submoduleIdentity_3 φ).le k
    obtain rfl : matrixInProof_4 φ *ᵥ (v + H.y₀) = x := (mulVec_add _ _ _).trans (add_eq_of_eq_sub k)
    exact ⟨_, h.pNeNatDegree_2 (by positivity) (by rwa [add_zero]), rfl⟩
  · rintro ⟨y, m, rfl⟩
    exact ⟨b.2.2.2.1 y m, submoduleIdentity_3 φ ▸ ⟨y - H.y₀, yMemSubmodule, map_sub _ _ _⟩⟩
theorem singleEqProdIdentity {Z : MatrixMvPolynomialCondition H.n ℂ} {x y : MatrixMvPolynomialCondition H.n ℝ} (m : y ∈ H.X) : D.subringInProof_7 ((matrixInProof_4 φ).map ofReal *ᵥ Z) (matrixInProof_4 φ *ᵥ x) (matrixInProof_4 φ *ᵥ y) ↔ H.subringInProof_7 Z x y := by
  have h := (aEqZero_8 s' s b).1
  simpa only [add_zero, ComapIdentitySubmoduleCondition, Dt.subringInProof_7] using h.algebraicIndependentEqZero (x := x) (h.e2 Z) (by rw [continuousComapIdentity, map_zero, mulVec_zero]) m
theorem pull (sl : AutomorphicForms.MinpolyIdentitySliceCondition) (a : D.IsCompactIndLinearIndependentYData) (n : ∀ j, zeroLocusGt (a.N j) ∈ mulVecLinMatrixIdentity φ) : ∃ (a' : H.IsCompactIndLinearIndependentYData) (ζ : (Fin a.m → ℂ) → Fin a'.m → ℂ),
    ∀ z, (matrixInProof_4 φ).map ofReal *ᵥ a'.subringExt (ζ z) = a.subringExt z ∧ ((∀ j, 0 ≤ (z j).im) → ∀ j, 0 ≤ (ζ z j).im) := by
  choose v _ hvImpl using n
  obtain ⟨d, d0, hd⟩ := idealIdentityIdentity_6 (of v)
  choose n hn using fun i j => Subring.mem_bot.1 (hd i j)
  obtain ⟨ψ, l⟩ := mulEqOne_8 b.2.1
  have e : ∀ j, φ *ᵥ zeroLocusGt (n j) = zeroLocusGt ((d : ℤ) • a.N j) := fun j => by
    rw [show zeroLocusGt (n j) = (d : ℚ) • v j from funext (hn j), mulVec_smul, show φ *ᵥ v j = _ from hvImpl j]
    exact funext fun i => by simp [zeroLocusGt]
  let f := fun k => (Int.castRingHom ℚ).mapMatrix (m := Fin k)
  have w : ∀ j, f _ ((d : ℤ) • ad D.L ℤ (a.N j)) * φ = φ * f _ (ad H.L ℤ (n j)) := fun j => by
    rw [← matrixMapSmulEq, ← AutomorphicForms.Y.castRingHomIdentity_2, ← AutomorphicForms.Y.castRingHomIdentity_2]
    exact (congrArg (ad D.L ℚ · * φ) (e j)).symm.trans (b.2.2.1 _).symm
  have cm : ∀ k (A : FlipCondition k ℤ) x, zeroLocusGt (A *ᵥ x) = f k A *ᵥ zeroLocusGt x := fun k A x => funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) A x i
  have z1Impl : ∀ z : Fin a.m → ℂ, (matrixInProof_4 φ).map ofReal *ᵥ (∑ j, z j • fun i => (n j i : ℂ)) = a.subringExt ((d : ℂ) • z) := fun z => by
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_smul, show (fun i => (n j i : ℂ)) = comapIdentity (isAdicCompleteIdeal (zeroLocusGt (n j))) from funext fun i => by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt], ← comapIdentityEqOfReal, matrixIdentity_8, e]
    exact funext fun i => by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt, mul_left_comm, mul_assoc]
  refine ⟨⟨a.m, n, ∅, ⟨isCompact_empty, Set.empty_subset _⟩, Fintype.linearIndependent_iff.2 fun g t j => ?_, fun i j k => ⟨?_, ?_⟩,
    fun z p x m => ?_, ⟨0, fun _ _ _ => False.elim⟩⟩, fun z => (d : ℂ)⁻¹ • z, fun z => ⟨(z1Impl _).trans (by
      rw [smul_inv_smul₀ (Nat.cast_ne_zero.2 d0.ne')]), fun p j => by simpa using mul_nonneg (by positivity) (p j)⟩⟩
  · have := z1Impl fun j => g j
    rw [show ∑ j, _ = (0 : MatrixMvPolynomialCondition H.n ℂ) from funext fun i => by simpa using congrArg (Int.cast : ℤ → ℂ) (congrFun t i), mulVec_zero,
      subringExtIdentity_3, eq_comm, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 d0.ne')] at this
    exact Fintype.linearIndependent_iff.1 a.ind g (funext fun i => Int.cast_injective (α := ℂ) (by
      simpa [Dt.IsCompactIndLinearIndependentYData.subringExt] using congrFun this i)) j
  · have := mulVecMulVecCharZeroEq (w i) (zeroLocusGt (n j))
    rw [e, ← cm, ← cm, smul_mulVec, mulVec_smul, (a.mvPolynomialNeAeval i j k).1] at this
    replace this := congrArg (ψ *ᵥ ·) this
    simp only [mulVec_mulVec, l, one_mulVec, smul_zero, show zeroLocusGt (0 : MatrixMvPolynomialCondition D.n ℤ) = 0 from funext fun _ => Int.cast_zero,
      mulVec_zero] at this
    exact funext fun i => Int.cast_eq_zero.1 (congrFun this.symm i)
  · have := congrArg (ψ * ·) (subalgebraInProof_34 (subalgebraInProof_34 (w i) (w j)) (w k))
    simp only [← map_mul, smul_mul_smul_comm, (a.mvPolynomialNeAeval i j k).2, smul_zero, map_zero, ← Matrix.mul_assoc, l, Matrix.mul_zero,
      Matrix.zero_mul, one_mul] at this
    exact Matrix.ext fun i j => Int.cast_eq_zero.1 (congrFun₂ this.symm i j)
  · obtain ⟨y, t⟩ := a.pos ((d : ℂ) • z) (fun j => by simpa using mul_nonneg d.cast_nonneg (p j)) _ (b.2.2.2.1 x m)
    obtain ⟨-, -, -, -, k, -⟩ := sl D a _ _ (matrixIdentity_28 s' s b).1 fun j => ⟨v j, trivial, hvImpl j⟩
    obtain ⟨y, m', rfl⟩ := (matrixIdentity_28 s' s b).2.le (k _ _ y ((matrixIdentity_28 s' s b).2.ge ⟨x, m, rfl⟩) t)
    exact ⟨y, (singleEqProdIdentity s' s b m').1 (by rw [z1Impl]; exact t)⟩
theorem sMemEval (cn : BasisAevalIdentityCondition) (k : ModelClosedConditionCondition) (withLpEqStar : SubsemiringDepCoprimeCondition) : ∃ u ∈ H.castGtDet, (fun y => (u y)⁻¹) ∈ H.castGtDet ∧ ∀ x ∈ H.X, u x ≠ 0 ∧
    (∀ γ ∈ D.subMembership 3, ∀ γ', ArithmeticActionCondition_2 H.L H.y₀ γ' → isAlgebraicIff γ * φ = φ * isAlgebraicIff γ' → arithmeticAction γ (matrixInProof_4 φ *ᵥ x) = matrixInProof_4 φ *ᵥ arithmeticAction γ' x ∧
      u (arithmeticAction γ' x) * D.castGt (adjoinEqA D γ) (matrixInProof_4 φ *ᵥ x) = H.castGt (adjoinEqA H γ') x ^ (D.n / H.n) * u x) ∧ ∀ (a : D.IsCompactIndLinearIndependentYData) (a' : H.IsCompactIndLinearIndependentYData) z z' y,
      (matrixInProof_4 φ).map ofReal *ᵥ a'.subringExt z' = a.subringExt z → (∀ j, 0 ≤ (z' j).im) → H.subringInProof_7 (a'.subringExt z') x y →
        u y * D.castGt (D.e2 (a.subringExt z)) (matrixInProof_4 φ *ᵥ x) = H.castGt (H.e2 (a'.subringExt z')) x ^ (D.n / H.n) * u x := by
  obtain ⟨h, -, un⟩ := aEqZero_8 s' s b
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := castGtEqSubring h cn k
  have differentiableOnIdentity : ((1 : ℕ) : ℝ) * (D.n / H.n : ℕ) = (D.n / H.n : ℕ) := by simp
  refine ⟨u, u1, primrecGtUnpair, fun x m => ⟨(wittVector x m).1, fun γ g γ' g' e => ?_, fun a a' z z' y e p t => ?_⟩⟩
  · have a := ((canonicalHeights D 3).1 γ).1 g
    have i : idealIdentity ℝ γ * matrixInProof_4 φ = matrixInProof_4 φ * idealIdentity ℝ γ' := by rw [← castIdentity, ← castIdentity, ← mulIdentity_4, e, mulIdentity_4]
    obtain ⟨G, l⟩ := h.normLeC.lift cn rfl differentiableOnIdentity (transitionMapImpl withLpEqStar s' b.2.1 b.2.2.1 g e fun _ => AutomorphicForms.Y.arithmeticActionMembership_3 g')
    obtain ⟨G', l'⟩ := (matrixInProof_637 (connectedComponentInSubsetIsClosed oneMemSubgroup)).lift (a := 1) (b := 1) cn (by simp) (by simp)
      (transitionMapImpl (φ := 1) withLpEqStar s (by simp) (by simp) g (by simp) fun _ => AutomorphicForms.Y.arithmeticActionMembership_3 a.1)
    obtain rfl : G' = idealIdentity ℝ γ := by simpa using l'.submoduleInProof_59.1
    obtain rfl : G = idealIdentity ℝ γ := sub_eq_zero.1 (un _ (fun T t => mulIdentity_153 (l.cm T t) (l'.cm T t)) (by
      rw [Matrix.sub_mul, i]; exact sub_eq_zero.2 l.submoduleInProof_59.1))
    have c := (wittVector x m).2.2 _ (arithmeticAction γ' x) (ofRealInProof l'.aevalMemSubmodule.1.1) (arithmeticActionBij ⟨i, mulVec_zero _⟩ x ▸ ofRealInProof_2 l'.aevalMemSubmodule.1 (h.mem x m))
    rw [idealIdentityIdentity_7, idealIdentityIdentity_7, ← add_zero (matrixInProof_4 φ *ᵥ x), c, add_zero]
    exact ⟨mulVecMulVecCharZeroEq i x, congrArg (· * _) ((pow_one _).symm.trans (add_zero (matrixInProof_4 φ *ᵥ x) ▸ l.j x m :))⟩
  · have r : ∀ (t : ℂ) y, H.subringInProof_7 (a'.subringExt (t • z')) x y → ComapIdentitySubmoduleCondition D (D.e2 (a.subringExt (t • z))) (matrixInProof_4 φ *ᵥ x + 0) (matrixInProof_4 φ *ᵥ y + 0) := fun t y k => by
      rw [add_zero, add_zero, subringExtIdentity_3, ← e, ← mulVec_smul, ← subringExtIdentity_3]; exact (singleEqProdIdentity s' s b k.1).2 k
    have := h.normLeC.aevalIff_8 cn rfl differentiableOnIdentity (G := fun t => D.e2 (a.subringExt ((t : ℂ) • z))) (e ▸ subringExtGt a z :) (subringExtGt a' z') m fun t t0 =>
      ⟨AutomorphicForms.Y.subringExt_2 (D := D) comapIdentityConnectedComponentIn a _, AutomorphicForms.Y.subringExt_2 comapIdentityConnectedComponentIn a' _, (a'.pos ((t : ℂ) • z') (fun j => by
        simpa using mul_nonneg t0.1 (p j)) x m).imp fun y k => ⟨k, (AutomorphicForms.P.connectedComponentInEqCastGtEq _).ge (r _ y k).1, (r _ y k).2⟩⟩
    have c := (wittVector x m).2.2 _ y (AutomorphicForms.Y.subringExt_2 comapIdentityConnectedComponentIn a _) (r 1 y ((one_smul ℂ z').symm ▸ t))
    rw [ofReal_one, pow_one] at this
    simpa only [one_smul, add_zero] using c.trans (congrArg (· * _) this)
omit s' s b in
theorem univGtAevalIff (cn : BasisAevalIdentityCondition) (k : ModelClosedConditionCondition) (withLpEqStar : SubsemiringDepCoprimeCondition) (red : SubmoduleIsHomogeneousCondition) (submoduleInProof_37 : F.RelBoundSubmoduleSubmoduleCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition) (bp : AutomorphicForms.SubmoduleSubmoduleSubringCondition) (sl : AutomorphicForms.MinpolyIdentitySliceCondition) (matrixInProof_30 : AutomorphicForms.IsCompactIsOpenCondition)
    (fg : SubringCondition_3) (existsInjectiveIdealSpan : DetSubMembershipCondition) (D H : Dt) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (N X : ℕ) (s : IsStarProjectionCondition D) (s' : IsStarProjectionCondition H) (b : PrimeMatrixCondition H D φ N X) :
    ∃ j : MatrixMvPolynomialCondition H.n ℝ → ℂ, (∀ y ∈ H.X, j y ≠ 0) ∧ H.OpensDifferentiableAtToMulData j ∧ (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.subMembership M', ∃ γ ∈ D.subMembership M, isAlgebraicIff γ * φ = φ * isAlgebraicIff γ') →
      D.subringInProof_4 M w f → H.subringInProof_4 M' (D.n / H.n * w) fun y => j y ^ w * f (aevalIff_2 φ y)) ∧ ∀ M w r (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) Δ M' k f,
        RankMatrixCondition D M w z Δ → 0 < M' → H.subringInProof_4 M' (D.n / H.n * w * k) f → Int H.X Set.univ k f fun y => j y ^ w • z (aevalIff_2 φ y) := by
  obtain ⟨h, e0, -⟩ := aEqZero_8 s' s b
  obtain ⟨u, u1, ⟨-, LinearIndependentEvalCondition, isUnitComap, primrecGtUnpair⟩, wittVector⟩ := sMemEval s' s b cn k withLpEqStar
  generalize D.n / H.n = e at *
  have lm : ∀ {M M' γ}, M ∣ M' → γ ∈ D.subMembership M' → γ ∈ D.subMembership M := fun d => by
    apply Subgroup.closure_mono fun γ h => ?_
    exact ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  have law : ∀ M w f, 3 ∣ M → D.subringInProof_4 M w f → ∀ γ ∈ D.subMembership M, ∀ M', ∀ γ' ∈ H.subMembership M', isAlgebraicIff γ * φ = φ * isAlgebraicIff γ' → ∀ y ∈ H.X,
      u (arithmeticAction γ' y) ^ w * f (matrixInProof_4 φ *ᵥ arithmeticAction γ' y) = H.castGt (adjoinEqA H γ') y ^ (e * w) * (u y ^ w * f (matrixInProof_4 φ *ᵥ y)) := fun M w f d a γ g M' γ' g' t y m => by
    obtain ⟨p, r⟩ := (wittVector y m).2.1 γ (lm d g) γ' (((canonicalHeights H M').1 _).1 g').1 t
    rw [← p, a.2 γ g (matrixInProof_4 φ *ᵥ y) (b.2.2.2.1 y m), pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← r]; rfl
  have isHomogeneousIdentity : ∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.subMembership M', ∃ γ ∈ D.subMembership M, isAlgebraicIff γ * φ = φ * isAlgebraicIff γ') → D.subringInProof_4 M w f →
      H.subringInProof_4 M' (e * w) fun y => u y ^ w * f (aevalIff_2 φ y) := fun M M' w f d l a => ⟨AutomorphicForms.P.powGtMem ((AutomorphicForms.P.subalgebraInProof_6 H).mul_mem (pow_mem u1 w)
        (h.castGtDet k a.1)) fun y _ => by simp [aevalIff_2, matrixInProof_4], fun γ' g' y m => let ⟨γ, g, t⟩ := l γ' g'; law M w f d a γ g M' γ' g' t y m⟩
  refine ⟨u, fun y m => (wittVector y m).1, u1.1, isHomogeneousIdentity, fun M w r z Δ M' k f E M0 F => ?_⟩
  obtain ⟨-, M1Impl, M3Impl, finsuppStrictBound, -⟩ := E.pos
  obtain ⟨c, existsInjectiveIdealSpan⟩ := existsInjectiveIdealSpan D.n
  obtain ⟨q, q0, -, existsInjectiveIdealSpan⟩ := existsInjectiveIdealSpan D H φ (N + X + (isKillingDistinct H.L ℤ).det.natAbs) le_rfl s s' ⟨Bc.impDenIdentity b.1 (by omega), b.2.1, b.2.2.1,
    b.2.2.2.1, b.2.2.2.2.1.trans (by omega), b.2.2.2.2.2⟩ (by rw [Int.abs_eq_natAbs]; omega)
  refine (fg H _ _ (e * w) _ _ s' (onePoint_31.maxIdentity (mul_pos M1Impl q0) (M3Impl.mul_right q)) (mul_pos e0 finsuppStrictBound) (fun i => ModCastBetaReduceTheory.arithmeticActionIff.2 (isHomogeneousIdentity M _ w _ M3Impl
    (fun γ' g => (existsInjectiveIdealSpan M γ' g).imp fun _ p => ⟨lm (dvd_mul_left _ _) p.1, p.2⟩) (E.isHomogeneousIdentity i))) fun k f F => ?_).2 _ _ k f
      (onePoint_31.maxIdentity (mul_pos three_pos M0) (dvd_mul_right _ _)) (ModCastBetaReduceTheory.arithmeticActionIff.2 (AlgebraicCoordinates.K.subringInProof_38 F (dvd_mul_left _ _)))
  obtain ⟨K, K0, hK⟩ := mulIdentity_44 s' b.2.1 b.2.2.1
  obtain ⟨n, ws⟩ := matrixIdentity_28 s' s b
  obtain ⟨𝒞, f1, f2, f3Impl⟩ := AutomorphicForms.Y.submoduleSubmoduleLtSubring red submoduleInProof_37 cn subringInProof_501 bp D (M * K) _ _ (mul_pos M1Impl K0) n
  rw [ws] at f2 f3Impl
  have key : ∀ a ∈ 𝒞, ∃ C : ℝ, ∀ y ∈ H.X, matrixInProof_4 φ *ᵥ y ∈ a.set → ‖f y‖ ≤ C * ‖u y ^ w • z (matrixInProof_4 φ *ᵥ y)‖ ^ k := fun a ha => by
    obtain ⟨a1, a2, k₀, G, mvPolynomialInProof, submonoidInProof, ε, ε0, G2⟩ := f3Impl a ha
    obtain ⟨a', ζ, p⟩ := pull s' s b sl a a2
    have c1 : IsCompact ((matrixInProof_4 φ).mulVec ⁻¹' a.K) := (LinearMap.isClosedEmbedding_of_injective (f := (matrixInProof_4 φ).mulVecLin)
      (LinearMap.ker_eq_bot.2 h.inj)).isCompact_preimage a.existsValuationSubringAlgebraMap.1
    have c2 : (matrixInProof_4 φ).mulVec ⁻¹' a.K ⊆ H.X := fun x m => let ⟨y, t, r⟩ := a1 m; h.inj r ▸ t
    obtain ⟨η, hValuePos_3, O, -, IdealMvPolynomialCondition_5, -, OfFunCondition⟩ := matrixInProof_30 H 3 a' _ three_pos c1 c2
    obtain ⟨Θ, t1, t2, -⟩ := OfFunCondition _ f F
    obtain ⟨T, hT⟩ := ((isCompact_closedBall 0 1).prod (c1.image_of_continuousOn (((continuousContinuous H).1 _ mvPolynomialEqSum).1.mono
      c2))).exists_bound_of_continuousOn (t1.continuousOn.mono (Set.prod_mono (Metric.closedBall_subset_ball
        (Real.one_lt_exp_iff.2 (by positivity))) IdealMvPolynomialCondition_5))
    obtain ⟨R, hR⟩ := c1.isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := mulBoundInProof_21 (E.int _ k₀ _ (mul_pos M1Impl K0) (AlgebraicCoordinates.K.subringGtPow submonoidInProof w))
    refine ⟨|T| * ((|LinearIndependentEvalCondition| * (1 + |R|) ^ isUnitComap) ^ w * (1 + |C| / ε ^ w)) ^ k, fun y m ⟨t, t0, x, x1, tr⟩ => ?_⟩
    obtain ⟨x, x2Impl, rfl⟩ := a1 x1
    have i0 : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
    obtain ⟨p1, p2⟩ := p fun j => I * t j
    have lamGt_3 := (singleEqProdIdentity s' s b m).1 (p1 ▸ tr :)
    have b1Impl := G2 _ x1 _ _ i0 tr
    have b2Impl := congrArg norm ((div_eq_iff (wittVector x x2Impl).1).2 ((wittVector x x2Impl).2.2 a a' _ _ y p1 (p2 i0) lamGt_3))
    have b3Impl : ‖(u x)⁻¹‖ ≤ |LinearIndependentEvalCondition| * (1 + |R|) ^ isUnitComap := (primrecGtUnpair x x2Impl).trans (by
      gcongr
      exacts [le_abs_self _, (hR x x1).trans (le_abs_self R)])
    have b4Impl := hC _ tr.1
    rw [← t2 x x2Impl (IdealMvPolynomialCondition_5 ⟨x, x1, rfl⟩) _ y (fun j => (neg_lt_zero.2 hValuePos_3).trans_le (p2 i0 j)) lamGt_3, norm_mul, pow_mul, pow_mul, norm_pow,
      norm_pow, ← b2Impl, div_eq_mul_inv, norm_mul, norm_mul, mul_assoc |T|, ← mul_pow, norm_smul, norm_pow]
    have J0Impl := norm_nonneg (D.castGt (D.e2 (a.subringExt fun j => I * t j)) (matrixInProof_4 φ *ᵥ x))
    generalize ‖D.castGt _ _‖ = J at b1Impl J0Impl ⊢
    have pointSubmoduleLePow : J ^ w ≤ (1 + |C| / ε ^ w) * ‖z (matrixInProof_4 φ *ᵥ y)‖ := le_of_pow_le_pow_left₀ mvPolynomialInProof.ne' (by positivity) (by
      rw [mul_pow, pow_right_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀
        (le_add_of_nonneg_right (by positivity)) mvPolynomialInProof.ne')) (by positivity))
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), ← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) b1Impl w).trans ((norm_pow _ _).ge.trans (b4Impl.trans (by gcongr; exact le_abs_self C))))
    refine mul_le_mul ((hT _ ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), x, x1, rfl⟩).trans
      (le_abs_self T)) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg T)
    · dsimp only
      rw [SiegelModularVarieties.ex, norm_exp, Real.exp_le_one_iff, show (2 * (3 : ℕ) : ℂ) = (6 : ℝ) by norm_num]
      simpa using mul_nonneg Real.two_pi_pos.le (div_nonneg (p2 i0 j) (by norm_num : (0 : ℝ) ≤ 6))
    · rw [mul_pow, mul_pow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left pointSubmoduleLePow (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) b3Impl w) (by positivity)
        (by positivity)).trans_eq (by ring)
  choose! C hC using key
  obtain ⟨B, hB⟩ := (f1.image C).bddAbove
  refine ⟨B, fun y m => ?_⟩
  obtain ⟨γ, g, st, a, ha, t⟩ := f2 _ ⟨y, m, rfl⟩
  obtain ⟨γ', g', l⟩ := hK γ (lm (dvd_mul_left _ _) g) st
  have i := (((canonicalHeights H 3).1 _).1 g').1
  have := (hC a ha _ (AutomorphicForms.Y.arithmeticActionMembership_3 i m) (((wittVector y m).2.1 γ (lm (M3Impl.mul_right K) g) γ' i l).1 ▸ t)).trans
    (mul_le_mul_of_nonneg_right (hB ⟨a, ha, rfl⟩) (by positivity))
  rw [F.2 γ' g' y m, show u _ ^ w • z _ = H.castGt (adjoinEqA H γ') y ^ (e * w) • u y ^ w • z (matrixInProof_4 φ *ᵥ y) from funext fun j =>
    law M w _ M3Impl (E.isHomogeneousIdentity j) γ (lm (dvd_mul_right _ _) g) 3 γ' g' l y m, norm_smul, mul_pow, mul_left_comm, norm_mul, pow_mul,
    norm_pow] at this
  exact le_of_mul_le_mul_left this (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (AutomorphicForms.P.valuationSubringValuation cn i m).1)) k)
omit s' s b
variable (cn : BasisAevalIdentityCondition) (k : ModelClosedConditionCondition) (withLpEqStar : SubsemiringDepCoprimeCondition) (red : SubmoduleIsHomogeneousCondition) (submoduleInProof_37 : F.RelBoundSubmoduleSubmoduleCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition) (bp : AutomorphicForms.SubmoduleSubmoduleSubringCondition) (sl : AutomorphicForms.MinpolyIdentitySliceCondition) (matrixInProof_30 : AutomorphicForms.IsCompactIsOpenCondition)
  (fg : SubringCondition_3) (existsInjectiveIdealSpan : DetSubMembershipCondition)
include cn k withLpEqStar red submoduleInProof_37 subringInProof_501 bp sl matrixInProof_30 fg existsInjectiveIdealSpan
theorem redSubmodule : SubMembershipSubringCondition := fun D H φ N X s s' b => (univGtAevalIff cn k withLpEqStar red submoduleInProof_37 subringInProof_501 bp sl matrixInProof_30 fg existsInjectiveIdealSpan D H φ N X s s' b).imp fun _ => And.right
theorem isAlgebraicInProof_9 : EvalInlCondition := fun n => (existsInjectiveIdealSpan n).imp fun _ l D H φ N a s s' b d => by
  obtain ⟨q, q0, q1Impl, t⟩ := l D H φ N a s s' b d
  obtain ⟨j, j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := univGtAevalIff cn k withLpEqStar red submoduleInProof_37 subringInProof_501 bp sl matrixInProof_30 fg existsInjectiveIdealSpan D H φ N N s s' b
  exact ⟨q, j, q0, q1Impl, j2Impl, j1Impl, fun M w f F => hValuationSubringGtPowerSeries _ _ w f (dvd_mul_right 3 M) (t M) (AlgebraicCoordinates.K.subringInProof_38 F (dvd_mul_left _ _)), hPowerSeriesGt⟩
end PureShimura.FixedLocusForms.MatrixPosDefCondition
