import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.IntegralShimuraModels.FrobeniusCongruences.CoefficientNorm
import P.IntegralShimuraModels.FrobeniusCongruences.BaseConditionClosedCondition
import P.IntegralShimuraModels.FrobeniusCongruences.MatMemZpowers

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.hMap_23
open Matrix PureShimura PureShimura.L PureShimura.HeckeFrobenius PureShimura.FrobeniusCongruences.addSubgroupLam MvPolynomial AckLeAckLtAckRightTheory Pointwise
open matrixInProof_3 (valuationSubringInProof DenEqvCondition isAlgebraicIff idealEqFinrank algebraicIndependentEqZero)
variable {D : Dt} {F : ℕ → ℕ} {b d : ℕ} {g a : FlipCondition D.n ℚ} {x : MatrixMvPolynomialCondition D.n ℝ}

open PureShimura.MonodromyFramework PureShimura.H PureShimura.H.EqZeroOfAbsDerivLeMulAbsSelfOfEqTheory in
theorem valueEqZero_993 (bs : SubringBaseCondition) (dimInProof_3 : PureShimura.F.LieSubmoduleSubmoduleCondition) (al : CharZeroFamCondition) (fkImpl : PureShimura.F.IsCompactRelBoundCondition) (fpImpl : BaseConditionClosedCondition) (hx : x ∈ D.X) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ)
    (hF : ∀ 𝓡 : Subalgebra ℂ (MatrixMvPolynomialCondition D.n ℝ → ℂ), N.AddEqOfEqSubTransposePowTheory.ElimSubmonoidCondition 𝓡 comapIdentity → f ∈ 𝓡) (z : ∀ γ ∈ D.subMembership 3, f (arithmeticAction γ x) = 0) : ∀ y' ∈ D.X, f y' = 0 := by
  intro y' hy'
  obtain ⟨r, θ, 𝒯, hB⟩ := bs D 3 three_pos dvd_rfl
  have a1 : ∀ x : MatrixMvPolynomialCondition D.n ℝ, arithmeticAction 1 x = x := fun x => (congrArg (· *ᵥ x) idealIdentityEqOne).trans (one_mulVec x)
  have n0 : D.SubSubmoduleCondition ⊤ D.y₀ := ⟨AlgImpl.memConnectedComponentInMemMem, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩
  have hW := (al D 3 _ θ 𝒯 three_pos dvd_rfl hB _ _ n0).1
  obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, Γ, le, 𝓡, -, idealSpan, k⟩ := fpImpl D 3 _ θ 𝒯 three_pos dvd_rfl hB _ hW
  obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
  obtain ⟨t, sub, -⟩ := h3 y hy
  have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D 3 _ θ 𝒯 three_pos dvd_rfl hB _ _ t.1).1.1
    ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
      (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
      fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
  obtain ⟨γ, hγ, h6Impl⟩ := (fkImpl D U y t.1).2 3 _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m, (a1 x).symm⟩
  have h7 : D.X ⊆ D.submoduleSubmodule U y := by
    have := Set.image_mono (f := arithmeticAction γ⁻¹) (show D.X ⊆ _ from fun x m => h6Impl ⟨m, yMemSubmodule⟩)
    rwa [(AlgImpl.canonicalHeightsMulNonneg (inv_mem hγ)).2, ← arithmeticActionIdentity, inv_mul_cancel, arithmeticActionEqEval] at this
  obtain ⟨z₁, i1Impl, e1⟩ := xEqExp dimInProof_3 t.1 (h7 hx)
  obtain ⟨z₂, i2Impl, e2⟩ := xEqExp dimInProof_3 t.1 (h7 hy')
  have := k f (hF 𝓡 idealSpan) _ (k f (hF 𝓡 idealSpan) x (fun γ m => z γ (le m)) y hy _ (neg_mem i1Impl)) y hy _ i2Impl 1 (one_mem _)
  rwa [a1, e1, mulVec_neg, matrixMapNegEq, mulVec_mulVec y, mul_eq_one_comm.1 (expEqOne_4 _), one_mulVec, ← e2] at this
theorem memPts_4 {n : ℕ} (h : 1 ≤ b) : subringMvPolynomial b (1 : memPts n) := fun i j => by
  simp only [inv_one, Units.val_one, one_apply, and_self]; split_ifs <;> simp [h]
theorem mulBoundInProof_324 {n : ℕ} {A B : FlipCondition n ℤ} (h : ∀ i j, |A i j| ≤ b) (k : ∀ i j, |B i j| ≤ d) (i j) : |(A * B) i j| ≤ (n * (b * d) : ℕ) := by
  rw [mul_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ ((b : ℤ) * d) fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (h i l) (k l j) (abs_nonneg _) (Nat.cast_nonneg b))).trans_eq (by simp))
theorem subMembershipMembership_6 (j : ℕ) : ∀ γ ∈ {γ ∈ D.subMembership 3 | subringMvPolynomial b γ} ^ j, γ ∈ D.subMembership 3 ∧ subringMvPolynomial ((D.n * b + 1) ^ j) γ := by
  induction j with
  | zero => rintro _ rfl; exact ⟨one_mem _, memPts_4 le_rfl⟩
  | succ j ih =>
    rw [pow_succ']
    rintro _ ⟨γ, u, β, v, rfl⟩
    have e : D.n * (b * (D.n * b + 1) ^ j) ≤ (D.n * b + 1) ^ (j + 1) := by
      rw [pow_succ', ← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    refine ⟨mul_mem u.1 (ih β v).1, fun i l => ⟨(mulBoundInProof_324 (fun i l => (u.2 i l).1) (fun i l => ((ih β v).2 i l).1) i l).trans (Nat.cast_le.2 e), ?_⟩⟩
    exact (mulBoundInProof_324 (fun i l => ((ih β v).2 i l).2) (fun i l => (u.2 i l).2) i l).trans (Nat.cast_le.2 (mul_comm b _ ▸ e))
theorem comapIdentityEqIdealIdentity (γ : memPts D.n) (y) : comapIdentity (arithmeticAction γ y) = idealEqFinrank (isAlgebraicIff γ.1) *ᵥ comapIdentity y := by rw [← traceIdentity_6, comapIdentityIdentity_7]
theorem comapIdentityIdentity_59 (pd : ∀ f : MatrixMvPolynomialCondition D.n ℝ → ℂ, (∀ 𝓡 : Subalgebra ℂ (MatrixMvPolynomialCondition D.n ℝ → ℂ), N.AddEqOfEqSubTransposePowTheory.ElimSubmonoidCondition 𝓡 comapIdentity → f ∈ 𝓡) → (∀ γ ∈ D.subMembership 3, f (arithmeticAction γ x) = 0) →
    ∀ y' ∈ D.X, f y' = 0) (h : SubMembershipSubgroupCondition D 3 b) (o : 1 ≤ b) (k : ℕ) : ∃ (J : Type) (_ : Fintype J) (γ : J → memPts D.n),
    Fintype.card J ≤ (D.n + 1) ^ k ∧ (∀ j, γ j ∈ D.subMembership 3 ∧ subringMvPolynomial ((D.n * b + 1) ^ ((D.n + 1) ^ k + 1)) (γ j)) ∧
      ∀ y ∈ D.X, ∃ t : J → ℂ, ∑ j, t j • ν k (comapIdentity (arithmeticAction (γ j) x)) = ν k (comapIdentity y) := by
  classical
  have ch := differentialEqAevalAeval (fun γ : memPts D.n => ν k (comapIdentity (arithmeticAction γ x))) (fun γ => (existsElimMulVec (idealEqFinrank (isAlgebraicIff γ.1))).imp fun ρ e β => by
    rw [← e, ← comapIdentityEqIdealIdentity, Q.arithmeticActionIdentity]) (S := {γ ∈ D.subMembership 3 | subringMvPolynomial b γ}) ⟨one_mem _, memPts_4 o⟩ fun γ u => ⟨inv_mem u.1, fun i j => (u.2 i j).symm⟩
  have fr : Module.finrank ℂ ((Fin k → Option (Fin D.n)) → ℂ) = (D.n + 1) ^ k := by simp
  rw [fr] at ch
  obtain ⟨s, s1, s2, s3Impl⟩ := exists_linearIndependent ℂ ((fun γ : memPts D.n => ν k (comapIdentity (arithmeticAction γ x))) '' ({γ ∈ D.subMembership 3 | subringMvPolynomial b γ} ^ ((D.n + 1) ^ k + 1)))
  have := s3Impl.finite
  have := Fintype.ofFinite s
  choose γ g1 g2 using fun j : s => s1 j.2
  refine ⟨s, this, γ, s3Impl.fintype_card_le_finrank.trans_eq fr, fun j => subMembershipMembership_6 _ _ (g1 j), fun y m =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (by_contra fun n => ?_)⟩
  rw [funext g2, Subtype.range_coe, s2] at n
  obtain ⟨φ, u, v⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  refine u (pd (fun y => φ (ν k (comapIdentity y))) (fun 𝓡 r => ?_) (fun β t => v.le ⟨_, ch β (h.1 t), rfl⟩) y m)
  convert sum_mem (t := Finset.univ) fun (f : Fin k → Option (Fin D.n)) _ => 𝓡.smul_mem (prod_mem (t := Finset.univ) fun i _ =>
    show (fun y => (f i).elim 1 (comapIdentity y)) ∈ 𝓡 by cases f i; exacts [one_mem _, r _]) (φ (Pi.single f 1)) using 1
  funext y
  rw [pi_eq_sum_univ' (ν k (comapIdentity y))]
  simp [ν, mul_comm]
def matrixInProof_40 {n : ℕ} (L : LieLattice n) {A : Type} [CommRing A] (t i : A) (ξ : MatrixMvPolynomialCondition n A) : FlipCondition n A := t • (i • ad L A ξ - ad L A ξ ^ 2)
def endInProof_3 {n : ℕ} {A : Type} [CommRing A] (P P' : FlipCondition n A) : A := (P * P' + (1 - P) * (1 - P')).det
theorem submoduleInProof_431 {ι : Type} {ξ : MatrixMvPolynomialCondition D.n (MvPolynomial ι ℂ)} (h : ∀ i, ξ i ∈ coefficientNormImpl ι ^ 1) : submoduleInProof_31 1 (ad D.L _ ξ) := fun i j => by
  rw [PureShimura.ad, Matrix.sum_apply]
  exact sum_mem fun k _ => show ξ k * ((D.L.c k i j : ℤ) : MvPolynomial ι ℂ) ∈ _ by
    rw [mul_comm, ← zsmul_eq_mul]; exact zsmul_mem (h k) _
theorem evalIdentity_473 (P : FlipCondition D.n ℂ) : ∃ Q ∈ coefficientNormImpl (Fin D.n) ^ (2 * D.n), ∀ y, eval (comapIdentity y) Q = endInProof_3 P (D.pm y) := by
  have u : submoduleInProof_31 1 (ad D.L (MvPolynomial (Fin D.n) ℂ) X) := submoduleInProof_431 idealMembership_3
  have v : submoduleInProof_31 2 (matrixInProof_40 D.L (C 2⁻¹) (C Complex.I) X) := (((u.smImpl _).up (by decide)).intermediateFieldGt (by rw [pow_two]; exact u.mul u)).smImpl _
  refine ⟨endInProof_3 (P.map C) (matrixInProof_40 D.L (C 2⁻¹) (C Complex.I) X), by
    simpa only [zero_add, Fintype.card_fin, endInProof_3] using (((submoduleInProof_31.c (k := 0) P).mul v).add ((submoduleInProof_31.ackMembership.intermediateFieldGt (submoduleInProof_31.c (k := 0) P)).mul (submoduleInProof_31.ackMembership.intermediateFieldGt v))).det,
    fun y => ?_⟩
  have e : ∀ (t : MvPolynomial (Fin D.n) ℂ) (Y : FlipCondition D.n (MvPolynomial (Fin D.n) ℂ)), (eval (comapIdentity y)).mapMatrix (t • Y) = eval (comapIdentity y) t • (eval (comapIdentity y)).mapMatrix Y :=
    fun t Y => Matrix.ext fun i j => map_mul (eval (comapIdentity y)) t (Y i j)
  simp only [endInProof_3, matrixInProof_40, (eval (comapIdentity y)).map_det, map_add, map_mul, map_sub, map_one, e, map_pow, eval_C]
  simp only [RingHom.mapMatrix_apply, FrobeniusCongruences.addSubgroupLam.algebraMapIdentity_2, show (P.map C).map (eval (comapIdentity y)) = P from Matrix.ext fun _ _ => eval_C _,
    show eval (comapIdentity y) ∘ X = comapIdentity y from funext eval_X]
  rfl
theorem mulIdentity_845 (h : DenEqvCondition D D d g) (y) : idealEqFinrank g * D.pm y = D.pm (algebraicIndependentEqZero g y) * idealEqFinrank g := by
  have := matrixSingle_2 h (comapIdentity y)
  rw [Dt.pm, Dt.pm, Dt.ofRealIdentity_2, Dt.ofRealIdentity_2, comapIdentityIdentity_7, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, pow_two, pow_two,
    ← mul_assoc, this, mul_assoc, this, mul_assoc]
theorem detIdentity_8 (h : DenEqvCondition D D d g) (k : DenEqvCondition D D b a) (y) : (idealEqFinrank g).det * (D.pm y * idealEqFinrank g⁻¹ * idealEqFinrank a * D.pm y +
    (1 - D.pm y) * idealEqFinrank g⁻¹ * idealEqFinrank a * (1 - D.pm y)).det = endInProof_3 (D.pm (algebraicIndependentEqZero g y)) (D.pm (algebraicIndependentEqZero a y)) * (idealEqFinrank a).det := by
  rw [endInProof_3, ← det_mul, ← det_mul]
  congr 1
  have u : idealEqFinrank g * D.pm y * idealEqFinrank g⁻¹ = D.pm (algebraicIndependentEqZero g y) := by rw [mulIdentity_845 h, mul_assoc, mulEqOne_7 h, mul_one]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, u, mulEqOne_7 h, mulIdentity_845 k]
  simp only [mul_assoc, mulIdentity_845 k]
theorem smulPowTwo {S : Subring ℂ} (t : 2⁻¹ ∈ S) (i : Complex.I ∈ S) (h : vanishingIdealMvPolynomial S (comapIdentity x)) : ColDetAbsoluteValueColData S (D.pm x) :=
  (((ColDetAbsoluteValueColData.ad h).smul i).intermediateFieldGt (pow_two (D.ofRealIdentity_2 x) ▸ (ColDetAbsoluteValueColData.ad h).mul (ColDetAbsoluteValueColData.ad h))).smul t
theorem comapIdentity_13 {R : ℕ} (h : MvPolynomialMatrixCondition ℝ R x) (i) : IsAlgebraicSubringCondition R (comapIdentity x i) := K.P.algebraMapIff_2 Complex.ofRealHom (h (i, ()))
theorem oneLeValuation (bs : SubringBaseCondition) (dimInProof_3 : PureShimura.F.LieSubmoduleSubmoduleCondition) (al : CharZeroFamCondition) (fkImpl : PureShimura.F.IsCompactRelBoundCondition) (fpImpl : H.EqZeroOfAbsDerivLeMulAbsSelfOfEqTheory.BaseConditionClosedCondition) (fl : K.MatrixMvPolynomialCondition_10) (grImpl : submoduleCompletion F) (fractionRingAlgebraMap : SubmoduleIsHomogeneousCondition F) : ContainsSpecialLinearUnivCondition (casesZero F) := by
  classical
  intro D c 𝔱 R h
  have m : c ∈ D.X := h.2.1.1.1
  have B : ContainsSpecialLinearImpl (F R) := h.1.1.trans (grImpl.auxTerm R)
  have n : D.n ≤ F R := h.1.2.1.1.trans (grImpl.auxTerm R)
  obtain ⟨J, _, γ, cd, s, sp⟩ := comapIdentityIdentity_59 (valueEqZero_993 bs dimInProof_3 al fkImpl fpImpl m) ((fractionRingAlgebraMap D R h.1).2.2 3 three_pos (K.P.starIdentity h.1.1)) (K.P.starIdentity B) (2 * D.n)
  have n2Impl : 2 * D.n ≤ A 1 (F R) := ValInvImpTheory.evalGtIdentity (j := 0) B (K.P.starIdentity B) n
  have toNNRealSubmodule : (D.n + 1) ^ (2 * D.n) ≤ A 2 (F R) := ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.ad (j := 0) B n (K.P.starIdentity B)) n2Impl
  have powBoundInProof_3 : (D.n * F R + 1) ^ ((D.n + 1) ^ (2 * D.n) + 1) ≤ A 4 (F R) :=
    ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.up (ValInvImpTheory.ad B (ValInvImpTheory.evalGtIdentity (j := 0) B n le_rfl) (ValInvImpTheory.coeffEqSupport B (by decide)))) (ValInvImpTheory.ad B toNNRealSubmodule (ValInvImpTheory.coeffEqSupport B (by decide)))
  have q : ∀ j, subalgebraInProof_3 (A 4 (F R)) (isAlgebraicIff (γ j).1) := fun j i l => subringInProof_14 (((s j).2 i l).1.trans (Nat.cast_le.2 powBoundInProof_3)) (ValInvImpTheory.coeffEqSupport B (by decide))
  have st : ∀ j {z : ℂ}, IsAlgebraicSubringCondition (finrankEqSubmodule^[4] (A j (F R))) z → IsAlgebraicSubringCondition (A (1 + j) (F R)) z := fun j z t => subringMono t ((powBoundUnfold (ValInvImpTheory.factorialBound B)).trans ValInvImpTheory.addIdentity_4.le)
  have hAddEqCastAdd : ∀ j i, IsAlgebraicSubringCondition (A 6 (F R)) (comapIdentity (arithmeticAction (γ j) c) i) := fun j i => by
    rw [comapIdentityEqIdealIdentity]
    exact st 5 (sumMembership_3 (s := Finset.univ) (f := fun l => idealEqFinrank (isAlgebraicIff (γ j).1) i l * comapIdentity c l) (by simpa using ValInvImpTheory.powIdentity_2 n) fun l _ =>
    st 4 (subringCard_2 (pNeNatDegree_3 (q j i l)) (subringMono (comapIdentity_13 h.2.2.1 l) (ValInvImpTheory.powIdentity_2 (grImpl.auxTerm R))) (ValInvImpTheory.coeffEqSupport B (by decide))))
  have := fl Empty _ J (A 7 (F R)) (of fun f j => C (ν (2 * D.n) (comapIdentity (arithmeticAction (γ j) c)) f)) (ValInvImpTheory.factorialBound B) (by simp) (ValInvImpTheory.up (cd.trans toNNRealSubmodule))
    fun f j => matrixMvPolynomial_4 (st 6 (prodIffFilter (by simpa using ValInvImpTheory.up n2Impl) fun i _ => by
      cases f i; exacts [by simpa using M.subringStarIdentity (K := ℂ) (ValInvImpTheory.factorialBound B) (c := 1) le_rfl, hAddEqCastAdd j _]))
  rw [ValInvImpTheory.addIdentity_4] at this
  have le := (grImpl.auxTerm R).trans (ValInvImpTheory.leRflSuccLe (j := 0) grImpl (by decide))
  refine ⟨Finset.univ.image fun j => isAlgebraicIff (γ j).1, Finset.card_image_le.trans ((cd.trans toNNRealSubmodule).trans (ValInvImpTheory.leRflSuccLe grImpl (by decide))), fun a u => ?_,
    fun p hp l V w w' d g o k => by_contra fun z => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 u
    exact ⟨powBoundInProof_34 (q j) (ValInvImpTheory.leRflSuccLe grImpl (by decide)), 1, FrobeniusCongruences.hk1Impl (s j).1⟩
  have iVImpl := fun {z : ℂ} (t : IsAlgebraicSubringCondition R z) => isFractionRingIsAlgebraicIffMem t p hp (le.trans_lt l) V w
  have i1Impl := fun {d g} (o : Nat.Coprime d p) (k : DenEqvCondition D D d g) => (subringInProof_76 (v := ⟨V, w⟩) hp o k).le subringLeToSubring_2
  have i2Impl : ∀ {d g}, Nat.Coprime d p → DenEqvCondition D D d g → vanishingIdealMvPolynomial V.toSubring (comapIdentity (algebraicIndependentEqZero g c)) := fun o k =>
    (comapIdentityIdentity_7 _ c).symm ▸ (i1Impl o k).inlIdentity fun i => iVImpl (comapIdentity_13 h.2.2.1 i)
  have i3Impl := fun {x : MatrixMvPolynomialCondition D.n ℝ} => smulPowTwo (x := x) (S := V.toSubring) (iVImpl (K.P.polynomialMonomial h.1.1 16 le_rfl (by norm_num)))
    (iVImpl (K.P.polynomialMonomial h.1.1 1 (by decide) (by simp)))
  have i4Impl := i3Impl fun i => iVImpl (comapIdentity_13 h.2.2.1 i)
  have y : algebraicIndependentEqZero g c ∈ D.X := k.2.1.2 c m
  obtain ⟨t, e⟩ := sp _ y
  have comapIffValuation : ∀ (t : J → MvPolynomial Empty ℂ) f, constantCoeff ((of (fun f j => C (ν (2 * D.n) (comapIdentity (arithmeticAction (γ j) c)) f)) *ᵥ t) f) =
      ∑ j, ν (2 * D.n) (comapIdentity (arithmeticAction (γ j) c)) f * constantCoeff (t j) := fun t f => by simp [mulVec, dotProduct]
  have e' : ∀ f, ∑ j, ν (2 * D.n) (comapIdentity (arithmeticAction (γ j) c)) f * constantCoeff (C (t j) : MvPolynomial Empty ℂ) = ν (2 * D.n) (comapIdentity (algebraicIndependentEqZero g c)) f :=
    fun f => by simpa [mul_comm] using congrFun e f
  obtain ⟨t', e1, e2⟩ := this p hp ((ValInvImpTheory.leRflSuccLe grImpl (by decide)).trans_lt l) V w (fun j => C (t j)) fun f μ => by
    rw [Subsingleton.elim μ 0]
    exact ((comapIffValuation _ f).trans (e' f)).symm.subst (motive := (· ∈ V)) (prod_mem fun i _ => by cases f i; exacts [one_mem _, i2Impl o k _])
  obtain ⟨Q, q1Impl, q2Impl⟩ := evalIdentity_473 (D.pm (algebraicIndependentEqZero g c))
  have u := evalIdentity_292 q1Impl fun f => (e' f).symm.trans ((comapIffValuation _ f).symm.trans ((congrArg (fun x => constantCoeff (x f)) e1.symm).trans (comapIffValuation t' f)))
  simp only [q2Impl] at u
  rw [endInProof_3, show D.pm (algebraicIndependentEqZero g c) * D.pm (algebraicIndependentEqZero g c) + (1 - D.pm (algebraicIndependentEqZero g c)) * (1 - D.pm (algebraicIndependentEqZero g c)) = 1 by
    linear_combination (norm := noncomm_ring) 2 * (mulIdentity_159 y).1, det_one] at u
  refine (V.valuation.map_sum_lt one_ne_zero fun j _ => IntegralExpansions.P.small ?_ (e2 j 0)).ne ((congrArg _ u.symm).trans (map_one _))
  have r : DenEqvCondition D D 1 (isAlgebraicIff (γ j).1) := FrobeniusCongruences.hk1Impl (s j).1
  have r1 := i1Impl p.coprime_one_left r
  have r2 := (FrobeniusCongruences.valuationIdentity_14 r1.det (i1Impl p.coprime_one_left (addIff r)).det (by rw [← det_mul, mulEqOne_7 r, det_one, map_one])).1
  rw [← FrobeniusCongruences.valuationIdentity_26 r2, mul_comm, ← traceIdentity_6, ← detIdentity_8 k r]
  exact FrobeniusCongruences.qNeAeval (i1Impl o k).det (IntegralExpansions.P.valuationLtOne_10 ((((i4Impl.mul (i1Impl o (addIff k))).mul r1).mul i4Impl).add ((((ColDetAbsoluteValueColData.ackMembership.intermediateFieldGt i4Impl).mul (i1Impl o (addIff k))).mul r1).mul
    (ColDetAbsoluteValueColData.ackMembership.intermediateFieldGt i4Impl))).det fun t => z ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), t⟩)

end PureShimuraBounds.M.hMap_23
