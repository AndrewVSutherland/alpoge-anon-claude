import P.SiegelThetaBounds.WronskianDivisibility.IsHomogeneousIsDomain
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PureShimuraVarieties.SiegelSets.UpMax
import P.PureShimuraVarieties.HermitianSymmetricDomains.AlgebraicNumbers
import P.PureShimuraVarieties.HermitianSymmetricDomains.ContinuousContinuous
import P.PureShimuraVarieties.GaloisActionOnPoints.Chart

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.submoduleInProof_11.UpMapMulVecTheory
open PureShimura Matrix Complex PureShimura.L PureShimura.H.DivisorsPrimePowOneMemDivisorsTheory K Module

theorem differentialEqAevalAeval {G M : Type} [Group G] [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (ρ : G → M →ₗ[ℂ] M)
    (m : ∀ a b u, ρ (a * b) u = ρ b (ρ a u)) (o : ∀ u, ρ 1 u = u) (N : Submodule ℂ M) {T : ℕ → Set G} (t : Monotone T) (t1 : 1 ∈ T 0)
    {S : Set G} (s : ∀ a ∈ S, ∀ k, ∀ b ∈ T k, a * b ∈ T (k + 1) ∧ a⁻¹ * b ∈ T (k + 1)) {u : M} (h : ∀ b ∈ T (finrank ℂ M), ρ b u ∈ N) :
    ∀ a ∈ Subgroup.closure S, ρ a u ∈ N := by
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Submodule ℂ M, ∀ k u, u ∈ V k ↔ ∀ b ∈ T k, ρ b u ∈ N :=
    ⟨fun k => ⨅ b ∈ T k, N.comap (ρ b), fun k u => by simp [Submodule.mem_iInf]⟩
  obtain ⟨k, l, e⟩ : ∃ k ≤ finrank ℂ M, V k ≤ V (k + 1) := by
    by_contra! c
    have : ∀ k ≤ finrank ℂ M + 1, finrank ℂ (V k) + k ≤ finrank ℂ M := fun k => by
      induction k with
      | zero => exact fun _ => (V 0).finrank_le
      | succ k i =>
        intro l
        have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge
          (fun u a => (hV k u).2 fun b q => (hV (k + 1) u).1 a b (t k.le_succ q)) (c k (by omega)))
        have := i (by omega)
        omega
    have := this _ le_rfl
    omega
  have : ∀ a ∈ Subgroup.closure S, ∀ u ∈ V k, ρ a u ∈ V k ∧ ρ a⁻¹ u ∈ V k := fun a q => by
    induction q using Subgroup.closure_induction with
    | mem a q =>
      exact fun u c => ⟨(hV _ _).2 fun b r => by rw [← m]; exact (hV _ _).1 (e c) _ (s a q k b r).1,
        (hV _ _).2 fun b r => by rw [← m]; exact (hV _ _).1 (e c) _ (s a q k b r).2⟩
    | one => exact fun u c => by rw [inv_one, o]; exact ⟨c, c⟩
    | mul a b _ _ p q => exact fun u c => by rw [_root_.mul_inv_rev, m, m]; exact ⟨(q _ (p u c).1).1, (p _ (q u c).2).2⟩
    | inv a _ p => exact fun u c => by rw [inv_inv]; exact (p u c).symm
  intro a q
  rw [← o (ρ a u)]
  exact (hV _ _).1 (this a q u ((hV _ _).2 fun b r => h b (t l r))).1 1 (t k.zero_le t1)

variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} {R : ℕ}
theorem maximalIdealMembership {δ : memPts D.n} (g : ArithmeticActionCondition_2 D.L D.y₀ δ) (u : FlipCondition D.n ℂ) :
    (1 - D.natDegreeNeEval_2 (arithmeticAction δ y)) * u * D.natDegreeNeEval_2 (arithmeticAction δ y) = 0 ↔ (1 - D.natDegreeNeEval_2 y) * (idealIdentity ℂ δ⁻¹ * u * idealIdentity ℂ δ) * D.natDegreeNeEval_2 y = 0 := by
  rw [← (IsUnit.of_mul_eq_one _ (idealIdentityIdentity (R := ℂ) δ).1).mul_right_eq_zero (b := (1 - D.natDegreeNeEval_2 y) * _ * _),
    ← (IsUnit.of_mul_eq_one _ (idealIdentityIdentity (R := ℂ) δ).2).mul_left_eq_zero (a := idealIdentity ℂ δ * _), comapIdentityIdentity_2,
    show comapIdentity (arithmeticAction δ y) = idealIdentity ℂ δ *ᵥ comapIdentity y from (comapIdentityEqOfReal _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => ofReal_intCast _)),
    MvPolynomialIsHomogeneousCondition.homogeneousComponentEqBind (idealIdentityIdentity_3 g) (idealIdentityIdentity _).1, mulIdentity_119 (idealIdentityIdentity _).2, ← comapIdentityIdentity_2]
  simp only [mul_sub, sub_mul, one_mul, mul_assoc]
  rw [← mul_assoc (idealIdentity ℂ δ) (idealIdentity ℂ δ⁻¹), (idealIdentityIdentity δ).1, one_mul]
instance mvPolynomialInProof_42 {s : Sc} {n j : ℕ} [mulIdentity s n j] {b : Bool} : valuationSubringInProof ℂ s (fun x : toLexInProof n → ℂ => wxImpl x b) (j + 4) :=
  have h : valuationSubringInProof ℂ s (fun a : toLexInProof n → ℂ => a) (j + 4) := valuationSubringInProof.id'.up'
  .algebraMapLeMul h.c fun x y => valuationSubringInProof.eNNRealIdentity (x := (b, x, y)) (h := h)

theorem mulEqDiagonal {n k : ℕ} {a b : FlipCondition n ℤ} (p : ∀ i j, |a i j| ≤ R) (q : ∀ i j, |b i j| ≤ ((n * R + 1) ^ k : ℕ)) (i j) :
    |(a * b) i j| ≤ ((n * R + 1) ^ (k + 1) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    (abs_mul _ _).trans_le (mul_le_mul (p i l) (q l j) (abs_nonneg _) R.cast_nonneg)).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, pow_succ']
  exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ _)

variable (lv : PureShimura.F.CanonicalHeightsImpl) (bs : PureShimura.SubringBaseCondition) (subringInProof_8 : PureShimura.H.BaseConditionMvPolynomialCondition)
include lv bs subringInProof_8
theorem cardBound_4 (ge : SubMembershipSubgroupCondition D 3 R) (m : y ∈ D.X) {u : FlipCondition D.n ℂ} (h : ∀ δ ∈ D.subMembership 3, (∀ i j, |δ.1 i j| ≤ ((D.n * R + 1) ^ (D.n * D.n) : ℕ)) →
    (1 - D.natDegreeNeEval_2 (arithmeticAction δ y)) * u * D.natDegreeNeEval_2 (arithmeticAction δ y) = 0) : elimAddCases D u := by
  obtain ⟨r, θ, 𝒯, b⟩ := bs D 3 three_pos dvd_rfl
  have g := fun δ (c : δ ∈ D.subMembership 3) => (((lv D 3).1 _).1 c).1
  refine memConnectedComponentInMem_3 continuousContinuous comapIdentityConnectedComponentIn (S := Set.range fun δ : D.subMembership 3 => arithmeticAction δ.1 y)
    (Set.range_subset_iff.2 fun δ => (g _ δ.2).2.le ⟨y, m, rfl⟩)
    (fun P k => (subringInProof_8 D 3 _ θ 𝒯 three_pos dvd_rfl b).1 y m P fun γ c => k _ ⟨⟨γ, c⟩, rfl⟩)
    (Set.forall_mem_range.2 fun δ => (maximalIdealMembership (g _ δ.2) u).2 ?_)
  have := differentialEqAevalAeval (fun δ : memPts D.n => LinearMap.mulLeftRight ℂ (idealIdentity ℂ δ⁻¹, idealIdentity ℂ δ))
    (fun a b u => by simp only [LinearMap.mulLeftRight_apply, _root_.mul_inv_rev, idealIdentityIdentity_2, mul_assoc])
    (fun u => by simp only [LinearMap.mulLeftRight_apply, inv_one, idealIdentityEqOne, one_mul, mul_one])
    (LinearMap.ker (LinearMap.mulLeftRight ℂ (1 - D.natDegreeNeEval_2 y, D.natDegreeNeEval_2 y)))
    (T := fun k => {δ ∈ D.subMembership 3 | ∀ i j, |δ.1 i j| ≤ ((D.n * R + 1) ^ k : ℕ)})
    (fun k l e δ q => ⟨q.1, fun i j => (q.2 i j).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos _) e))⟩)
    ⟨one_mem _, fun i j => by rw [Units.val_one, one_apply]; split_ifs <;> simp⟩
    (S := {γ ∈ D.subMembership 3 | subringMvPolynomial R γ}) (fun a p k b q => ⟨⟨mul_mem p.1 q.1, mulEqDiagonal (fun i j => (p.2 i j).1) q.2⟩, mul_mem (inv_mem p.1) q.1,
      mulEqDiagonal (fun i j => (p.2 i j).2) q.2⟩) (u := u) (fun b q => by
        rw [finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at q
        simpa only [LinearMap.mem_ker, LinearMap.mulLeftRight_apply] using (maximalIdealMembership (g b q.1) u).1 (h b q.1 q.2)) δ (ge.1 δ.2)
  simpa only [LinearMap.mem_ker, LinearMap.mulLeftRight_apply] using this

theorem sMemEval (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition) (evalEqOne : ContainsSpecialLinearCardCondition_38) : SubringPullCondition := fun D R y m h ge ay => by
  have B := h.1
  have : Dd (sAImpl B) D 0 := ⟨h⟩
  have : CsImpl ℝ (sAImpl B) y 0 := ⟨ay⟩
  have cardBound_4 := fun u => cardBound_4 lv bs subringInProof_8 ge m (u := u)
  have cbImpl := subgroupEquivEval (sAImpl B) ((D.n * R + 1) ^ (D.n * D.n)) 4
  generalize (D.n * R + 1) ^ (D.n * D.n) = c at cardBound_4 cbImpl
  have fin : {δ : D.subMembership 3 | ∀ i j, |δ.1.1 i j| ≤ c}.Finite :=
    ((Set.Finite.pi' fun i => Set.Finite.pi' fun j => Set.finite_Icc (-c : ℤ) c).preimage (f := fun δ : D.subMembership 3 => δ.1.1)
      (Units.val_injective.comp Subtype.val_injective).injOn).subset fun δ q i j => abs_le.1 (q i j)
  have smImpl : ∀ δ : memPts D.n, (∀ i j, |δ.1 i j| ≤ c) → CsImpl ℝ (sAImpl B) (arithmeticAction δ y) 8 := fun δ q =>
    have : ∀ i j, mulIdentity (sAImpl B) (δ.1 i j).natAbs 4 := fun i j => .mulIdentityNatAbs ((q i j).trans (Nat.cast_le.2 cbImpl))
    ⟨integralBound _ 8⟩
  have sc : ∀ {M : FlipCondition D.n ℂ}, MvPolynomialMatrixCondition ℝ ((sAImpl B).mvPolynomialInProof_3 20) M → ∀ i j, IsAlgebraicSubringCondition (A 21 R) (M i j) := fun q i j =>
    AckLeAckLtAckRightTheory.subringMono ((ForAllDataInProof.algebraicIndependentAlgebraic_2.2.2 (A 20 R) _ (ValInvImpTheory.factorialBound B)).2 fun t => q (i, j, t)) ValInvImpTheory.addIdentity_4.le
  refine ⟨(A 9 (A 40 R)).factorial, ValInvImpTheory.traceEqZero B (ValInvImpTheory.up ValInvImpTheory.addIdentity_4.le), fin.toFinset, Nat.factorial_pos _, fun O w c0 c1 c2 c3Impl ofNatCond i j => ?_⟩
  obtain ⟨pt, p0, p1, p2⟩ := castRingHomIdentity_3 O w c1
  have mv : ∀ (W : FlipCondition D.n ℤ) a, (Int.castRingHom ℂ).mapMatrix W *ᵥ toSubmoduleInProof ℂ a = toSubmoduleInProof ℂ (W *ᵥ a) := fun W a =>
    funext fun i => ((Int.castRingHom ℂ).map_mulVec W a i).symm
  have az : ∀ a, ad D.L ℂ (toSubmoduleInProof ℂ a) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ a) := fun a =>
    (PureShimura.H.MaxStepsIsLeTheory.algebraMapIdentity_2 (Int.castRingHom ℂ) a).symm
  have := evalEqOne (toLexInProof D.n) {f | addSubmonoidInProof ℂ ((sAImpl B).mvPolynomialInProof_3 40) f ∧ O.valuation (f pt) < 1} (fun x => (wxImpl x true - 1 : FlipCondition D.n ℂ) i j) (A 40 R) (ValInvImpTheory.factorialBound B)
    (subgroupEquivEval (sAImpl B) _ 40) (Set.forall_mem_insert.2 ⟨natDegreeNeEval_2 (sAImpl B) 40, fun f q => q.1⟩) (fun x x1 u0 => ?_) O c0 pt p0 fun f q => q.2
  · beta_reduce at this
    rwa [p1, ← map_one (Int.castRingHom ℂ).mapMatrix, ← map_sub] at this
  have us : ∀ F : (toLexInProof D.n → ℂ) → FlipCondition D.n ℂ, addSubmonoidInProof ℂ ((sAImpl B).mvPolynomialInProof_3 40) F → (∀ i j, O.valuation (F pt i j) < 1) → F x = 0 := fun F p q =>
    Matrix.ext fun i j => u0 (F · i j) ⟨fun t => p (i, j, t), q i j⟩
  refine congrFun (congrFun (sub_eq_zero.2 (ackMembership auImpl (w := wxImpl x true) (w' := wxImpl x false) (fun i j => (x1 _).isIntegral)
    (sub_eq_zero.1 (us (fun x => wxImpl x true * wxImpl x false - 1) (natDegreeNeEval_2 _ 40) fun i j => ?_)) (fun z => ?_) (fun a k => ?_)
      fun σ => cardBound_4 _ fun δ k q => ?_)) i) j
  · simp only [p2, sub_self, Matrix.zero_apply, map_zero, zero_lt_one]
  · have s : ∀ i, (Pi.single i 1 : MatrixMvPolynomialCondition D.n ℂ) = toSubmoduleInProof ℂ (Pi.single i 1) := fun i => funext fun k => by
      simp only [toSubmoduleInProof, Pi.single_apply]; split_ifs <;> simp
    have primrecGtUnpair : ∀ l, wxImpl x true * ad D.L ℂ (Pi.single l 1) = ad D.L ℂ (wxImpl x true *ᵥ Pi.single l 1) * wxImpl x true := fun l =>
      sub_eq_zero.1 (us (fun x => wxImpl x true * ad D.L ℂ (Pi.single l 1) - ad D.L ℂ (wxImpl x true *ᵥ Pi.single l 1) * wxImpl x true) (natDegreeNeEval_2 _ 40)
        fun i j => by
          simp only [p1, s, mv, az]
          rw [← map_mul, ← map_mul, ← map_sub]
          exact c2 _ i j)
    rw [pi_eq_sum_univ' z]
    simp only [sumIdentity_2, matrixMapSmulEq, mulVec_sum, mulVec_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    simp only [primrecGtUnpair]
  · have ez : ∀ a : MatrixMvPolynomialCondition D.n ℤ, comapIdentity (isAdicCompleteIdeal (zeroLocusGt a)) = toSubmoduleInProof ℂ a := fun a => funext fun i => by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt]
    have mvPolynomialInProof_15 := (ForAllDataInProof.intermediateFieldSubalgebraGt_2 (Fin D.n) (A 21 R)
        {l | ∃ δ ∈ D.subMembership 3, (∀ i j, |δ.1 i j| ≤ c) ∧ ∃ i, l = D.ofRealIdentity_2 (arithmeticAction δ y) i} (ValInvImpTheory.factorialBound       B) (subgroupEquivEval (sAImpl B) _ 21)
        fun l ⟨δ, _, q, i, e⟩ t => by have := smImpl δ q; rw [e]; exact sc (M := D.ofRealIdentity_2 (arithmeticAction                δ y)) (integralBound _ 20) i t.1).1 (zeroLocusGt a) (fun l ⟨δ, g, _, i, e⟩ => by
          rw [e]
          exact (congrFun (comapIdentityIdentity_4 _ (isAdicCompleteIdeal (zeroLocusGt a))) i).trans (by
            rw [k _ ((((lv D 3).1 _).1 g).1.2.le ⟨y, m, rfl⟩)]; exact ofReal_zero)) fun                             i => Rat.den_intCast _
    have := (AddSubgroup.closure_le ((wxImpl x true - 1).mulVecLin.toAddMonoidHom.comp
      ((Rat.castHom ℂ).compLeft (Fin D.n)).toAddMonoidHom).ker).2 ?_ mvPolynomialInProof_15
    · replace this : (wxImpl x true - 1) *ᵥ comapIdentity (isAdicCompleteIdeal (zeroLocusGt a)) = 0 := this
      rwa [ez, sub_mulVec, one_mulVec, sub_eq_zero] at this
    rintro z ⟨z1Impl, z2Impl⟩
    obtain ⟨a, rfl⟩ : ∃ a, z = zeroLocusGt a := ⟨fun i => (z i).num, funext fun i => (Rat.coe_int_num_of_den_eq_one (z2Impl i).1).symm⟩
    have : ∀ i, mulIdentity (sAImpl B) (a i).natAbs 22 := fun i => .mulIdentityNatAbs (by
      have := (z2Impl i).2
      rw [ValInvImpTheory.addIdentity_4, zeroLocusGt] at this
      exact_mod_cast this)
    show (wxImpl x true - 1) *ᵥ comapIdentity (isAdicCompleteIdeal (zeroLocusGt a)) = 0
    rw [ez, sub_mulVec, one_mulVec]
    refine funext fun i => u0 (fun x => (wxImpl x true *ᵥ toSubmoduleInProof ℂ a - toSubmoduleInProof ℂ a) i) ⟨natDegreeNeEval_2 _ 40, ?_⟩
    beta_reduce
    rw [p1, mv, Pi.sub_apply, ← Int.cast_sub]
    refine c3Impl a (fun v hvImpl => funext fun l => ofReal_injective ((congrFun (comapIdentityIdentity_4 v _) l).symm.trans (congrFun (aevalElim
      (cardBound_4 _ fun δ g q => ?_) hvImpl) l))) i
    have e : Commute (ad D.L ℂ (comapIdentity (isAdicCompleteIdeal (zeroLocusGt a)))) (D.ofRealIdentity_2 (arithmeticAction δ y)) := (sub_eq_zero.1 ((mulIdentity_3 _ _).symm.trans
      ((congrArg _ (funext fun l => z1Impl _ ⟨δ, g, q, l, rfl⟩)).trans valueEqZero))).symm
    rw [mul_assoc, (show Commute _ (D.natDegreeNeEval_2 (arithmeticAction δ y)) from (((e.smul_right I).add_right (e.pow_right 2)).smul_right _).neg_right).eq,
      ← mul_assoc, sub_mul, one_mul, AutomorphicForms.P.interIdentity ((((lv D 3).1 _).1 g).1.2.le ⟨y, m, rfl⟩), sub_self, zero_mul]
  · have := smImpl δ q
    have : CsImpl ℂ (sAImpl B) ((D.natDegreeNeEval_2 (arithmeticAction δ y)).map σ.symm) 21 := ⟨fun t => (ForAllDataInProof.denIsIntegral _ _ (sc (integralBound _ 20) t.1 t.2.1)).2.2.2.1 σ.symm⟩
    have := congrArg σ.mapMatrix (us (fun x => (1 - (D.natDegreeNeEval_2 (arithmeticAction δ y)).map σ.symm) * wxImpl x true * (D.natDegreeNeEval_2 (arithmeticAction δ y)).map σ.symm) (natDegreeNeEval_2 _ 40)
      fun i j => by
        simp only [p1]
        exact ofNatCond ⟨δ, k⟩ (fin.mem_toFinset.2 q) σ.symm i j)
    simp only [map_mul, map_sub, map_one, map_zero] at this
    rwa [show σ.mapMatrix ((D.natDegreeNeEval_2 (arithmeticAction δ y)).map σ.symm) = D.natDegreeNeEval_2 (arithmeticAction δ y) from σ.mapMatrix.apply_symm_apply _] at this

end PureShimuraBounds.submoduleInProof_11.UpMapMulVecTheory
