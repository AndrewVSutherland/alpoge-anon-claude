import P.SpecialClosureComplexity.AdicRootDecompositions.ToValRat2

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
open Matrix NumberField
open E (snocLast)
open W (IsStarProjectionCondition PrimeMatrixCondition)
open InvariantKernel (matrixInProof_8)

def NumberFieldIsTotallyRealCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (D : Dt) (ε : FlipCondition D.n F), IsStarProjectionCondition D → ε ∈ cenImpl D.L F →
  ε * ε = ε → ε ≠ 0 → (∀ X ∈ cenImpl D.L F, ∃ t : F, ε * X = t • ε) → ∃ (D₁ : Dt) (P : Matrix (Fin D.n) (Fin D₁.n) F)
    (ι : Matrix (Fin D₁.n) (Fin D.n) ℤ) (m : ℕ) (O : Fin m → FlipCondition D₁.n ℤ) (X : Fin m → Matrix (Fin D.n) (Fin D₁.n) ℤ),
    (IsStarProjectionCondition D₁ ∧ D₁.n ≤ D.n * Module.finrank ℚ F ∧ PrimeMatrixCondition D D₁ (idealEqTop ℚ ι) 1 (isKillingDistinct D₁.L ℤ).det.natAbs ∧
      (isKillingDistinct D₁.L ℤ).det.natAbs ≤ ((discr F).natAbs * (isKillingDistinct D.L ℤ).det.natAbs) ^ D₁.n ∧
      ∀ ω ∈ W.TrdegOverCondition_2 D, ∃ ω' ∈ W.TrdegOverCondition_2 D₁, idealEqTop ℚ ι * ω = ω' * idealEqTop ℚ ι) ∧ (∑ i, O i * ι * X i = 1 ∧ ∀ i, E.TrdegOverCondition_2 D₁ ⊤ (O i)) ∧
    ε * P = P ∧ P * idealEqTop F ι = ε ∧ (∀ y, P * ad D₁.L F y = ad D.L F (P *ᵥ y) * P) ∧
    (∀ f : F, ∃ ω ∈ cenImpl D₁.L ℚ, P * ω.map (Rat.cast : ℚ → F) = f • P) ∧
    isKillingDistinct D₁.L ℂ = ∑ τ : F →+* ℂ, (Pᵀ * isKillingDistinct D.L F * P).map τ ∧ ∀ i k, IsIntegral ℤ ((discr F : F) * (isKillingDistinct D.L F * P) i k)

section
variable {n m : ℕ} {K a : Type} [Field K]
theorem addIdentity_21 {T : FlipCondition n K} (h : T.det ≠ 0) {A B : Matrix (Fin n) a K} (e : T * A = T * B) : A = B := by
  rw [← T.nonsing_inv_mul_cancel_left A h.isUnit, e, T.nonsing_inv_mul_cancel_left B h.isUnit]
theorem detMemSubring {T : FlipCondition n K} {S : FlipCondition m K} (h : S.det ≠ 0) {P : Matrix (Fin n) (Fin m) K} {J : Matrix (Fin m) (Fin n) K}
    (e : S * J = Pᵀ * T) {A A' : FlipCondition m K} {B B' : FlipCondition n K} (p : P * A = B * P) (r : Aᵀ * S = S * A') (s : Bᵀ * T = T * B') :
    A' * J = J * B' := addIdentity_21 h <| by
  rw [← Matrix.mul_assoc, ← r, Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← transpose_mul, p, transpose_mul, Matrix.mul_assoc, s,
    ← Matrix.mul_assoc, ← e, Matrix.mul_assoc]
theorem mulCommCastMul {b : Type} {d q : ℕ} (h : d ∣ q) {A : Matrix a b ℂ} (z : MatrixCastCondition d A) : MatrixCastCondition q A := fun i j => by
  obtain ⟨k, rfl⟩ := h
  rw [mul_comm, Nat.cast_mul, mul_smul]; exact (isIntegral_natCast k).mul (z i j)
theorem natAbsInProof_21 {b : Type} {d : ℤ} {A : Matrix a b ℂ} (z : ∀ i j, IsIntegral ℤ (d * A i j)) : MatrixCastCondition d.natAbs A := fun i j => by
  change IsIntegral ℤ ((d.natAbs : ℂ) * A i j)
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases abs_choice d with h | h <;> rw [h]
  exacts [z i j, by simpa using (z i j).neg]
theorem detNatAbs_3 {L : LieLattice n} {A : Matrix (Fin n) a ℂ} {d : ℤ} (z : ∀ i j, IsIntegral ℤ (d * (isKillingDistinct L ℂ * A) i j)) :
    MatrixCastCondition ((isKillingDistinct L ℤ).det * d).natAbs A := natAbsInProof_21 fun i j => by
  have : (isKillingDistinct L ℂ).adjugate * (isKillingDistinct L ℂ * A) = (((isKillingDistinct L ℤ).det : ℤ) : ℂ) • A := by
    rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Int.cast_det]; rfl
  rw [Int.cast_mul, mul_comm _ (d : ℂ), mul_assoc, ← smul_eq_mul _ (A i j), ← Matrix.smul_apply, ← this, Matrix.mul_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun k _ => ?_
  rw [mul_left_comm]
  refine IsIntegral.mul ?_ (z k j)
  rw [← aevalMatrixEq (Int.castRingHom ℂ), ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; exact isIntegral_intCast _
theorem mulIdentity_123 [CharZero K] (D : Dt) {X Y : FlipCondition D.n K} (h : X ∈ cenImpl D.L K) (h' : Y ∈ cenImpl D.L K) : X * Y = Y * X :=
  aEqB_2 fun x => PureShimura.L.injectiveLieAlgebra D.mem (by rw [← mulVec_mulVec, ← mulVec_mulVec, depIdentity_8 h, depIdentity_8 h' x, h' x, depIdentity_8 h', h' (X *ᵥ x), depIdentity_8 h, mul_assoc])
theorem divEqDivIffNeEq {K' : Type} [Field K'] (f : K →+* K') {L : LieLattice n} {L' : LieLattice m} {P : Matrix (Fin n) (Fin m) K}
    (h : ∀ y, P * ad L' K y = ad L K (P *ᵥ y) * P) : ∀ y, P.map f * ad L' K' y = ad L K' (P.map f *ᵥ y) * P.map f :=
  natDegreeNeEval _ (by simp [PureShimura.L.valueEqZero]) (fun x y p q => by
    rw [mulVec_add, PureShimura.L.addIdentity_2, PureShimura.L.addIdentity_2, Matrix.mul_add, Matrix.add_mul, p, q]) fun i t => by
  rw [mulVec_smul, PureShimura.L.matrixMapSmulEq, PureShimura.L.matrixMapSmulEq, Matrix.mul_smul, Matrix.smul_mul, ← singleIdentity_59 f, ← valuationStrictBound, ← subIff_2, ← subIff_2, ← ofRealIdentity_4, ← ofRealIdentity_4, h]
end

theorem detNatAbs_4 (hA : SiegelModularVarieties.F.SubfieldCountableCondition) (hB : NumberFieldIsTotallyRealCondition) : NumberFieldSubringCondition_2 := by
  classical
  refine fun D sD f => ⟨((isKillingDistinct D.L ℤ).det.natAbs + 1) * (D.n * f + 1), fun F _ ε tr hf subtypeEqA id ε0 hε sc => ?_⟩
  choose x hx using fun φ : F →+* ℂ => (hA F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
  haveI : IsTotallyReal F := ⟨fun v => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun z =>
    (tr.2 _ (hx v.embedding z ▸ (tr.2 z z.2 _).1) (.refl ℂ)).2))⟩
  obtain ⟨ε, rfl⟩ : ∃ ε₀ : FlipCondition D.n F, ε₀.map (algebraMap F ℂ) = ε := ⟨of fun i j => ⟨_, subtypeEqA i j⟩, rfl⟩
  obtain ⟨D₁, P, ι, m, O, X, ⟨s1, n1, toAffinePoint, dt, ci⟩, one, e1, e2, varLocalHeight, om, kl, totalDegreeIffEval⟩ := hB F D ε sD
    (fun y => aEqB_10 (algebraMap F ℂ) (by rw [ofRealIdentity_4, ofRealIdentity_4, subIff_2, hε])) (aEqB_10 (algebraMap F ℂ) (by rw [ofRealIdentity_4, id])) (fun z => ε0 (by rw [z, matrixEqZero_4]))
    fun Y y => by
      obtain ⟨z, e⟩ := sc _ (aevalGtEval (algebraMap F ℂ) y)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ε0
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
      rw [← ofRealIdentity_4] at e
      have : algebraMap F ℂ ((ε * Y) i j / ε i j) = z := by
        rw [map_div₀]; exact (div_eq_iff hj).2 (congrFun (congrFun e i) j)
      exact ⟨(ε * Y) i j / ε i j, aEqB_10 (algebraMap F ℂ) (e.trans (Matrix.ext fun a b => by
        rw [← this]; exact (map_mul (algebraMap F ℂ) _ _).symm))⟩
  have k1Impl : (isKillingDistinct D₁.L ℂ).det ≠ 0 := PureShimura.L.detNeZero D₁.mem
  obtain ⟨J, hInsertEqImage, finiteIndexInProof_19⟩ : ∃ J, IntegralBoundLieCondition F J ∧ isKillingDistinct D₁.L ℂ * J = (P.map (algebraMap F ℂ))ᵀ * isKillingDistinct D.L ℂ :=
    ⟨((isKillingDistinct D₁.L F)⁻¹ * (Pᵀ * isKillingDistinct D.L F)).map (algebraMap F ℂ), fun i j => Subtype.prop _, by
      rw [← aevalMatrixEq (algebraMap F ℂ), ← ofRealIdentity_4, mul_nonsing_inv_cancel_left _ _ (PureShimura.L.detNeZero D₁.mem).isUnit, ofRealIdentity_4, aevalMatrixEq]; rfl⟩
  have hEvalDistinctEqPull : IntegralBoundLieCondition F (P.map (algebraMap F ℂ)) := fun i j => Subtype.prop _
  have S : ∑ σ ∈ Finset.univ.image x, (J * P.map (algebraMap F ℂ)).map σ = 1 := addIdentity_21 k1Impl <| by
    rw [Finset.sum_image fun a _ b _ e => RingHom.ext fun z => by rw [← hx, ← hx, e], mul_one, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) kl.symm
    rw [← aevalMatrixEq (x τ), ← ofRealIdentity_4, ← Matrix.mul_assoc, finiteIndexInProof_19, ← aevalMatrixEq (algebraMap F ℂ), ← transpose_map, ← ofRealIdentity_4, ← ofRealIdentity_4]
    exact Matrix.ext fun i j => hx τ _
  have U (σ : valuationSubringArithmeticAction) : ∃! τ, τ ∈ Finset.univ.image x ∧ ValuationAlgebraMapCondition F σ τ := ⟨x ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)),
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z m => (hx ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)) ⟨z, m⟩).symm⟩, fun τ ⟨p, r⟩ => by
      obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 p
      exact congrArg x (RingHom.ext fun z => (hx φ z).symm.trans (r z z.2).symm)⟩
  have submoduleExpIdentity_5 : ∀ i k, IsIntegral ℤ ((discr F : ℂ) * (isKillingDistinct D.L ℂ * P.map (algebraMap F ℂ)) i k) := fun i k => by
    rw [← aevalMatrixEq (algebraMap F ℂ), ← ofRealIdentity_4, ← map_intCast (algebraMap F ℂ), map_apply, ← map_mul]
    exact (totalDegreeIffEval i k).map (algebraMap F ℂ).toIntAlgHom
  have resInProof_5 (z) (m : z ∈ F) : ∃ ω ∈ cenImpl D₁.L ℚ, P.map (algebraMap F ℂ) * matrixInProof_8 ω = z • P.map (algebraMap F ℂ) :=
    (om ⟨z, m⟩).imp fun ω h => ⟨h.1, by
      rw [show matrixInProof_8 ω = (ω.map (Rat.cast : ℚ → F)).map (algebraMap F ℂ) from Matrix.ext fun _ _ => (map_ratCast (algebraMap F ℂ) _).symm, ← ofRealIdentity_4, h.2]; rfl⟩
  replace varLocalHeight := divEqDivIffNeEq (algebraMap F ℂ) varLocalHeight
  replace e1 := (ofRealIdentity_4 (algebraMap F ℂ) _ _).symm.trans (congrArg (Matrix.map · (algebraMap F ℂ)) e1)
  replace e2 : P.map (algebraMap F ℂ) * idealEqTop ℂ ι = ε.map (algebraMap F ℂ) := by
    rw [← e2, ofRealIdentity_4]; exact congrArg _ (Matrix.ext fun _ _ => (map_intCast (algebraMap F ℂ) _).symm)
  generalize P.map (algebraMap F ℂ) = J' at *
  generalize ε.map (algebraMap F ℂ) = ε' at *
  have mulIdentity_28 : J * ε' = J := (detMemSubring k1Impl finiteIndexInProof_19 (A := 1) (A' := 1) (by rw [e1, Matrix.mul_one]) (by simp) (mulIdentity_236 hε)).symm.trans J.one_mul
  have ja (y) : ad D₁.L ℂ y * J = J * ad D.L ℂ (J' *ᵥ y) := by
    simpa using detMemSubring k1Impl finiteIndexInProof_19 (varLocalHeight y) ((PureShimura.L.mulIdentity_13 y).trans (mul_neg _ _).symm) ((PureShimura.L.mulIdentity_13 _).trans (mul_neg _ _).symm)
  have or (σ : valuationSubringArithmeticAction) (n : ¬ ValuationAlgebraMapCondition F σ (.refl ℂ)) : J' * J.map σ = 0 := by
    obtain ⟨z, n⟩ := not_forall.1 n
    obtain ⟨m, n⟩ := Classical.not_imp.1 n
    obtain ⟨ω, c, e⟩ := resInProof_5 z m
    have p : matrixInProof_8 ω * J = z • J := by
      simpa using detMemSubring k1Impl finiteIndexInProof_19 (A := matrixInProof_8 ω) (A' := matrixInProof_8 ω) (B := z • 1) (B' := z • 1) (by simpa using e) (mulIdentity_236 (aevalGtEval (Rat.castHom ℂ) c)) (by simp)
    have p' : matrixInProof_8 ω * J.map σ = σ z • J.map σ := by
      rw [← matrixIdentity_80 σ, ← ofRealIdentity_4, p]; exact Matrix.ext fun _ _ => map_mul σ _ _
    refine (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 ?_
    rw [sub_smul, ← Matrix.mul_smul, ← p', ← Matrix.mul_assoc, e, Matrix.smul_mul]; exact sub_self _
  have jjImpl : J' * J = ε' := by
    obtain ⟨τ, ⟨p, r⟩, u⟩ := U (.refl ℂ)
    have := congrArg (J' * · * idealEqTop ℂ ι) S
    simp only [Matrix.mul_sum, Matrix.mul_one] at this
    rw [Finset.sum_eq_single_of_mem τ p fun μ p' n => by
      rw [ofRealIdentity_4, ← Matrix.mul_assoc, or μ fun e => n (u μ ⟨p', eqvNoncommRing e⟩), Matrix.zero_mul], ← matrixReflEq (sumMemMulMem hInsertEqImage hEvalDistinctEqPull) r] at this
    change J' * (J * J') * _ = _ at this
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, e2, mulIdentity_28] at this
  have evalInProof : J * J' ∈ cenImpl D₁.L ℂ := fun y => by rw [Matrix.mul_assoc, varLocalHeight, ← Matrix.mul_assoc, ← ja, Matrix.mul_assoc]
  have hValuationSubringGtPowerSeries : J * J' * J = J := by rw [Matrix.mul_assoc, jjImpl, mulIdentity_28]
  have a1 (y) : J' * ad D₁.L ℂ (J *ᵥ y) = ad D.L ℂ y * J' := by rw [varLocalHeight, mulVec_mulVec, jjImpl, depIdentity_8 hε, hε, Matrix.mul_assoc, e1]
  have a2 (y) : ad D₁.L ℂ (J *ᵥ y) * J = J * ad D.L ℂ y := by rw [ja, mulVec_mulVec, jjImpl, depIdentity_8 hε, ← Matrix.mul_assoc, mulIdentity_28]
  have z0 (D : Dt) : 0 < (isKillingDistinct D.L ℤ).det.natAbs := Int.natAbs_pos.2 fun z => PureShimura.L.detNeZero (R := ℚ) D.mem
    ((Int.cast_det (isKillingDistinct D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  have p0 : 0 < (discr F).natAbs * (isKillingDistinct D.L ℤ).det.natAbs := Nat.mul_pos (Int.natAbs_pos.2 (discr_ne_zero F)) (z0 D)
  replace n1 : D₁.n + 1 ≤ D.n * f + 1 := Nat.succ_le_succ (n1.trans (Nat.mul_le_mul_left _ (by convert hf)))
  refine ⟨D₁, (isKillingDistinct D₁.L ℤ).det.natAbs * ((discr F).natAbs * (isKillingDistinct D.L ℤ).det.natAbs),
    (Nat.le_succ _).trans (n1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), (Nat.mul_le_mul_right _ dt).trans ?_,
    ⟨⟨ι, J, J', m, O, X, _, ⟨s1, Nat.mul_pos (z0 D₁) p0, ⟨toAffinePoint.1, toAffinePoint.2.1, toAffinePoint.2.2.1, toAffinePoint.2.2.2.1, toAffinePoint.2.2.2.2.1.trans
      (Int.ofNat_le.2 (Nat.le_mul_of_pos_right _ p0)), toAffinePoint.2.2.2.2.2⟩, Int.natAbs_dvd_natAbs.1 (dvd_mul_right _ _), ci⟩, one,
      ⟨jjImpl, mulIdentity_28, e1, by rw [Matrix.mul_assoc, e2, mulIdentity_28], evalInProof, fun ω c => ?_, fun y => ?_⟩, hInsertEqImage, hEvalDistinctEqPull,
      mulCommCastMul ?_ (detNatAbs_3 (L := D₁.L) (d := discr F) fun i j => ?_), mulCommCastMul ?_ (detNatAbs_3 submoduleExpIdentity_5), fun σ => ⟨or σ, U σ⟩, S⟩⟩⟩
  · rw [← pow_succ, pow_mul, pow_succ' _ (isKillingDistinct D.L ℤ).det.natAbs]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
      (Nat.pow_le_pow_right (by positivity) n1)
  · obtain ⟨z, e⟩ := sc (J' * ω * J) fun y => by
      rw [Matrix.mul_assoc, ← a2, ← Matrix.mul_assoc, Matrix.mul_assoc J', c, ← Matrix.mul_assoc, a1]
      simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1] at e
    refine ⟨z, ?_⟩
    conv_lhs => rw [← hValuationSubringGtPowerSeries, ← Matrix.mul_assoc, mulIdentity_123 D₁ c evalInProof, Matrix.mul_assoc J, Matrix.mul_assoc J, e, Matrix.mul_smul, mulIdentity_28]
  · rw [Matrix.mul_assoc, ← a1, ← Matrix.mul_assoc, ← depIdentity_8 evalInProof, mulVec_mulVec, hValuationSubringGtPowerSeries]
  · rw [Int.natAbs_mul, ← mul_assoc]; exact dvd_mul_right _ _
  · rw [finiteIndexInProof_19, ← PureShimura.L.matrixCastEq, ← transpose_mul]; exact submoduleExpIdentity_5 j i
  · rw [Int.natAbs_mul, mul_comm]; exact dvd_mul_left _ _
end PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
