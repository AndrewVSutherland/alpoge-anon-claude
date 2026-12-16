import P.PureShimuraVarieties.SymplecticEmbeddings.ProveClosedDistanceConstraints

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.Ab
open Matrix PureShimura.L PureShimura.SymplecticEmbeddings PureShimura.PadicPlaces.M
open SiegelModularVarieties (matrixSymplecticGroup derivationInProof idealMvPowerSeries_2)
open E (snocLast)
variable {g : ℕ} {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {y : MatrixMvPolynomialCondition D.n ℝ} {U V : CoeffConstantZeroCondition D.n} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {τ : SiegelModularVarieties.Pt g} {k k' : snocLast}
  {O : ValuationSubring ℂ}

lemma singleIdentity_8 {M : Type} [AddCommGroup M] [Module ℂ M] (f : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] M)
    (h : ∀ u ∈ U, ∀ v ∈ V, f (comapIdentity (isAdicCompleteIdeal u)) (comapIdentity (isAdicCompleteIdeal v)) = 0) : ∀ a ∈ integralBound U, ∀ b ∈ integralBound V, f a b = 0 := fun _ p b q =>
  integralBoundLeLinearMap (W := LinearMap.ker (f.flip b)) (fun u m => integralBoundLeLinearMap (W := LinearMap.ker (f (comapIdentity (isAdicCompleteIdeal u)))) (h u m) q) p
lemma comapIdentityIdentity_33 (u v : MatrixMvPolynomialCondition D.n ℚ) : ad D.L ℂ (comapIdentity (isAdicCompleteIdeal u)) *ᵥ comapIdentity (isAdicCompleteIdeal v) = comapIdentity (isAdicCompleteIdeal (ad D.L ℚ u *ᵥ v)) := (comapIdentityIdentity_4 _ _).trans (congrArg comapIdentity (matrixIdentityMapNegEq_2 u v))
lemma integralBoundEqZero_4 (h : U ≤ D.cenImpl V) : ∀ a ∈ integralBound U, CommuteIsHomogeneousCondition D.L a (integralBound V) := singleIdentity_8 (mulVecBilin ℂ ℂ ∘ₗ matrixInProof_14 D.L ℂ) fun u p v q =>
  (comapIdentityIdentity_33 u v).trans (by rw [mulVecDotProductEq, cenIff.1 (h p) v q]; exact funext fun i => by simp [comapIdentity, isAdicCompleteIdeal])
lemma integralBoundEqMatrix_2 (r : Real D U ρ y τ) : ∀ a ∈ integralBound U, ∀ b ∈ integralBound U, matrixInProof_30 ρ ℂ (ad D.L ℂ a *ᵥ b) = matrixInProof_30 ρ ℂ a * matrixInProof_30 ρ ℂ b - matrixInProof_30 ρ ℂ b * matrixInProof_30 ρ ℂ a :=
  fun a p b q => sub_eq_zero.1 (singleIdentity_8 ((mulVecBilin ℂ ℂ ∘ₗ matrixInProof_14 D.L ℂ).compr₂ (matrixInProof_30 ρ ℂ) - ((LinearMap.mul ℂ _).compl₁₂ (matrixInProof_30 ρ ℂ) (matrixInProof_30 ρ ℂ) -
    ((LinearMap.mul ℂ _).compl₁₂ (matrixInProof_30 ρ ℂ) (matrixInProof_30 ρ ℂ)).flip)) (fun u p v q => sub_eq_zero.2 (by
      change matrixInProof_30 ρ ℂ (ad D.L ℂ _ *ᵥ _) = matrixInProof_30 ρ ℂ _ * matrixInProof_30 ρ ℂ _ - matrixInProof_30 ρ ℂ _ * matrixInProof_30 ρ ℂ _
      rw [comapIdentityIdentity_33, comapIdentityEqCastHom, comapIdentityEqCastHom, comapIdentityEqCastHom, matrixEqCast, matrixEqCast, matrixEqCast, (r.2.2.2.1 u p).2 v q]
      exact (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (by rw [map_mul, map_mul]; rfl))) a p b q)
lemma mulLeCast (R : Type) [CommRing R] : isKillingDistinct D.L R = (Int.castRingHom R).mapMatrix (isKillingDistinct D.L ℤ) := Matrix.ext fun _ _ => rfl
lemma supportIdentity {u : MatrixMvPolynomialCondition D.n ℚ} (h : ∀ x ∈ V, u ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0) : ∀ z ∈ integralBound V, comapIdentity (isAdicCompleteIdeal u) ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ z = 0 := fun _ m =>
  (toBilin'_apply' _ _ _).symm.trans (integralBoundLeLinearMap (W := LinearMap.ker (toBilin' (isKillingDistinct D.L ℂ) (comapIdentity (isAdicCompleteIdeal u)))) (fun x p =>
    (toBilin'_apply' _ _ _).trans (by
      simpa [mulLeCast ℚ, mulLeCast ℂ, mulVec, dotProduct, comapIdentity, isAdicCompleteIdeal] using congrArg (Rat.cast : ℚ → ℂ) (h x p))) m)
lemma detIdentity_3 (x : MatrixMvPolynomialCondition D.n ℂ) : ((isKillingDistinct D.L ℤ).det : ℂ) • x = (Int.castRingHom ℂ).mapMatrix (isKillingDistinct D.L ℤ).adjugate *ᵥ isKillingDistinct D.L ℂ *ᵥ x := by
  rw [mulVec_mulVec, mulLeCast ℂ, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
lemma qEqZ (q : ℚ) (h : ∀ (l : ℕ) (_ : Fact l.Prime), ‖(q : ℚ_[l])‖ ≤ 1) : ∃ z : ℤ, q = z :=
  ⟨q.num, (Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l p c => by
    have := Fact.mk p
    exact (PadicInt.norm_int_lt_one_iff_dvd (q.den : ℤ)).not.1 (PadicInt.isUnit_iff.1 (PadicInt.isUnit_den q (h l this))).not_lt
      (Int.natCast_dvd_natCast.2 c))).symm⟩
lemma natDegreeBound {t β : ℕ} {z : ℂ} (h : t ∣ β) (m : t * z ∈ O) : β * z ∈ O := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, mul_right_comm]
  exact mul_mem m (natCast_mem O c)
lemma submonoidDet {N : ℕ} (h : D.MatrixSubmoduleCondition V N) : submonoidInProof_5 D.L O ((isKillingDistinct D.L ℤ).det.natAbs * N : ℕ) (integralBound V) := fun x m o i => by
  have k : ∀ j, N * (isKillingDistinct D.L ℂ *ᵥ x) j ∈ O := fun j => by
    obtain ⟨b, b1Impl, b2Impl⟩ := h.2 (Pi.single j 1)
    have := supportIdentity b2Impl x m
    rw [show comapIdentity (isAdicCompleteIdeal ((N : ℚ) • zeroLocusGt (Pi.single j 1) - zeroLocusGt b)) = Pi.single j (N : ℂ) - isIntegrallyClosedMvPolynomial ℂ b from funext fun i => by
      by_cases e : i = j <;> simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt, isIntegrallyClosedMvPolynomial, e], sub_dotProduct, single_dotProduct, sub_eq_zero, traceIdentityTraceMulCommEq] at this
    exact this ▸ o _ (wMembership_6.1 le_rfl b b1Impl) fun i => intCast_mem O _
  have e : N * ((isKillingDistinct D.L ℤ).det * x i) ∈ O := by
    rw [show (isKillingDistinct D.L ℤ).det * x i = _ from congrFun (detIdentity_3 x) i, mulVec, dotProduct, Finset.mul_sum]
    exact sum_mem fun j _ => by rw [mul_left_comm]; exact mul_mem (intCast_mem O _) (k j)
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc, mul_left_comm, Nat.cast_natAbs]
  rcases abs_choice (isKillingDistinct D.L ℤ).det with c | c <;> rw [c]
  exacts [e, by rw [Int.cast_neg, neg_mul, mul_neg]; exact neg_mem e]
lemma evalIdentity_3 {t : ℕ} (h : SiegelModularVarieties.MatrixSubmoduleCondition (ρ '' U) t) {x} (m : x ∈ integralBound U) (o : ∀ a ∈ integralBound U, DiagonalMvPolynomialCondition O (matrixInProof_30 ρ ℂ a) → (matrixInProof_30 ρ ℂ x * matrixInProof_30 ρ ℂ a).trace ∈ O)
    (i j : idealMvPowerSeries_2 g) : t * matrixInProof_30 ρ ℂ x i j ∈ O := by
  obtain ⟨B, ⟨u, p, e⟩, q⟩ := h.2 (single j i 1)
  have z : (((t : ℚ) • derivationInProof (single j i 1) - derivationInProof B).map (Rat.castHom ℂ) * matrixInProof_30 ρ ℂ x).trace = 0 :=
    integralBoundLeLinearMap (W := LinearMap.ker (traceLinearMap (idealMvPowerSeries_2 g) ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ
      (((t : ℚ) • derivationInProof (single j i 1) - derivationInProof B).map (Rat.castHom ℂ)) ∘ₗ matrixInProof_30 ρ ℂ)) (fun v s => by
      change trace (_ * matrixInProof_30 ρ ℂ _) = 0
      rw [comapIdentityEqCastHom, matrixEqCast]
      exact (congrArg trace (Matrix.map_mul (f := Rat.castHom ℂ)).symm).trans ((AddMonoidHom.map_trace (Rat.castHom ℂ) _).symm.trans
        (by rw [q _ ⟨v, s, rfl⟩, map_zero]))) m
  have e' : matrixInProof_30 ρ ℂ (comapIdentity (isAdicCompleteIdeal u)) = B.map (Int.cast : ℤ → ℂ) := by rw [comapIdentityEqCastHom, matrixEqCast, e, AdelicGaloisAction.arithmeticActionSubring.derivationCast]
  rw [show ((t : ℚ) • derivationInProof (single j i 1) - derivationInProof B).map (Rat.castHom ℂ) = single j i (t : ℂ) - B.map (Int.cast : ℤ → ℂ) from
    Matrix.ext fun a b => by by_cases c : j = a ∧ i = b <;> simp [derivationInProof, single_apply, c], sub_mul, trace_sub, trace_single_mul,
    sub_eq_zero, trace_mul_comm, ← e'] at z
  exact (show t * matrixInProof_30 ρ ℂ x i j = _ from z) ▸ o _ (Submodule.subset_span ⟨u, p, rfl⟩) fun a b => e' ▸ intCast_mem O _
lemma detLog (l1 : SiegelModularVarieties.coefficientNormImpl) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (submoduleInProof_36 : AdelicGaloisAction.ValuationPrimesExpSymCondition) (t1 : CoreConditionSpanInsertCondition) {l : ℕ} [Fact l.Prime] (P : valuationSubringInProof l) (i : C.subalgebraInProof k y) (le : k ≤ k')
    (d : ProjectiveVarietiesCondition_5 y U V) (r : Real D U ρ y τ) {m c₀ c t N : ℕ} (m0 : m ≠ 0) (hm : ∀ a, zeroLocusGt a ∈ U → ∃ A, derivationInProof A = (m : ℚ) • ρ (zeroLocusGt a))
    (avImpl : ∀ σ ∈ matrixInProof_61 k', ∃ u v, C.SrcTgtCoreConditionToRData σ y y u ∧ SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ v ∧ SiegelModularVarieties.CoreCondition 3 (v 3) 1 ∧ InsertUnionCondition U ρ u v)
    (op : ∀ N, 0 < N → ∃ k' : snocLast, FiniteDimensional ℚ k' ∧ ∀ σ ∈ matrixInProof_61 k', ∃ v, SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ v ∧ SiegelModularVarieties.CoreCondition 3 (v 3) 1 ∧ SiegelModularVarieties.CoreCondition N (v N) 1)
    (lc : ∀ β U (d : Loc D.L (idealMvPowerSeries_2 g) c₀ P.O β U), d.SubmoduleSpanCondition → submonoidInProof_5 D.L P.O ((c.factorial * β) ^ c) U)
    (supportEqUpdate : SubringIntSubmoduleIsKillingData D.L c₀ (integralBound (zzImpl y)) (integralBound V) (integralBound U) (ssImpl C k y P)) {e} (tor : DimFinrankCondition D.L P.O t (integralBound (zzImpl y)) (ssImpl C k y P) e) (totalDegreeIffEval : D.MatrixSubmoduleCondition V N)
    (B : ℕ) : ∃ (H : Subgroup (matrixInProof_61 k')) (k₁ : snocLast), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ CutOutInWeightImpl H k₁ ∧ ∀ k₂ b (β : ℕ), k' ≤ k₂ → CutOutInWeightImpl H k₂ →
      b ≤ B → submoduleAddSubmonoid U ρ τ k₂ b → t ∣ β → b ∣ β → m ∣ β → (isKillingDistinct D.L ℤ).det.natAbs * N ∣ β → submonoidInProof_5 D.L P.O ((c.factorial * β) ^ c) (integralBound U) := by
  classical
  obtain ⟨a, b, h⟩ := hom (l := l) l1 l2Impl i le fun σ s => (avImpl σ s).elim fun _ h => h.imp fun _ h => ⟨h.2.1, h.2.2.1⟩
  obtain ⟨Φ, p1, p2⟩ : ∃ Φ : matrixInProof_61 k' →* GL (Fin D.n) ℂ × GL (idealMvPowerSeries_2 g) ℂ, (∀ σ, (Φ σ).1.1 = (a σ).map (padicAlgCl_2 P)) ∧ ∀ σ, (Φ σ).2.1 = (b σ).map (padicAlgCl_2 P) :=
    ⟨((padicAlgCl_2 P).mapMatrix.toMonoidHom.comp a).toHomUnits.prod ((padicAlgCl_2 P).mapMatrix.toMonoidHom.comp b).toHomUnits, fun _ => rfl, fun _ => rfl⟩
  let W := fun (Γ : Subgroup (GL (Fin D.n) ℂ × GL (idealMvPowerSeries_2 g) ℂ)) (z : ℂ) => ∀ x ∈ integralBound U, DiagonalMvPolynomialCondition P.O (matrixInProof_30 ρ ℂ x) →
    z • matrixInProof_30 ρ ℂ x ∈ Submodule.span P.O ((·.2.1) '' (Γ : Set (GL (Fin D.n) ℂ × GL (idealMvPowerSeries_2 g) ℂ)))
  have weightInProof : ∀ Γ z (c : P.O), W Γ z → W Γ (z * c) := fun Γ z c w x p q => by
    rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ c (w x p q)
  obtain ⟨Γ, ⟨g1, g2, π, continuousLinearMapInProof, subgroupInProof_2⟩, aevalEqZero⟩ := (InvImage.wf (fun Γ => (Finset.range (B + 1)).filter fun t : ℕ => W Γ t) wellFounded_lt).has_min
    {Γ | Γ.relIndex Φ.range ≠ 0 ∧ Γ.relIndex Φ.range ≤ g + g + 1 ∧ ∃ π : ℂ, π ≠ 0 ∧ ∀ γ ∈ Φ.range, DiagonalMvPolynomialCondition P.O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ}
    ⟨⊤, by simp, by simp, 1, one_ne_zero, fun _ _ _ => trivial⟩
  obtain ⟨j, hj⟩ := rNeDistBound P π⁻¹
  obtain ⟨k₁, f, o⟩ := op _ (inlGtInr (p := l) (j := j))
  refine ⟨Γ.comap Φ, k₁, (Γ.index_comap Φ).symm ▸ g1, (Γ.index_comap Φ).symm ▸ g2, ⟨f, fun σ s => subgroupInProof_2 _ ⟨σ, rfl⟩ fun p q => ?_⟩,
    fun k₂ s β le' addBound_2 sBImpl sp d1 d2 d3 mulLePow => lc β _ ⟨_, _, _, e, matrixInProof_30 ρ ℂ, Φ.range, supportEqUpdate, ⟨tor.1, fun χ p q => natDegreeBound d1 (tor.2.1 χ p q), tor.2.2⟩,
      ⟨natCast_mem _ _, fun x p q j => natDegreeBound mulLePow (submonoidDet totalDegreeIffEval x p q j)⟩, ⟨injOnMatrix r.2.2.1, fun x p => ⟨integralBoundEqMatrix_2 r x p, fun o p' q => natDegreeBound d3 ?_,
        fun o p' q => natDegreeBound d2 (evalIdentity_3 sp.1 p o p' q)⟩⟩, ?_⟩ fun Γ' _ i1Impl i2Impl i3Impl => ?_⟩
  · obtain ⟨v, v1, v2, v3⟩ := o σ s
    obtain ⟨w, e⟩ := subEqPow_3 ((subIffIdentity l1 l2Impl (h σ).2 v1 v2 j).trans ((SiegelModularVarieties.MumfordTateBounds.coreConditionIff.1 v3).trans ((map_one _).trans (map_one (coeffIffRange j)).symm)))
    rw [p2, eq_add_of_sub_eq e, ← RingHom.mapMatrix_apply, map_add, map_one, add_sub_cancel_right]
    convert mul_mem hj (intPowMemMem P (w p q)) using 1
    simp [mul_left_comm, mul_assoc]
  · obtain ⟨B, -, e⟩ := weierstrassPIdentity hm
    rw [show m * matrixInProof_30 ρ ℂ x p' q = _ from congrFun (congrFun (e x p).symm p') q, AdelicGaloisAction.arithmeticActionSubring.rangeInclusionCast, Matrix.sum_apply]
    exact sum_mem fun i _ => mul_mem (o i) (intCast_mem _ _)
  · rintro _ ⟨σ, rfl⟩
    obtain ⟨u, v, u1, v1, v2, elimMono⟩ := avImpl σ σ.2
    rw [p1, p2]
    exact ⟨fun _ _ => intPowMemMem P _, fun _ _ => intPowMemMem P _, fun x p => ⟨mvPolynomialIffMatrix P submoduleInProof_36 r.1 (h σ).1 p, fun q => comapBound P submoduleInProof_36 t1 d
      (fun z m => σ.2 z (le m)) (h σ).1 q, mulEqSubringIdentity_2 P submoduleInProof_36 r.1 m0 hm (h σ).1 u1 (subIffIdentity l1 l2Impl (h σ).2 v1 v2) elimMono x p⟩⟩
  have w : W Γ s := aevalEqSpan P l1 l2Impl sp fun σ m _ _ => ⟨_, (h ⟨σ, fun z p => m z (le' p)⟩).2, Submodule.subset_span ⟨_, addBound_2.2 _ m, p2 _⟩⟩
  change W Γ' β
  obtain ⟨q, hq⟩ := id d2
  rw [hq, Nat.cast_mul]
  refine weightInProof Γ' s ⟨q, natCast_mem _ _⟩ (by_contra fun n => aevalEqZero Γ' ⟨i1Impl, i2Impl.trans (by simp), i3Impl⟩ (lt_of_le_not_ge (fun t p => ?_) fun p =>
    n (Finset.mem_filter.1 (p (Finset.mem_filter.2 ⟨Finset.mem_range_succ_iff.2 sBImpl, w⟩))).2))
  rw [Finset.mem_filter] at p ⊢
  obtain ⟨z, e | e⟩ := ValuationRing.cond (⟨s, natCast_mem _ _⟩ : P.O) ⟨t, natCast_mem _ _⟩
  exacts [⟨p.1, (show (s : ℂ) * z = t from congrArg Subtype.val e) ▸ weightInProof _ _ z w⟩,
    (n ((show (t : ℂ) * z = s from congrArg Subtype.val e) ▸ weightInProof _ _ z p.2)).elim]
lemma addGtCard {N M : ℕ} (h : D.MatrixSubmoduleCondition U N) (M0 : 0 < M) (u : ∀ l ∈ N.primeFactors, ∃ (_ : Fact l.Prime) (P : valuationSubringInProof l), submonoidInProof_5 D.L P.O M (integralBound U)) :
    D.MatrixSubmoduleCondition U M := ⟨M0, fun a => by
  obtain ⟨b, b1Impl, b2Impl⟩ := h.2 a
  have inlInr_2 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  have m := U.smul_mem (N : ℚ)⁻¹ b1Impl
  have o : ∀ x ∈ U, (zeroLocusGt a - (N : ℚ)⁻¹ • zeroLocusGt b) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0 := fun x p => by
    rw [← inv_smul_smul₀ inlInr_2 (zeroLocusGt a), ← smul_sub, smul_dotProduct, b2Impl x p, smul_zero]
  choose z hz using fun i => qEqZ (((M : ℚ) • (N : ℚ)⁻¹ • zeroLocusGt b) i) fun l hl => by
    by_cases c : l ∣ N
    · obtain ⟨_, P, u⟩ := u l (hl.out.mem_primeFactors c h.1.ne')
      have := u _ (Submodule.subset_span ⟨_, m, rfl⟩) (fun x p q => by
        have := supportIdentity o x p
        rw [show comapIdentity (isAdicCompleteIdeal (zeroLocusGt a - (N : ℚ)⁻¹ • zeroLocusGt b)) = isIntegrallyClosedMvPolynomial ℂ a - comapIdentity (isAdicCompleteIdeal ((N : ℚ)⁻¹ • zeroLocusGt b)) from funext fun i => by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt, isIntegrallyClosedMvPolynomial],
          sub_dotProduct, sub_eq_zero] at this
        rw [← this]
        simp only [dotProduct, mulVec]
        exact sum_mem fun i _ => mul_mem (intCast_mem _ _) (sum_mem fun j _ => mul_mem (intCast_mem _ _) (q j))) i
      rw [← P.int, map_ratCast]
      simpa [comapIdentity, isAdicCompleteIdeal] using this
    rw [show ((M : ℚ) • (N : ℚ)⁻¹ • zeroLocusGt b) i = (M * b i : ℤ) / N by simp [zeroLocusGt]; ring, Padic.eq_padicNorm, padicNorm.div,
      (padicNorm.nat_eq_one_iff N).2 c, div_one]
    exact_mod_cast padicNorm.of_int (p := l) (M * b i)
  rw [← funext_iff] at hz
  exact ⟨z, (show _ = zeroLocusGt z from hz) ▸ U.smul_mem _ m, fun x p => by
    rw [← show _ = zeroLocusGt z from hz, ← smul_sub, smul_dotProduct, o x p, smul_zero]⟩⟩
lemma subringIdentity (A : ℕ) {N : ℕ} (inlInr_2 : 0 < N) : (A + 1) ^ N.primeFactors.card ≤ (A + 1) ^ (A + 1) * N := by
  rw [← Finset.card_filter_add_card_filter_not (fun p => p < A + 1), pow_add]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right A.succ_pos ((Finset.card_le_card fun p h => Finset.mem_range.2
    (Finset.mem_filter.1 h).2).trans_eq (Finset.card_range _))) ((Finset.pow_card_le_prod _ id _ fun p h => not_lt.1
      (Finset.mem_filter.1 h).2).trans (Nat.le_of_dvd inlInr_2 ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
        N.prod_primeFactors_dvd)))
def Bd (Y : ℝ) (x e : ℕ) : Prop := (x : ℝ) ≤ Y ^ e
section
variable {Y : ℝ} {x x' e e' : ℕ} (hMap_6 : 2 ≤ Y)
lemma Bd.mul (h : Bd Y x e) (h' : Bd Y x' e') : Bd Y (x * x') (e + e') := by
  rw [Bd, Nat.cast_mul, pow_add]; exact mul_le_mul h h' x'.cast_nonneg (x.cast_nonneg.trans h)
lemma Bd.pow (h : Bd Y x e) (c : ℕ) : Bd Y (x ^ c) (e * c) := by rw [Bd, Nat.cast_pow, pow_mul]; exact pow_le_pow_left₀ x.cast_nonneg h c
lemma Bd.subringLinearMap (h : Bd Y x e) (l : x' ≤ x) : Bd Y x' e := (Nat.cast_le.2 l).trans h
include hMap_6
lemma Bd.coeffEqSupport (x : ℕ) : Bd Y x x := (show (x : ℝ) ≤ 2 ^ x by exact_mod_cast x.lt_two_pow_self.le).trans (pow_le_pow_left₀ zero_le_two hMap_6 x)
lemma Bd.starIdentity (h : Bd Y x e) : Bd Y (x + 2) (e + 2) := by
  have := one_le_pow₀ (n := e) (one_le_two.trans hMap_6)
  rw [Bd] at h ⊢
  rw [pow_add, Nat.cast_add, Nat.cast_two]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hMap_6 2) (zero_le_one.trans this)]
lemma Bd.fin (x0 : 0 < x) (h : Bd (Y * 2 ^ x.primeFactors.card) x e) : Bd Y x (e * 2 + (4 ^ e + 1) ^ (4 ^ e + 1)) := by
  have k : ((4 : ℝ) ^ e) ^ x.primeFactors.card ≤ Y ^ (4 ^ e + 1) ^ (4 ^ e + 1) * x := le_trans (by
    exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (subringIdentity (4 ^ e) x0)) (mul_le_mul_of_nonneg_right (Bd.coeffEqSupport hMap_6 _) x.cast_nonneg)
  have := h.pow 2
  rw [Bd, mul_pow, ← pow_mul, mul_comm _ (e * 2), pow_mul 2, mul_comm e, pow_mul 2, mul_comm 2, show (2 : ℝ) ^ 2 = 4 by norm_num,
    Nat.cast_pow, sq] at this
  refine le_of_mul_le_mul_right (this.trans ?_) (Nat.cast_pos.2 x0)
  rw [pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left k (by positivity)
end

theorem evalIdentityGen (l1 : SiegelModularVarieties.coefficientNormImpl) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (base : SiegelModularVarieties.SubringBaseCondition) (a1 : SiegelModularVarieties.FromBlocksUCondition) (dbImpl : SiegelModularVarieties.MumfordTateBounds.StdIntermediateFieldCondition) (c2 : ThetaFunctions.MatrixIntermediateFieldCondition) (f1 : ThetaFunctions.hcoordEach) (addBound_3 : F.LieSubmoduleCondition)
    (dimInProof_2 : F.LieValuationPrimesCondition) (t1 : CoreConditionSpanInsertCondition) (S : EvenAevalIdentityValuationData) : SubgroupZModSubalgebraCondition_2 S := fun pl injectiveIdentity re sp lc submoduleInProof_36 mvPolynomialSubring avImpl ge tor fl D U₀ s => by
  classical
  obtain ⟨c₀, injectiveIdentity⟩ := injectiveIdentity D
  obtain ⟨matrixInProof_11, re⟩ := re D
  obtain ⟨subalgebraMatrixOfReal, mvPolynomialSubring⟩ := mvPolynomialSubring D
  obtain ⟨gam_2, tor⟩ := tor D U₀ s
  obtain ⟨cF, fl⟩ := fl D U₀ s
  choose isAdicCompleteIdeal_2 avImpl using avImpl D
  choose cS sp using sp
  choose algebraMapInProof lc using fun g => lc D.n D.L (idealMvPowerSeries_2 g) c₀ ⟨_, D.mem⟩
  obtain ⟨E, hE⟩ := Finite.exists_le fun p : Σ g : Fin (matrixInProof_11 + 1), Fin (isAdicCompleteIdeal_2 g + 1) => ((algebraMapInProof p.2).factorial + (gam_2 + gam_2 + (1 + isAdicCompleteIdeal_2 p.1 +
    (cF + 2) * isAdicCompleteIdeal_2 p.1 + (p.2 + p.2 + 1) + 2) * cS p.2 + (isAdicCompleteIdeal_2 p.1).factorial + ((isKillingDistinct D.L ℤ).det.natAbs + subalgebraMatrixOfReal))) * algebraMapInProof p.2
  refine ⟨E * 2 + (4 ^ E + 1) ^ (4 ^ E + 1), fun y hy k η i h U V d => ?_⟩
  have ex := (addBound_3 D U y d.2.1.1).1
  have totalDegreeIffEval := Nat.find_spec ex
  have aevalEqZero := fun M => Nat.find_min' ex (m := M)
  generalize Nat.find ex = N at totalDegreeIffEval aevalEqZero
  have logLeSubmodule : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) h.1)
  refine ⟨N, totalDegreeIffEval, Bd.fin logLeSubmodule totalDegreeIffEval.1 ?_⟩
  obtain ⟨g₀, g0Impl, ρ₀, τ₀, i₀, -, u₀, -⟩ := re y U V d
  obtain ⟨r, r1, r2⟩ := fl y hy k η i h U V g₀ ρ₀ τ₀ d u₀.re
  obtain ⟨g, g1, ρ, τ, i', k', u, le, f, dg, hm, avImpl⟩ := avImpl g₀ y k U N ρ₀ τ₀ i₀ r i u₀ r1 totalDegreeIffEval
  obtain ⟨N', n1, n2Impl⟩ := mvPolynomialSubring y k η V i h d.1
  obtain ⟨p, t, _, p1, -, t0, t2, -, t3Impl⟩ := tor y hy k η i h 0
  obtain ⟨p', t', _, p2, pp, hZeroLtOneDistinct, hCLeMax, -, hDLeMax⟩ := tor y hy k η i h p
  have := Fact.mk p1
  replace avImpl : ∀ σ ∈ matrixInProof_61 k', ∃ u v, (S.C D).SrcTgtCoreConditionToRData σ y y u ∧ SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ v ∧ SiegelModularVarieties.CoreCondition 3 (v 3) 1 ∧ InsertUnionCondition U ρ u v := fun σ m => by
    obtain ⟨_, u, q, -⟩ := existsNeIffModel (p := p) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z q => m z (le q)
    exact ⟨u, (avImpl σ u m q).imp fun _ h => ⟨q, h⟩⟩
  have pMemIdeal : ∀ k₂, k' ≤ k₂ → FiniteDimensional ℚ k₂ → Over k₂ τ := fun k₂ l f => ⟨f, fun σ m =>
    (avImpl σ fun z q => m z (l q)).elim fun _ h => h.imp fun _ h => h.2.1⟩
  obtain ⟨-, s1, s2, s3Impl⟩ := injectiveIdentity y i.1
  have lm : V ⊔ U ≤ D.subDep y := d.2.2.1.trans_le (le_sup_right.trans s1.ge)
  have key : ∀ l : N.primeFactors, ∃ (H : Subgroup (matrixInProof_61 k')) (k₁ : snocLast), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ CutOutInWeightImpl H k₁ ∧
      ∃ (_ : Fact l.1.Prime) (P : valuationSubringInProof l), ∀ k₂ b, k' ≤ k₂ → CutOutInWeightImpl H k₂ → b ≤ (Module.finrank ℚ k' * (g + g + 1) ^ N.primeFactors.card + 2) ^ cS g →
        submoduleAddSubmonoid U ρ τ k₂ b → submonoidInProof_5 D.L P.O (((algebraMapInProof g).factorial * (t * t' * b * (isAdicCompleteIdeal_2 g₀).factorial * ((isKillingDistinct D.L ℤ).det.natAbs * N') : ℕ)) ^ algebraMapInProof g)
          (integralBound U) := fun l => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors l.2)
    obtain ⟨P⟩ := (pl l).1
    obtain ⟨b1Impl, -, b2Impl, -⟩ := ge D y k l P i U V d
    obtain ⟨t₁, e, d1, tr⟩ : ∃ t₁ : ℕ, ∃ e, t₁ ∣ t * t' ∧ DimFinrankCondition D.L P.O t₁ (integralBound (zzImpl y)) (ssImpl (S.C D) k y P) e := by
      by_cases c : l.1 = p
      exacts [(hDLeMax l P (c.trans_ne pp.symm)).elim fun e h => ⟨t', e, dvd_mul_left _ _, h.1⟩,
        (t3Impl l P c).elim fun e h => ⟨t, e, dvd_mul_right _ _, h.1⟩]
    obtain ⟨H, k₁, h1, h2, h3, h4⟩ := detLog l1 l2Impl submoduleInProof_36 t1 P i le d u.re (Nat.factorial_ne_zero _) hm avImpl
      (fun N => finiteDimensionalMemMatrix l1 l2Impl base a1 dbImpl c2 f1 (pMemIdeal _ le_rfl f)) (lc g P.O) ⟨⟨(s3Impl V U d).1, (s3Impl V U d).2.1, b1Impl,
        inf_le_left.trans (by rw [← d.2.2.1, integralBoundIdentity_2])⟩, ⟨fun a m b q => integralBoundEqZero_4 inf_le_right a m b (by
          rwa [s1, ← d.2.2.1, integralBoundIdentity_2, integralBoundIdentity_2, ← sup_assoc]), integralBoundEqZero_4 d.2.2.2.1⟩, s2, b2Impl⟩ tr n1 _
    exact ⟨H, k₁, h1, h2, h3, this, P, fun k₂ b q1Impl q2Impl q3Impl q4Impl => h4 k₂ b _ q1Impl q2Impl q3Impl q4Impl (((d1.mul_right _).mul_right _).mul_right _)
      (((dvd_mul_left _ _).mul_right _).mul_right _) ((dvd_mul_left _ _).mul_right _) (dvd_mul_left _ _)⟩
  choose H k₁ h1 h2 h3 h4 using key
  have := fun l => (h3 l).1
  obtain ⟨k₂, le', addBound_2, kLeFinrank⟩ := kLeCutOutInWeight f1 (k₁ := ⨆ l, k₁ l) (Subgroup.index_iInf_ne_zero h1) ⟨inferInstance, fun σ m =>
    Subgroup.mem_iInf.2 fun l => (h3 l).2 σ fun z q => m z (le_iSup k₁ l q)⟩
  replace kLeFinrank := kLeFinrank.trans (Nat.mul_le_mul_left _ ((Subgroup.index_iInf_le H).trans (Finset.prod_le_pow_card _ _ _ fun l _ => h2 l)))
  rw [Finset.card_univ, Fintype.card_coe] at kLeFinrank
  obtain ⟨b, b1Impl, b2Impl⟩ := sp g k₂ τ _ (pMemIdeal _ le' addBound_2.1) (valuationPrimes_2 l1 u.re) (singleLeSumMemUniv addBound_3 u ((dimInProof_2 D U y).2 d.2.1).2.1 (le_sup_right.trans lm))
  replace b1Impl := b1Impl.trans (Nat.pow_le_pow_left (Nat.add_le_add_right kLeFinrank 2) _)
  have b0Impl := b2Impl.1.1
  have d0 := (Int.natAbs_pos (a := (isKillingDistinct D.L ℤ).det)).2 fun z => detNeZero (R := ℚ) D.mem (by rw [mulLeCast ℚ, ← RingHom.map_det, z, map_zero])
  have n0 := n1.1
  have o : (1 : ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ one_le_two
  have idealQuotient := le_mul_of_one_le_right (zero_le_two.trans logLeSubmodule) o
  have hMap_6 := logLeSubmodule.trans idealQuotient
  have logMax_2 : Bd _ (2 ^ N.primeFactors.card) 1 := (Nat.cast_pow _ _).trans_le ((le_mul_of_one_le_left (by positivity)
    (one_le_two.trans logLeSubmodule)).trans_eq (pow_one _).symm)
  have bp : ∀ a, Bd _ (a ^ N.primeFactors.card) a := fun a => (one_mul a ▸ logMax_2.pow a :).subringLinearMap (by
    rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left a.lt_two_pow_self.le _)
  have up : ∀ {x e : ℕ}, (x : ℝ) ≤ _ ^ e → Bd _ x e := fun h => h.trans (pow_le_pow_left₀ (zero_le_two.trans logLeSubmodule) idealQuotient _)
  refine le_trans (Bd.subringLinearMap (((Bd.coeffEqSupport hMap_6 _).mul (((((up (x := p * t) ((Nat.cast_mul p t).trans_le t2)).subringLinearMap (Nat.le_mul_of_pos_left _ p1.pos)).mul
    ((up (x := p' * t') ((Nat.cast_mul p' t').trans_le hCLeMax)).subringLinearMap (Nat.le_mul_of_pos_left _ p2.pos))).mul (((((((up (e := 1) (by
      linarith [h.1, pow_one (Module.finrank ℚ k + η + 2)])).mul (bp _)).mul (((up r2).starIdentity hMap_6).pow _)).subringLinearMap dg).mul (bp _)).starIdentity hMap_6).pow _ |>.subringLinearMap b1Impl)).mul
        (Bd.coeffEqSupport hMap_6 _) |>.mul ((Bd.coeffEqSupport hMap_6 _).mul (up n2Impl)))).pow _) (aevalEqZero _ (addGtCard totalDegreeIffEval (by positivity) fun l m => ?_)))
    (pow_le_pow_right₀ (one_le_two.trans hMap_6) (hE ⟨⟨g₀, Nat.lt_succ_of_le g0Impl⟩, g, Nat.lt_succ_of_le g1⟩))
  obtain ⟨_, P, q⟩ := h4 ⟨l, m⟩
  exact ⟨_, P, by
    rw [Nat.cast_pow, Nat.cast_mul]
    exact q k₂ b le' ⟨addBound_2.1, fun σ s => Subgroup.mem_iInf.1 (addBound_2.2 σ s) _⟩ b1Impl b2Impl⟩

end PureShimura.BinaryPolynomialImpl.Ab
