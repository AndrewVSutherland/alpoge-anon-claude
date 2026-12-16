import P.PureShimuraVarieties.SymplecticEmbeddings.CutOutInWeight

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.Ab
open Matrix PureShimura.L PureShimura.SymplecticEmbeddings PadicInt PureShimura.PadicPlaces.M
open SiegelModularVarieties (matrixSymplecticGroup toR derivationInProof ofRealIdentity idealMvPowerSeries_2)
open E (snocLast)
open PadicPlaces (valuationSubringArithmeticAction intermediateFieldMatrix evalEqFderivGt)
open AdelicGaloisAction.arithmeticActionSubring (rangeInclusion rangeInclusionIdentity_2 rangeInclusionCast)
variable {n g l : ℕ} [hl : Fact l.Prime] {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {y : MatrixMvPolynomialCondition D.n ℝ} {U V : CoeffConstantZeroCondition D.n} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {τ : SiegelModularVarieties.Pt g}
  {σ σ' : valuationSubringArithmeticAction} {a : FlipCondition D.n ℤ_[l]} {b b' : matrixSymplecticGroup g ℤ_[l]} {k k' : snocLast} (P : valuationSubringInProof l)

def coeffIffRange (j : ℕ) : matrixSymplecticGroup g ℤ_[l] →+* matrixSymplecticGroup g (ZMod (l ^ j)) := (toZModPow j).mapMatrix
lemma bIdentity_26 (h : ∀ j, coeffIffRange j b = coeffIffRange j b') : b = b' := Matrix.ext fun k k' => ext_of_toZModPow.1 fun j => congrFun (congrFun (h j) k) k'
lemma subEqPow_3 {j : ℕ} (h : coeffIffRange j b = coeffIffRange j b') : ∃ c, b - b' = (l : ℤ_[l]) ^ j • c := by
  choose c e using fun i i' => Ideal.mem_span_singleton.1 ((ker_toZModPow j).le
    ((map_sub _ _ _).trans (sub_eq_zero.2 (congrFun (congrFun h i) i')) : toZModPow j (b i i' - b' i i') = 0))
  exact ⟨of c, Matrix.ext e⟩
def MatrixCondition_3 (σ : valuationSubringArithmeticAction) (τ : SiegelModularVarieties.Pt g) (b : matrixSymplecticGroup g ℤ_[l]) : Prop :=
  ∃ v, SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ v ∧ SiegelModularVarieties.CoreCondition 3 (v 3) 1 ∧ ∀ j, coeffIffRange j b = SiegelModularVarieties.MumfordTateBounds.fractionRingAlgebraMap _ (v (l ^ j))
lemma evalEqZero_16 {v} (m : SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ v) : ∃ b : matrixSymplecticGroup g ℤ_[l], ∀ j, coeffIffRange j b = SiegelModularVarieties.MumfordTateBounds.fractionRingAlgebraMap _ (v (l ^ j)) := by
  have h : ∀ k k' i, (l : ℤ) ^ i ∣ v (l ^ (i + 1)) k k' - v (l ^ i) k k' := fun k k' i => dvd_sub_comm.1 (by
    exact_mod_cast m.zModIdentity _ _ inlGtInr (pow_dvd_pow l i.le_succ) k k')
  exact ⟨fun k k' => ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub _ l (h k k')), fun j => Matrix.ext fun k k' =>
    toZModPow_ofIntSeq_of_pow_dvd_sub _ l (h k k') j⟩
section
variable (l1 : SiegelModularVarieties.coefficientNormImpl) (l2Impl : SiegelModularVarieties.TendstoFilterCondition)
include l1 l2Impl
lemma subIffIdentity (h : MatrixCondition_3 σ τ b) {v} (m : SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ v) (c : SiegelModularVarieties.CoreCondition 3 (v 3) 1) (j : ℕ) : coeffIffRange j b = SiegelModularVarieties.MumfordTateBounds.fractionRingAlgebraMap _ (v (l ^ j)) :=
  h.elim fun _ h => (h.2.2 j).trans (oneMemInjectiveEq l1 l2Impl m h.1 c h.2.1 inlGtInr)
lemma hom (i : C.subalgebraInProof k y) (le : k ≤ k') (h : ∀ σ ∈ matrixInProof_61 k', ∃ v, SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ v ∧ SiegelModularVarieties.CoreCondition 3 (v 3) 1) :
    ∃ (a : matrixInProof_61 k' →* FlipCondition D.n ℤ_[l]) (b : matrixInProof_61 k' →* matrixSymplecticGroup g ℤ_[l]), ∀ σ, intermediateFieldMatrix C σ.1 y y (a σ) ∧ MatrixCondition_3 σ.1 τ (b σ) := by
  choose a ha using fun σ : matrixInProof_61 k' => existsNeIffModel (p := l) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z m => σ.2 z (le m)
  choose v v1 v2 using fun σ : matrixInProof_61 k' => h σ σ.2
  choose b hb using fun σ => evalEqZero_16 (l := l) (v1 σ)
  have o := (SiegelModularVarieties.ThetaGaloisAction.srcTgt l1 l2Impl g).2 1 τ (v1 1).src (.inl (SiegelModularVarieties.MumfordTateBounds.coreConditionIff.2 rfl))
  rw [(l2Impl g).1, show derivationInProof (1 : SiegelModularVarieties.submoduleAddSubmonoid g).1 = 1 from Matrix.map_one _ rfl rfl, ((l2Impl g).2.2.1 τ).1] at o
  exact ⟨⟨⟨a, aEqB_52 (ha 1) (by simpa [AutomorphicForms.P.arithmeticActionEqEval] using mk_one (C := C) (p := l) i.1 (one_mem _))⟩, fun σ σ' =>
    aEqB_52 (ha _) (mulEqAdd_5 (ha σ') (ha σ))⟩, ⟨⟨b, bIdentity_26 fun j => (subIffIdentity l1 l2Impl ⟨_, v1 1, v2 1, hb 1⟩ o (SiegelModularVarieties.MumfordTateBounds.coreConditionIff.2 rfl) j).trans
      ((map_one _).trans (map_one _).symm)⟩, fun σ σ' => bIdentity_26 fun j => (subIffIdentity l1 l2Impl ⟨_, v1 _, v2 _, hb _⟩
        ((SiegelModularVarieties.ThetaGaloisAction.srcTgt l1 l2Impl g).1 _ _ _ _ _ _ _ (v1 σ') (v1 σ)) (SiegelModularVarieties.MumfordTateBounds.coreConditionIff.2 (by
          rw [map_mul, SiegelModularVarieties.MumfordTateBounds.coreConditionIff.1 (v2 σ), SiegelModularVarieties.MumfordTateBounds.coreConditionIff.1 (v2 σ'), ← map_mul, mul_one])) j).trans (by
            simp only [map_mul, hb])⟩, fun σ => ⟨ha σ, _, v1 σ, v2 σ, hb σ⟩⟩
end
def padicAlgCl_2 : ℤ_[l] →+* ℂ := P.j.comp Coe.ringHom
lemma intPowMemMem (a : ℤ_[l]) : padicAlgCl_2 P a ∈ P.O := (P.int a).2 a.2
lemma rNeDistBound (z : ℂ) : ∃ j, (l : ℂ) ^ j * z ∈ P.O := by
  have m : ∀ j, (l : ℂ) ^ j ∈ P.O := fun j => pow_mem (natCast_mem _ l) j
  let V := P.O.ofLE ⟨⟨⟨⟨{z | ∃ j, (l : ℂ) ^ j * z ∈ P.O}, fun ⟨i, p⟩ ⟨j, q⟩ => ⟨i + j, by
    rw [pow_add, mul_mul_mul_comm]; exact mul_mem p q⟩⟩, 0, by simp⟩, fun ⟨i, p⟩ ⟨j, q⟩ => ⟨i + j, by
      convert add_mem (mul_mem (m j) p) (mul_mem (m i) q) using 1; ring⟩, 0, by simp⟩, fun ⟨i, p⟩ => ⟨i, by
        rw [mul_neg]; exact neg_mem p⟩⟩ fun z h => ⟨0, by rwa [pow_zero, one_mul]⟩
  have f : ∀ x : P.j.fieldRange, x.1 ∈ V := by
    rintro ⟨_, x, rfl⟩
    obtain ⟨j, h⟩ := pow_unbounded_of_one_lt ‖x‖ (Nat.one_lt_cast.2 hl.out.one_lt)
    refine ⟨j, ?_⟩
    rw [← map_natCast P.j, ← map_pow, ← map_mul, P.int, norm_mul, norm_pow, Padic.norm_p, inv_pow]
    exact inv_mul_le_one_of_le₀ h.le (by positivity)
  exact (IsIntegrallyClosed.isIntegral_iff.1 ((P.alg z).isIntegral.map_of_comp_eq (T := V) (P.j.fieldRange.subtype.codRestrict V f)
    (RingHom.id ℂ) rfl)).elim fun b e => (show b.1 = z from e) ▸ b.2
omit hl in
lemma subIffZMod_2 {N : ℕ} {x z : MatrixMvPolynomialCondition n ℤ} : (∀ i, (N : ℤ) ∣ (x - z) i) ↔ isIntegrallyClosedMvPolynomial (ZMod N) x = isIntegrallyClosedMvPolynomial (ZMod N) z := AdelicGaloisAction.CastAddHomCompLeftTheory.subIffEvalIff
omit hl in
lemma castRingHomIdentity_35 (R : Type) [CommRing R] (A : FlipCondition n ℤ) (x : MatrixMvPolynomialCondition n ℤ) : isIntegrallyClosedMvPolynomial R (A *ᵥ x) = A.map (Int.castRingHom R) *ᵥ isIntegrallyClosedMvPolynomial R x := mapMatrixIdentity _ A x
lemma polynomialIdentity {j : ℕ} {w : FlipCondition D.n ℤ} (h : fractionRingAlgebraMap j a = algebraMapEqSingle _ w) (x : MatrixMvPolynomialCondition D.n ℤ) : toZModPow j ∘ (a *ᵥ isIntegrallyClosedMvPolynomial ℤ_[l] x) = isIntegrallyClosedMvPolynomial _ (w *ᵥ x) := by
  rw [mapMatrixIdentity, mapIntCastComapIdentityEq, castRingHomIdentity_35]
  exact congrArg (· *ᵥ _) h
lemma lamEqResidue {x z : MatrixMvPolynomialCondition n ℤ_[l]} (h : ∀ j, toZModPow j ∘ x = toZModPow j ∘ z) : x = z :=
  funext fun i => ext_of_toZModPow.1 fun j => congrFun (h j) i
lemma submoduleSubgroupZModEq (a : FlipCondition n ℤ_[l]) (x : MatrixMvPolynomialCondition n ℤ) : a.map (padicAlgCl_2 P) *ᵥ isIntegrallyClosedMvPolynomial ℂ x = padicAlgCl_2 P ∘ (a *ᵥ isIntegrallyClosedMvPolynomial _ x) := by rw [mapMatrixIdentity, mapIntCastComapIdentityEq]; rfl
lemma mvPolynomialIffMatrix (submoduleInProof_36 : AdelicGaloisAction.ValuationPrimesExpSymCondition) (t : D.valuationPrimes U y) (m : intermediateFieldMatrix C σ y y a) : integralBound U ≤ (integralBound U).comap (a.map (padicAlgCl_2 P)).mulVecLin := by
  obtain ⟨w, m, r⟩ := mk_iff.1 m
  obtain ⟨Q, q1Impl, q2Impl⟩ := inrBound U
  refine wMembership_6.2 fun x hx => ?_
  have e : residueIdentity Q *ᵥ a *ᵥ isIntegrallyClosedMvPolynomial ℤ_[l] x = a *ᵥ isIntegrallyClosedMvPolynomial ℤ_[l] x := lamEqResidue fun j => by
    obtain ⟨z, z1Impl, z2Impl⟩ := submoduleInProof_36 D C σ y w U m t _ (inlGtInr (p := l) (j := j)) x hx
    rw [mapMatrixIdentity, polynomialIdentity (r j), subIffZMod_2.1 z2Impl, ← fractionRingAlgebraMap, residueIdentity_2]
    exact (castRingHomIdentity_35 _ Q z).symm.trans (congrArg _ (q2Impl z z1Impl))
  change a.map (padicAlgCl_2 P) *ᵥ isIntegrallyClosedMvPolynomial ℂ x ∈ integralBound U
  rw [submoduleSubgroupZModEq, ← e, mapMatrixIdentity, pi_eq_sum_univ' (padicAlgCl_2 P ∘ _), mulVec_sum]
  refine sum_mem fun i _ => ?_
  rw [mulVec_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [← singleIdentity_6 (Int.castRingHom ℂ), show (padicAlgCl_2 P).mapMatrix (residueIdentity Q) = (Int.castRingHom ℂ).mapMatrix Q from
    Matrix.ext fun _ _ => map_intCast (padicAlgCl_2 P) _, ← mapMatrixIdentity]
  exact wMembership_6.1 le_rfl _ (q1Impl _)
lemma integralBoundBound_4 (t1 : CoreConditionSpanInsertCondition) (m : intermediateFieldMatrix C σ y y a) : integralBound (zzImpl y) ≤ (integralBound (zzImpl y)).comap (a.map (padicAlgCl_2 P)).mulVecLin := by
  obtain ⟨w, m', r⟩ := mk_iff.1 m
  refine wMembership_6.2 fun x hx => ?_
  change a.map (padicAlgCl_2 P) *ᵥ isIntegrallyClosedMvPolynomial ℂ x ∈ integralBound (zzImpl y)
  rw [submoduleSubgroupZModEq, show a *ᵥ isIntegrallyClosedMvPolynomial ℤ_[l] x = isIntegrallyClosedMvPolynomial ℤ_[l] x from lamEqResidue fun j => by
    rw [polynomialIdentity (r j), mapIntCastComapIdentityEq]
    exact subIffZMod_2.1 fun i => t1 D C σ y w m' x (submoduleIff_4.1 (submoduleMembership hx.2) y (subDep_2 (adjoinRootMembership m).1).2.2) _ i inlGtInr, mapIntCastComapIdentityEq]
  exact wMembership_6.1 le_rfl _ hx
lemma normIff_11 {j : ℕ} {a b : FlipCondition n ℤ_[l]} : (∀ i i', ‖evalEqFderivGt a i i' - evalEqFderivGt b i i'‖ ≤ ((l : ℝ) ^ j)⁻¹) ↔ fractionRingAlgebraMap j a = fractionRingAlgebraMap j b := by
  rw [normIff_7, _root_.zpow_neg, zpow_natCast]; rfl
lemma canonicalHeightsBound_3 (s : σ ∈ matrixInProof_61 k) (m : intermediateFieldMatrix C σ y y a) : canonicalHeights_2 C k y P ≤ (canonicalHeights_2 C k y P).comap (a.map (padicAlgCl_2 P)).mulVecLin := Submodule.span_le.2 (by
  rintro _ ⟨u, G, x, ⟨σ', s', m'⟩, t, ⟨g1, g2⟩, rfl⟩
  obtain ⟨G, rfl⟩ : ∃ G₀, G = evalEqFderivGt G₀ := ⟨fun i i' => ⟨G i i', sub_add_cancel (G i i') (u (l ^ 0) i i') ▸
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simpa using t 0 i i') (Padic.norm_int_le_one _))⟩, rfl⟩
  obtain ⟨a', m₁, e⟩ := invEqOfMulEqOneRightEq m
  replace e := mul_eq_one_comm.1 e
  obtain ⟨w, m₂, r⟩ := mk_iff.1 (mulEqAdd_5 (mulEqAdd_5 m₁ (mk_iff.2 ⟨u, m', fun j => ((normIff_11 (b := residueIdentity _)).1 (t j)).trans (residueIdentity_2 _)⟩)) m)
  have q : ∀ a b : FlipCondition D.n ℤ_[l], evalEqFderivGt (a * b) = evalEqFderivGt a * evalEqFderivGt b := fun a b => Matrix.map_mul (f := Coe.ringHom)
  have q1Impl : evalEqFderivGt (1 : FlipCondition D.n ℤ_[l]) = 1 := Matrix.map_one _ rfl rfl
  have e' : evalEqFderivGt a * evalEqFderivGt a' = 1 := by rw [← q, e, q1Impl]
  refine Submodule.subset_span ⟨w, _, evalEqFderivGt a *ᵥ x, ⟨_, mul_mem s (mul_mem (show σ' ∈ matrixInProof_61 k from s') (inv_mem s)), m₂⟩,
    fun j => (normIff_11 (b := residueIdentity _)).2 ((r j).trans (residueIdentity_2 _).symm), ⟨?_, ?_⟩, (mapMatrixIdentity P.j (evalEqFderivGt a) x).symm⟩
  · rw [← q1Impl] at g1 ⊢
    exact normIff_11.2 (by rw [map_mul, map_mul, normIff_11.1 g1, map_one, one_mul, ← map_mul, e, map_one])
  rw [show ad D.L ℚ_[l] (evalEqFderivGt a *ᵥ x) = evalEqFderivGt a * ad D.L ℚ_[l] x * evalEqFderivGt a' from (mapMatrixInProof Coe.ringHom (lieInProof_17 m).2).singleIdentity_3 e' x]
  convert (g2.mul_left (evalEqFderivGt a)).mul_right (evalEqFderivGt a') using 2 with i
  rw [mul_smul_comm, smul_mul_assoc, show evalEqFderivGt (a * (G * a')) - 1 = evalEqFderivGt a * (evalEqFderivGt G - 1) * evalEqFderivGt a' by
    rw [q, q, mul_sub, sub_mul, mul_one, e', mul_assoc]]
  exact congrArg _ (Units.conj_pow ⟨_, _, e', mul_eq_one_comm.1 e'⟩ _ _))
omit hl in
lemma integralBoundIdentity_2 : integralBound (U ⊔ V) = integralBound U ⊔ integralBound V := le_antisymm (integralBoundLeLinearMap fun x m => by
  obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 m
  rw [addIdentity_26, continuousComapIdentity, map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨u, p, rfl⟩) (Submodule.subset_span ⟨v, q, rfl⟩))
  (sup_le (Submodule.span_mono (Set.image_mono fun _ => Submodule.mem_sup_left))
    (Submodule.span_mono (Set.image_mono fun _ => Submodule.mem_sup_right)))
lemma comapBound (submoduleInProof_36 : AdelicGaloisAction.ValuationPrimesExpSymCondition) (t1 : CoreConditionSpanInsertCondition) (d : ProjectiveVarietiesCondition_5 y U V) (s : σ ∈ matrixInProof_61 k) (m : intermediateFieldMatrix C σ y y a) :
    ssImpl C k y P ⊔ integralBound V ≤ (ssImpl C k y P ⊔ integralBound V).comap (a.map (padicAlgCl_2 P)).mulVecLin := by
  have injectiveIdentity : ∀ {A B : subringInProof_5 D.n ℂ}, A ≤ A.comap (a.map (padicAlgCl_2 P)).mulVecLin → B ≤ B.comap (a.map (padicAlgCl_2 P)).mulVecLin →
      A ⊔ B ≤ (A ⊔ B).comap (a.map (padicAlgCl_2 P)).mulVecLin := fun p q =>
    sup_le (p.trans (Submodule.comap_mono le_sup_left)) (q.trans (Submodule.comap_mono le_sup_right))
  refine injectiveIdentity ?_ (mvPolynomialIffMatrix P submoduleInProof_36 d.1.1 m)
  rw [ssImpl, ← d.2.2.1, integralBoundIdentity_2]
  exact inf_le_inf (injectiveIdentity (mvPolynomialIffMatrix P submoduleInProof_36 d.1.1 m) (mvPolynomialIffMatrix P submoduleInProof_36 d.2.1 m)) (injectiveIdentity (canonicalHeightsBound_3 P s m) (integralBoundBound_4 P t1 m))
omit hl in
lemma weierstrassPIdentity {m : ℕ} (h : ∀ a, zeroLocusGt a ∈ U → ∃ A, derivationInProof A = (m : ℚ) • ρ (zeroLocusGt a)) : ∃ B : Fin D.n → matrixSymplecticGroup g ℤ,
    (∀ a, zeroLocusGt a ∈ U → derivationInProof (rangeInclusion ℤ B a) = (m : ℚ) • ρ (zeroLocusGt a)) ∧ ∀ x ∈ integralBound U, rangeInclusion ℂ B x = (m : ℂ) • matrixInProof_30 ρ ℂ x := by
  obtain ⟨Q, q1Impl, q2Impl⟩ := inrBound U
  choose B hB using fun i => h _ (q1Impl (Pi.single i 1))
  have e : ∀ a, zeroLocusGt a ∈ U → derivationInProof (rangeInclusion ℤ B a) = (m : ℚ) • ρ (zeroLocusGt a) := fun a p => by
    rw [AdelicGaloisAction.arithmeticActionSubring.derivationEqRangeInclusion, ← congrArg (fun a => ρ (zeroLocusGt a)) (q2Impl a p), AdelicGaloisAction.castInProof]
    exact LinearMap.congr_fun (g := (m : ℚ) • ρ ∘ₗ (AdelicGaloisAction.isAlgebraicIff Q).mulVecLin) ((Pi.basisFun ℚ _).ext fun i => by
      rw [Pi.basisFun_apply, AdelicGaloisAction.arithmeticActionSubring.rangeInclusionEqDerivation, hB, AdelicGaloisAction.castInProof, show zeroLocusGt (Pi.single i 1) = _ from singleIdentity_6 (Int.castRingHom ℚ) i]; rfl) _
  refine ⟨B, e, (wMembership_6 (W := LinearMap.eqLocus (rangeInclusion ℂ B) ((m : ℂ) • matrixInProof_30 ρ ℂ))).2 fun a p => ?_⟩
  change rangeInclusion ℂ B _ = (m : ℂ) • matrixInProof_30 ρ ℂ _
  rw [isIntegrallyClosedMvPolynomial, ← rangeInclusionIdentity_2, ← isIntegrallyClosedMvPolynomial, ← comapIdentityIdentity_17, comapIdentityEqCastHom, matrixEqCast]
  ext i j
  simpa [derivationInProof] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun (e a p) i) j)
lemma mulEqSubringIdentity_2 (submoduleInProof_36 : AdelicGaloisAction.ValuationPrimesExpSymCondition) (t : D.valuationPrimes U y) {m : ℕ} (m0 : m ≠ 0) (h : ∀ a, zeroLocusGt a ∈ U → ∃ A, derivationInProof A = (m : ℚ) • ρ (zeroLocusGt a))
    (measureInProof_2 : intermediateFieldMatrix C σ y y a) {u v} (mu : C.SrcTgtCoreConditionToRData σ y y u) (hb : ∀ j, coeffIffRange j b = SiegelModularVarieties.MumfordTateBounds.fractionRingAlgebraMap _ (v (l ^ j))) (elimMono : InsertUnionCondition U ρ u v) :
    ∀ x ∈ integralBound U, b.map (padicAlgCl_2 P) * matrixInProof_30 ρ ℂ x = matrixInProof_30 ρ ℂ (a.map (padicAlgCl_2 P) *ᵥ x) * b.map (padicAlgCl_2 P) := fun x hx => by
  obtain ⟨B, b1Impl, b2Impl⟩ := weierstrassPIdentity h
  obtain ⟨d, d0, elimMono⟩ := elimMono
  refine smul_right_injective _ ((Nat.cast_ne_zero (R := ℂ)).2 m0) (show (m : ℂ) • _ = (m : ℂ) • _ from ?_)
  rw [← mul_smul_comm, ← b2Impl x hx, ← smul_mul_assoc, ← b2Impl (a.map (padicAlgCl_2 P) *ᵥ x) (mvPolynomialIffMatrix P submoduleInProof_36 t measureInProof_2 hx)]
  refine (wMembership_6 (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (b.map (padicAlgCl_2 P)) ∘ₗ rangeInclusion ℂ B) (LinearMap.mulRight ℂ (b.map (padicAlgCl_2 P)) ∘ₗ
    rangeInclusion ℂ B ∘ₗ (a.map (padicAlgCl_2 P)).mulVecLin))).2 (fun x hx => ?_) hx
  have e : d • (b * rangeInclusion _ B (isIntegrallyClosedMvPolynomial _ x)) = d • (rangeInclusion _ B (a *ᵥ isIntegrallyClosedMvPolynomial _ x) * b) := (bIdentity_26 fun j => by
    have inlInr_2 := Nat.mul_pos d0 (inlGtInr (p := l) (j := j))
    obtain ⟨z, z1Impl, z2Impl⟩ := submoduleInProof_36 D C σ y u U mu t _ inlInr_2 x hx
    have c : ∀ x, zeroLocusGt x ∈ U → zeroLocusGt (m • x) ∈ U ∧ derivationInProof (d • rangeInclusion ℤ B x) = (d : ℚ) • ρ (zeroLocusGt (m • x)) := fun x p => by
      rw [show zeroLocusGt (m • x) = (m : ℚ) • zeroLocusGt x from funext fun i => by simp [zeroLocusGt], map_smul, ← b1Impl x p]
      exact ⟨U.smul_mem _ p, SiegelModularVarieties.ThetaGaloisAction.mapApplyMatrixEq d _⟩
    have := SiegelModularVarieties.MumfordTateBounds.coreConditionIff.1 (elimMono _ inlGtInr _ _ _ _ (c x hx).1 (c z z1Impl).1 (fun i => by
      rw [mulVec_smul, ← smul_sub]; exact (z2Impl i).mul_left m) (c x hx).2 (c z z1Impl).2)
    have r : ∀ x, coeffIffRange j (rangeInclusion _ B x) = rangeInclusion _ B (toZModPow (p := l) j ∘ x) := fun x => rangeInclusionIdentity_2 _ x
    have r' : ∀ x, SiegelModularVarieties.MumfordTateBounds.fractionRingAlgebraMap (l ^ j) (rangeInclusion _ B x) = rangeInclusion _ B (isIntegrallyClosedMvPolynomial _ x) := fun x => rangeInclusionIdentity_2 _ x
    simp only [map_mul, map_nsmul, mul_smul_comm, smul_mul_assoc, r, r', hb, mapIntCastComapIdentityEq] at this ⊢
    rwa [polynomialIdentity (expSym_10 measureInProof_2 mu inlInr_2 (dvd_mul_left _ _) AdelicGaloisAction.expSym_3), subIffZMod_2.1 fun i => (Int.natCast_dvd_natCast.2 (dvd_mul_left _ d)).trans (z2Impl i)])
  replace e : b * rangeInclusion _ B (isIntegrallyClosedMvPolynomial _ x) = rangeInclusion _ B (a *ᵥ isIntegrallyClosedMvPolynomial _ x) * b :=
    Matrix.ext fun p q => smul_right_injective ℤ_[l] d0.ne' (congrFun (congrFun e p) q)
  change b.map (padicAlgCl_2 P) * rangeInclusion ℂ B (isIntegrallyClosedMvPolynomial ℂ x) = rangeInclusion ℂ B (a.map (padicAlgCl_2 P) *ᵥ isIntegrallyClosedMvPolynomial ℂ x) * b.map (padicAlgCl_2 P)
  rw [submoduleSubgroupZModEq, ← mapIntCastComapIdentityEq (padicAlgCl_2 P), ← rangeInclusionIdentity_2, ← rangeInclusionIdentity_2, ← Matrix.map_mul, ← Matrix.map_mul, e]
lemma proveClosedDistanceConstraints {M : Submodule ℤ_[l] (matrixSymplecticGroup g ℤ_[l])} (h : ∀ j, ∃ B ∈ M, coeffIffRange j b = coeffIffRange j B) : b ∈ M :=
  (Submodule.Quotient.mk_eq_zero M).1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := matrixSymplecticGroup g ℤ_[l] ⧸ M) (Ideal.span {(l : ℤ_[l])})
    (Ideal.span_singleton_ne_top p_nonunit)).le ((Submodule.mem_iInf _).2 fun j => by
      obtain ⟨B, m, e⟩ := h j
      obtain ⟨c, e⟩ := subEqPow_3 e
      rw [eq_add_of_sub_eq e, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero M).2 m, add_zero, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) j) trivial))
variable (U ρ τ k) in
def submoduleAddSubmonoid (t : ℕ) : Prop := SiegelModularVarieties.MatrixSubmoduleCondition (ρ '' U) t ∧ ∀ A, derivationInProof A ∈ ρ '' U → ∀ N, 0 < N → ∃ B ∈ AddSubgroup.closure
  {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ v ∧ SiegelModularVarieties.CoreCondition 3 (v 3) 1 ∧ w = v N}, SiegelModularVarieties.CoreCondition N (t • A) B
lemma aevalEqSpan (l1 : SiegelModularVarieties.coefficientNormImpl) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) {t : ℕ} (h : submoduleAddSubmonoid U ρ τ k t) {W : Submodule P.O (matrixSymplecticGroup g ℂ)}
    (w : ∀ σ ∈ matrixInProof_61 k, ∀ v, SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ v → ∃ b, MatrixCondition_3 σ τ b ∧ b.map (padicAlgCl_2 P) ∈ W) :
    ∀ x ∈ integralBound U, DiagonalMvPolynomialCondition P.O (matrixInProof_30 ρ ℂ x) → (t : ℂ) • matrixInProof_30 ρ ℂ x ∈ W := fun x hx o => by
  let φ : matrixSymplecticGroup g ℚ →ₗ[ℚ] idealMvPowerSeries_2 g × idealMvPowerSeries_2 g → ℚ := ⟨⟨fun A p => A p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨Q, q1Impl, q2Impl⟩ := inrBound (U.map (φ ∘ₗ ρ))
  let M : Submodule ℤ_[l] (matrixSymplecticGroup g ℤ_[l]) := ⟨W.toAddSubmonoid.comap (padicAlgCl_2 P).mapMatrix, fun c b m => show (c • b).map (padicAlgCl_2 P) ∈ W from Set.mem_of_eq_of_mem
    (Matrix.map_smul' (padicAlgCl_2 P) c b (map_mul (padicAlgCl_2 P))) (W.smul_mem ⟨_, intPowMemMem P c⟩ m)⟩
  have r : ∀ j A, coeffIffRange j ((Int.castRingHom ℤ_[l]).mapMatrix A) = SiegelModularVarieties.MumfordTateBounds.fractionRingAlgebraMap (g := g) _ A := fun j A => Matrix.ext fun _ _ => map_intCast (toZModPow j) _
  have k : ∀ A, derivationInProof A ∈ ρ '' U → (t : ℂ) • A.map (Int.cast : ℤ → ℂ) ∈ W := fun A m => by
    have : (Int.castRingHom ℤ_[l]).mapMatrix (t • A) ∈ M := proveClosedDistanceConstraints fun j => by
      obtain ⟨B, m, e⟩ := h.2 A m _ (inlGtInr (p := l) (j := j))
      obtain ⟨b, p, q⟩ := (AddSubgroup.closure_le ((M.toAddSubgroup.map (coeffIffRange j).toAddMonoidHom).comap
        (SiegelModularVarieties.MumfordTateBounds.fractionRingAlgebraMap (l ^ j)).toAddMonoidHom)).2 (by
          rintro _ ⟨σ, v, s, m, c, rfl⟩
          exact (w σ s v m).imp fun b p => ⟨p.2, subIffIdentity l1 l2Impl p.1 m c j⟩) m
      exact ⟨b, p, (r j _).trans ((SiegelModularVarieties.MumfordTateBounds.coreConditionIff.1 e).trans q.symm)⟩
    exact Set.mem_of_eq_of_mem (y := (padicAlgCl_2 P).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (t • A))) (Matrix.ext fun i j =>
      ((map_intCast (padicAlgCl_2 P) (t * A i j)).trans ((Int.cast_mul _ _).trans (congrArg (· * _) (Int.cast_natCast t)))).symm) this
  have e : matrixInProof_30 ρ ℂ x = ∑ q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, matrixInProof_30 ρ ℂ x q.1 q.2 • (of fun i j => Q (i, j) q).map (Int.cast : ℤ → ℂ) := by
    clear o
    induction hx using Submodule.span_induction with
    | mem x m =>
      obtain ⟨x, m, rfl⟩ := m
      obtain ⟨d, A, d0, e⟩ := SiegelModularVarieties.ThetaGaloisAction.aevalIdentity_34 (ρ x)
      have e' : ∀ i j, (A i j : ℂ) = d * ρ x i j := fun i j => by
        simpa [derivationInProof] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun e i) j)
      ext i j
      have := congrArg (Int.cast : ℤ → ℂ) (congrFun (q2Impl (fun p => A p.1 p.2) ⟨(d : ℚ) • x, U.smul_mem _ m,
        congrArg φ ((map_smul _ _ _).trans e.symm)⟩) (i, j))
      simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, e', mul_left_comm _ (d : ℂ), ← Finset.mul_sum] at this
      simpa only [comapIdentityEqCastHom, matrixEqCast, Matrix.sum_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul, mul_comm] using
        (mul_left_cancel₀ (Nat.cast_ne_zero.2 d0.ne') this).symm
    | zero => simp
    | add x z _ _ p q => simpa only [map_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib] using congrArg₂ (· + ·) p q
    | smul c x _ p => simpa only [map_smul, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] using congrArg (c • ·) p
  rw [e, Finset.smul_sum]
  refine sum_mem fun q _ => ?_
  rw [smul_comm]
  obtain ⟨u, m, e⟩ := q1Impl (Pi.single q 1)
  exact W.smul_mem ⟨_, o q.1 q.2⟩ (k _ ⟨u, m, Matrix.ext fun i j => (congrFun e (i, j)).trans (by simp [derivationInProof])⟩)

end PureShimura.BinaryPolynomialImpl.Ab
