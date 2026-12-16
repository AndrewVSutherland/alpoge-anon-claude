import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ComapSubmodule
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
open IsLocalRing PowerSeries
variable {Λ : LtImpl l}

theorem TwoFamGenSymData.mulMemSubmodule_46 (γ : TwoFamGenSymData H R) {t u : FlipCondition n R} (ht : t ∈ T H ⊤) (hu : u ∈ mvPolynomialInProof_6 H Λ ⊤ 1) :
    t * u ∈ submoduleInProof_11 H R (addSubgroupLam (l := l) 1) ∧ ∃ b ∈ submoduleInProof_11 H R (addSubgroupLam (l := l) 1), t * u * b = 1 :=
  let ⟨_, a, b, _⟩ := mulEqOne_12 ht; let ⟨_, c, d, _⟩ := γ.invInv hu
  ⟨mul_mem (submoduleBound_15 _ ht) (γ.submoduleBound_7 (fun _ _ e => e.2.le) hu), _, mul_mem (γ.submoduleBound_7 (fun _ _ e => e.2.le) c) (submoduleBound_15 _ a), Decompositions.mulEqOne_6 b d⟩
theorem ofRealIdentity_4 {A B : Type} [CommRing A] [CommRing B] (φ : R →+* A) (ψ : A →+* B) (g : FlipCondition n R) :
    ψ.mapMatrix (φ.mapMatrix g) = (ψ.comp φ).mapMatrix g := rfl
variable (H Λ R) in
def SubringIsUnitCondition_3 : Prop := (∀ t₀ ∈ T H (⊤ : Subring R⟦X⟧), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring R⟦X⟧), ForAllDataStdCondition (.span {X}) g t₀ → ∃ k ∈ G H Λ (⊤ : Subring R⟦X⟧), ∃ t ∈ T H (⊤ : Subring R⟦X⟧),
      ForAllDataStdCondition (.span {X}) k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : MatrixMvPolynomialCondition _ R⟦X⟧, AddSubgroupIsOpenDifferentiableOn H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L R⟦X⟧ y₀ i i)) → (∀ i, (y - y₀) i ∈ Ideal.span {(X : R⟦X⟧)}) →
    ∃ k ∈ H.K (⊤ : Subring R⟦X⟧), ForAllDataStdCondition (.span {X}) k 1 ∧ AddSubgroupIsOpenDifferentiableOn H (k *ᵥ y)
theorem existsIsUnitFactorial_4 (reg : IsOfFinAddOrderLinearIndependent) (σ : Std H) : ∃ c, 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    StdIsUnitSepData H k ∧ StdIsUnitSepKaData H k ∧ ∀ Λ, SubringIsUnitCondition_3 H k Λ :=
  let ⟨c, a, b⟩ := σ.existsIsUnitFactorial; let ⟨d, _, e⟩ := reg n l H σ
  ⟨c + d, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (Decompositions.subringInProof_78 (Decompositions.isUnitFactorial (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
variable {k : Type} [Field k] (γ : StdIsUnitSepData H k) (δ : StdIsUnitSepKaData H k)
include γ δ
theorem StdIsUnitSepData.mulIdentity_572 {t t' h : FlipCondition n k} (ht : t ∈ T H ⊤) (ht' : t' ∈ T H ⊤) (hh : h ∈ G H Λ ⊤) (e : h * t = t' * h) :
    ∃ s ∈ submonoidInProof_7 H k Λ, s * t = t' * s := by
  obtain ⟨u, u1, s, s1, v, v1, rfl⟩ := γ.submonoidEqMul (Decompositions.baseElim γ.hasFDerivAtIdentity) (Decompositions.baseElim γ.hasFDerivAtIdentity) hh
  obtain ⟨y, y1Impl, y2⟩ := Decompositions.mulIdentity_81 ht' u1
  obtain ⟨u', primrecGtUnpair, -, wittVector⟩ := γ.invInv u1
  obtain ⟨v', v2, v3, -⟩ := γ.invInv v1
  obtain ⟨r, r1, r2, addBound⟩ := mulEqOne_12 ht
  obtain ⟨z, z1Impl, z2Impl⟩ := Decompositions.mulIdentity_81 r1 v1
  obtain ⟨a, w, b, -⟩ := mul_mem (topLeSubmonoid ht') s1
  obtain ⟨a', w', b', -⟩ := mul_mem s1 (topLeSubmonoid ht)
  refine ⟨s, s1, (δ.statement_eq_proof_type (γ.submoduleBound_2 a).1 (by simpa only [map_zero] using b.aevalIff_3 0) a' b' (mul_mem primrecGtUnpair y1Impl) (mul_mem z1Impl v2) ?_).symm⟩
  rw [mul_assoc u', ← mul_assoc y, ← y2, ← mul_one (t' * u * s), ← v3, ← mul_assoc _ v, mul_assoc t', mul_assoc t', ← e, ← mul_one z, ← addBound,
    ← mul_assoc z, ← z2Impl]
  simp only [mul_assoc, ← mul_assoc u', ← mul_assoc t r, wittVector, r2, one_mul]
variable [IsAlgClosed k] (coeffIffRange : SubringIsUnitCondition_3 H k Λ)
include coeffIffRange
theorem StdIsUnitSepData.submoduleMembership_42 (y : MatrixMvPolynomialCondition n k) : ∃ g ∈ G H ⊤ (⊤ : Subring k), g *ᵥ y ∈ submoduleInProof_108 H k (addSubgroupLam (l := l) 1) := by
  obtain ⟨h, d, hd, h0, d1, -⟩ := γ.idealMemAdjoin
  obtain ⟨F, _, ι, O, B, j, c, s, p1, p2, p3Impl, primrecGtPair, -⟩ := existsValuationSubringSubring k
  have primrecGt : ∀ a, (c a).1 = C a := RingHom.congr_fun p2
  obtain ⟨a, a1, -, a2⟩ := coeffIffRange.2 (C ∘ h) (B.subtype ∘ fun i => c (h i) + s * c (y i - h i)) (submoduleMembership_39 (C : k →+* k⟦X⟧) h0)
    (fun i f => by simpa [← algebraMapIdentity_2, hd] using (d1 i f).map (C : k →+* k⟦X⟧)) fun i => Ideal.mem_span_singleton.2 ⟨C (y i - h i), by simp [p3Impl, primrecGt]⟩
  have t2 := (γ.map (C : k →+* k⟦X⟧)).two
  obtain ⟨u, u1, t, t1, b, b1Impl, b2Impl⟩ := subringEqMul_6 (δ.map (j.comp c)) (mapMatrixMemTop ι t2 ((valuationIdentityIdentity_5 t2).le a1))
  have q := submoduleMembership_39 (residue O) (yMemSubmodule_9 O.subtype O.subtype_injective (y := b *ᵥ (j ∘ fun i => c (h i) + s * c (y i - h i))) (S := addSubgroupLam (l := l) 1) (by
    rw [← mapMatrixIdentity_7, b2Impl, ← mulVec_mulVec, ← Function.comp_assoc, ← RingHom.coe_comp, p1, RingHom.coe_comp, Function.comp_assoc, mapMatrixIdentity_7]
    exact submoduleMembership_10 (((δ.map (j.comp c)).map O.subtype).mulMemSubmodule_46 t1 u1).1.2 (submoduleMembership_39 (S := {0}) _ a2) (by rintro v a _ rfl; rwa [add_zero])))
  rw [← mapMatrixIdentity_7, show residue O ∘ j ∘ _ = (residue O).comp (j.comp c) ∘ y from funext fun i => by simp [primrecGtPair]] at q
  obtain ⟨A, c', χ, e1, e2, -, g, g1, g2⟩ := spec ((residue O).comp (j.comp c)) γ.two (mapMatrixMemTop (residue O) (δ.map (j.comp c)).two b1Impl) 0
  rw [g2, ← e1, RingHom.coe_comp, Function.comp_assoc, mapMatrixIdentity_7] at q
  have := submoduleMembership_39 χ (yMemSubmodule_9 _ A.subtype_injective q)
  rw [← mapMatrixIdentity_7, ← Function.comp_assoc, ← RingHom.coe_comp, e2] at this
  exact ⟨_, mapMatrixMemTop χ (γ.map c').two g1, this⟩
theorem StdIsUnitSepData.existsSubring_22 {g : FlipCondition n k} (hg : g ∈ G H Λ ⊤) : ∃ h ∈ G H Λ (⊤ : Subring k), SubmoduleMapMatrixCondition H h g := by
  classical
  obtain ⟨M, hM⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ 1).natAbs
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (insert 0 (Polynomial.nthRootsFinset M.factorial (1 : k)))
  rw [Finset.mem_insert, not_or, Polynomial.mem_nthRootsFinset M.factorial_pos] at hz
  obtain ⟨t₀, z1Impl, z2Impl⟩ : ∃ t₀ ∈ T H (⊤ : Subring k), ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1) :=
    ⟨_, Decompositions.subringMembership_5 1 (Units.mk0 z hz.1), fun i a b => (sub_ne_zero.2 fun e => hz.2 (by
      obtain ⟨f, hf⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (Decompositions.baseElim γ.hasFDerivAtIdentity i a b)) (hM i)))
      rw [← _root_.zpow_natCast, hf, _root_.zpow_mul, show z ^ (H.wt i ⬝ᵥ 1) = 1 by simpa [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule] using e, _root_.one_zpow])).isUnit⟩
  obtain ⟨t', powMemAddSubmonoid, -, finCasesExacts⟩ := mulEqOne_12 z1Impl
  obtain ⟨F, _, ι, O, B, j, c, s, p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := existsValuationSubringSubring k
  have δ' := δ.map (j.comp c)
  obtain ⟨p, a1, a2, a3⟩ := mapMatrixIdentity_18 c (constantCoeff.comp B.subtype) ((residue O).comp j) (s := s) (by simp [p3Impl]) primrecGtPair primrecGt γ.two (mul_mem hg (gMembership powMemAddSubmonoid))
  obtain ⟨a, a4Impl, t, ackBound_2, -, ackBound_3⟩ := coeffIffRange.1 _ (mapMatrixMemTop_3 (C : k →+* k⟦X⟧) z1Impl) (fun i a b => by simpa using (z2Impl i a b).map (C : k →+* k⟦X⟧)) _
    (mapMatrixMemTop B.subtype (γ.map c).two (mul_mem a1 (gMembership (mapMatrixMemTop_3 c z1Impl)))) fun a b => Ideal.mem_span_singleton.2 (X_dvd_iff.2
      (congrFun₂ (show (constantCoeff : k⟦X⟧ →+* k).mapMatrix (B.subtype.mapMatrix (p * c.mapMatrix t₀) - (C : k →+* k⟦X⟧).mapMatrix t₀) = 0 by
        rw [map_sub, map_mul, map_mul, ofRealIdentity_4 _ _ p, a2, one_mul, ofRealIdentity_4 c, p2, sub_self]) a b))
  obtain ⟨a', -, a7, -⟩ := (γ.map (C : k →+* k⟦X⟧)).mulEqOne a4Impl
  obtain ⟨u, u1, r, r1, b, b1Impl, b2Impl⟩ := subringEqMul_6 δ' (mapMatrixMemTop ι (γ.map (C : k →+* k⟦X⟧)).two a4Impl)
  obtain ⟨f1, f, f2, f3Impl⟩ := (δ'.map O.subtype).mulMemSubmodule_46 r1 u1
  have q := (SubmoduleMapMatrixCondition.comapSubmodule O.subtype (g := j.mapMatrix (p * c.mapMatrix t₀)) O.subtype_injective (δ'.mulEqOne b1Impl).choose_spec.2.1
    ⟨_, b2Impl ▸ Decompositions.mulEqOne_6 f3Impl (by rw [← map_mul, a7, map_one]), by
      rw [b2Impl, ofRealIdentity_4 j, p1, ← ofRealIdentity_4 _ ι, mul_assoc (r * u), mul_assoc (r * u), ← mul_assoc _ _ f, ← map_mul, ← map_mul, ackBound_3, mul_assoc t, a7, mul_one]
      exact (mul_mem f1 (mul_mem (submoduleBound_15 _ (mapMatrixMemTop_3 _ ackBound_2)) f2)).2⟩).map (residue O)
  rw [ofRealIdentity_4 j, map_mul, a3, ofRealIdentity_4 c, ← map_mul, mul_assoc, finCasesExacts, mul_one] at q
  obtain ⟨A, c', χ, e1, e2, -, h, h1, h2⟩ := spec (((residue O).comp j).comp c) γ.two (mapMatrixMemTop (residue O) δ'.two b1Impl) 0
  rw [h2, ← e1, ← ofRealIdentity_4 c'] at q
  have := (q.comapSubmodule _ A.subtype_injective ((γ.map c').mulEqOne h1).choose_spec.2.1).map χ
  rw [ofRealIdentity_4 c', e2] at this
  exact ⟨_, mapMatrixMemTop χ (γ.map c').two h1, this⟩
theorem StdIsUnitSepData.mvPolynomialEqMul_2 {g : FlipCondition n k} (hg : g ∈ G H Λ ⊤) :
    ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H ⊤, ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ 1, h * g = t * u * h ∧ t * u = u * t := by
  obtain ⟨h, h1, _, h2, h3⟩ := γ.existsSubring_22 δ coeffIffRange hg
  obtain ⟨h', h4, h5, h6Impl⟩ := γ.mulEqOne h1
  obtain rfl := right_inv_eq_right_inv h5 h2
  obtain ⟨t, t1, u, u1, e⟩ := γ.topSubmodule δ (mul_mem (mul_mem h1 hg) h4) h3
  obtain ⟨v, v1, u', primrecGtUnpair, f, c⟩ := γ.mvPolynomialEqMul_14 t1 u1
  exact ⟨_, mul_mem (gMembership_2 v1) h1, t, t1, u', primrecGtUnpair, by rw [← mul_assoc _ v h, ← f, ← e]; simp only [mul_assoc, h6Impl, mul_one], c⟩
theorem StdIsUnitSepData.existsSubringSubmodule {y : MatrixMvPolynomialCondition n k} (hy : Module.End.IsSemisimple (toLin' (ad H.L k y))) : ∃ g ∈ G H ⊤ (⊤ : Subring k), g *ᵥ y ∈ submoduleInProof_108 H k {0} := by
  obtain ⟨g, g1, g2⟩ := γ.submoduleMembership_42 δ coeffIffRange y
  obtain ⟨p, p1, p2⟩ := subMemSubmodule_6 (Decompositions.baseElim γ.hasFDerivAtIdentity) g2
  obtain ⟨d, hd, d0⟩ : ∃ d, ad H.L k p = diagonal d ∧ ∀ a, H.wt a = 0 → d a = 0 :=
    let ⟨t, ht⟩ := γ.hasFDerivAtIdentity.existsBaseDiagonalIdentity p1; ⟨_, ht, fun a e => by simp [e, dotProduct]⟩
  obtain ⟨u, u1, z, z1Impl, z2Impl, e⟩ := γ.addIdentity_421 (Λ := ⊤) (ρ := 1) hd p1 fun a f => p2 a fun b => f ⟨trivial, b⟩
  have s1 := mul_mem (gMembership_2 u1) g1
  rw [mulVec_mulVec] at e
  generalize u * g = s at s1 e
  obtain ⟨s', -, s2, s3Impl⟩ := γ.mulEqOne s1
  have m := (γ.submoduleBound_2 s1).1
  obtain ⟨h, d', hd', h0, d1, -⟩ := γ.idealMemAdjoin
  have mvPolynomialInProof : ∀ {v}, (∀ a, d a ≠ 0 → v a = 0) → ad H.L k p *ᵥ v = 0 := fun a => funext fun b => by
    rw [hd, mulVec_diagonal]; exact mul_eq_zero.2 ((em _).imp_right (a b))
  have cm := mulIdentity_3 (L := H.L) p z
  rw [mvPolynomialInProof fun a b => z2Impl a b.isUnit, valueEqZero, eq_comm, sub_eq_zero] at cm
  have : ∀ i : ℕ, ad H.L k p *ᵥ ad H.L k z ^ i *ᵥ h = 0 ∧ s *ᵥ ad H.L k y ^ i *ᵥ s' *ᵥ h = ad H.L k z ^ i *ᵥ h := fun i => by
    induction i with
    | zero => exact ⟨by rw [pow_zero, one_mulVec]; exact mvPolynomialInProof fun a b => h0 a (mt (d0 a) b), by simp [s2]⟩
    | succ i ih =>
      simp only [pow_succ', ← mulVec_mulVec]
      exact ⟨by rw [mulVec_mulVec, cm, ← mulVec_mulVec, ih.1, mulVec_zero], by rw [m.colIdentity, e, ih.2, addIdentity_2, add_mulVec, ih.1, zero_add]⟩
  obtain ⟨i, hi⟩ := isNilpotentInProof_6 (ρ := 1) (submoduleMembership_7 fun a b => z1Impl a fun c => b c.2)
  have q := Module.End.mem_eigenspace_iff.1 ((hy.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace 0).le
    ((Module.End.mem_maxGenEigenspace _ 0 (s' *ᵥ h)).2 ⟨i, by
      rw [zero_smul, sub_zero, ← toLin'_pow, toLin'_apply, ← one_mulVec (_ *ᵥ _), ← s3Impl, ← mulVec_mulVec, (this i).2, hi, zero_mulVec, mulVec_zero]⟩))
  have q' := (this 1).2
  rw [pow_one, pow_one, ← toLin'_apply (ad H.L k y), q, zero_smul, mulVec_zero, mulVecDotProductEq, hd', zero_eq_neg] at q'
  exact ⟨s, s1, e ▸ add_mem p1 fun a b => (d1 a b).mul_right_eq_zero.1 ((mulVec_diagonal _ _ a).symm.trans (congrFun q' a))⟩
omit γ δ coeffIffRange
theorem endIsSemisimpleOfSquarefreeAevalEq (reg : IsOfFinAddOrderLinearIndependent) : SSImpl := fun n l H σ => by
  obtain ⟨c, c0, hc⟩ := existsIsUnitFactorial_4 reg σ
  refine ⟨c, c0, fun Λ k _ _ ok => ?_⟩
  obtain ⟨γ, δ, coeffIffRange⟩ := hc c le_rfl k ok.unit'
  exact ⟨fun g => γ.mvPolynomialEqMul_2 δ (coeffIffRange Λ), fun y h => valuationIdentityIdentity_5 γ.two ▸ γ.existsSubringSubmodule δ (coeffIffRange Λ) h,
    fun t a t' b h c e => (γ.mulIdentity_572 δ a b c e).imp fun s f => ⟨γ.gMemTop f.1, f.2⟩⟩

end PureShimura.ChevalleyGroups
