import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.SubringIsUnitCondition
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
open IsLocalRing MvPolynomial
variable {Λ : LtImpl l} {y y₀ : MatrixMvPolynomialCondition n R} {t t' : Fin l → R} {g u : FlipCondition n R} {w : diagonalFMembershipDiagonal l}

def vandermondeGtDet (v : Fin l → ℤ) (t : Fin l → R) : R := (fun k => (v k : R)) ⬝ᵥ t
theorem singleIdentity_61 (k) (t : Fin l → R) : vandermondeGtDet (Pi.single k 1) t = t k := by simp [vandermondeGtDet, dotProduct, Pi.single_apply]
theorem convLhsPiEqSumUnivEq {ω : subalgebraEnd_2 l} (h : ∀ k, vandermondeGtDet (ω (Pi.single k 1)) t = t' k) (v) : vandermondeGtDet (ω v) t = vandermondeGtDet v t' := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  simp only [vandermondeGtDet, dotProduct, ← h, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem Std.tailIdentitySubalgebraEnd (σ : Std H) : (tailIdentity_2 H Λ : Set (subalgebraEnd_2 l)).Finite :=
  Set.Finite.of_injOn (f := fun (w : subalgebraEnd_2 l) b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt}) (fun _ h b => (σ.rangeMembership h).1 _ ⟨b, rfl⟩)
    (fun _ _ _ _ e => (Pi.basisFun ℤ _).ext fun k => by
      obtain ⟨b, f⟩ := σ.base.1 k; rw [Pi.basisFun_apply, ← f]; exact congrFun e b) (Set.Finite.pi' fun _ => Set.finite_range _)
def polynomialMvPolynomial_6 (s : Finset (subalgebraEnd_2 l)) (t : Fin l → R) : MvPolynomial (Option (Fin l)) R :=
  ∏ ω ∈ s, (X none - ∑ k, C (vandermondeGtDet (ω (Pi.single k 1)) t) * X (some k))
variable (H) in
def InlCondition (y : MatrixMvPolynomialCondition n R) (t : Fin l → R) : Prop :=
  ∃ g ∈ G H ⊤ (⊤ : Subring R), ∃ y₀ ∈ submoduleInProof_108 H R {0}, g *ᵥ y - y₀ ∈ submoduleInProof_108 H R (Bp 1) ∧ ad H.L R y₀ = ringHomEqSupport H t
section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem ringHomMapMulVecEq_2 (s) (t : Fin l → R) : map φ (polynomialMvPolynomial_6 s t) = polynomialMvPolynomial_6 s (φ ∘ t) := by simp [polynomialMvPolynomial_6, vandermondeGtDet, dotProduct]
theorem mapMatrixIdentity_11 (t : Fin l → R) : φ.mapMatrix (ringHomEqSupport H t) = ringHomEqSupport H (φ ∘ t) := by simp [ringHomEqSupport, diagonal_map, dotProduct]
theorem InlCondition.map (h2 : IsUnit (2 : R)) (h : InlCondition H y t) : InlCondition H (φ ∘ y) (φ ∘ t) :=
  let ⟨_, a, y₀, b, c, d⟩ := h
  ⟨_, mapMatrixMemTop φ h2 a, _, submoduleMembership_39 φ b, by rw [mapMatrixIdentity_7]; exact fun i e => (map_sub φ _ _).symm.trans (submoduleMembership_39 φ c i e), by rw [← algebraMapIdentity_2, d, mapMatrixIdentity_11]⟩
end
theorem Std.tIdentity_41 (σ : Std H) (h : ringHomEqSupport H t = ringHomEqSupport H t') : t = t' := funext fun k => by
  obtain ⟨b, e⟩ := σ.base.1 k
  rw [← singleIdentity_61 k t, ← singleIdentity_61 k t', ← e]; exact congrFun (diagonal_injective h) b
theorem Std.rep (σ : Std H) (hg : g ∈ G H ⊤ ⊤) (h : g *ᵥ y ∈ submoduleInProof_108 H R (addSubgroupLam (l := l) 1)) : ∃ t, InlCondition H y t :=
  let ⟨p, a, b⟩ := subMemSubmodule_6 (Decompositions.baseElim σ) h; let ⟨t, c⟩ := σ.existsBaseDiagonalIdentity a; ⟨t, g, hg, p, a, b, c⟩
theorem yMemSubmodule_22 (h : y ∈ submoduleInProof_108 H R (Bp 1)) : y ∈ submoduleInProof_108 H R {0}ᶜ := fun a b => h a (by simp [show H.wt a = 0 from not_not.1 b, Bp])
theorem TwoFamGenSymData.subMemSubmodule_15 (γ : TwoFamGenSymData H R) (hu : u ∈ mvPolynomialInProof_6 H Λ ⊤ 1) (h0 : y₀ ∈ submoduleInProof_108 H R {0}) (h : y - y₀ ∈ submoduleInProof_108 H R (Bp 1)) : u *ᵥ y - y₀ ∈ submoduleInProof_108 H R (Bp 1) := by
  convert add_mem ((gMembership_3 (γ.uMemSubmodule hu)).1 _ h) (submoduleMembership_10 (γ.lamIff.1 hu).2 h0 (by rintro v a _ rfl; rw [add_zero]; exact a.2)) using 1
  rw [mulVec_sub, sub_mulVec, one_mulVec, sub_add_sub_cancel]
theorem Std.toFinsetProdNbij (σ : Std H) {ω} (h : ω ∈ tailIdentity_2 H Λ) (e : ∀ v, vandermondeGtDet (ω v) t = vandermondeGtDet v t') : polynomialMvPolynomial_6 (σ.tailIdentitySubalgebraEnd (Λ := Λ)).toFinset t' = polynomialMvPolynomial_6 (σ.tailIdentitySubalgebraEnd (Λ := Λ)).toFinset t :=
  let ⟨ω', a, b, c⟩ := tailIdentityLeSubmonoid h
  Finset.prod_nbij' (ω * ·) (ω' * ·) (fun _ f => by simpa using mul_mem h (by simpa using f)) (fun _ f => by simpa using mul_mem a (by simpa using f))
    (fun _ _ => by simp only [← mul_assoc, c, one_mul]) (fun _ _ => by simp only [← mul_assoc, b, one_mul]) fun _ _ => by
      simp only [Module.End.mul_apply, e]
theorem existsAevalElim [IsDomain R] {s : Finset (subalgebraEnd_2 l)} (h : 1 ∈ s) (e : polynomialMvPolynomial_6 s t = polynomialMvPolynomial_6 s t') : ∃ ω ∈ s, ∀ v, vandermondeGtDet (ω v) t = vandermondeGtDet v t' := by
  have := congrArg (aeval fun o : Option (Fin l) => (o.elim (∑ k, C (t' k) * X k) X : MvPolynomial (Fin l) R)) e
  simp only [polynomialMvPolynomial_6, map_prod] at this
  obtain ⟨ω, a, b⟩ := Finset.prod_eq_zero_iff.1 (this.trans (Finset.prod_eq_zero h (by simp [singleIdentity_61])))
  exact ⟨ω, a, convLhsPiEqSumUnivEq fun k => Eq.symm (by simpa [Pi.single_apply, sub_eq_zero] using congrArg (eval (Pi.single k 1)) b)⟩
theorem InlCondition.int {A : Type} [CommRing A] (φ : A →+* R) (γ : TwoFamGenSymData H R) {y : MatrixMvPolynomialCondition n A} (h : InlCondition H (φ ∘ y) t) (a) : φ.IsIntegralElem (vandermondeGtDet (H.wt a) t) := by
  obtain ⟨g, g1, p, -, p2, p3Impl⟩ := h
  obtain ⟨g', -, g2, -⟩ := γ.mulEqOne g1
  have h1 := submoduleMembership_7 p2
  rw [subIdentity, p3Impl] at h1
  have h2 := congrArg (fun M => (g * M * g') a a) (aeval_self_charpoly (ad H.L R (φ ∘ y)))
  simp only [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    fun i => (SemiconjBy.pow_right ((γ.submoduleBound_2 g1).1 (φ ∘ y)) i).eq, mul_assoc _ g, g2, mul_one, Matrix.sum_apply, Matrix.smul_apply,
    fun i => sub_eq_zero.1 (diagonalMemSubmodule_3 h1 i a a (by simp [Bp])), diagonal_pow, diagonal_apply_eq, mul_zero, zero_mul] at h2
  refine ⟨_, charpoly_monic (ad H.L A y), ?_⟩
  rw [← Polynomial.eval_map, ← charpoly_map, ← φ.mapMatrix_apply, algebraMapIdentity_2, Polynomial.eval_eq_sum_range]
  exact h2
theorem InlCondition.val {K : Type} [Field K] {O : ValuationSubring K} (δ : StdIsUnitSepKaData H O) {y : MatrixMvPolynomialCondition n O} {t} (h : InlCondition H (O.subtype ∘ y) t) :
    ∃ t₀, O.subtype ∘ t₀ = t ∧ InlCondition H y t₀ := by
  obtain ⟨g, g1, p, p1, p2, p3Impl⟩ := h
  obtain ⟨u, u1, _, r1, k, k1Impl, k2Impl⟩ := subringEqMul_6 δ g1
  obtain ⟨z, -, rfl⟩ := Decompositions.coeffIff.1 r1
  have h1 := (gMembership_3 (submoduleBound_15 _ r1).2).1 _ ((δ.map O.subtype).subMemSubmodule_15 u1 p1 p2)
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, ← k2Impl, mapMatrixIdentity_7, show Decompositions.logBound_4 H z *ᵥ p = p from funext fun a => by
    by_cases e : H.wt a = 0 <;> simp [Decompositions.logBound_4, mulVec_diagonal, e, Decompositions.oneIdentity_16, p1 a]] at h1
  obtain ⟨q, q1Impl, q2Impl⟩ := subMemSubmodule_6 (Decompositions.baseElim δ.hasFDerivAtIdentity) (yMemSubmodule_9 _ O.subtype_injective (y := k *ᵥ y) (sub_add_cancel (O.subtype ∘ (k *ᵥ y)) p ▸
    add_mem (fun a b => h1 a fun c => b (le_of_lt c : 0 ≤ H.wt a ⬝ᵥ 1)) fun a b => p1 a fun c => b (c ▸ zero_mem (addSubgroupLam (l := l) 1))))
  obtain ⟨t₀, q3Impl⟩ := δ.hasFDerivAtIdentity.existsBaseDiagonalIdentity q1Impl
  refine ⟨t₀, δ.hasFDerivAtIdentity.tIdentity_41 ?_, k, k1Impl, q, q1Impl, q2Impl, q3Impl⟩
  rw [← mapMatrixIdentity_11, ← q3Impl, algebraMapIdentity_2, ← p3Impl, sub_eq_zero.1 (valueEqZero_264 (sub_mem (submoduleMembership_39 O.subtype q1Impl) p1) (yMemSubmodule_22 ?_))]
  convert sub_mem h1 (submoduleMembership_39 O.subtype q2Impl) using 1
  ext; simp
theorem algebraMapEqF_2 {A K : Type} [CommRing A] [IsDomain A] [Field K] [IsAlgClosed K] (f : A →+* K) (i : Function.Injective f) :
    ∃ e : AlgebraicClosure (FractionRing A) →+* K, e.comp (algebraMap A _) = f := by
  let _ := (IsFractionRing.lift i : FractionRing A →+* K).toAlgebra
  let e : AlgebraicClosure (FractionRing A) →ₐ[FractionRing A] K := IsAlgClosed.lift
  exact ⟨e.toRingHom, RingHom.ext fun a => (e.commutes (algebraMap A _ a)).trans (IsFractionRing.lift_algebraMap i a)⟩
theorem InlCondition.toPIdentity {k : Type} [Field k] (γ : StdIsUnitSepData H k) {y : MatrixMvPolynomialCondition n k} {t t'} (h : InlCondition H y t) (h' : InlCondition H y t') :
    polynomialMvPolynomial_6 (γ.hasFDerivAtIdentity.tailIdentitySubalgebraEnd (Λ := ⊤)).toFinset t' = polynomialMvPolynomial_6 (γ.hasFDerivAtIdentity.tailIdentitySubalgebraEnd (Λ := ⊤)).toFinset t := by
  obtain ⟨g, g1, p, p1, p2, p3Impl⟩ := h
  obtain ⟨f, f1, q, q1Impl, q2Impl, q3Impl⟩ := h'
  obtain ⟨f', f2, -, f3Impl⟩ := γ.mulEqOne f1
  obtain ⟨u, u1, s, ⟨s1, w, s2, s3Impl⟩, v, v1, e⟩ := γ.submonoidEqMul (Decompositions.baseElim γ.hasFDerivAtIdentity) (Decompositions.baseElim γ.hasFDerivAtIdentity) (mul_mem g1 f2)
  obtain ⟨u', primrecGtUnpair, -, wittVector⟩ := γ.invInv u1
  have h1 := yMemSubmodule_22 (γ.subMemSubmodule_15 primrecGtUnpair p1 p2)
  rw [← mul_one g, ← f3Impl, ← mul_assoc, e, mulVec_mulVec, mul_assoc u, mul_assoc u, ← mul_assoc u', wittVector, one_mul, ← mulVec_mulVec, ← mulVec_mulVec] at h1
  have h2 := sub_mem h1 (submoduleMembership_103 (g := s) (S := {0}ᶜ) (fun a b c d => s2 a b fun z => d ((map_eq_zero_iff w w.injective).1 (z.symm.trans (not_not.1 c))))
    (yMemSubmodule_22 (γ.subMemSubmodule_15 v1 q1Impl q2Impl)))
  rw [mulVec_sub s, sub_sub_sub_cancel_left] at h2
  have h3 := (γ.submoduleBound_2 s1).1 q
  rw [sub_eq_zero.1 (valueEqZero_264 (sub_mem (submoduleMembership_103 (S := {0}) (S' := {0}) (fun a b c d => s2 a b fun z => c (z.trans ((congrArg w d).trans (map_zero w)))) q1Impl) p1) h2),
    p3Impl, q3Impl] at h3
  refine γ.hasFDerivAtIdentity.toFinsetProdNbij s3Impl (convLhsPiEqSumUnivEq fun j => ?_)
  obtain ⟨b, hb⟩ := γ.hasFDerivAtIdentity.base.1 j
  obtain ⟨a, ha⟩ := Decompositions.valueNeZero_27 (γ.mulEqOne s1).choose_spec.2.1 b
  have := congrFun₂ h3 a b
  rw [ringHomEqSupport, ringHomEqSupport, mul_diagonal, diagonal_mul, mul_comm, not_not.1 (mt (s2 a b) ha), hb] at this
  exact (mul_right_cancel₀ ha this).symm.trans (singleIdentity_61 j t')

theorem subsemiringDepEqMul (reg : IsOfFinAddOrderLinearIndependent) : IdealValuationSubringCondition := fun n l H σ => by
  classical
  obtain ⟨c1, c0, h1⟩ := existsIsUnitFactorial_4 reg σ
  obtain ⟨c2, -, h2⟩ := σ.existsIsUnitFactorial
  replace h2 := h2 (c1 + c2) le_add_self
  have ex : ∀ (k : Type) [Field k] [IsAlgClosed k], IsUnit ((c1 + c2).factorial : k) → ∀ y : MatrixMvPolynomialCondition n k, ∃ t, InlCondition H y t := fun k _ _ u y =>
    let ⟨γ, δ, coeffIffRange⟩ := h1 _ le_self_add k u; let ⟨_, a, b⟩ := γ.submoduleMembership_42 δ (coeffIffRange ⊤) y; σ.rep a b
  let A := MvPolynomial (Fin n) ℤ
  let K := AlgebraicClosure (FractionRing A)
  have u0 : IsUnit ((c1 + c2).factorial : K) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hValuePos_30 := (h2 K u0).1
  obtain ⟨t, ht⟩ := ex K u0 (algebraMap A K ∘ X)
  obtain ⟨Ψ, hΨ⟩ : polynomialMvPolynomial_6 (σ.tailIdentitySubalgebraEnd (Λ := ⊤)).toFinset t ∈ Set.range (map (algebraMap A K)) := mem_range_map_iff_coeffs_subset.2 fun z hz => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
    obtain ⟨r, hr⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := FractionRing A) ((polynomialMvPolynomial_6 (σ.tailIdentitySubalgebraEnd (Λ := ⊤)).toFinset t).coeff m)).2 fun τ => by
      have := ht.map τ.toRingEquiv.toRingHom hValuePos_30.two
      rw [show τ.toRingEquiv.toRingHom ∘ algebraMap A K ∘ X = algebraMap A K ∘ X from funext fun i => τ.commutes (algebraMap A _ (X i))] at this
      exact (coeff_map τ.toRingEquiv.toRingHom _ m).symm.trans (congrArg (·.coeff m) ((ringHomMapMulVecEq_2 _ _ _).trans (ht.toPIdentity hValuePos_30 this)))
    obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (x := r)).1 (isIntegral_algebraMap_iff.1 (show IsIntegral A (algebraMap _ K r) by
      have := ringHomMapMulVecEq_2 (integralClosure A K).val.toRingHom (σ.tailIdentitySubalgebraEnd (Λ := ⊤)).toFinset fun j => ⟨t j, by
        obtain ⟨b, e⟩ := σ.base.1 j
        exact singleIdentity_61 j t ▸ e ▸ ht.int _ hValuePos_30.toTwoFamGenSymData b⟩
      exact (((coeff_map _ _ m).symm.trans (congrArg (·.coeff m) this)).trans hr.symm) ▸ Subtype.prop _))
    exact ⟨a, hr⟩
  have key : ∀ (k : Type) [Field k], IsUnit ((c1 + c2).factorial : k) → ∀ (y : MatrixMvPolynomialCondition n k) s, InlCondition H y s →
      map (eval₂Hom (Int.castRingHom k) y) Ψ = polynomialMvPolynomial_6 (σ.tailIdentitySubalgebraEnd (Λ := ⊤)).toFinset s := fun k _ u y s hs => by
    obtain ⟨K', _, _, ι, i⟩ : ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (ι : MvPolynomial (k ⊕ Fin n) ℤ →+* K'), Function.Injective ι :=
      ⟨AlgebraicClosure (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)), inferInstance, inferInstance,
        (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).comp (algebraMap _ _), (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).injective.comp
          (IsFractionRing.injective _ (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)))⟩
    obtain ⟨O, β, lam, b1Impl, b2Impl⟩ := lamEqResidue (eval₂Hom (Int.castRingHom k) (Sum.elim id y)) (fun a => ⟨X (Sum.inl a), eval₂_X _ _ _⟩) ι i
    obtain ⟨e, he⟩ := algebraMapEqF_2 (ι.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom) (i.comp (rename_injective _ Sum.inr_injective))
    let β' := β.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom
    replace he : e.comp (algebraMap A K) = O.subtype.comp β' := he.trans (RingHom.ext fun a => (b1Impl _).symm)
    have hl : lam.comp (eval₂Hom (Int.castRingHom k) y) = (residue O).comp β' := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      simpa [β'] using b2Impl (X (Sum.inr i))
    obtain ⟨γ, δ⟩ := h2 O (isUnit_of_map_unit (residue O) _ (by rw [map_natCast, ← map_natCast lam]; exact u.map lam))
    obtain ⟨t₀, t1, t2⟩ := InlCondition.val δ (y := β' ∘ X) (by
      have := ht.map e hValuePos_30.two
      rwa [← Function.comp_assoc, ← RingHom.coe_comp, he] at this)
    have t3Impl := t2.map (residue O) γ.two
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← hl, show lam.comp _ ∘ X = lam ∘ y from funext fun i => by simp] at t3Impl
    refine map_injective lam lam.injective ?_
    rw [MvPolynomial.map_map, hl, ← MvPolynomial.map_map, MvPolynomial.map_injective _ O.subtype_injective
      (show MvPolynomial.map O.subtype (MvPolynomial.map β' Ψ) = MvPolynomial.map O.subtype (polynomialMvPolynomial_6 (σ.tailIdentitySubalgebraEnd (Λ := ⊤)).toFinset t₀) by
        rw [MvPolynomial.map_map, ← he, ← MvPolynomial.map_map, hΨ, ringHomMapMulVecEq_2, ringHomMapMulVecEq_2, t1]), ringHomMapMulVecEq_2, ringHomMapMulVecEq_2]
    exact (hs.map lam (h2 k u).1.two).toPIdentity (γ.map (residue O)) t3Impl
  refine ⟨c1 + c2, by omega, fun _ => ⟨Ψ.coeffs, fun k _ ok => ?_⟩⟩
  have γ := (h2 k ok.unit').1
  refine ⟨fun P hP g hg y => ?_, fun y y' a a' e => ?_⟩
  · obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hP
    let φ := algebraMap k (AlgebraicClosure k)
    have u : IsUnit ((c1 + c2).factorial : AlgebraicClosure k) := map_natCast φ _ ▸ ok.unit'.map φ
    obtain ⟨s, f, f1, f2⟩ := ex _ u (φ ∘ (g *ᵥ y))
    have := congrArg (·.coeff m) ((key _ u _ s ⟨f, f1, f2⟩).trans (key _ u (φ ∘ y) s ⟨_, mul_mem f1 (mapMatrixMemTop φ γ.two ((valuationIdentityIdentity_5 γ.two).le hg)), by
      rwa [← mulVec_mulVec, mapMatrixIdentity_7]⟩).symm)
    rw [coeff_map, coeff_map] at this
    refine φ.injective ?_
    rw [map_aeval, map_aeval, RingHom.ext_int (φ.comp _) (Int.castRingHom _)]
    exact this
  obtain ⟨s, hs⟩ := σ.existsBaseDiagonalIdentity (y := y) a
  obtain ⟨s', hs'⟩ := σ.existsBaseDiagonalIdentity (y := y') a'
  obtain ⟨ω, oneMemPow, powBoundInProof⟩ := existsAevalElim (by simp) ((key k ok.unit' y' s' ⟨1, one_mem _, y', a', by simp, hs'⟩).symm.trans
    ((MvPolynomial.ext _ _ fun m => by
      rw [coeff_map, coeff_map]
      exact (em (Ψ.coeff m = 0)).elim (fun z => by simp [z]) fun z => (e _ (coeff_mem_coeffs m z)).symm).trans
      (key k ok.unit' y s ⟨1, one_mem _, y, a, by simp, hs⟩)))
  obtain ⟨g, g1, w, g2, rfl⟩ := γ.existsSubring (Λ := ⊤) (by simpa using oneMemPow)
  obtain ⟨g', -, continuousLinearMapInProof, -⟩ := γ.mulEqOne g1
  refine ⟨g, γ.gMemTop ⟨g1, w, g2, by simpa using oneMemPow⟩, sub_eq_zero.1 (γ.inj ?_)⟩
  rw [subIdentity, (γ.submoduleBound_2 g1).1.singleIdentity_3 continuousLinearMapInProof, hs, hs', show g * ringHomEqSupport H s = ringHomEqSupport H s' * g from Matrix.ext fun p q => ?_, mul_assoc, continuousLinearMapInProof, mul_one, sub_self]
  rw [ringHomEqSupport, ringHomEqSupport, mul_diagonal, diagonal_mul, mul_comm]
  exact (em (H.wt p = w (H.wt q))).elim (fun z => by rw [z]; exact congrArg (· * _) (powBoundInProof _).symm) fun z => by rw [g2 p q z, mul_zero, mul_zero]

end PureShimura.ChevalleyGroups
