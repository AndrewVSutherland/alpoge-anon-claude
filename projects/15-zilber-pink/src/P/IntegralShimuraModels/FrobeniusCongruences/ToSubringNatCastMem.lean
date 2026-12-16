import P.IntegralShimuraModels.FrobeniusCongruences.SubgroupEquivEval
import P.IntegralShimuraModels.EtaleCompletions.InvMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusCongruences.addSubgroupLam
open Matrix PureShimura.GradedRingModels PureShimura.HeckeFrobenius PureShimura.L
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv ContainsSpecialLinearImpl isAlgebraicIff idealEqFinrank algebraicIndependentEqZero DimFinrankCondition)
open PureShimura.IntegralExpansions
open AdelicGaloisAction (ExpSymMatrixCondition mvPolynomialIsHomogeneous_2 idealSpan_2 mulEqSurjective ofRealHomInProof mapMatrixEqMul submonoidDepCondition existsNumMatrix subalgebraIffIdeal idealSpanIff idealSpanIdentity idealSpanEqOne injectiveIdealSpan)

section
variable {p n : ℕ} {v : valuationSubringInProof p} {π : ℂ} {l m o : Type}
open NumberField in
theorem powIdentity_1216 (K : dualNumber) (f : FiniteDimensional ℚ K) : FiniteDimensionalValuationSubring fun p v => ∀ j, ∀ x ∈ K, x ∈ v.V → ∃ k : ℤ, ∃ y ∈ v.V, x = k + p ^ j * y := by
  have : NumberField K := {}
  refine impValuationSubring (maxGtLeISup fun i => subringGt_5 (a := algebraMap K ℂ (RingOfIntegers.basis K i)) (Algebra.IsAlgebraic.isAlgebraic _).algebraMap)
    fun p v hp h => ?_
  let A := (integralClosure ℤ ℂ).toSubring ⊓ K.toSubalgebra.toSubring
  have : Algebra.IsIntegral ℤ A := ⟨fun a => (isIntegral_algebraMap_iff (B := ℂ)).1 a.2.1⟩
  have r : ∀ s ∈ K, IsIntegral A s → s ∈ subringInProof_27 v := fun s m i => by
    have := congrArg (fun a : 𝓞 K => algebraMap K ℂ (algebraMap _ K a)) ((RingOfIntegers.basis K).sum_repr
      ⟨⟨s, m⟩, (isIntegral_algebraMap_iff (B := ℂ)).1 (isIntegral_trans (A := A) _ i)⟩)
    simp only [map_sum, map_zsmul] at this
    exact (show _ = s from this) ▸ sum_mem fun i _ => zsmul_mem (h i) _
  have k : ∀ x ∈ K, x ∈ v.V → x ∈ subringInProof_27 v := fun x m m' => by
    obtain ⟨f, pairIdentity, z⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (Algebra.IsAlgebraic.isAlgebraic (⟨x, m⟩ : K)).algebraMap
    have z' := Polynomial.aeval_primPart_eq_zero pairIdentity z
    rw [Polynomial.aeval_eq_sum_range] at z'
    obtain ⟨s, c, u, i, j⟩ := distLeAdd.T.detLog v.V A (fun a h => distLeAdd.T.fMemO h.1 _ (intCast_mem _)) m' _
      (fun i => (f.primPart.coeff i : ℂ)) (fun i => intCast_mem _ _) (by simpa using z') (by_contra fun n =>
        (Nat.prime_iff_prime_int.1 hp).not_unit (f.isPrimitive_primPart p ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => by_contra fun d =>
          n ⟨i, Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero fun e => d (e ▸ dvd_zero _)), valuationEqOne_37 hp d⟩)))
    have c' : s ∈ K := (Subring.closure_le (t := K.toSubalgebra.toSubring)).2 (Set.insert_subset m fun _ h => h.2) c
    have := mul_mem (subringMembership_23 hp (r s c' i) u) (r _ (mul_mem c' m) j)
    rwa [inv_mul_cancel_left₀ fun e => by simp [e] at u] at this
  intro j
  induction j with
  | zero => exact fun x _ m => ⟨0, x, m, by simp⟩
  | succ j ih =>
    intro x m m'
    obtain ⟨a, y, b, e⟩ := k x m m'
    obtain ⟨a', y', b', e'⟩ := ih y (by
      rw [show y = (x - a) / p by rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hp.ne_zero)]]
      exact div_mem (sub_mem m (intCast_mem _ _)) (natCast_mem _ _)) b
    exact ⟨a + p * a', y', b', by rw [e, e']; push_cast; ring⟩
theorem coprimeIdentity (hp : p.Prime) {α : FlipCondition n ℚ} (h : ColDetAbsoluteValueColData v.V.toSubring (idealEqFinrank α)) : ∃ d : ℕ, 0 < d ∧ d.Coprime p ∧ ∃ A, isAlgebraicIff A = (d : ℚ) • α := by
  refine ⟨∏ s : _ × _, (α s.1 s.2).den, Finset.prod_pos fun _ _ => Rat.den_pos _, Nat.Coprime.prod_left fun s _ =>
    (hp.coprime_iff_not_dvd.2 fun ⟨c, e⟩ => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (α s.1 s.2).reduced ?_ ⟨c, e⟩)).symm, isIntegralIffPolynomial.1 fun i j => ?_⟩
  · refine Int.natCast_dvd.1 (polynomialDvdP (v := v) hp (Eq.trans_lt (congrArg _ ?_) (smImpl (mul_mem (natCast_mem _ c) (h s.1 s.2)) v.lt)))
    rw [← mul_assoc, ← Nat.cast_mul, ← e]
    change _ = _ * ((α s.1 s.2 : ℚ) : ℂ)
    exact_mod_cast (Rat.den_mul_eq_num (α s.1 s.2)).symm
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun s : _ × _ => (α s.1 s.2).den) (Finset.mem_univ (i, j))
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
    exact_mod_cast Rat.den_intCast ((α i j).num * c)
def MatrixCastCondition (v : valuationSubringInProof p) (π : ℂ) (X : Matrix l m ℂ) : Prop := ColDetAbsoluteValueColData v.V.toSubring (π⁻¹ • X)
variable {X Y : Matrix l m ℂ}
theorem MatrixCastCondition.add (h : MatrixCastCondition v π X) (k : MatrixCastCondition v π Y) : MatrixCastCondition v π (X + Y) := by rw [MatrixCastCondition, smul_add]; exact ColDetAbsoluteValueColData.add h k
theorem MatrixCastCondition.intermediateFieldGt (h : MatrixCastCondition v π X) (k : MatrixCastCondition v π Y) : MatrixCastCondition v π (X - Y) := by rw [MatrixCastCondition, smul_sub]; exact ColDetAbsoluteValueColData.intermediateFieldGt h k
theorem MatrixCastCondition.r [Fintype m] {A : Matrix m o ℂ} (h : MatrixCastCondition v π X) (k : ColDetAbsoluteValueColData v.V.toSubring A) : MatrixCastCondition v π (X * A) := by
  rw [MatrixCastCondition, ← Matrix.smul_mul]; exact ColDetAbsoluteValueColData.mul h k
theorem MatrixCastCondition.q [Fintype l] {A : Matrix o l ℂ} (h : MatrixCastCondition v π X) (k : ColDetAbsoluteValueColData v.V.toSubring A) : MatrixCastCondition v π (A * X) := by
  rw [MatrixCastCondition, ← Matrix.mul_smul]; exact ColDetAbsoluteValueColData.mul k h
theorem castInProof_38 {N : ℕ} {A B : FlipCondition n ℤ} (h : expSym N A B) : MatrixCastCondition v N (idealEqFinrank (isAlgebraicIff A) - idealEqFinrank (isAlgebraicIff B)) := fun i j => by
  obtain ⟨c, e⟩ := h i j
  rw [show ((N : ℂ)⁻¹ • (idealEqFinrank (isAlgebraicIff A) - idealEqFinrank (isAlgebraicIff B))) i j = (N : ℂ)⁻¹ * (N * c) from congrArg ((N : ℂ)⁻¹ * ·)
    (show ((A i j : ℚ) : ℂ) - (B i j : ℚ) = _ by simpa using congrArg (Int.cast : ℤ → ℂ) e)]
  by_cases z : (N : ℂ) = 0 <;> simp [z]
theorem valuationEqOne_104 {x y : ℂ} (h : v.V.valuation x = 1) (k : v.V.valuation y < 1) : v.V.valuation (x + y) = 1 :=
  (v.V.valuation.map_add_eq_of_lt_left (h ▸ k)).trans h
theorem xNeZero_4 {x : ℂ} (h : v.V.valuation x = 1) : x ≠ 0 := fun e => by simp [e] at h
end

variable {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} {p : ℕ} {v : valuationSubringInProof p} {θ : FlipCondition D.n ℚ} {a : MatrixMvPolynomialCondition D.n ℚ}
theorem mapMatrixInProof {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : FlipCondition D.n R} (h : L.MvPolynomialIsHomogeneousCondition D.L g) : L.MvPolynomialIsHomogeneousCondition D.L (g.map f) := fun x => by
  have e : ∀ i, g.map f * matrixInProof_14 D.L S (Pi.single i 1) = matrixInProof_14 D.L S (g.map f *ᵥ Pi.single i 1) * g.map f := fun i => by
    have := congrArg f.mapMatrix (h (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (algebraMapIdentity_2 f _).symm)).trans
      (this.trans (congrArg (· * g.map f) ((algebraMapIdentity_2 f _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply, apply_ite f]
    · simp
  rw [matrixIdentity_13, matrixIdentity_13, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem existsIsFractionRingAeval {θ'} (m : D.y₀ ∈ submoduleInProof_2 𝔱) (h : L.MvPolynomialIsHomogeneousCondition D.L θ) (i : θ * θ' = 1) (f : ∀ a ∈ 𝔱, θ *ᵥ a = a) : D.Hom D θ := ⟨h, fun y b =>
  (isPreconnected_connectedComponentIn.image (matrixInProof_4 θ *ᵥ ·) (by fun_prop)).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn D.mem, (submoduleIff (W := LinearMap.eqLocus (matrixInProof_4 θ).mulVecLin .id)).2
      (fun a k => (matrixIdentity_8 θ a).trans (congrArg isAdicCompleteIdeal (f a k))) m⟩
    (Set.forall_mem_image.2 fun _ c => (mapMatrixInProof (Rat.castHom ℝ) h).pts ((mulIdentity_4 ..).symm.trans ((congrArg _ i).trans matrixEqOne))
      (connectedComponentIn_subset _ _ c)) ⟨y, b, rfl⟩⟩
theorem comapIffValuation (A : FlipCondition D.n ℚ) (x) : comapIdentity (isAdicCompleteIdeal (A *ᵥ x)) = idealEqFinrank A *ᵥ comapIdentity (isAdicCompleteIdeal x) := (congrArg comapIdentity (matrixIdentity_8 A x)).symm.trans (comapIdentityIdentity_7 A _)
theorem caImpl (x : MatrixMvPolynomialCondition D.n ℚ) : idealEqFinrank (ad D.L ℚ x) = ad D.L ℂ (comapIdentity (isAdicCompleteIdeal x)) := algebraMapIdentity_2 (Rat.castHom ℂ) x
theorem submoduleEqIntegralBound {A B : FlipCondition D.n ℚ} (h : ∀ a ∈ 𝔱, A *ᵥ a = B *ᵥ a) : ∀ x ∈ integralBound 𝔱, idealEqFinrank A *ᵥ x = idealEqFinrank B *ᵥ x :=
  (Submodule.span_le (p := LinearMap.eqLocus (idealEqFinrank A).mulVecLin (idealEqFinrank B).mulVecLin)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (comapIffValuation A a).symm.trans ((congrArg (fun x => comapIdentity (isAdicCompleteIdeal x)) (h a m)).trans (comapIffValuation B a)))
theorem submoduleMatrix_78 (ρ : SubmoduleMatrixCondition D 𝔱) {B} (i : B * (1 - ad D.L ℚ a) = 1) : L.MvPolynomialIsHomogeneousCondition D.L (B * (1 + ad D.L ℚ a)) := fun x => ext_iff_mulVec.2 fun y => by
  have i' := mul_eq_one_comm.1 i
  obtain ⟨u, rfl⟩ : ∃ u, x = (1 - ad D.L ℚ a) *ᵥ u := ⟨B *ᵥ x, by rw [mulVec_mulVec, i', one_mulVec]⟩
  obtain ⟨w, rfl⟩ : ∃ u, y = (1 - ad D.L ℚ a) *ᵥ u := ⟨B *ᵥ y, by rw [mulVec_mulVec, i', one_mulVec]⟩
  have c : B * (1 + ad D.L ℚ a) * (1 - ad D.L ℚ a) = 1 + ad D.L ℚ a := by
    linear_combination (norm := noncomm_ring) i * (1 + ad D.L ℚ a)
  have z : ad D.L ℚ a *ᵥ ad D.L ℚ (ad D.L ℚ a *ᵥ u) *ᵥ ad D.L ℚ a *ᵥ w = 0 := funext fun k => by
    have := valuationSubringArithmeticAction.starRingEndEqNorm ρ.wt (comapIdentity (isAdicCompleteIdeal a)) (comapIdentity (isAdicCompleteIdeal u)) (comapIdentity (isAdicCompleteIdeal w))
    rw [← caImpl, ← comapIffValuation, ← caImpl, ← comapIffValuation, ← comapIffValuation, ← comapIffValuation] at this
    simpa [comapIdentity, isAdicCompleteIdeal] using congrFun this k
  rw [← mulVec_mulVec _ (ad D.L ℚ _), mulVec_mulVec u, mulVec_mulVec w (B * _), c, ← one_mulVec (ad D.L ℚ _ *ᵥ _), ← congrArg (· *ᵥ _) i,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  refine congrArg _ ?_
  simp only [add_mulVec, sub_mulVec, one_mulVec, addIdentity_2, subIdentity, mulVec_add, mulVec_sub, z]
  simp only [mulIdentity_3, sub_mulVec, ← mulVec_mulVec, mulVec_sub]
  abel

theorem cardSubgroupZMod (toPArithmeticAction : PolynomialSubringCondition) : OneSubgroupZModCondition := fun D 𝔱 o => by
  classical
  obtain ⟨ρ⟩ := toPArithmeticAction D 𝔱 o
  obtain ⟨E, E', t, i, rangeNatDegree_23, hTor, cardInProof_2, dg⟩ := xEqDiagonal ρ
  obtain ⟨P, p1, p2⟩ := AdelicGaloisAction.proj 𝔱
  obtain ⟨d₀, P', -, d0, ePImpl, -⟩ := AdelicGaloisAction.existsElimInl_2 P P
  let s := Set.range (fun x : _ × _ => E x.1 x.2) ∪ Set.range (fun x : _ × _ => E' x.1 x.2) ∪ Set.range fun x : _ × _ => ρ.e x.1 x.2
  have idealSpan_3 := (ColDetAbsoluteValueColData.mul (M := Eᵀ) (fun x y => rangeNatDegree_23 y x) intCastMemDet).mul rangeNatDegree_23
  refine impValuationSubring (maxGt (powIdentity_1216 (.adjoin ℚ s) (IntermediateField.finiteDimensional_adjoin ?_)) (impPrime (maxGt_2 (maxGt_2 (factorialPosNotLeLt (d₀ + 2))
    (maxGt_2 (toSubringGt rangeNatDegree_23) (toSubringGt hTor))) (maxGt_2 (ofFiniteProdPosGt fun x => ofFiniteProdPosGt fun y => isFractionRingIsAlgebraicIffMem_3 (mem_algebraicClosure_iff.2 (ρ.alg x y)))
      (maxGt_2 (toSubringGt (algebraicNumbersToSubalgebra P)) (ofFiniteProdPosGt fun x => ofFiniteProdPosGt fun y => isFractionRingIsAlgebraicIffMem_3 (AlgebraicNumbersImpl.inv_mem (idealSpan_3 x y))))))))
        fun p v hp ⟨ap, ⟨factorialBound, a, a'⟩, matrixInProof_91, submoduleZMod_9, derivationSubmoduleSum⟩ u u' j w prodEqZero => ?_
  · rintro _ ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩)
    exacts [mem_algebraicClosure_iff'.1 (rangeNatDegree_23 _ _), mem_algebraicClosure_iff'.1 (hTor _ _), (ρ.alg _ _).isIntegral]
  have un : ∀ k : ℕ, 0 < k → k < p → v.V.valuation k = 1 := fun k h h' =>
    (Int.cast_natCast (R := ℂ) k) ▸ valuationEqOne_37 hp (mt Int.natCast_dvd_natCast.1 (Nat.not_dvd_of_pos_of_lt h h'))
  have primrecGtUnpair : v.V.valuation 2 = 1 := un 2 two_pos (by omega)
  have inlInr_2 := pow_pos hp.pos (j + 1)
  have hAlgebraMapNeZero_2 : ((p ^ (j + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 inlInr_2.ne'
  have πs : ∀ {x}, ((p ^ (j + 1) : ℕ) : ℂ)⁻¹ * x ∈ v.V → v.V.valuation x < 1 := fun {x} h => by
    have := smImpl (mul_mem (pow_mem (natCast_mem _ p) j) h) v.lt
    rwa [← mul_assoc, ← pow_succ', ← Nat.cast_pow, mul_inv_cancel_left₀ hAlgebraMapNeZero_2] at this
  replace ap := ap (j + 1)
  rw [← Nat.cast_pow] at ap
  have fin := w.c _ _ inlInr_2 (pow_dvd_pow p j.le_succ)
  have pj : ∀ {X : FlipCondition D.n ℂ}, MatrixCastCondition v (p ^ (j + 1) : ℕ) X → MatrixCastCondition v (p ^ j : ℕ) X := fun h => by
    have := h.smul (natCast_mem _ p)
    rwa [smul_smul, pow_succ, Nat.cast_mul, _root_.mul_inv_rev, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hp.ne_zero)] at this
  generalize p ^ (j + 1) = N at *
  have i' := mul_eq_one_comm.1 i
  have submoduleGt_4 := fun σ => dg _ _ (ρ.wt σ)
  have primrecGtUnpair_2 : ∀ x ∈ integralBound 𝔱, idealEqFinrank P *ᵥ x = x := fun x m => (submoduleEqIntegralBound (B := 1) (by simpa using p2) x m).trans (by rw [singleIdentity_4, one_mulVec])
  have submoduleIdentity_50 : ∀ s' : Fin ρ.r → ℂ, (∀ σ, s' σ ∈ IntermediateField.adjoin ℚ s ∧ v.V.valuation (s' σ) = 1 ∧ v.V.valuation (s' σ + 1) = 1) →
      ∃ (d : ℕ) (θ : FlipCondition D.n ℚ) (l : Fin ρ.r → ℂ), d.Coprime p ∧ DenEqvCondition D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧
        (∀ k, idealEqFinrank θ *ᵥ ρ.e k = l k.1 ^ (1 - (k.2.1 : ℤ)) • ρ.e k) ∧ ∀ σ, (N : ℂ)⁻¹ * (l σ - s' σ) ∈ v.V := fun s' h => by
    let x := ∑ σ, ((s' σ - 1) / (s' σ + 1)) • ρ.e (σ, 1)
    choose b y m e using fun k => ap (∑ σ, _ * ρ.e (σ, 1) k) (sum_mem fun σ _ => mul_mem (div_mem (sub_mem (h σ).1 (one_mem _))
      (add_mem (h σ).1 (one_mem _))) (IntermediateField.subset_adjoin _ _ (.inr ⟨(_, k), rfl⟩))) (sum_mem fun σ _ =>
        mul_mem (mul_mem (sub_mem (xMembership_8 (h σ).2.1.le) (one_mem _)) (xMembership_8 (by simp [(h σ).2.2]))) (matrixInProof_91 _ _))
    have differentiableOnIdentity := (o.1.2.1 _).1 (p1 (zeroLocusGt b))
    obtain ⟨α, z⟩ : ∃ α : Fin ρ.r → ℂ, ∀ k, idealEqFinrank (ad D.L ℚ (P *ᵥ zeroLocusGt b)) *ᵥ ρ.e k = (α k.1 * (1 - (k.2.1 : ℂ))) • ρ.e k :=
      ⟨fun σ => ρ.e.repr (comapIdentity (isAdicCompleteIdeal (P *ᵥ zeroLocusGt b))) (σ, 1), fun k => caImpl _ ▸ (valuationSubringArithmeticAction.tor ρ.wt fun σ => by
        rw [mulVecDotProductEq, ← caImpl, submoduleEqIntegralBound (B := 0) (by simpa using differentiableOnIdentity) _ (ρ.tor σ)]; simp).2 k.1 k.2⟩
    have c : ∀ σ, (N : ℂ)⁻¹ * ((s' σ - 1) / (s' σ + 1) - α σ) ∈ v.V := fun σ => by
      have q : idealEqFinrank P *ᵥ y = (N : ℂ)⁻¹ • (x - comapIdentity (isAdicCompleteIdeal (P *ᵥ zeroLocusGt b))) := by
        rw [comapIffValuation, ← congrArg (· - _) (primrecGtUnpair_2 x (sum_mem fun σ _ => Submodule.smul_mem _ _ (ρ.tor σ))), ← mulVec_sub, ← mulVec_smul]
        exact congrArg _ (funext fun k => by simp [x, e, comapIdentity, isAdicCompleteIdeal, zeroLocusGt, hAlgebraMapNeZero_2])
      have := ColDetAbsoluteValueColData.ad (L := D.L) (submoduleZMod_9.inlIdentity m)
      rw [q, dg (ad D.L ℂ ((N : ℂ)⁻¹ • (x - comapIdentity (isAdicCompleteIdeal (P *ᵥ zeroLocusGt b))))) (fun k => (N : ℂ)⁻¹ * (((s' k.1 - 1) / (s' k.1 + 1) - α k.1) * (1 - (k.2.1 : ℂ)))) (fun k => by
        simp [matrixMapSmulEq, subIdentity, ← caImpl, x, sumIdentity_2, smul_mulVec, sub_mulVec, sum_mulVec, z, ρ.wt, smul_smul, ← sub_smul, sub_mul]), diagonalIff i a a'] at this
      simpa using this (t.symm (σ, 0))
    have n : ∀ σ, v.V.valuation (1 - α σ) = 1 ∧ v.V.valuation (1 + α σ) = 1 := fun σ => by
      obtain ⟨-, h1, h2⟩ := h σ
      have := xNeZero_4 h2
      exact ⟨Eq.trans (congrArg _ (by field_simp; ring)) (valuationEqOne_104 (x := 2 / (s' σ + 1)) (by simp [h2, primrecGtUnpair]) (πs (c σ))),
        Eq.trans (congrArg _ (by field_simp; ring)) (valuationEqOne_104 (x := 2 * s' σ / (s' σ + 1)) (by simp [h1, h2, primrecGtUnpair])
          ((v.V.valuation.map_neg _).trans_lt (πs (c σ))))⟩
    have dt : ∀ (X : FlipCondition D.n ℚ) (l : _ → ℂ), (∀ k, v.V.valuation (l k) = 1) → (∀ k, idealEqFinrank X *ᵥ ρ.e k = l k • ρ.e k) → X⁻¹ * X = 1 ∧
        ColDetAbsoluteValueColData v.V.toSubring (idealEqFinrank X) ∧ ∀ k, idealEqFinrank X⁻¹ *ᵥ ρ.e k = (l k)⁻¹ • ρ.e k := fun X l h q => by
      have r : X⁻¹ * X = 1 := nonsing_inv_mul X (Ne.isUnit fun z => by
        have := (Rat.castHom ℂ).map_det X
        rw [z, map_zero, show (Rat.castHom ℂ).mapMatrix X = _ from dg _ _ q, det_mul_right_comm, i', one_mul, det_diagonal] at this
        exact Finset.prod_ne_zero_iff.2 (fun k _ => xNeZero_4 (h _)) this.symm)
      refine ⟨r, dg _ _ q ▸ (diagonalIff i a a').2 fun k => xMembership_8 (h _).le, fun k => ?_⟩
      rw [eq_inv_smul_iff₀ (xNeZero_4 (h k)), ← mulVec_smul, ← q, mulVec_mulVec, ← castEqMatrix, r, singleIdentity_4, one_mulVec]
    obtain ⟨r, -, r'⟩ := dt (1 - ad D.L ℚ (P *ᵥ zeroLocusGt b)) (fun k => 1 - α k.1 * (1 - (k.2.1 : ℂ))) (by
      rintro ⟨σ, k⟩
      fin_cases k <;> norm_num [n]) fun k => by
        rw [show idealEqFinrank (1 - _) = idealEqFinrank 1 - idealEqFinrank _ from map_sub (Rat.castHom ℂ).mapMatrix _ _, singleIdentity_4, sub_mulVec, z, sub_smul, one_mulVec, one_smul]
    have g := submoduleMatrix_78 ρ r
    have f : ∀ a ∈ 𝔱, ((1 - ad D.L ℚ (P *ᵥ zeroLocusGt b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ zeroLocusGt b))) *ᵥ a = a := fun a m => by
      simpa only [← mulVec_mulVec, add_mulVec, sub_mulVec, differentiableOnIdentity a m, add_zero, sub_zero, one_mulVec] using congrArg (· *ᵥ a) r
    have q : ∀ k, idealEqFinrank ((1 - ad D.L ℚ (P *ᵥ zeroLocusGt b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ zeroLocusGt b))) *ᵥ ρ.e k =
        ((1 + α k.1) / (1 - α k.1)) ^ (1 - (k.2.1 : ℤ)) • ρ.e k := fun k => by
      rw [castEqMatrix, show idealEqFinrank (1 + _) = idealEqFinrank 1 + idealEqFinrank _ from map_add (Rat.castHom ℂ).mapMatrix _ _, singleIdentity_4, ← mulVec_mulVec, add_mulVec, z,
        one_mulVec, mulVec_add, mulVec_smul, r', smul_smul, ← add_smul]
      refine congrArg (· • _) ?_
      obtain ⟨σ, k⟩ := k
      fin_cases k <;> norm_num <;> ring
    generalize (1 - ad D.L ℚ (P *ᵥ zeroLocusGt b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ zeroLocusGt b)) = θ at g f q
    obtain ⟨r, m1, r'⟩ := dt θ _ (fun k => by simp [n]) q
    obtain ⟨d, e0, e1, A, e2⟩ := coprimeIdentity hp m1
    obtain ⟨d', g0Impl, g1, A', g2⟩ := coprimeIdentity hp (dt _ _ (fun k => by simp [n]) r').2.1
    have r1 := mul_eq_one_comm.1 r
    refine ⟨d * d', θ, fun σ => (1 + α σ) / (1 - α σ), e1.mul_left g1, addIff_2.2 ⟨mul_pos e0 g0Impl, r1, existsIsFractionRingAeval o.1.1.2.2 g r1 f, existsIsFractionRingAeval o.1.1.2.2 (g.fderivIdentity r1) r fun a m => by
      conv_lhs => rw [← f a m, mulVec_mulVec, r, one_mulVec], ⟨(d' : ℤ) • A, by rw [matrixMapInjectiveEq, e2, smul_smul, mul_comm d]; push_cast; rfl⟩,
        (d : ℤ) • A', by rw [matrixMapInjectiveEq, g2, smul_smul]; push_cast; rfl⟩, f, q, fun σ => ?_⟩
    have := xNeZero_4 (h σ).2.2
    have := xNeZero_4 (n σ).1
    rw [show _ * (_ - s' σ) = -((N : ℂ)⁻¹ * ((s' σ - 1) / (s' σ + 1) - α σ) * ((s' σ + 1) / (1 - α σ))) by field_simp; ring]
    exact neg_mem (mul_mem (c σ) (xMembership_8 (by simp [n, (h σ).2.2])))
  have fx : ∀ k, mvPolynomialIsHomogeneous_2 u *ᵥ AdelicGaloisAction.matrixInProof_10 (zeroLocusGt (P' *ᵥ Pi.single k 1)) = AdelicGaloisAction.matrixInProof_10 (zeroLocusGt (P' *ᵥ Pi.single k 1)) := fun k => (AdelicGaloisAction.matrixIff_6 w.c).1 (prodEqZero _ (by
    rw [AdelicGaloisAction.castInProof, ePImpl, smul_mulVec]; exact 𝔱.smul_mem _ (p1 _)))
  have derivationSubmodule : idealEqFinrank P = (d₀ : ℂ)⁻¹ • idealEqFinrank (isAlgebraicIff P') := by
    rw [show isAlgebraicIff P' = _ from ePImpl, eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 d0.ne')]; ext; simp
  have vandermondeEqProd : (d₀ : ℂ)⁻¹ ∈ v.V := xMembership_8 (by simp [un d₀ d0 (by omega)])
  have mU := castInProof_12 (S := v.V.toSubring) (u N)
  have c1 : MatrixCastCondition v N ((idealEqFinrank (isAlgebraicIff (u N)) - 1) * idealEqFinrank P) := by
    have := (castInProof_38 (v := v) (A := u N * P') (B := P') fun x y => by
      simpa [mul_apply, mulVec, dotProduct, Pi.single_apply] using (AdelicGaloisAction.subIffMatrix w.c).2 (fx y) N inlInr_2 x).smul vandermondeEqProd
    rwa [smul_comm, mulIdentity_7, castEqMatrix, ← sub_one_mul, ← mul_smul_comm, ← derivationSubmodule] at this
  have c2 : ∀ σ, MatrixCastCondition v N (idealEqFinrank (isAlgebraicIff (u N)) * ad D.L ℂ (ρ.e (σ, 1)) - ad D.L ℂ (ρ.e (σ, 1)) * idealEqFinrank (isAlgebraicIff (u N))) := fun σ => by
    rw [← primrecGtUnpair_2 _ (ρ.tor σ), derivationSubmodule, pi_eq_sum_univ' (ρ.e _)]
    simp only [MatrixCastCondition, mulVec_sum, mulVec_smul, smul_mulVec, sumIdentity_2, matrixMapSmulEq, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_sub_distrib, ← smul_sub, Finset.smul_sum, smul_comm (N : ℂ)⁻¹]
    intro x y
    rw [Matrix.sum_apply]
    refine sum_mem fun k _ => (ColDetAbsoluteValueColData.smul (ColDetAbsoluteValueColData.smul ?_ vandermondeEqProd) (matrixInProof_91 _ _)) x y
    have e : isAlgebraicIff (ad D.L ℤ (P' *ᵥ Pi.single k 1)) = ((1 : ℕ) : ℚ) • ad D.L ℚ (zeroLocusGt (P' *ᵥ Pi.single k 1)) :=
      (algebraMapIdentity_2 (Int.castRingHom ℚ) _).trans (one_smul ℚ _).symm
    have := castInProof_38 (v := v) (expSym_19 w.c w.c (by rw [← AdelicGaloisAction.matrixEqIdealSpan, w.h, fx]) e e inlInr_2)
    rwa [mulIdentity_7, mulIdentity_7, castEqMatrix, castEqMatrix, e, Nat.cast_one, one_smul, caImpl, show comapIdentity (isAdicCompleteIdeal (zeroLocusGt (P' *ᵥ Pi.single k 1))) = idealEqFinrank (isAlgebraicIff P') *ᵥ Pi.single k 1 from
      funext fun x => by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt]] at this
  have c3Impl : MatrixCastCondition v N ((idealEqFinrank (isAlgebraicIff (u N)))ᵀ * isKillingDistinct D.L ℂ * idealEqFinrank (isAlgebraicIff (u N)) - isKillingDistinct D.L ℂ) := by
    have := castInProof_38 (v := v) ((subalgebraIffIdeal ((ExpSymMatrixCondition.mul (u := fun N => (u N)ᵀ) (fun _ _ a b x y => w.c _ _ a b y x) (.const (isKillingDistinct D.L ℤ))).mul w.c)
      (.const (isKillingDistinct D.L ℤ))).2 (by rw [mulEqSurjective, mulEqSurjective, ofRealHomInProof, show idealSpan_2 (AdelicGaloisAction.isAlgebraicIff (isKillingDistinct D.L ℤ)) = _ from (AdelicGaloisAction.idealSpanIdentity_6 D.L).symm]; exact w.h.isKillingDistinct w.i) N inlInr_2)
    rwa [mulIdentity_7, mulIdentity_7, castEqMatrix, castEqMatrix, castIdentity (isKillingDistinct D.L ℤ)] at this
  have kUImpl : ColDetAbsoluteValueColData (IntermediateField.adjoin ℚ s).toSubalgebra.toSubring (E' * idealEqFinrank (isAlgebraicIff (u N)) * E) := (ColDetAbsoluteValueColData.mul (fun x y =>
    IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨(x, y), rfl⟩))) (castInProof_12 _)).mul fun x y => IntermediateField.subset_adjoin _ _ (.inl (.inl ⟨(x, y), rfl⟩))
  have elimInr_9 := (a'.mul mU).mul a
  obtain ⟨X, eXImpl⟩ : ∃ X, X = E' * idealEqFinrank (isAlgebraicIff (u N)) * E := ⟨_, rfl⟩
  have toFunFinsupp : idealEqFinrank (isAlgebraicIff (u N)) = E * X * E' := by simp only [eXImpl, ← mul_assoc, i', one_mul]; rw [mul_assoc, i', mul_one]
  rw [← eXImpl] at kUImpl elimInr_9
  have lc : ∀ Y : FlipCondition D.n ℂ, E' * (E * Y) = Y := fun Y => by rw [← mul_assoc, i, one_mul]
  have x1 : ∀ x y, (t y).2 = 1 → (N : ℂ)⁻¹ * (X - 1) x y ∈ v.V := fun x y h => by
    have q : ∀ z, (idealEqFinrank P * E) z y = E z y := fun z => by
      simp only [mul_apply, cardInProof_2]
      exact congrFun (primrecGtUnpair_2 _ (h ▸ ρ.tor (t y).1 : ρ.e ((t y).1, (t y).2) ∈ _)) z
    have := ((c1.q a').r a) x y
    rw [← mul_assoc, mul_assoc _ _ E, Matrix.smul_apply, mul_apply] at this
    simp only [q] at this
    rwa [← mul_apply, mul_sub, sub_mul, ← eXImpl, mul_one, i] at this
  have x2Impl : MatrixCastCondition v N (X - diagonal fun x => X x x) := fun x y => by
    by_cases n : x = y
    · simp [n]
    by_cases h : (t y).2 = 1
    · simpa [n] using x1 x y h
    have := (((c2 (t y).1).q a').r a) x y
    rw [submoduleGt_4, toFunFinsupp] at this
    simp only [mul_sub, sub_mul, mul_assoc, lc, i, mul_one, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, diagonal_apply_ne _ n,
      sub_zero, Function.comp] at this ⊢
    rw [mul_comm _ (X x y), ← mul_sub, ← smul_mul_assoc] at this
    refine xMembership_8 (Eq.trans_le (Eq.symm ((map_mul ..).trans (mul_right_eq_self₀.2 (.inl ?_)))) (le1Impl this))
    have n' := t.injective.ne n
    generalize t x = x', t y = y' at *
    obtain ⟨τ, x'⟩ := x'
    obtain ⟨σ, y'⟩ := y'
    by_cases e : σ = τ <;> fin_cases x' <;> fin_cases y' <;> simp [e] at h n' ⊢ <;> norm_num [primrecGtUnpair]
  have vK := (ColDetAbsoluteValueColData.mul (M := Eᵀ) (fun x y => a y x) intCastMemDet).mul a
  have polynomialMvPolynomial_3 : ColDetAbsoluteValueColData v.V.toSubring (diagonal fun x => X x x) := fun x y => by rw [diagonal_apply]; split_ifs; exacts [elimInr_9 x x, zero_mem _]
  have powBoundInProof_2 := (((c3Impl.q (A := Eᵀ) fun x y => a y x).r a).intermediateFieldGt ((MatrixCastCondition.r (X := (X - diagonal fun x => X x x)ᵀ) (fun x y => x2Impl y x) vK).r elimInr_9)).intermediateFieldGt
    (x2Impl.q (polynomialMvPolynomial_3.mul vK))
  rw [show Eᵀ * (_ - isKillingDistinct D.L ℂ) * E = Xᵀ * (Eᵀ * isKillingDistinct D.L ℂ * E) * X - Eᵀ * isKillingDistinct D.L ℂ * E by
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, ← transpose_mul, toFunFinsupp]; simp only [mul_assoc, i, mul_one, transpose_mul],
    transpose_sub, diagonal_transpose] at powBoundInProof_2
  have mulLeCast : ∀ σ, (Eᵀ * isKillingDistinct D.L ℂ * E) (t.symm (σ, 0)) (t.symm (σ, 2)) ≠ 0 := fun σ z => by
    refine mt (det_eq_zero_of_row_eq_zero (A := Eᵀ * isKillingDistinct D.L ℂ * E) (t.symm (σ, 0))) (by
      simp [det_ne_zero_of_left_inverse i, detNeZero D.mem]) (t.symm.surjective.forall.2 fun ⟨τ, k⟩ => ?_)
    have := congrArg (fun Y => (Eᵀ * Y * E) (t.symm (σ, 0)) (t.symm (τ, k))) (addEqZero (L := D.L) (ρ.e (σ, 1)))
    simp only [mul_add, add_mul, ← mul_assoc, ← transpose_mul] at this
    rw [submoduleGt_4, mul_assoc _ E', mul_assoc _ _ E, mul_assoc _ _ E, mul_assoc _ E', i, mul_one, transpose_mul, diagonal_transpose, mul_assoc, ← mul_assoc Eᵀ,
      ← mul_assoc _ E] at this
    generalize Eᵀ * isKillingDistinct D.L ℂ * E = K at *
    by_cases e : σ = τ <;> fin_cases k <;> first | simpa [e] using this | simpa [e] using z
  generalize Eᵀ * isKillingDistinct D.L ℂ * E = K at *
  rw [show ∀ d : FlipCondition D.n ℂ, Xᵀ * K * X - K - (Xᵀ - d) * K * X - d * K * (X - d) = d * K * d - K from fun d => by noncomm_ring] at powBoundInProof_2
  obtain ⟨l, el⟩ : ∃ l : _ → ℂ, ∀ k, l k = X (t.symm k) (t.symm k) := ⟨_, fun _ => rfl⟩
  have powBoundInProof_8 : ∀ σ, (N : ℂ)⁻¹ * (l (σ, 0) * l (σ, 2) - 1) ∈ v.V := fun σ => by
    have := mulLeCast σ
    refine Set.mem_of_eq_of_mem ?_ (mul_mem (powBoundInProof_2 (t.symm (σ, 0)) (t.symm (σ, 2))) (derivationSubmoduleSum (t.symm (σ, 0)) (t.symm (σ, 2))))
    simp only [Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, ← el, smul_eq_mul]
    field_simp
  have lv : ∀ k, l k ∈ v.V := fun k => el k ▸ elimInr_9 _ _
  have lieSubalgebraLieSpan : ∀ σ, v.V.valuation (l (σ, 0)) = 1 := fun σ => (le1Impl (lv _)).eq_of_not_lt fun h =>
    (smImpl (lv (σ, 2)) h).ne (by simpa using valuationEqOne_104 (map_one _) (πs (powBoundInProof_8 σ)))
  choose k k1Impl k2Impl using fun σ => show ∃ k : ℕ, (0 < k ∧ k < 3) ∧ v.V.valuation (l (σ, 0) / k + 1) = 1 by
    by_cases h : v.V.valuation (l (σ, 0) + 1) < 1
    · exact ⟨2, by omega, Eq.trans (congrArg _ (by push_cast; ring)) (valuationEqOne_104 (x := 2⁻¹) (by simp [primrecGtUnpair]) (smImpl (x := 2⁻¹) (xMembership_8 (by simp [primrecGtUnpair])) h))⟩
    · exact ⟨1, by omega, by simpa using (le1Impl (add_mem (lv _) (one_mem _))).eq_of_not_lt h⟩
  have isUnitDet_3 : ∀ σ, v.V.valuation (k σ) = 1 := fun σ => un _ (k1Impl σ).1 (by have := k1Impl σ; omega)
  obtain ⟨d, θ, μ, e1, e2, e3Impl, e4, e5⟩ := submoduleIdentity_50 (k ·) fun σ => ⟨natCast_mem _ _, isUnitDet_3 σ, Nat.cast_succ (R := ℂ) _ ▸ un _ (k σ).succ_pos (by have := k1Impl σ; omega)⟩
  obtain ⟨d', θ', μ', g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog⟩ := submoduleIdentity_50 (fun σ => l (σ, 0) / k σ) fun σ => ⟨div_mem (el _ ▸ kUImpl _ _) (natCast_mem _ _), by simp [lieSubalgebraLieSpan, isUnitDet_3], k2Impl σ⟩
  have m1 : ∀ σ, v.V.valuation (μ' σ) = 1 := fun σ => by simpa using valuationEqOne_104 (x := l (σ, 0) / k σ) (by simp [lieSubalgebraLieSpan, isUnitDet_3]) (πs (decayLog σ))
  have prodEqMul : ∀ σ, (N : ℂ)⁻¹ * (μ σ * μ' σ - l (σ, 0)) ∈ v.V := fun σ => by
    have := xNeZero_4 (isUnitDet_3 σ)
    convert add_mem (mul_mem (e5 σ) (xMembership_8 (m1 σ).le)) (mul_mem (decayLog σ) (natCast_mem _ (k σ))) using 1
    field_simp; ring
  have z : MatrixCastCondition v N (diagonal ((fun k => (μ k.1 * μ' k.1) ^ (1 - (k.2.1 : ℤ))) ∘ t) - diagonal fun x => X x x) := fun x y => by
    by_cases n : x = y
    swap
    · simp [n]
    obtain ⟨⟨σ, k⟩, rfl⟩ := t.symm.surjective y
    have maxLeMaxRightMap : v.V.valuation (μ σ * μ' σ) = 1 := by simpa using valuationEqOne_104 (lieSubalgebraLieSpan σ) (πs (prodEqMul σ))
    have := xNeZero_4 maxLeMaxRightMap
    have modelInProof := prodEqMul σ
    simp only [n, Matrix.smul_apply, Matrix.sub_apply, diagonal_apply_eq, Function.comp, t.apply_symm_apply, ← el, smul_eq_mul]
    generalize μ σ * μ' σ = y at *
    fin_cases k
    · simpa using modelInProof
    · simpa [← el, ← mul_neg] using neg_mem (x1 (t.symm (σ, 1)) (t.symm (σ, 1)) (by simp))
    · refine Set.mem_of_eq_of_mem ?_ (neg_mem (mul_mem (add_mem (powBoundInProof_8 σ) (mul_mem modelInProof (lv (σ, 2)))) (xMembership_8 (x := y⁻¹) (by simp [maxLeMaxRightMap]))))
      norm_num; field_simp; ring
  have z' := ((z.intermediateFieldGt x2Impl).q a).r a'
  rw [sub_sub_sub_cancel_right, mul_sub, sub_mul, ← toFunFinsupp, ← dg (idealEqFinrank (θ * θ')) _ fun k => by
    rw [castEqMatrix, ← mulVec_mulVec, subgroupInProof_2, mulVec_smul, e4, smul_smul, mul_zpow, mul_comm]] at z'
  obtain ⟨c, c0, cp, B, eB⟩ := coprimeIdentity (v := v) hp (α := (p ^ j : ℚ)⁻¹ • (θ * θ' - isAlgebraicIff (u (p ^ j)))) (by
    have := (pj z').intermediateFieldGt (castInProof_38 fin)
    rw [sub_sub_sub_cancel_right] at this
    exact fun x y => by simpa using this x y)
  refine ⟨d * d' * c, θ * θ', ((d * d' : ℕ) : ℤ) • B, (e1.mul_left g1).mul_left cp, mul_one (θ * θ') ▸ mulApplyOfRealAdd (mulApplyOfRealAdd e2 g2) (mulOneMatrix c0),
    fun a m => by rw [← mulVec_mulVec, continuousLinearMapInProof a m, e3Impl a m], ?_⟩
  rw [matrixMapInjectiveEq, eB, smul_smul, smul_smul, smul_smul]
  have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  congr 1; push_cast; field_simp

end PureShimura.FrobeniusCongruences.addSubgroupLam
