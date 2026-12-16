import P.IntegralShimuraModels.FrobeniusCongruences.CastIdentity
import P.IntegralShimuraModels.FrobeniusCongruences.ToSubringNatCastMem

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.FrobeniusCongruences.addSubgroupLam
open Matrix PureShimura.GradedRingModels PureShimura.HeckeFrobenius PureShimura.L
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv ContainsSpecialLinearImpl isAlgebraicIff idealEqFinrank algebraicIndependentEqZero DimFinrankCondition)
open PureShimura.IntegralExpansions
open AdelicGaloisAction (ExpSymMatrixCondition mvPolynomialIsHomogeneous_2 idealSpan_2 mulEqSurjective ofRealHomInProof mapMatrixEqMul submonoidDepCondition existsNumMatrix subalgebraIffIdeal idealSpanIff idealSpanIdentity idealSpanEqOne injectiveIdealSpan)
theorem cardCardFin {F : ℕ → ℕ} (G : PureShimuraBounds.submoduleCompletion F) (toPArithmeticAction : PureShimuraBounds.M.PolynomialSubringCondition F) (fkImpl : PureShimuraBounds.M.ContainsSpecialLinearExistsSingle F) : PureShimuraBounds.M.OneSubgroupZModCondition (PureShimuraBounds.casesZero F) := fun D 𝔱 R o factorialBoundIdentity => by
  classical
  have ch := G.subMemSubmodule factorialBoundIdentity.1.1
  have nR : Fintype.card (Fin D.n) ≤ F R := ((Fintype.card_fin _).trans_le factorialBoundIdentity.1.2.1.1).trans ch.2.1
  obtain ⟨ρ, -, -, starIdentity_2, -⟩ := toPArithmeticAction D 𝔱 R o factorialBoundIdentity
  replace starIdentity_2 : ∀ x y, PureShimuraBounds.IsAlgebraicSubringCondition (F R) (ρ.e x y) := fun x y => starIdentity_2 x (y, ())
  obtain ⟨E, E', t, i, -, -, cardInProof_2, dg⟩ := xEqDiagonal ρ
  obtain ⟨P, d₀, P', p1, p2, d0, d1, ePImpl⟩ := PureShimuraBounds.M.castIdentity_27 G factorialBoundIdentity.1.1 factorialBoundIdentity.1.2.1.1 factorialBoundIdentity.2.2.2
  replace ePImpl : AdelicGaloisAction.isAlgebraicIff P' = (d₀ : ℚ) • P := ePImpl
  let s := {z : ℂ | PureShimuraBounds.IsAlgebraicSubringCondition (F (F R)) z}
  have rangeNatDegree_23 : ∀ x y, PureShimuraBounds.IsAlgebraicSubringCondition (F R) (E x y) := fun x y => cardInProof_2 x y ▸ starIdentity_2 _ _
  have hTor := G.instInvMatrix rangeNatDegree_23 i nR
  have idealSpan_3 := G.valuationSubringGtMul (G.valuationSubringGtMul (E := Eᵀ) (E' := isKillingDistinct D.L ℂ) (fun x y => rangeNatDegree_23 y x) (fun x y => PureShimuraBounds.AckLeAckLtAckRightTheory.subringInProof_14 (PureShimuraBounds.M.detBound_3 G factorialBoundIdentity.1 x y) (by omega)) nR)
    (E' := E) (fun x y => (rangeNatDegree_23 x y).up) (by omega)
  refine PureShimuraBounds.M.withReducibleLeRfl_3 (PureShimuraBounds.M.maxGt (fkImpl.algebraMapEqSingle (F (F R))) (PureShimuraBounds.M.impPrime (PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.toSubringGt rangeNatDegree_23) (PureShimuraBounds.M.toSubringGt hTor))
    (PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.ofFiniteProdPosGt fun x => PureShimuraBounds.M.ofFiniteProdPosGt fun y => PureShimuraBounds.M.isFractionRingIsAlgebraicIffMem_2 (starIdentity_2 x y))
      (PureShimuraBounds.M.ofFiniteProdPosGt fun x => PureShimuraBounds.M.ofFiniteProdPosGt fun y => PureShimuraBounds.M.isFractionRingIsAlgebraicIffMem_2 (PureShimuraBounds.AckLeAckLtAckRightTheory.subringFderivIdentity (idealSpan_3 x y)))))))
        fun p v hp factorialBound ⟨algebraMapEqSingle, ⟨a, a'⟩, matrixInProof_91, derivationSubmoduleSum⟩ u u' j w prodEqZero => ?_
  replace factorialBound : d₀ < p ∧ 3 < p := by omega
  have ap : ∀ j : ℕ, ∀ x ∈ IntermediateField.adjoin ℚ s, x ∈ v.V → ∃ k : ℤ, ∃ y ∈ v.V, x = k + p ^ j * y := fun j => by
    induction j with
    | zero => exact fun x _ m => ⟨0, x, m, by simp⟩
    | succ j r =>
      intro x m m'
      obtain ⟨k, y, q, e⟩ := algebraMapEqSingle x m m'
      obtain ⟨k', y', q', e'⟩ := r y (Set.mem_of_eq_of_mem (eq_div_of_mul_eq (Nat.cast_ne_zero.2 hp.ne_zero) (by rw [e]; ring))
        (div_mem (sub_mem m (intCast_mem _ k)) (natCast_mem _ p))) q
      exact ⟨k + p * k', y', q', by rw [e, e']; push_cast; ring⟩
  have s1 : ∀ z, PureShimuraBounds.IsAlgebraicSubringCondition (F (F R)) z → z ∈ IntermediateField.adjoin ℚ s := fun z h => IntermediateField.subset_adjoin ℚ s h
  clear ch d1 nR
  have un : ∀ k : ℕ, 0 < k → k < p → v.V.valuation k = 1 := fun k h h' =>
    (Int.cast_natCast (R := ℂ) k) ▸ valuationEqOne_37 hp (mt Int.natCast_dvd_natCast.1 (Nat.not_dvd_of_pos_of_lt h h'))
  have derivationSubmodule : idealEqFinrank P = (d₀ : ℂ)⁻¹ • idealEqFinrank (isAlgebraicIff P') := by
    rw [show isAlgebraicIff P' = _ from ePImpl, eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 d0.ne')]; ext; simp
  have vandermondeEqProd : (d₀ : ℂ)⁻¹ ∈ v.V := xMembership_8 (by simp [un d₀ d0 factorialBound.1])
  have submoduleZMod_9 : ColDetAbsoluteValueColData v.V.toSubring (idealEqFinrank P) := by rw [derivationSubmodule]; exact (castInProof_12 P').smul vandermondeEqProd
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
      (add_mem (h σ).1 (one_mem _))) (s1 _ ((starIdentity_2 _ k).up (G.auxTerm _)))) (sum_mem fun σ _ =>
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
    s1 _ (hTor x y)) (castInProof_12 _)).mul fun x y => s1 _ ((rangeNatDegree_23 x y).up (G.auxTerm _))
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
