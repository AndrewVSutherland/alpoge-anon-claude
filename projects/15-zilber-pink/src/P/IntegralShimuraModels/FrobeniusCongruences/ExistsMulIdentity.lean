import P.IntegralShimuraModels.FrobeniusCongruences.DetBound
import P.IntegralShimuraModels.FrobeniusCongruences.SubgroupEquivEval

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusCongruences.addSubgroupLam
open Matrix PureShimura.GradedRingModels PureShimura.HeckeFrobenius PureShimura.L
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv ContainsSpecialLinearImpl isAlgebraicIff idealEqFinrank algebraicIndependentEqZero DimFinrankCondition)
open PureShimura.IntegralExpansions

open IsLocalRing in
theorem existsMulIdentity {F : ℕ → ℕ} (grImpl : PureShimuraBounds.submoduleCompletion F) (f3Impl : AdelicGaloisAction.hscalarImpl) (topEquivFin : ZModPrimeCondition) (c3Impl : PrimeZModCondition_9) (topSubmodule : PureShimuraBounds.M.ValuationPrimesSubmoduleCondition F) : PureShimuraBounds.M.mulIdentityEqMatrix (PureShimuraBounds.casesZero F) := fun D 𝔱 ρ M R sd submoduleInProof_2 lv => by
  classical
  obtain ⟨E, E', t, i, -, -, cardInProof_2, dg⟩ := xEqDiagonal ρ
  have hCastEqDiagonal := dg _ _ ρ.cenImpl.2.2
  have am : ∀ {S : Subring ℂ}, ColDetAbsoluteValueColData S E → ColDetAbsoluteValueColData S E' → ∀ σ, ρ.a σ ∈ S := fun a a' σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (diagonalIff i a a').1 (hCastEqDiagonal ▸ castIdentity ρ.ω ▸ castInProof_12 ρ.ω) _
    rwa [t.apply_symm_apply] at this
  have := grImpl.subMemSubmodule sd.1
  obtain ⟨M0, M3Impl, CoreConditionGeneralPosition⟩ := id lv
  have nn : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le sd.2.1.1
  have toNNRealInProof : ∀ x y, PureShimuraBounds.IsAlgebraicSubringCondition R (E x y) := fun x y => cardInProof_2 x y ▸ submoduleInProof_2.2.2.1 _ (x, ())
  have hToNNRealIdentity_2 := grImpl.instInvMatrix toNNRealInProof i nn
  have mulBoundInProof : ∀ σ, PureShimuraBounds.IsAlgebraicSubringCondition (F (F (F R))) (ρ.a σ) := fun σ => by
    have := grImpl.valuationSubringGtMul (grImpl.valuationSubringGtMul hToNNRealIdentity_2 (E' := idealEqFinrank (isAlgebraicIff ρ.ω)) (fun x y => (PureShimuraBounds.M.pNeNatDegree_3 (submoduleInProof_2.2.2.2 x y)).up) (by omega)) (fun x y => (toNNRealInProof x y).up) (by omega)
      (by omega) (t.symm (σ, 0)) (t.symm (σ, 0))
    rwa [castIdentity, hCastEqDiagonal, ← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one, diagonal_apply_eq, Function.comp, t.apply_symm_apply] at this
  intro p hp d V l σ
  obtain ⟨v, rfl⟩ : ∃ v : valuationSubringInProof p, v.V = V := ⟨⟨V, l⟩, rfl⟩
  have mv : ∀ {b z}, PureShimuraBounds.IsAlgebraicSubringCondition b z → b < p → z ∈ v.V := fun h o => PureShimuraBounds.M.isFractionRingIsAlgebraicIffMem h p hp o _ l
  have factorialBound : M < p := by omega
  have a : ColDetAbsoluteValueColData v.V.toSubring E := fun x y => mv (toNNRealInProof x y) (by omega)
  have a' : ColDetAbsoluteValueColData v.V.toSubring E' := fun x y => mv (hToNNRealIdentity_2 x y) (by omega)
  have k := mv (PureShimuraBounds.AckLeAckLtAckRightTheory.subringFderivIdentity (grImpl.analyticAtGtDet (PureShimuraBounds.M.ofNatLeAbsSumLeSumAbs grImpl sd) (by omega))) (by omega)
  have u := fun σ τ => mv (PureShimuraBounds.AckLeAckLtAckRightTheory.subringFderivIdentity (grImpl.leSuccSubring (mulBoundInProof σ) (mulBoundInProof τ))) (by omega)
  have sp : ∀ j (A B : FlipCondition D.n ℂ), (∀ s ∈ algebraMapIffMul '' (D.subMembership M : Set (memPts D.n)), ColDetAbsoluteValueColData v.V.toSubring (A * idealEqFinrank s * B)) →
      ColDetAbsoluteValueColData v.V.toSubring (A * idealEqFinrank (ad D.L ℚ (Pi.single j 1)) * B) := fun j A B h x y => by
    obtain ⟨S, c, m, q⟩ := topSubmodule D M R sd lv submoduleInProof_2.1.2.1 j
    rw [q, show idealEqFinrank (∑ γ ∈ S, c γ • algebraMapIffMul γ) = ∑ γ ∈ S, (c γ : ℂ) • idealEqFinrank (algebraMapIffMul γ) from (map_sum (Rat.castHom ℂ).mapMatrix _ _).trans
      (Finset.sum_congr rfl fun γ _ => Matrix.ext fun _ _ => Rat.cast_mul _ _), Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    refine sum_mem fun γ w => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    exact (h _ ⟨γ, (m γ w).1, rfl⟩).smul (mv (PureShimuraBounds.M.pNeNatDegree_3 (m γ w).2) (by omega)) x y
  have := Nat.le_of_dvd M0 M3Impl
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using smImpl m h
  refine ⟨fun G _ μ Γ g r => ?_, fun _ d η η' δ co h e c ⟨⟨j, hk⟩, f, q, w⟩ => ?_⟩
  · have auxTerm : ∀ g, μ g⁻¹ = (μ g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
    refine ⟨fun β h => ⟨Set.mem_preimage.2 (auxTerm β ▸ eqvIffEqvMem k h), fun γ m => ?_, by_contra fun n => eqvIffToSubring k h fun j => sp j _ _ ?_⟩, ?_⟩
    · obtain ⟨γ', b, e⟩ := (g γ).1 m
      exact Set.mem_preimage.2 (by rw [map_mul, e]; exact mulMembership_6 f3Impl M3Impl b h)
    · rintro _ ⟨γ, m, rfl⟩
      obtain ⟨x, e⟩ := r γ m
      obtain ⟨γ', -, b⟩ := (g _).1 (by_contra fun o => n ⟨x, (g x).2 ⟨γ, m, e⟩, o⟩)
      rw [map_mul, map_mul, auxTerm, e] at b
      rw [← castEqMatrix, ← castEqMatrix]
      exact (congrArg (fun X => ColDetAbsoluteValueColData _ (idealEqFinrank X)) b).mpr (castInProof_12 _)
    have := Fact.mk hp
    have := charPIsLocalRing (v := v) hp
    let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
    let a₀ := fun τ => (⟨_, am a a' τ⟩ : v.V)
    let E₀ : FlipCondition D.n v.V := of fun x y => ⟨_, a x y⟩
    let E₁ : FlipCondition D.n v.V := of fun x y => ⟨_, a' x y⟩
    have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
    have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
    have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (hCastEqDiagonal.trans (by
      simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
    have detBound : ∀ (R : Type) [CommRing R], (isKillingDistinct D.L R).det = (isKillingDistinct D.L ℤ).det := fun R _ => (Int.cast_det _).symm
    obtain ⟨W, w1Impl, w2Impl, submoduleExpSym⟩ := xMemW_4 ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
      (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
      (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
      ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
        have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
          nu (sub_ne_zero.2 (ρ.cenImpl.1.ne n)) (u _ _) ((isLocalRingIffValuation (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
        exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
      (castIdentity_12 ρ _) (fun z => nu (detNeZero D.mem) k (by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((detBound _).symm.trans z)
        rw [detBound, e, Int.cast_mul, Int.cast_natCast]; exact smImpl (intCast_mem _ m) l))
    obtain ⟨ln, S, s1, s2⟩ := c3Impl _ p _ W (by omega) matrixCastEq w1Impl w2Impl
    have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have matrixInProof_58 : ∀ {B B' : FlipCondition D.n ℤ} {β β'}, isAlgebraicIff B = (p : ℚ) • β → isAlgebraicIff B' = (p : ℚ) • β' → isAlgebraicIff (Bᵀ * isKillingDistinct D.L ℤ * B') = (p ^ 2 : ℚ) • (βᵀ * isKillingDistinct D.L ℚ * β') :=
      fun {B B' β β'} e e' => by
        rw [mulIdentity_7, mulIdentity_7, show isAlgebraicIff Bᵀ = (isAlgebraicIff B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, pow_two]; rfl
    let subalgebraInProof_5 := fun β s => μ β ∈ ρ.H v.V p M σ ∧ ∃ B, isAlgebraicIff B = (p : ℚ) • μ β ∧ expSym (p ^ 2) (Bᵀ * isKillingDistinct D.L ℤ * B) 0 ∧
      ∃ u : MatrixMvPolynomialCondition D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u
    have A : ∀ β, μ β ∈ ρ.H v.V p M σ → ∃ s ∈ S, subalgebraInProof_5 β s := fun β h => by
      obtain ⟨b, -, -, e, n⟩ := eqvIff.1 h
      obtain ⟨-, b1Impl, b2Impl, -, ⟨B, eB⟩, -⟩ := addIff_2.1 b
      have o : Bᵀ * isKillingDistinct D.L ℤ * B = (p : ℤ) ^ 2 • isKillingDistinct D.L ℤ := injectiveInProof_5 (by rw [matrixInProof_58 eB eB, L.MvPolynomialIsHomogeneousCondition.isKillingDistinct b2Impl.1 b1Impl, matrixMapInjectiveEq]; push_cast; rfl)
      let x := fun j i => (B i j : ZMod p)
      have x0 : ∀ j j', x j ⬝ᵥ isKillingDistinct D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
        simpa [mul_apply, mulVec, dotProduct, isKillingDistinct, x, -zsmul_eq_mul] using congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
      have eCImpl : B.map Int.cast = (p : ℂ) • idealEqFinrank (μ β) := (castIdentity B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp)
      have cardSubmodule : ∀ j, x j ∈ W := fun j => submoduleExpSym _ (funext fun y => by
        have := (isLocalRingIffValuation ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
          have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : FlipCondition D.n ℂ) =
              (p : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * idealEqFinrank (μ β) : FlipCondition D.n ℂ) := by
            rw [← mul_smul_comm, ← eCImpl, sub_mul, smul_mul_assoc, one_mul]
          simpa [mul_apply, a₀] using congrFun₂ this y j)) (smImpl (e y j) l))
        simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
      obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
        rw [← mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * idealEqFinrank (μ β) y j by simpa [e] using congrFun₂ eCImpl y j)]
        exact intCast_mem _ _
      obtain ⟨s, m, c, e⟩ := s2 _ (cardSubmodule j) (x0 j j) x1
      choose c' e' using fun j' => ln _ (cardSubmodule j) _ (cardSubmodule j') x1 (x0 j j) (x0 j j') (x0 j' j')
      have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      exact ⟨s, m, h, B, eB, fun y y' => ⟨isKillingDistinct D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
        fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
    have B : ∀ β β' s, subalgebraInProof_5 β s → subalgebraInProof_5 β' s → ColDetAbsoluteValueColData v.V.toSubring (idealEqFinrank ((μ β)⁻¹ * μ β')) := by
      rintro β β' s ⟨h, B, e, b⟩ ⟨-, B', e', b'⟩
      choose Z z using topEquivFin _ p _ B B' s hp (by omega) matrixCastEq (by rintro _ (rfl | rfl); exacts [b, b'])
      have o : isAlgebraicIff (of Z) = (μ β)ᵀ * isKillingDistinct D.L ℚ * μ β' := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
        simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (matrixInProof_58 e e') x y))
      refine toSubringInProof k ?_
      have := castInProof_12 (S := v.V.toSubring) (of Z)
      rwa [o, castEqMatrix, castEqMatrix, show idealEqFinrank (isKillingDistinct D.L ℚ) = isKillingDistinct D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
        show idealEqFinrank (μ β)ᵀ = (idealEqFinrank (μ β))ᵀ from rfl, ← mulIdentity_83 h.1, mul_assoc, ← castEqMatrix] at this
    choose! y hy using fun s (h : ∃ β, subalgebraInProof_5 β s) => h
    refine ⟨S.image y, Finset.card_image_le.trans s1, fun β h => ?_⟩
    obtain ⟨s, m, c⟩ := A β h
    have c' := hy s ⟨β, c⟩
    obtain ⟨γ, b, e⟩ := ratLog hp (Nat.coprime_of_lt_prime M0.ne' factorialBound hp).symm (j := 1) (j' := 1) ((pow_one p).symm ▸ c'.1.1)
      ((pow_one p).symm ▸ h.1) (eqvE c'.1.2.1 (eqvInProof h.2.1)) (B _ _ s c' c) (B _ _ s c c')
    exact ⟨_, Finset.mem_image_of_mem y m, (g _).2 ⟨γ, b, by rw [map_mul, auxTerm, e, ← mul_assoc, mulEqOne_2 c'.1.1, one_mul]⟩⟩
  obtain rfl := inv_eq_right_inv e
  choose x hx using valuationSubringArithmeticAction.existsEqOrNeOneSmul ρ.wt (matrixSingle_2 hk) fun τ => (Submodule.span_le (p := LinearMap.eqLocus (idealEqFinrank δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (comapIdentityIdentity_7 δ _).symm.trans (congrArg comapIdentity ((matrixIdentity_8 δ a).trans (congrArg isAdicCompleteIdeal (f a m))))) (ρ.tor τ)
  have hPowEqDivDiv := dg _ _ hx
  have valuationLtOne_9 : ∀ j, v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) := fun j =>
    w _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (hx j)
  obtain ⟨c1, c2, -⟩ := conj i (w := fun j => if σ = (t j).1 then 1 - ((t j).2.1 : ℤ) else 0) (fun j => by
    have := (t j).2.2
    split_ifs <;> omega) rfl hp a a' hk hPowEqDivDiv fun j => valuationLtOne_9 _
  obtain ⟨-, h1, h2, h3, -⟩ := addIff_2.1 hk
  have q' := eqvInProof_25 (show Eqv p (M * d * d) δ 1 by rwa [mul_assoc, ← pow_two]) (addIff_2.1 h).2.2.2.2.1.choose_spec (addIff_2.1 h).2.2.2.2.2.choose_spec
  rw [mul_one, e] at q'
  have r := (subringInProof_76 (v := v) hp co h).le subringLeToSubring_2
  have r' := (subringInProof_76 (v := v) hp co (addIff h)).le subringLeToSubring_2
  refine eqvIff.2 ⟨powIdentityToSubring hp v co h (addIff h) (addIff_2.2 ⟨hp.pos, h1, h2, h3, addIffPosOfMulPosLeft hp hk c1, addIffPosOfMulPosLeft hp (addIff hk) c2⟩) (matrixEqOne_5.symm ▸ q'), q',
    (c.mul_left ?_).mul_left (completionEqU h c), ?_, fun m => ?_⟩
  · refine Matrix.map_injective (f := (Rat.cast : ℚ → ℂ)) Rat.cast_injective ((castEqMatrix ..).trans (Eq.trans ?_ (castEqMatrix ..).symm))
    exact valuationSubringArithmeticAction.aEqB_2 ρ.e fun j => by simp only [castIdentity, ← mulVec_mulVec, ρ.cenImpl.2.2, hx, mulVec_smul, smul_smul, mul_comm]
  · rw [castEqMatrix, castEqMatrix, ← mul_assoc, ← mul_assoc, castIdentity_7 c, mul_assoc (idealEqFinrank η), dg (_ * idealEqFinrank δ) (fun j => x j * (ρ.a j.1 - ρ.a σ)) fun j => by
      simp only [← mulVec_mulVec, hx, mulVec_smul, sub_mulVec, ρ.cenImpl.2.2, smul_mulVec, one_mulVec, ← sub_smul, smul_smul]]
    refine (r.mul ((diagonalIff i a a').2 fun j => ?_)).mul r'
    by_cases o : σ = (t j).1
    · simp [o]
    · exact mul_mem (xMembership_8 (by simp [valuationLtOne_9, o])) (sub_mem (am a a' _) (am a a' _))
  · have := (r'.mul m).mul r
    rw [← castEqMatrix, ← castEqMatrix, mul_assoc, mul_assoc, mulEqOne_2 h, mul_one, ← mul_assoc, mulEqOne_2 h, one_mul, hPowEqDivDiv, diagonalIff i a a'] at this
    refine nu (Nat.cast_ne_zero.2 hp.ne_zero) (xMembership_8 ?_) l
    simpa [valuationLtOne_9] using le1Impl (this (t.symm (σ, 2)))

end PureShimura.FrobeniusCongruences.addSubgroupLam
