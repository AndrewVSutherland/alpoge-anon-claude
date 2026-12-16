import P.MumfordTateHeights.EffectiveLieBounds.MulLeMulOff
import P.MumfordTateHeights.EffectiveLieBounds.ComapSubmodule

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.hPowIdentity_8
open Matrix SiegelModularVarieties OptimalSubvarieties.ThetaValueBounds OptimalSubvarieties.ThetaValueBounds.I
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl submoduleField)
open ThetaFunctions (finrankIdentity toSubmoduleInProof subringInProof_7)
variable {g r : ℕ}

lemma finrankIdentityIdentity_15 (E : Ext) (M : ℕ) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (k : elimAddCases g r M) :
    co M T k = polynomialMvPolynomial_3 T (finrankIdentity M fun i => ((k.2 i : ℕ) : ℤ)) (evalIff_4 k.1) := by
  rw [(((E.b.2.1 g r).1 T hT).2.2.2 M k).1, polynomialMvPolynomial_3, ringHomBound]
  simp only [← evalIffEqInlIdentity, Rat.cast_intCast]
  congr 2
lemma toRIdentity_9 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [toR, J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
lemma derivationIdentity_37 : derivationInProof (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [derivationInProof, J, one_apply]
lemma sumIdentity_44 (τ : Pt g) (x y z : idealMvPowerSeries_2 g → ℝ) {γ : matrixSymplecticGroup g ℝ} (hγ : γᵀ * J (Fin g) ℝ * γ = J (Fin g) ℝ) :
    ex ((-coeffEqSign (γ *ᵥ z) (γ *ᵥ y) / 2 : ℝ) : ℂ) * subringInProof_7 (-J (Fin g) ℤ) x (MumfordTateBounds.intermediateFieldInProof_9 τ) (z + y) =
      ex ((-coeffEqSign x z / 2 : ℝ) : ℂ) * valuationStrictBound_2 τ (x + z) y := by
  have : coeffEqSign (γ *ᵥ z) (γ *ᵥ y) = coeffEqSign z y := by
    rw [coeffEqSign, coeffEqSign, ← vecMul_transpose γ z, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hγ]
  rw [this, rangeLeCard_2, iioIdentity, iioIdentity, addIdentity_431, addIdentity_515, ← add_assoc, ← mul_assoc, ← mul_assoc, ← SiegelModularVarieties.hPowIdentity_8.addEqMul,
    ← SiegelModularVarieties.hPowIdentity_8.addEqMul]
  congr 2; push_cast; ring
lemma powEqOne_18 {N q : ℕ} (h : q ∣ N) (inlInr_2 : N ≠ 0) (n : ℤ) : ex (n / q) ^ N = 1 := by
  obtain ⟨t, rfl⟩ := h
  rw [div_eq_mul_one_div, SiegelModularVarieties.hPowIdentity_8.mulEqPow, pow_mul, residueIdentity n (SiegelModularVarieties.hPowIdentity_8.isPrimitiveRoot (left_ne_zero_of_mul inlInr_2)).pow_eq_one, one_pow]

theorem aevalIdentity_28 : EffectiveLieBounds.ExtSubmoduleFieldCondition_4 := by
  intro E h0 h1 grpOverEqSpan addLePow smImpl dg g
  refine EffectiveLieBounds.supportedBound (valuationBound_9 E h0 h1 addLePow smImpl dg g) fun M M0 ⟨_, V⟩ r => ?_
  obtain ⟨ne, c, C, V⟩ := V r
  obtain ⟨c₁, b₁⟩ := ((((EffectiveLieBounds.PrImpl.const (2 * M)).mul (EffectiveLieBounds.PrImpl.idImpl.pow 2)).add EffectiveLieBounds.PrImpl.starIdentity).pow c).add
    (((EffectiveLieBounds.PrImpl.const (c * (r ^ 2 + 1))).mul (EffectiveLieBounds.PrImpl.const (C + 1 + Fintype.card (elimAddCases g r M)))).add
      ((EffectiveLieBounds.PrImpl.starIdentity.mul EffectiveLieBounds.PrImpl.idImpl).pow (Fintype.card (idealMvPowerSeries_2 g))))
  refine ⟨c₁, fun T k α D mulIdentity_5 natDegreeEqEval ⟨D0Impl, A, hA⟩ => ?_⟩
  obtain ⟨γ, hγ, b, s, hs, rfl⟩ := (((E.matrixIdentity_5.2.1 g r).1 ℚ).1 α).1 natDegreeEqEval
  have hT := mulIdentity_5.1
  have hτ : rankLeMinpoly T ∈ pNeEval g := hT.2
  obtain ⟨eT, hTMembership, -⟩ := (E.matrixIdentity_5.2.2.1 g r).1 T hT
  have e' := ((E.matrixIdentity_5.2.2.1 g r).2.1 _ hτ (morGt T) _ hTMembership).2.2.2.2 γ hγ b s hs
  rw [eT] at e'
  obtain ⟨hτ', upTop, -⟩ := ((E.fr.hL2 g).2.2.2 γ hγ).2 _ hτ
  obtain ⟨m', t1, t2, t3Impl, -⟩ := (E.matrixIdentity_5.2.2.1 g r).2.1 _ hτ' (toR γ * morGt T + matrixInProof_4 b)
    (ssImpl T + matrixInProof_12 (matrixInProof_4 s + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (toR γ * morGt T))) (hTMembership.add (IsSymm.map
    ((hs.map _).add ((((E.matrixIdentity_5.1 g r).1 ℝ 0 0 0 0 0 (matrixInProof_4 b) (toR γ * morGt T) 0 0).2.2.2.1).smul (2 : ℝ)⁻¹)) _))
  have SubfieldCountableCondition_3 : (D : ℚ) ≠ 0 := by exact_mod_cast D0Impl.ne'
  have hNeDistinct_5 : (D : ℝ) ≠ 0 := by exact_mod_cast D0Impl.ne'
  have en : ∀ p q, mulMembership γ b s (e3Impl g r p) (e3Impl g r q) = A (e3Impl g r p) (e3Impl g r q) / D := fun p q => by
    have := congrFun (congrFun hA (e3Impl g r p)) (e3Impl g r q)
    rw [map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ SubfieldCountableCondition_3]
  let A₀ : matrixSymplecticGroup g ℤ := of fun i j => A (e3Impl g r (.inl i)) (e3Impl g r (.inl j))
  let B : OptimalSubvarieties.subringInProof_9 g r ℤ := of fun i j => A (e3Impl g r (.inl i)) (e3Impl g r (.inr (.inr j)))
  let S : subalgebraInProof_3 r ℤ := of fun i j => A (e3Impl g r (.inr (.inl i))) (e3Impl g r (.inr (.inr j)))
  have a0 : derivationInProof A₀ = (D : ℚ) • γ := by
    ext i j
    have : γ i j = A₀ i j / D := by simpa [mulMembership, detEqFromCols, A₀, B, S] using en (.inl i) (.inl j)
    rw [Matrix.smul_apply, this, smul_eq_mul, mul_div_cancel₀ _ SubfieldCountableCondition_3]; rfl
  have b0Impl : ∀ i j, matrixInProof_4 b i j = B i j / D := fun i j => by
    have : b i j = B i j / D := by simpa [mulMembership, detEqFromCols, A₀, B, S] using en (.inl i) (.inr (.inr j))
    rw [matrixInProof_4, map_apply, this]; push_cast; rfl
  have s0 : ∀ m : Fin r → ℤ, castIdentity (matrixInProof_12 (matrixInProof_4 s)) m / 2 = (m ⬝ᵥ S *ᵥ m : ℤ) / (2 * D : ℕ) := fun m => by
    have e1 : matrixInProof_4 s = (D : ℝ)⁻¹ • S.map (Int.cast : ℤ → ℝ) + (2 : ℝ)⁻¹ • ((matrixInProof_4 b)ᵀ * J (Fin g) ℝ * matrixInProof_4 b) := by
      ext i j
      have : s i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j = S i j / D := by
        simpa [mulMembership, detEqFromCols, A₀, B, S] using en (.inr (.inl i)) (.inr (.inr j))
      rw [sub_eq_iff_eq_add] at this
      rw [← toRIdentity_9, matrixInProof_4, map_apply, this]
      simp only [toR, matrixInProof_4, Matrix.add_apply, Matrix.smul_apply, map_apply, mul_apply, transpose_apply, smul_eq_mul]
      push_cast; ring
    have e2 := dotProductMulVecMulVecTransposeEq_3 (matrixInProof_4 b *ᵥ toSubmoduleInProof m) (matrixInProof_4 b *ᵥ toSubmoduleInProof m)
    rw [castIdentityEqToSubmodule, e1, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, mulIdentity_371,
      show coeffEqSign (matrixInProof_4 b *ᵥ toSubmoduleInProof m) (matrixInProof_4 b *ᵥ toSubmoduleInProof m) = 0 by linarith, smul_zero, add_zero]
    simp only [toSubmoduleInProof, dotProduct, mulVec, map_apply, smul_eq_mul]
    push_cast; ring
  have tr : ∀ X : matrixSymplecticGroup g ℚ, toR X = (Rat.castHom ℝ).mapMatrix X := fun _ => rfl
  have logBound_4 : ∀ X : matrixSymplecticGroup g ℤ, derivationInProof X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have g1 := SymplecticGroup.mem_iff'.1 hγ
  have g2 : (toR γ)ᵀ * J (Fin g) ℝ * toR γ = J (Fin g) ℝ := by
    have := congrArg toR g1
    rwa [tr (_ * _), map_mul, map_mul, ← tr (J _ _), toRIdentity_9] at this
  have continuousLinearMapInProof : toR γ * -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) = 1 := mul_eq_one_comm.1 (by
    rw [neg_mul, mul_assoc, mul_assoc, ← mul_assoc (toR γ)ᵀ, g2, J_squared, neg_neg])
  have a1 : toR (derivationInProof A₀) = (D : ℝ) • toR γ := by rw [a0]; ext i j; simp [toR]
  have subgroupInProof_2 : ∀ i j, (-(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ)) i j =
      (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) : matrixSymplecticGroup g ℤ) i j / D := fun i j => by
    have : toR (derivationInProof (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ))) = (D : ℝ) • -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) := by
      rw [logBound_4, map_neg, map_mul, map_mul, ← logBound_4 (J _ _), derivationIdentity_37, tr, map_neg, map_mul, map_mul, ← tr (J _ _), toRIdentity_9,
        smul_neg, ← smul_mul_assoc, ← mul_smul_comm, ← transpose_smul, ← a1]; rfl
    have := congrFun (congrFun this i) j
    rw [Matrix.smul_apply, smul_eq_mul, toR, derivationInProof, map_apply, map_apply, Rat.cast_intCast] at this
    rw [this, mul_div_cancel_left₀ _ hNeDistinct_5]
  obtain ⟨σ, n, x, hValueNonneg_29, key⟩ := grpOverEqSpan.1 g A₀ D D0Impl (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change derivationInProof _ = derivationInProof _
      have : derivationInProof A₀ᵀ = (derivationInProof A₀)ᵀ := rfl
      rw [logBound_4, logBound_4, map_mul, map_mul, map_zsmul, ← logBound_4, ← logBound_4, ← logBound_4, this, a0, derivationIdentity_37, transpose_smul, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, g1, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1; push_cast; ring)) _ hτ _ hτ' (by
    rw [a1, upTop, smul_mul_assoc, mul_smul_comm, nonsing_inv_mul_cancel_right _ _
      ((isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ continuousLinearMapInProof))])
  simp only [a1, smul_mulVec, inv_smul_smul₀ hNeDistinct_5] at key
  have inlInr_2 : 2 * M * D ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, hAevalIdentityMulIdentity, fd, le, derivationMvPolynomial, aevalIdentity_14, posOfNeZero, hZImpl, ok⟩ := V T k mulIdentity_5 (2 * M * D ^ 2) r (Finset.univ.image evalIff_4)
    (Nat.pos_of_ne_zero inlInr_2) fun m hm => by
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hm
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
      rcases o with _ | p
      · simp [evalIff_4]
      · simp only [evalIff_4, Option.elim_some]; split_ifs <;> simp
  have N2 : 2 * (2 * M * D ^ 2) ^ 2 ≠ 0 := by positivity
  rw [← e'] at m' t1 t2 t3Impl
  obtain ⟨valuePosCastPosEq, ht⟩ := addBound_220 (k := k') h1 posOfNeZero (div_ne_zero hValueNonneg_29 hAevalIdentityMulIdentity) (ne _ m') fun p => by
    obtain ⟨a₁, e1⟩ := finrankIdentityIdentity_12 (N := M) (N' := M * D) ⟨D, rfl⟩ (by positivity) fun i => ((p.2 i : ℕ) : ℤ)
    obtain ⟨a₂, e2⟩ := finrankIdentityIdentity_12 (N := D * 1) (N' := M * D) ⟨M, by ring⟩ (by positivity) (B *ᵥ evalIff_4 p.1)
    rw [← finrankIdentityEqMatrix B b0Impl, finrankLeTotalDegree] at e2
    obtain ⟨a₃, e3Impl⟩ := finrankIdentityIdentity_12 (N := D * (M * D)) ⟨2, by ring⟩ inlInr_2 (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) *ᵥ (a₁ + a₂))
    rw [← finrankIdentityEqMatrix _ subgroupInProof_2] at e3Impl
    have e4 : finrankIdentity (M * D) a₁ + finrankIdentity (M * D) a₂ = toR γ *ᵥ finrankIdentity (2 * M * D ^ 2) a₃ := by
      rw [← e3Impl, mulVec_mulVec, continuousLinearMapInProof, one_mulVec, finrankIdentityIdentity_3]
    choose x' hx using fun m => finrankIdentityIdentity_12 (N := 2 * D ^ 2) ⟨M, by ring⟩ inlInr_2 (x m)
    have sh := toSubmoduleIdentity (castToBlocks γ (rankLeMinpoly T)) (finrankIdentity (M * D) a₁) (matrixInProof_4 b) (toR γ * morGt T) (ssImpl T + matrixInProof_12 (matrixInProof_4 s)) (evalIff_4 p.1)
    rw [e2, e4, iioIdentity _ (_ *ᵥ _), ← mulVec_mulVec, ← mulVec_add, castIdentityIdentity (ssImpl T) (matrixInProof_12 (matrixInProof_4 s)), add_div, s0,
      SiegelModularVarieties.hPowIdentity_8.addEqMul] at sh
    have fin : σ / ϑ * co M (castToBlocks (mulMembership γ b s) T) p = ∑ m, ex ((-coeffEqSign (finrankIdentity (M * D) a₁) (finrankIdentity (M * D) a₂) / 2 : ℝ) : ℂ) *
        (ex ((evalIff_4 p.1 ⬝ᵥ S *ᵥ evalIff_4 p.1 : ℤ) / (2 * D : ℕ)) * (ex (n m / (8 * D ^ 4 : ℕ)) *
          (ex ((-coeffEqSign (finrankIdentity (2 * M * D ^ 2) (x' m)) (finrankIdentity (2 * M * D ^ 2) a₃) / 2 : ℝ) : ℂ) *
            (polynomialMvPolynomial_3 T (finrankIdentity (2 * M * D ^ 2) (x' m + a₃)) (evalIff_4 p.1) / ϑ)))) := by
      have aevalMemSubmodule : matrixInProof_12 (matrixInProof_4 s + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (toR γ * morGt T)) =
          matrixInProof_12 (matrixInProof_4 s) + matrixInProof_12 ((2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (toR γ * morGt T)) := Matrix.map_add _ Complex.ofReal_add _ _
      rw [finrankIdentityIdentity_15 E M m', polynomialMvPolynomial_3, t1, t2, t3Impl, e1, aevalMemSubmodule, ← add_assoc]
      refine (congrArg (σ / ϑ * ·) sh).trans ?_
      have k1Impl := congrArg (· * (ex ((-coeffEqSign (finrankIdentity (M * D) a₁) (finrankIdentity (M * D) a₂) / 2 : ℝ) : ℂ) *
        ex ((-coeffEqSign (toR γ *ᵥ finrankIdentity (2 * M * D ^ 2) a₃) (toR γ *ᵥ morGt T *ᵥ toSubmoduleInProof (evalIff_4 p.1)) / 2 : ℝ) : ℂ) *
        (ex (castIdentity (ssImpl T) (evalIff_4 p.1) / 2) * ex ((evalIff_4 p.1 ⬝ᵥ S *ᵥ evalIff_4 p.1 : ℤ) / (2 * D : ℕ))) / ϑ))
        (key (finrankIdentity (2 * M * D ^ 2) a₃ + morGt T *ᵥ toSubmoduleInProof (evalIff_4 p.1)))
      simp only [Finset.sum_mul] at k1Impl
      refine Eq.trans (by ring) (k1Impl.trans (Finset.sum_congr rfl fun m _ => ?_))
      have eeImpl : OptimalSubvarieties.eeImpl (n m / (8 * D ^ 4)) = ex (n m / (8 * D ^ 4 : ℕ)) := by push_cast; rfl
      have := sumIdentity_44 (rankLeMinpoly T) (finrankIdentity (2 * M * D ^ 2) (x' m)) (morGt T *ᵥ toSubmoduleInProof (evalIff_4 p.1)) (finrankIdentity (2 * M * D ^ 2) a₃) g2
      rw [eeImpl, hx, polynomialMvPolynomial_3, finrankIdentityIdentity_3, ← castIdentity]
      linear_combination (ex ((-coeffEqSign (finrankIdentity (M * D) a₁) (finrankIdentity (M * D) a₂) / 2 : ℝ) : ℂ) * ex (n m / (8 * D ^ 4 : ℕ)) *
        (ex (castIdentity (ssImpl T) (evalIff_4 p.1) / 2) * ex ((evalIff_4 p.1 ⬝ᵥ S *ᵥ evalIff_4 p.1 : ℤ) / (2 * D : ℕ))) / ϑ) * this
    rw [fin]
    exact SubringLamCondition.mprInProof _ fun m => SubringLamCondition.pNeNatDegree N2 aevalIdentity_14 (by
      rw [show 2 * (2 * M * D ^ 2) ^ 2 = 2 * (M * D) ^ 2 * (4 * D ^ 2) by ring, pow_mul, finrankIdentityEqOne (by positivity),
        one_pow]) (SubringLamCondition.pNeNatDegree N2 aevalIdentity_14 (powEqOne_18 ⟨4 * M ^ 2 * D ^ 3, by ring⟩ N2 _) (SubringLamCondition.pNeNatDegree N2 aevalIdentity_14
          (powEqOne_18 ⟨M ^ 2, by ring⟩ N2 _) (SubringLamCondition.pNeNatDegree N2 aevalIdentity_14 (finrankIdentityEqOne inlInr_2 _ _)
            (ok _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))))
  have := mulIdentity_5.2.1
  obtain ⟨al, hIsAlgebraicIdentity⟩ := algInProof_2 h0 (ne T hT) mulIdentity_5.2.2.2
  have p0 := valueNonneg_117 h0 al
  have p1 := cardBound_123 h0 h1 al hIsAlgebraicIdentity
  have D1 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have valuationLePow := (b₁ (D + 2) (by linarith)).2
  have q1Impl : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by
    push_cast; gcongr; linarith
  have q2Impl : ((Finset.univ : Finset (idealMvPowerSeries_2 g → Fin (2 * D))).card : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (idealMvPowerSeries_2 g) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr; linarith
  generalize c * (r ^ 2 + 1) = e at ht valuationLePow
  rw [Nat.cast_add] at ht
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at valuationLePow
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have mvPolynomialInProof : (0 : ℝ) ≤ Fintype.card (elimAddCases g r M) := Nat.cast_nonneg _
  have q3Impl : (0 : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (idealMvPowerSeries_2 g) := by positivity
  have q4Impl : (0 : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by positivity
  refine ⟨k', le, derivationMvPolynomial.trans (Nat.mul_le_mul_left _ ?_), ⟨m', fd, le mulIdentity_5.2.2.1, valuePosCastPosEq⟩, ?_⟩
  · have : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ (D + 2) ^ c₁ := q1Impl.trans (le_trans (le_add_of_nonneg_right (by positivity)) valuationLePow)
    exact_mod_cast this
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right valuationLePow (by linarith))
    have := mul_le_mul_of_nonneg_left (hZImpl.trans (add_le_add le_rfl p1)) e0
    nlinarith [mul_nonneg q3Impl p0, mul_nonneg q4Impl p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0, mul_nonneg e0 mvPolynomialInProof]

end OptimalSubvarieties.hPowIdentity_8
