module
public import P.GaloisPrimeEstimates.TelescopingSums.AlgebraMapCardCondition
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {adjoinMembership : κ → ℕ} [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership]

namespace ModMulRightModProdCongrApplyTheory

theorem bijectiveGtExpIdentity (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (m0 M v : ℕ) [NeZero q] [NeZero m0]
    [NeZero M] [NeZero v] (hq : q = m0 * M * v) :
    Function.Bijective (fun x : expIdentity D q => (expIdentity_13 m0 M x, zModExpIdentity m0 M v x)) := by
  subst hq
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have mvPowerSeriesPderiv : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => Nat.div_lt_of_lt_mul (Nat.mod_lt a mvPowerSeriesPderiv)
  have hc : ∀ z : ZMod (m0 * M * v), z.val / (m0 * M) < v := fun z => Nat.div_lt_of_lt_mul (ZMod.val_lt z)
  have key : ∀ a : ℕ, a = m0 * M * (a / (m0 * M)) + (m0 * (a % (m0 * M) / m0) + a % m0) := by
    intro a
    have h1 := Nat.div_add_mod a (m0 * M)
    have h2 := Nat.div_add_mod (a % (m0 * M)) m0
    rw [Nat.mod_mul_right_mod] at h2
    linarith
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    have e1 := congrFun (congrArg Prod.fst h) j
    have e2 := congrFun (congrArg (fun r => r.2.1) h) j
    have e3Impl := congrFun (congrArg (fun r => r.2.2) h) j
    simp only [expIdentity_13, zModExpIdentity] at e1 e2 e3Impl
    rw [ZMod.natCast_eq_natCast_iff'] at e1 e2 e3Impl
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    apply ZMod.val_injective
    rw [key (x j).val, key (y j).val, e1, e2, e3Impl]
  · simp only [expIdentity, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    ring

end ModMulRightModProdCongrApplyTheory

namespace TilesIsGaloisTheory

open Classical in
theorem expIdentityGt_3 (cardCondition_63 : CardCondition_12 L) :
    ∃ mvPolynomialBound : ℕ, ∀ {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {adjoinMembership : κ → ℕ}
      [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership] [NeZero w.m0] (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership), mvPolynomialBound ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : UltrafilterTendstoAtTopRepData, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.scInProof.T → w.RpowNonnegCondition mvPolynomialBound s D.g →
    ∀ (J : ∀ α, w.MulSemiringActionCarrier s (D.M α) (fun τ' => (leRfl_2 D.σ (D.g.leRfl (D.iA α) (D.tA α)) ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)) τ').of_applyInProof)) (X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership), IsUniformLocal (fun o i => X i o) →
    ∃ (carrierInProof : Type) (_ : Fintype carrierInProof) (Z : MixedSampleSpace → carrierInProof) (subringMvPolynomial : w.W.M.F),
      IsUniformLocal (fun o => ((fun i => X i o), Z o)) ∧ IsUniformLocal (fun o i => (submoduleExpIdentity_11 D X i o, D.toNNRealInProof_11 X i o)) ∧
      Indep (fun o i => (submoduleExpIdentity_11 D X i o, D.toNNRealInProof_11 X i o)) Z ∧
      IsPolarToInvariants subringMvPolynomial ∧ subringMvPolynomial.firstMoment = 0 ∧ IsFixedByStabilizer Z subringMvPolynomial ∧ radius subringMvPolynomial ≤ D.scInProof.T ^ 4 ∧
      (∀ c', mvPolynomialBound ≤ c' → w.IsHomogeneousSubalgebraCondition subringMvPolynomial (D.scInProof.T ^ c') (D.g.β * D.scInProof.T ^ c') (D.scInProof.T ^ 20)⁻¹) ∧
      ∀ p ∈ D.Ps, (w.surjectiveIffValuation p).b ((w.spanUniv_8 (fun i : κ × Fin D.N => J i.1) (submoduleExpIdentity_11 D X) ⊞₂ subringMvPolynomial) ⊞₂ entropyFiltration w.W (fun o i => D.toNNRealInProof_11 X i o)) ((D.ν X).n p) ≤
        ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.TopGoodCutEqnData i.1)) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.scInProof.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.scInProof.T := by
  obtain ⟨cc, hcap⟩ := cardCondition_63
  refine ⟨cc, ?_⟩
  intro w c c₁ k κ _ _ adjoinMembership _ powIdentityMembership _ _ D hcCImpl hk hc s hsn hsY hsTImpl hAddLeFoldl J X hX
  have hTBound_2 : 100 ≤ D.sc.T := D.sc.tEqLeSelfPowLe
  have hT0Impl : 0 ≤ D.sc.T := by linarith
  have coefficientNormInProof : 1 ≤ D.sc.T := by linarith
  have hk0Impl : k ≠ 0 := by omega
  have hsT' : s.T = D.sc.T ^ k := hsTImpl.trans D.dualCondition_2.2.2.2.2.1
  have hTs : D.sc.T ≤ s.T := by rw [hsT']; exact le_self_pow₀ coefficientNormInProof hk0Impl
  have hSqrtEqOneLeSqrt_2 : 1 ≤ s.T := coefficientNormInProof.trans hTs
  have filterInProof_54 : 0 < D.g.β := D.g.hValuePos
  have hAddBound_15 : 1 ≤ D.g.β := (one_le_pow₀ coefficientNormInProof).trans D.logBound.1.2.2.2.1
  have hη : s.T⁻¹ ≤ D.g.η := (inv_anti₀ (by linarith) hTs).trans D.hPowBound_8
  have hY0Impl : 0 ≤ D.sc.Y := by
    obtain ⟨P, hP⟩ : D.sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (by rw [D.sc.ω.expLeAdd]; norm_num)
    exact (by positivity : (0 : ℝ) ≤ (P : ℝ)).trans (D.sc.existsComputableEffectiveCase P hP).2
  have hcard : ((Fintype.card (κ × Fin D.N) : ℕ) : ℝ) ≤ s.T := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, hsT']
    have h1 := D.card_le
    have h2 := D.expBound_3
    rw [D.inner'.2.2.2.2.1, ← pow_mul] at h2
    have h3 : D.sc.T ^ (20 * c₁) + 1 ≤ D.sc.T * D.sc.T ^ (20 * c₁) := by
      have := one_le_pow₀ coefficientNormInProof (n := 20 * c₁)
      nlinarith
    calc (Fintype.card κ : ℝ) * D.N ≤ D.sc.T * (D.sc.T * D.sc.T ^ (20 * c₁)) :=
          mul_le_mul h1 (h2.trans h3) (Nat.cast_nonneg _) hT0Impl
      _ = D.sc.T ^ (20 * c₁ + 2) := by ring
      _ ≤ D.sc.T ^ k := pow_le_pow_right₀ coefficientNormInProof hk
  have hILtBase : ∀ a : κ × Fin D.N, D.iA a.1 ≤ D.tA a.1 ∧ D.tA a.1 ≤ D.g.K :=
    fun a => ⟨(D.tiles a.1).2.1, (D.tiles a.1).2.2⟩
  have hf : ∀ (a : κ × Fin D.N) i, ((D.finiteTypeEqSpec a.1).cardBoundLeRfl (D.iA a.1)).f i ≤ s.n := by
    intro a i
    show (if i < D.iA a.1 then (D.finiteTypeEqSpec a.1).cardBound_2 i else 0) ≤ s.n
    split_ifs
    · rw [hsn]
      unfold TowerConstantsImpl.cardBound_2
      exact (Nat.sub_le _ _).trans (((D.finiteTypeEqSpec a.1).anti (Nat.zero_le i)).trans (D.hLe_23 a.1))
    · exact Nat.zero_le _
  have rEqZero : ∀ (a : κ × Fin D.N) i, D.iA a.1 ≤ i → ((D.finiteTypeEqSpec a.1).cardBoundLeRfl (D.iA a.1)).f i = 0 := by
    intro a i h
    show (if i < D.iA a.1 then (D.finiteTypeEqSpec a.1).cardBound_2 i else 0) = 0
    rw [if_neg (not_lt.mpr h)]
  have hM1 : ∀ α : κ, 1 ≤ (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u α := fun α =>
    Nat.one_le_iff_ne_zero.mpr (NeZero.ne (D.M α))
  have hq : ∀ a : κ × Fin D.N, s.Y ^ s.n * (D.g.β * s.T) ^ (cc * (s.n + 1)) ≤ (D.M a.1 : ℝ) := by
    intro a
    rw [hsY, hsn, hsT']
    have logInProof_149 : 1 ≤ D.g.β * D.sc.T := by nlinarith
    have h1 : D.g.β * D.sc.T ^ k ≤ (D.g.β * D.sc.T) ^ k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hAddBound_15 hk0Impl) (pow_nonneg hT0Impl _)
    have hexpImpl : k * (cc * (D.sc.n + 1)) ≤ c * (D.sc.n + 2) := by
      have h : k * cc ≤ k * c₁ := Nat.mul_le_mul_left _ hcCImpl
      calc k * (cc * (D.sc.n + 1)) = (k * cc) * (D.sc.n + 1) := by ring
        _ ≤ (k * c₁ + 1) * (D.sc.n + 1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ c * (D.sc.n + 2) := Nat.mul_le_mul hc (by omega)
    have h2 : (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1)) ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
      calc (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1)) ≤ ((D.g.β * D.sc.T) ^ k) ^ (cc * (D.sc.n + 1)) :=
            pow_le_pow_left₀ (mul_nonneg filterInProof_54.le (pow_nonneg hT0Impl _)) h1 _
        _ = (D.g.β * D.sc.T) ^ (k * (cc * (D.sc.n + 1))) := by rw [← pow_mul]
        _ ≤ _ := pow_le_pow_right₀ logInProof_149 hexpImpl
    calc D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T ^ k) ^ (cc * (D.sc.n + 1))
        ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hY0Impl _)
      _ ≤ ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := D.hPowLeProd
      _ ≤ (((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h0 => by
            have := hM1 a.1; rw [h0, mul_zero] at this; omega))
  have hΘ : ∀ a : κ × Fin D.N, Real.log (Fintype.card (D.TopGoodCutEqnData a.1)) ≤ s.T := by
    intro a
    have hUnivEqHcard : Fintype.card (D.TopGoodCutEqnData a.1) = (D.v₁ * D.v' a.1 * w.m0) ^ Fintype.card w.D := by
      simp only [AdjoinMembershipNeZeroScData.TopGoodCutEqnData, expIdentity, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
    have hle : D.v₁ * D.v' a.1 * w.m0 ≤ powIdentityMembership := by
      calc D.v₁ * D.v' a.1 * w.m0 = D.v₁ * D.v' a.1 * w.m0 * 1 := (mul_one _).symm
        _ ≤ D.v₁ * D.v' a.1 * w.m0 * ((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1) := Nat.mul_le_mul_left _ (hM1 a.1)
        _ = w.m0 * (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u a.1 * D.v₁ * D.v' a.1 := by ring
        _ = adjoinMembership a.1 * D.v' a.1 := congrArg (· * D.v' a.1) (D.hAdjoinMembershipEqProd a.1).symm
        _ = powIdentityMembership := (D.hAdjoinMembershipIdentity a.1).symm
    have hpos : (0 : ℝ) < ((D.v₁ * D.v' a.1 * w.m0 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero
        (mul_ne_zero (mul_ne_zero (NeZero.ne D.v₁) (NeZero.ne (D.v' a.1))) (NeZero.ne w.m0))
    rw [hUnivEqHcard, Nat.cast_pow, Real.log_pow]
    calc (Fintype.card w.D : ℝ) * Real.log ((D.v₁ * D.v' a.1 * w.m0 : ℕ) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * Real.log powIdentityMembership :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by exact_mod_cast hle)) (Nat.cast_nonneg _)
      _ ≤ D.z := D.hCardLeZ_2
      _ ≤ D.sc.T := D.mulLeDim
      _ ≤ s.T := hTs
  have hPs : ∀ p ∈ D.Ps, (∀ a : 𝓞 L, p.1.ι (D.σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧ w.algebraMapInProof < ((p.1.P : ℕ) : ℝ) ∧
      (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ s.T ∧
      ∀ a : κ × Fin D.N, 16 * Real.exp (((D.tA a.1 : ℝ) - D.iA a.1) * D.g.η) ≤ (p.1.P : ℕ) := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, -⟩ := D.hAlgebraMapStrictBound p hp
    refine ⟨h1, h2, h3.trans hTs, fun a => ?_⟩
    have hpos : 0 < D.g.β * Real.exp (D.iA a.1 * D.g.η) := mul_pos filterInProof_54 (Real.exp_pos _)
    have he : Real.exp (D.tA a.1 * D.g.η) = Real.exp (((D.tA a.1 : ℝ) - D.iA a.1) * D.g.η) *
        Real.exp (D.iA a.1 * D.g.η) := by
      rw [← Real.exp_add]; ring_nf
    have key : 16 * Real.exp (((D.tA a.1 : ℝ) - D.iA a.1) * D.g.η) * (D.g.β * Real.exp (D.iA a.1 * D.g.η)) =
        16 * (D.g.β * Real.exp (D.tA a.1 * D.g.η)) := by
      rw [he]; ring
    exact le_of_mul_le_mul_right (by rw [key]; exact h4 a.1) hpos
  have hs : ∀ (a : κ × Fin D.N) (p : valuationSubringInProof L), 0 ≤ D.s a.1 p ∧ D.s a.1 p ≤ D.g.β * s.T := by
    intro a p
    rcases D.hMulIdentity_4 a.1 p with h | ⟨h1, h2⟩
    · rw [h]; exact ⟨le_rfl, mul_nonneg filterInProof_54.le (by linarith)⟩
    · exact ⟨(div_nonneg filterInProof_54.le hT0Impl).trans h1, h2.trans (mul_le_mul_of_nonneg_left hTs filterInProof_54.le)⟩
  let e : (κ × Fin D.N → expIdentity w.D powIdentityMembership) ≃ (∀ i : κ × Fin D.N, expIdentity w.D (D.M i.1) × D.TopGoodCutEqnData i.1) :=
    Equiv.piCongrRight fun i => Equiv.ofBijective _
      (ModMulRightModProdCongrApplyTheory.bijectiveGtExpIdentity w.D w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (q := powIdentityMembership)
        ((D.hAdjoinMembershipIdentity i.1).trans ((congrArg (· * D.v' i.1) (D.hAdjoinMembershipEqProd i.1)).trans
          (by simp only [AdjoinMembershipNeZeroScData.M, AdjoinMembershipNeZeroScData.N₀]; ring))))
  have hTypeInProof_10 : IsUniformLocal (fun o (i : κ × Fin D.N) => (submoduleExpIdentity_11 D X i o, D.toNNRealInProof_11 X i o)) :=
    ExportDependsOnTheory.submoduleIndep hX e
  obtain ⟨carrierInProof, hCarrierBound, hMulLeMulOfNonnegRightIdentity_6, Z, subringMvPolynomial, hU, hHsplitCoeffCondition, memStabilizerIff, sqrtLog_7, psumInProof_2, hb⟩ :=
    hcap w s D.g hAddLeFoldl hη D.σ (κ × Fin D.N) hcard (fun i => D.iA i.1) (fun i => D.tA i.1) hILtBase
      (fun i => (D.finiteTypeEqSpec i.1).cardBoundLeRfl (D.iA i.1)) (fun _ _ => rfl) hf rEqZero (fun i => D.M i.1) hq
      (fun i => J i.1) (fun i => D.TopGoodCutEqnData i.1) hΘ (submoduleExpIdentity_11 D X) (D.toNNRealInProof_11 X) hTypeInProof_10 D.Ps hPs
      (fun i p => D.s i.1 p) hs
  have hUX : IsUniformLocal (fun o => ((fun i => X i o), Z o)) := by
    have h := ExportDependsOnTheory.submoduleIndep hU ((e.symm).prodCongr (Equiv.refl carrierInProof))
    have hE : ∀ o, e.symm (fun i => (submoduleExpIdentity_11 D X i o, D.toNNRealInProof_11 X i o)) = fun i => X i o :=
      fun o => e.symm_apply_eq.mpr rfl
    simpa only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, hE] using h
  refine ⟨carrierInProof, hCarrierBound, Z, subringMvPolynomial, hUX, hTypeInProof_10, (indepIff.mp hU).2.2, hHsplitCoeffCondition, IsPolarToInvariants.eNNRealLeBall hHsplitCoeffCondition, memStabilizerIff,
    by rw [← hsTImpl]; exact sqrtLog_7, ?_, ?_⟩
  · intro c' hc'
    rw [← hsTImpl]
    exact PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w psumInProof_2 (pow_le_pow_right₀ hSqrtEqOneLeSqrt_2 hc')
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hSqrtEqOneLeSqrt_2 hc') filterInProof_54.le) le_rfl
  · intro p hp
    have hn : (D.ν X).n p = (w.surjectiveIffValuation p).isUnitIffEval (normLeBoundedContinuousFunction w.W
        (fun (i : κ × Fin D.N) o => (p.1.ι (w.submoduleInProof_5 1 (submoduleExpIdentity_11 D X i) o), D.toNNRealInProof_11 X i o))
        (fun i => (D.s i.1 p).toNNReal)) := by
      rw [AdjoinMembershipNeZeroScData.ν, quantitativeEq _ (Finset.mem_union_left _ hp), AdjoinMembershipNeZeroScData.submoduleToNNReal, if_pos hp]
      rfl
    rw [hn]
    refine (hb p hp).trans (le_of_eq ?_)
    rw [hsn, hsTImpl]
    simp only [Nat.card_eq_fintype_card, mul_assoc]

end TilesIsGaloisTheory
end ZeroFreeHalfPlane.Field.QuantitativeImpl
