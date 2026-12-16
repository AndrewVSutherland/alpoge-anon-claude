import P.SiegelModularVarieties.ThetaValueFields.TendstoGtSym
import P.SiegelModularVarieties.ThetaValueFields.HbaseTransLe
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.R
open Matrix Complex Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13 castAddNatAdd)
open SiegelModularVarieties.IntegralClosureBounds (IC subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof HsImpl submoduleInProof_10)
variable {g M m n : ℕ}

theorem dLePow (m c : ℕ) (C : ℝ) : ∃ e : ℕ, ∀ (X Y d : ℕ) (Z : ℝ), 2 ≤ X → X ≤ Y → 0 ≤ Z → d ≤ X ^ m →
    (d + (X + 2 * (X * Z)) + 2) ^ c ≤ (Y + Z) ^ e ∧ C * ((d + 1) * (X + 2 * (X * Z)) + 1) ≤ (Y + Z) ^ e := by
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine ⟨(1 * m + 5 + 1 + 1 + 1) * c + (k + (1 * m + 0 + 1 + 5 + 0 + 1)), fun X Y d Z h1 h2 h3 h4 => ?_⟩
  have a1 : (2 : ℝ) ≤ X := by exact_mod_cast h1
  have a2 : (X : ℝ) ≤ Y := by exact_mod_cast h2
  have hW : (2 : ℝ) ≤ Y + Z := by linarith
  have b1Impl : (X : ℝ) ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have b2Impl : Z ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have b3Impl : (2 : ℝ) ≤ (Y + Z) ^ 1 := by rwa [pow_one]
  have b4Impl : (d : ℝ) ≤ (Y + Z) ^ (1 * m) := le_trans (by exact_mod_cast h4) (ThetaGaloisAction.univIdentitySupIdentityEq (by positivity) b1Impl m)
  have pointSubmoduleLePow : X + 2 * (X * Z) ≤ (Y + Z) ^ 5 := ThetaGaloisAction.singleEqMul hW b1Impl (ThetaGaloisAction.ofIsomorphicEquiv hW (by positivity) b3Impl (ThetaGaloisAction.ofIsomorphicEquiv hW h3 b1Impl b2Impl))
  have phiInProof : (1 : ℝ) ≤ (Y + Z) ^ 0 := by simp
  exact ⟨ThetaGaloisAction.monotoneInProof hW (ThetaGaloisAction.univIdentitySupIdentityEq (by positivity) (ThetaGaloisAction.singleEqMul hW (ThetaGaloisAction.singleEqMul hW b4Impl pointSubmoduleLePow) b3Impl) c) (Nat.le_add_right _ _),
    ThetaGaloisAction.monotoneInProof hW (ThetaGaloisAction.ofIsomorphicEquiv hW (by positivity) (hk.trans (ThetaGaloisAction.bLePow_2 hW k))
      (ThetaGaloisAction.singleEqMul hW (ThetaGaloisAction.ofIsomorphicEquiv hW (by positivity) (ThetaGaloisAction.singleEqMul hW b4Impl phiInProof) pointSubmoduleLePow) phiInProof)) (Nat.le_add_left _ _)⟩
theorem finrankPos {σ L F : Type} [Field L] [CharZero L] [Field F] {S : Fin m → F} {X Z N : ℕ} {T : σ → L} {ξ : Fin m → L}
    {ev : subringInProof_12 T →+* F} (subringInProof_17 : ModelInProof S X Z T ξ ev N) (i : Fin m) : IntegralClosureBounds.asIdealEqP T (N * ξ i) ≤ X := by
  have := subringInProof_17.basis.isAlgebraic_field
  have := (Set.finite_range ξ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := submoduleMatrix_5 T) (S := Set.range ξ) fun x _ =>
    Algebra.IsIntegral.isIntegral x
  let a : IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range ξ) :=
    ⟨N * ξ i, mul_mem (natCast_mem _ N) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩
  have h := (minpoly.natDegree_le (A := submoduleMatrix_5 T) a).trans subringInProof_17.rank
  rwa [IntermediateField.minpoly_eq] at h
theorem evalEqZero_18 {σ L : Type} [Field L] {T : σ → L} (φ : subringInProof_12 T →+* ℂ) {a : L} (h : a ∈ subringInProof_12 T)
    {P : Polynomial (MvPolynomial σ ℤ)} (e : P.eval₂ (mvPolynomialInProof_8 T) a = 0) :
    P.eval₂ (MvPolynomial.aeval fun i => val φ (T i) : MvPolynomial σ ℤ →ₐ[ℤ] ℂ).toRingHom (val φ a) = 0 := by
  have h1 := congrArg (val φ) e
  have h2 : ∀ f, mvPolynomialInProof_8 T f ∈ subringInProof_12 T := IntegralClosureBounds.aevalMemAdjoin (subringInProof_12 T) (IntegralClosureBounds.aMembershipSubringMembershipMem T)
  rw [Polynomial.eval₂_eq_sum_range, IntegralClosureBounds.algebraMapEqSum φ _ fun k _ => mul_mem (h2 _) (pow_mem h k), IntegralClosureBounds.valueEqZero_2] at h1
  rw [Polynomial.eval₂_eq_sum_range, ← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [IntegralClosureBounds.algebraMapInProof_2 φ (h2 _) (pow_mem h k), IntegralClosureBounds.aevalIdentity_32, IntegralClosureBounds.valuationEqUnder φ h, IntegralClosureBounds.mvPolynomialIdentity_3 φ (IntegralClosureBounds.aMembershipSubringMembershipMem T)]; rfl

theorem isIntegralDistinct (l2Impl : TendstoFilterCondition) (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) (h3 : IntegralClosureBounds.H3Impl) (subgroupInProof_2 : MumfordTateBounds.subgroupInProof_6) (decayLog : MumfordTateBounds.AddValuationCondition) : SubringCharZeroCondition_4 := by
  rintro g M m n ⟨-, ⟨𝒯, ⟨hM, -, c, c', η, c1, c2, -, red, -, BsImpl⟩, -⟩, -, ce, evalMemMul⟩
  obtain ⟨C, hC⟩ := decayLog g M c' 𝒯 BsImpl c1
  obtain ⟨e, he⟩ := dLePow m ce C
  refine ⟨e, fun L _ _ _ I c₀ S X Z T ξ ev N Y J 𝒮 Γ ρ subringInProof_17 hX hY submonoidEnd_2 W hW p hp ⟨q, a, q0, q1Impl, ha⟩ => ?_⟩
  obtain ⟨⟨hτ, -, h0, -, hz, hr⟩, φ, f1, f2⟩ := submonoidEnd_2.pts p hp
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, finSuccEquivIdentity]
  have hvImpl : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [IntegralClosureBounds.algebraMapInProof_2 φ (natCast_mem _ N) (aMembership_5 subringInProof_17.pos (subringInProof_17.hs i).1), IntegralClosureBounds.padicValNatIdentity, f2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, a4Impl⟩ := h3 _ L T subringInProof_17.basis _ (subringInProof_17.hs i).1
      have ackBound_2 := evalEqZero_18 φ (subringInProof_17.hs i).aMembership (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, hvImpl] at ackBound_2
      have := ThetaGaloisAction.isIntegralLeNatDegree a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (a4Impl _ _ (one_le_pow₀ one_le_two) (subringInProof_17.hs i) k)).1) _ ackBound_2
      exact ⟨this.1, this.2.trans (a2 ▸ finrankPos subringInProof_17 i)⟩
  obtain ⟨k, k1Impl, k2Impl, k3⟩ := ThetaGaloisAction.finrankEqLog_2 _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast subringInProof_17.pos.ne')
  have k4 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (k3 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have hinImpl : MumfordTateBounds.subalgebraInProof M k (linearIndependentIff p.2) := ⟨hτ, k1Impl, hz ▸ k4 _, fun c₁ c => by
    have := div_mem (k4 (I.u c)) (k4 (I.u c₁))
    rwa [(hr c).1, (hr c₁).1, matrixIdentity_3, matrixIdentity_3, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : MumfordTateBounds.DerivationMvPolynomialCondition M k (linearIndependentIff p.2) (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / spanBound M (linearIndependentIff p.2) c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← matrixIdentity_3, ← (hr c).1, mul_assoc]
    refine ⟨k3 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have mvPolynomialInProof_9 : ∀ x ∈ subringInProof_12 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [IntegralClosureBounds.valInProof _ hx, IntegralClosureBounds.valInProof _ hx]; rfl
    have b1Impl := (subringInProof_17.hs (I.u c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [mvPolynomialInProof_9 _ (IntegralClosureBounds.aMembershipSubringMembershipMem T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [mvPolynomialInProof_9 _ (subringInProof_17.hs _).aMembership, hvImpl] at b1Impl
    have b2Impl : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (b1Impl.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, n2Impl⟩ := he X Y _ W hX hY hW (by simpa using k2Impl)
  obtain ⟨N', ⟨𝔥, d1, d2⟩, d3⟩ := evalMemMul _ k _ hinImpl ho
  obtain ⟨γ, hγ⟩ := red _ hτ
  obtain ⟨i1Impl, i2Impl⟩ := (subgroupInProof_2 g γ _).2 M c' 𝒯 k BsImpl hM hinImpl
  refine ⟨⟨𝔥, N', d1, d2, d3.trans n1⟩, γ, fun i j => ?_⟩
  rw [castAddNatAdd, show sym (submoduleInProof_13 γ (symSubmatrix false p.2.1)) = _ from symIdentity_2 (ThetaGaloisAction.arithmeticActionIdentity_16 l2Impl γ hτ).1.1]
  exact ((hC _ k _ (ToEmbeddingApplyDecayTheory.hcMulLeMulOfNonnegRight hγ c2 c1.le) i1Impl (i2Impl _ ho) i j).trans n2Impl).trans (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])

end SiegelModularVarieties.GaloisOrbitLemmas.R
