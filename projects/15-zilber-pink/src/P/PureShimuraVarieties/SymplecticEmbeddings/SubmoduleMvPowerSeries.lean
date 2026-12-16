import P.PureShimuraVarieties.SymplecticEmbeddings.CurSubmatrixMulEquiv
import P.PureShimuraVarieties.SymplecticEmbeddings.ExistsFiniteDimensionalArithmetic

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction
open SiegelModularVarieties.MumfordTateBounds (snocLast ArithmeticActionSpanBoundCondition StdIntermediateFieldCondition wEqZero dvdMulRightDvdMulLeftGt)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} (k : snocLast) (τ : Pt g) {N N' : ℕ}

def submoduleFrame_5 (N : ℕ) : Set (matrixSymplecticGroup g ℤ) := {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ SrcTgtCoreConditionToRData σ τ τ v ∧ CoreCondition 3 (v 3) 1 ∧ w = v N}
def submoduleMvPowerSeries (N : ℕ) : Subring (matrixSymplecticGroup g ℤ) := ((Subring.closure (submoduleFrame_5 k τ N)).map (matrixZMod N)).comap (matrixZMod N)
variable {k τ}
theorem xMembership_60 {x y : matrixSymplecticGroup g ℤ} (h : matrixZMod N x = matrixZMod N y) (m : y ∈ submoduleMvPowerSeries k τ N) : x ∈ submoduleMvPowerSeries k τ N := by
  rw [submoduleMvPowerSeries, Subring.mem_comap] at m ⊢; rwa [h]
theorem primrecSuccIdentity_3 {σ : ℂ ≃+* ℂ} {v : ℕ → matrixSymplecticGroup g ℤ} (s : ∀ a ∈ k, σ a = a) (h : SrcTgtCoreConditionToRData σ τ τ v) (h3 : CoreCondition 3 (v 3) 1)
    (h0 : 0 < N') (d : N ∣ N') : v N' ∈ submoduleMvPowerSeries k τ N :=
  ⟨v N, Subring.subset_closure ⟨σ, v, s, h, h3, rfl⟩, subalgebraIffIdeal.1 (h.zModIdentity N N' h0 d)⟩
theorem xMembershipActionLe (h0 : 0 < N') (d : N ∣ N') : submoduleMvPowerSeries k τ N' ≤ submoduleMvPowerSeries k τ N := by
  rintro x ⟨y, m, e⟩
  refine xMembership_60 (subalgebraIffIdeal.1 ((subalgebraIffIdeal.2 e.symm).actionInProof d)) (Subring.closure_le.2 ?_ m)
  rintro _ ⟨σ, v, s, h, h3, rfl⟩
  exact primrecSuccIdentity_3 s h h3 h0 d
theorem mulMembership_51 (l1 : coefficientNormImpl) {σ : ℂ ≃+* ℂ} {v : ℕ → matrixSymplecticGroup g ℤ} (s : ∀ a ∈ k, σ a = a) (h : SrcTgtCoreConditionToRData σ τ τ v)
    (h3 : CoreCondition 3 (v 3) 1) (h0 : 0 < N) : J (Fin g) ℤ * (v N)ᵀ * -J (Fin g) ℤ ∈ submoduleMvPowerSeries k τ N := by
  obtain ⟨w, a, b⟩ := (iffPosOfDvdOfPosCastNeZero.1 h).2.2.fderivIdentity (subgroupGtArithmeticAction l1 h.tgt)
  obtain ⟨c, -, hc⟩ := h.mul N h0
  refine xMembership_60 ?_ (zsmul_mem (primrecSuccIdentity_3 (σ := σ.symm) (fun x m => σ.symm_apply_eq.2 (s x m).symm)
    (iffPosOfDvdOfPosCastNeZero.2 ⟨h.tgt, h.src, a⟩) (subalgebraIffIdeal.2 (by simpa [subalgebraIffIdeal.1 h3] using (b 3 three_pos).1)) h0 dvd_rfl) c)
  have e : c • w N = -J (Fin g) ℤ * (c • J (Fin g) ℤ) * w N := by
    rw [mul_smul_comm, neg_mul, J_squared, neg_neg, smul_mul_assoc, one_mul]
  rw [e, map_mul _ _ (w N), map_mul _ (-_), ← subalgebraIffIdeal.1 hc]
  simp only [map_mul, map_neg, mul_assoc, (b N h0).2, mul_one, mul_neg, neg_mul]
theorem existsAddSubgroupClosure (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (h : τ ∈ pNeEval g) {x : matrixSymplecticGroup g ℤ} (m : x ∈ submoduleMvPowerSeries k τ N) :
    ∃ B ∈ AddSubgroup.closure (submoduleFrame_5 k τ N), CoreCondition N x B := by
  obtain ⟨y, m, e⟩ := m
  let S : Submonoid (matrixSymplecticGroup g ℤ) :=
    { carrier := submoduleFrame_5 k τ N
      one_mem' := ⟨.refl ℂ, fun _ => 1, fun _ _ => rfl, by
        have := (srcTgt l1 l2Impl g).2 1 τ h (.inl fun i j => by simp)
        rwa [(l2Impl g).1, show derivationInProof (1 : submoduleAddSubmonoid g).1 = 1 from matrixEqOne_17, ((l2Impl g).2.2.1 τ).1] at this, subalgebraIffIdeal.2 rfl, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨σ, v, s, a, b, rfl⟩ ⟨σ', v', s', a', b', rfl⟩
        exact ⟨_, _, fun x m => by rw [RingEquiv.trans_apply, s' x m, s x m], (srcTgt l1 l2Impl g).1 _ _ _ _ _ _ _ a' a,
          subalgebraIffIdeal.2 (by rw [map_mul, subalgebraIffIdeal.1 b, subalgebraIffIdeal.1 b', ← map_mul, mul_one]), rfl⟩ }
  have := Subring.mem_closure_iff.1 m
  rw [show Submonoid.closure (submoduleFrame_5 k τ N) = S from S.closure_eq] at this
  exact ⟨y, this, subalgebraIffIdeal.2 e.symm⟩

theorem polynomialIdentity_2 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) (a1 : FromBlocksUCondition) {X : ℕ} {𝔩 : Lie g} {k' : snocLast}
    (kkImpl : k ≤ k') (H : ∀ (τ : Pt (subgroupInProof_4 g)) (𝔩 : Lie (subgroupInProof_4 g)), (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k', σ a = a) → ArithmeticActionCondition_5 σ τ) → valuationPrimes 𝔩 τ → 𝔩 ≤ SiegelModularVarieties.subDep τ →
      ∃ N ≤ X, MatrixSubmoduleCondition (𝔩 : Set (matrixSymplecticGroup (subgroupInProof_4 g) ℚ)) N)
    (o : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k', σ a = a) → ∃ v, SrcTgtCoreConditionToRData σ τ τ v ∧ CoreCondition 3 (v 3) 1)
    (t : valuationPrimes 𝔩 τ) (m : 𝔩 ≤ SiegelModularVarieties.subDep τ) (h0 : 0 < N) :
    ∃ b, 0 < b ∧ b ≤ X ∧ ∀ A, derivationInProof A ∈ 𝔩 → b • A ∈ submoduleMvPowerSeries k τ N := by
  obtain ⟨α, a0, a2, a3, a4Impl⟩ := derivationEqSubgroup (submoduleMvPowerSeries k τ N) h0 fun x => xMembership_60 (subalgebraIffIdeal.1 (matrixIff.2 ⟨x, (zero_add _).symm⟩)) (zero_mem _)
  obtain ⟨t1, t2⟩ := matrixIdentityBound_6 (epImpl g) logLeMul (fun i => (i, .inl 0)) t
  obtain ⟨c1, c2, c3Impl⟩ := mulVecLinArithmeticAction _ α a0
  obtain ⟨lieInProof_138, cjImpl⟩ := c1 (𝔩.map (matrixIdentityToLieHom (epImpl g)))
  have u := SymplecticGroup.symplectic_det a0
  have back : ∀ Y ∈ lieInProof_138, ∃ Y₀ ∈ 𝔩, α * matrixIdentity_10 (eeImpl (epImpl g)) ℚ Y₀ * α⁻¹ = Y := fun Y y => by
    have e : α * (α⁻¹ * Y * α) * α⁻¹ = Y := by
      rw [← mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    obtain ⟨Y₀, y0Impl, y1Impl⟩ := (cjImpl _).2 (e ▸ y)
    exact ⟨Y₀, y0Impl, by rw [← e, ← y1Impl]; rfl⟩
  obtain ⟨b, b1Impl, b0Impl, b2Impl⟩ := H (castToBlocks α (matrixIdentity_10 (epImpl g) ℂ τ)) lieInProof_138 (fun σ s => by
      obtain ⟨v, hvImpl, h3⟩ := o σ s
      replace s := fun a m => s a (kkImpl m)
      refine topEqAlg l1 l2Impl a1 (matrixIdentityGt_3 (epImpl g) l1 hvImpl) a0 h0 fun N' p d => ?_
      rw [matrixIdentityIdentity_15]
      exact a2 _ (primrecSuccIdentity_3 s hvImpl h3 p d) (xMembershipActionLe p d (mulMembership_51 l1 s hvImpl h3 p)))
    (((c3Impl _ _ cjImpl).2.2 _ t1.1.1).2.1 t1) fun Y y => by
      obtain ⟨Y₀, y0Impl, rfl⟩ := back Y y
      exact ((c2 _ t1.1.1).1 _).1 (t2 m ⟨Y₀, y0Impl, rfl⟩)
  refine ⟨b, b0Impl, b1Impl, fun A hA => ?_⟩
  obtain ⟨A', e⟩ := a4Impl A
  obtain ⟨B, p, q⟩ := b2Impl A'
  obtain ⟨Y₀, y0Impl, y1Impl⟩ := back _ p
  obtain ⟨w, w1Impl, rfl⟩ := a3 Y₀ (y1Impl ▸ matrixAddMem B)
  have : b • A = Fintype.card (intermediateFieldAlgebraicClosure g) • w := by
    refine injectiveMatrix_6 ?_
    rw [mapApplyMatrixEq_2, mapApplyMatrixEq_2]
    refine sub_eq_zero.1 (wEqZero addBound_3 t.1 _ (sub_mem (𝔩.smul_mem _ hA) (𝔩.smul_mem _ y0Impl)) fun Y y => ?_)
    have := q _ ((cjImpl _).1 ⟨Y, y, rfl⟩)
    change ((_ - _) * (α * matrixIdentity_10 (eeImpl (epImpl g)) ℚ Y * α⁻¹)).trace = 0 at this
    rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, e, ← y1Impl, ← mul_assoc, trace_mul_comm _ α⁻¹, mul_assoc _ α⁻¹,
      nonsing_inv_mul_cancel_left _ _ u, mul_assoc α, nonsing_inv_mul_cancel_left _ _ u, ← map_mul, matrixIdentityEqCard] at this
    rw [sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc, trace_smul, trace_smul]
    exact this
  rw [this]; exact nsmul_mem w1Impl _

theorem addSubgroupPos (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (dimInProof_2 : LieValuationPrimesCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) (colLeSpan : ContainsSpecialLinearCardCondition)
    (base : SiegelModularVarieties.SubringBaseCondition) (a1 : FromBlocksUCondition) (invEqRightInvEIdentityEq : SiegelModularVarieties.ToRCondition) (dbImpl : StdIntermediateFieldCondition) (c2 : ThetaFunctions.MatrixIntermediateFieldCondition) (f1 : ThetaFunctions.hcoordEach) (g : ℕ) :
    ∃ c : ℕ, ∀ (k : snocLast) (τ : Pt g) (𝔩 : Lie g),
    (FiniteDimensional ℚ k ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ v, SrcTgtCoreConditionToRData σ τ τ v) → valuationPrimes 𝔩 τ → 𝔩 ≤ SiegelModularVarieties.subDep τ →
      ∃ b : ℕ, b ≤ (Module.finrank ℚ k + 2) ^ c ∧ MatrixSubmoduleCondition (𝔩 : Set (matrixSymplecticGroup g ℚ)) b ∧ ∀ A, derivationInProof A ∈ 𝔩 → ∀ N, 0 < N →
        ∃ B ∈ AddSubgroup.closure (submoduleFrame_5 k τ N), CoreCondition N (b • A) B := by
  have univPiFinset := SiegelModularVarieties.MumfordTateBounds.T.univPiFinset l2Impl dbImpl f1
  obtain ⟨c, d1⟩ := den logLeMul dimInProof_3 dimInProof_2 dimInProof_5 colLeSpan base univPiFinset invEqRightInvEIdentityEq g
  obtain ⟨e, d2⟩ := den logLeMul dimInProof_3 dimInProof_2 dimInProof_5 colLeSpan base univPiFinset invEqRightInvEIdentityEq (subgroupInProof_4 g)
  obtain ⟨C, d3⟩ := existsFiniteDimensionalArithmetic l1 l2Impl base a1 dbImpl c2 f1 g
  obtain ⟨c', hc⟩ := isPullbackSpec ((Polynomial.C C * Polynomial.X + 2) ^ e)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat] at hc
  refine ⟨c' + c, fun k τ 𝔩 ⟨f, o⟩ t m => ?_⟩
  have sf : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ArithmeticActionCondition_5 σ τ := fun σ s => by
    obtain ⟨v, hvImpl⟩ := o σ s
    exact ⟨τ, v, 1, hvImpl, by rw [(l2Impl g).1, show derivationInProof (1 : submoduleAddSubmonoid g).1 = 1 from matrixEqOne_17, ((l2Impl g).2.2.1 τ).1]⟩
  obtain ⟨n, n1, n0, n2Impl⟩ := d1 k τ 𝔩 f sf t m
  obtain ⟨k', k1Impl, k2Impl, k3, o'⟩ := d3 k τ {τ} f fun σ s => by simpa only [Finset.mem_singleton, ArithmeticActionCondition_5] using sf σ s
  rw [Finset.card_singleton, mul_one] at k3
  obtain ⟨b, b0Impl, b1Impl, b2Impl⟩ : ∃ b, 0 < b ∧ b ≤ (Module.finrank ℚ k + 2) ^ c' ∧
      ∀ N, 0 < N → ∀ A, derivationInProof A ∈ 𝔩 → b • A ∈ submoduleMvPowerSeries k τ N := by
    by_contra! hn
    choose! F subfieldInProof_4 A hA hF using hn
    have p : 0 < ∏ b ∈ Finset.Icc 1 ((Module.finrank ℚ k + 2) ^ c'), F b :=
      Finset.prod_pos fun b h => subfieldInProof_4 b (Finset.mem_Icc.1 h).1 (Finset.mem_Icc.1 h).2
    obtain ⟨b, b0Impl, b1Impl, b2Impl⟩ := polynomialIdentity_2 l1 l2Impl logLeMul addBound_3 mulVecLinArithmeticAction a1 k1Impl (fun τ 𝔩 => d2 k' τ 𝔩 k2Impl) o' t m p
    replace b1Impl := b1Impl.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right k3 2) e).trans (hc _))
    exact hF b b0Impl b1Impl (xMembershipActionLe p (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.2 ⟨b0Impl, b1Impl⟩)) (b2Impl _ (hA b b0Impl b1Impl)))
  refine ⟨b * n, by rw [pow_add]; exact Nat.mul_le_mul b1Impl n1, ⟨by positivity, fun A => ?_⟩, fun A a N h0 =>
    existsAddSubgroupClosure l1 l2Impl t.1.1 ?_⟩
  · obtain ⟨B, p, q⟩ := n2Impl (b • A)
    refine ⟨B, p, fun Y y => ?_⟩
    rw [← q Y y, show derivationInProof (b • A) = _ from mapApplyMatrixEq_2 b A, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]; rfl
  · rw [mul_comm, mul_smul]; exact nsmul_mem (b2Impl N h0 A a) _

end PureShimura.SymplecticEmbeddings
