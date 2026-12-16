import P.PureShimuraVarieties.SymplecticEmbeddings.MulKroneckerMulFromBlocksMultiply
import P.PureShimuraVarieties.SymplecticEmbeddings.FderivIdentityTgt
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
import P.MumfordTateHeights.ThetaFunctions.FinrankPosTransLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction IntermediateField
open SiegelModularVarieties.MumfordTateBounds (snocLast subalgebraInProof ArithmeticActionSpanBoundCondition dvdMulRightDvdMulLeftGt isPrimitiveRoot_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem isPullbackSpec (p : Polynomial ℕ) : ∃ c, ∀ x, p.eval x ≤ (x + 2) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun x => ?_⟩
    have := (ha x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have := (hb x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [Polynomial.eval_add, pow_succ, mul_add]
    omega
  | monomial k a =>
    refine ⟨a + k, fun x => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (by omega) k)

theorem matrixIff {N : ℕ} {A B : matrixSymplecticGroup g ℤ} : CoreCondition N A B ↔ ∃ K, A = B + N • K := by
  refine ⟨fun h => ?_, fun ⟨K, h⟩ i j => ⟨K i j, by rw [h, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]⟩⟩
  choose K hK using h
  refine ⟨Matrix.of K, eq_add_of_sub_eq' ?_⟩
  ext i j; rw [hK, Matrix.smul_apply, nsmul_eq_mul, of_apply]
theorem derivationIdentity_92 {N : ℕ} {A B : matrixSymplecticGroup g ℤ} (h : CoreCondition N A B) : ∃ K, EvalElimCondition K ∧ derivationInProof A = derivationInProof B + (N : ℚ) • K := by
  obtain ⟨K, rfl⟩ := matrixIff.1 h
  exact ⟨idealEqTop K, matrixAddMem K, by rw [← mapApplyMatrixEq_2]; exact addIdentity_411 _ _⟩
def ArithmeticActionCondition_5 (σ : ℂ ≃+* ℂ) (τ : Pt g) : Prop := ∃ (τ' : Pt g) (u : _) (γ : submoduleAddSubmonoid g), SrcTgtCoreConditionToRData σ τ τ' u ∧ arithmeticActionImpl γ.1 τ' = τ

theorem topEqAlg (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (a1 : FromBlocksUCondition) {σ : ℂ ≃+* ℂ} {τ : Pt g} {u : ℕ → matrixSymplecticGroup g ℤ} (h : SrcTgtCoreConditionToRData σ τ τ u) {α : matrixSymplecticGroup g ℚ}
    (hα : α ∈ symplecticGroup (Fin g) ℚ) {N₀ : ℕ} (h0 : 0 < N₀) (hs : ∀ N, 0 < N → N₀ ∣ N → EvalElimCondition (α * derivationInProof (u N) * α⁻¹)) :
    ArithmeticActionCondition_5 σ (castToBlocks α τ) := by
  obtain ⟨M, hM, a1⟩ := a1 g
  obtain ⟨τ', v, hvImpl, -⟩ := a1 M hM dvd_rfl σ _ (toRIdentity l2Impl hα h.src).1
  obtain ⟨β, hβ, ⟨D, A, B, hD, hA, hB, hc⟩, rfl⟩ := uAevalIdentity l1 l2Impl g σ τ τ τ' u v α hα h hvImpl
  obtain ⟨w, -, hw⟩ := (iffPosOfDvdOfPosCastNeZero.1 hvImpl).2.2.fderivIdentity (subgroupGtArithmeticAction l1 hvImpl.tgt)
  obtain ⟨δ, hδ, e⟩ : ∃ δ ∈ symplecticGroup (Fin g) ℚ, δ * β = α :=
    ⟨_, (⟨α, hα⟩ * (⟨β, hβ⟩ : symplecticGroup (Fin g) ℚ)⁻¹).2,
      congrArg Subtype.val (inv_mul_cancel_right (⟨α, hα⟩ : symplecticGroup (Fin g) ℚ) ⟨β, hβ⟩)⟩
  have z : EvalElimCondition δ := by
    obtain ⟨a, a0, matrixInProof_62⟩ := valuePos_45 δ
    obtain ⟨b, b0Impl, subringInProof_19⟩ := valuePos_45 α⁻¹
    have inlInr_2 : 0 < D * (N₀ * (a * b)) := by positivity
    have s := hs _ inlInr_2 ((Dvd.intro _ rfl).mul_left D)
    obtain ⟨K, hKMembership_4, e1⟩ := derivationIdentity_92 (hc _ inlInr_2)
    obtain ⟨K', hDerivationIdentityMatrixZMod, e2⟩ := derivationIdentity_92 (subalgebraIffIdeal.2 (((matrixZMod _).map_mul _ _).trans ((hw _ inlInr_2).2.trans (matrixZMod _).map_one.symm)))
    rw [mulIdentity_12, show derivationInProof (1 : matrixSymplecticGroup g ℤ) = 1 from matrixEqOne_17] at e2
    rw [mulIdentity_12, mulIdentity_12, hA, hB, Nat.cast_mul, mul_smul, mul_smul_comm, smul_mul_assoc, ← smul_add] at e1
    replace e1 := smul_right_injective _ (by exact_mod_cast hD.ne' : (D : ℚ) ≠ 0) e1
    have inrEqPow : EvalElimCondition (derivationInProof (w (D * (N₀ * (a * b))))) := matrixAddMem _
    generalize derivationInProof (v _) = x, derivationInProof (u _) = y, derivationInProof (w _) = x' at *
    have e3Impl : δ * x = α * y * α⁻¹ + (N₀ : ℚ) • (((a : ℚ) • δ) * K * ((b : ℚ) • α⁻¹)) := by
      rw [← mul_nonsing_inv_cancel_right α x (SymplecticGroup.symplectic_det hα), e1, ← mul_assoc, mul_add, add_mul,
        ← mul_assoc, e]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]
    have e4 : δ = δ * x * x' - ((D * (N₀ * b) : ℕ) : ℚ) • (((a : ℚ) • δ) * K') := by
      rw [mul_assoc, e2, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, ← Nat.cast_mul,
        show D * (N₀ * b) * a = D * (N₀ * (a * b)) by ring, add_sub_cancel_right]
    rw [e4, e3Impl]
    exact ((s.add (((matrixInProof_62.mul hKMembership_4).mul subringInProof_19).smul _)).mul inrEqPow).intermediateFieldGt ((matrixInProof_62.mul hDerivationIdentityMatrixZMod).smul _)
  obtain ⟨γ, rfl⟩ := z.ex
  refine ⟨_, v, ⟨γ, SymplecticGroup.mem_iff'.2 (injectiveMatrix_6 ?_)⟩, hvImpl, ?_⟩
  · rw [mulMemZmultiples, mulMemZmultiples, oneApplyMulEq]; exact SymplecticGroup.mem_iff'.1 hδ
  · rw [(l2Impl g).1, ← e]; exact ((((l2Impl g).2.2.2 β hβ).2 τ h.src).2.2 _ hδ).symm

theorem finrankInProof_11 {M : ℕ} {k : snocLast} {τ : Pt g} (h : subalgebraInProof M k τ) : IntermediateFieldFiniteDimensional ⊥ M (Module.finrank ℚ k) τ := by
  have := h.2.1
  let L : IntermediateField (⊥ : Subfield ℂ) ℂ := k.toSubfield.toIntermediateField fun q => bot_le (a := k.toSubfield) q.2
  have e : Module.finrank ℚ k = Module.finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  exact ⟨L, Module.finite_of_finrank_pos (e ▸ Module.finrank_pos), e.ge, h.2.2.2⟩

theorem asIdealEqP (base : SiegelModularVarieties.SubringBaseCondition) (univPiFinset : ArithmeticActionSpanBoundCondition) (g : ℕ) : PrimesPminLogPminData fun M => ∃ C : ℕ, ∀ (k : snocLast) (τ : Pt g), FiniteDimensional ℚ k →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ArithmeticActionCondition_5 σ τ) → ∃ k₁, subalgebraInProof M k₁ τ ∧ Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k := by
  obtain ⟨M₀, h0, H⟩ := base g 1 one_pos
  refine ⟨M₀, h0, fun M hM d => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM d
  obtain ⟨C, univPiFinset⟩ := univPiFinset g M 1 𝒯 b hM
  have existsEqNegOfNatSmul : IsIntegral ℚ _ := ((isPrimitiveRoot_2 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional existsEqNegOfNatSmul
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, fun k τ f h => ?_⟩
  obtain ⟨k₁, a, b⟩ := univPiFinset τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := h σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  refine ⟨k₁, a, b.trans ?_⟩
  rw [Finset.card_singleton, mul_one, mul_right_comm]
  exact Nat.mul_le_mul_right _ (finrank_sup_le _ _)

theorem den (logLeMul : ModelSequenceOfBlowupsCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (dimInProof_2 : LieValuationPrimesCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (colLeSpan : ContainsSpecialLinearCardCondition) (base : SiegelModularVarieties.SubringBaseCondition) (univPiFinset : ArithmeticActionSpanBoundCondition) (invEqRightInvEIdentityEq : SiegelModularVarieties.ToRCondition) (g : ℕ) :
    ∃ c : ℕ, ∀ (k : snocLast) (τ : Pt g) (𝔩 : Lie g), FiniteDimensional ℚ k → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ArithmeticActionCondition_5 σ τ) →
      valuationPrimes 𝔩 τ → 𝔩 ≤ SiegelModularVarieties.subDep τ → ∃ N ≤ (Module.finrank ℚ k + 2) ^ c, MatrixSubmoduleCondition (𝔩 : Set (matrixSymplecticGroup g ℚ)) N := by
  obtain ⟨M, hM, H⟩ := dvdMulRightDvdMulLeftGt (asIdealEqP base univPiFinset g) (invEqRightInvEIdentityEq g)
  obtain ⟨⟨C, dg⟩, a, b, cbImpl⟩ := H M hM dvd_rfl
  obtain ⟨e, colLeSpan⟩ := colLeSpan g
  obtain ⟨c, hc⟩ := isPullbackSpec (((Polynomial.C a * (Polynomial.C C * Polynomial.X) ^ b + 2) ^ e + 2) ^ e)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat] at hc
  refine ⟨c, fun k τ 𝔩 f s t m => ?_⟩
  obtain ⟨k₁, i, d⟩ := dg k τ f s
  obtain ⟨𝔥, N, h1, h2, h3, h4⟩ := cbImpl _ τ i.1 (finrankInProof_11 i)
  obtain ⟨m1, prodEqMul⟩ := (logLeMul g).2.2.2.2 τ i.1
  have n1 := ((dimInProof_5 g τ).2.1 _ h1).1
  have n2Impl := ((dimInProof_5 g τ).2.1 _ m1).1
  have mono : ∀ {x y : Lie g}, x ≤ y → submoduleSubmodule x τ ⊆ submoduleSubmodule y τ := fun l _ p =>
    ⟨p.1, Submodule.span_mono (Set.image_mono l) p.2⟩
  have w : submoduleSubmodule (SiegelModularVarieties.subDep τ) τ = submoduleSubmodule 𝔥 τ := ((((dimInProof_3 g _ τ n2Impl).2.2.2.1 _ n1).2 (mono (prodEqMul _ h1.2.2))).2 h2.le)
  obtain ⟨hPowBoundOneBound, oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4⟩ := (dimInProof_2 g 𝔥 τ).1 n1
  obtain ⟨-, p1, p2⟩ := (dimInProof_2 g hPowBoundOneBound τ).2 powBoundInProof
  obtain ⟨-, q1Impl, q2Impl⟩ := (dimInProof_2 g 𝔩 τ).2 t
  obtain ⟨N₁, r1, r2⟩ := colLeSpan 𝔥 hPowBoundOneBound τ N n1 powBoundInProof.1 oneMemPow mulBoundInProof_4 p1 h3
  obtain ⟨N₂, addBound, zMod_4⟩ := colLeSpan hPowBoundOneBound 𝔩 τ N₁ powBoundInProof.1 t.1 (q2Impl _ τ powBoundInProof.1 (by rw [oneBound, ← w]; exact mono m))
    ((p2 _ τ n2Impl (by rw [oneBound, w])).trans (prodEqMul _ (((logLeMul g).2.2.1 𝔩 _).2 t.1.2.2))) q1Impl r2
  refine ⟨N₂, addBound.trans (le_trans ?_ (hc _)), zMod_4⟩
  gcongr
  refine r1.trans ?_
  gcongr
  refine h4.trans ?_
  gcongr

end PureShimura.SymplecticEmbeddings
