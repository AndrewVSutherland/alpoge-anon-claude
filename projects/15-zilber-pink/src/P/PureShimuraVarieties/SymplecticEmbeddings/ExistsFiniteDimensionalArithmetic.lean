import P.PureShimuraVarieties.SymplecticEmbeddings.SymplecticGroupSymplecticGroup
import P.MumfordTateHeights.ThetaFunctions.StatementEqProofType
import P.MumfordTateHeights.ThetaFunctions.FractionRingAlgebraMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds IntermediateField
variable {g : ℕ}

open SiegelModularVarieties.MumfordTateBounds.T in
theorem arithmeticActionLeSubalgebra (h2 : TendstoFilterCondition) (d1 : StdIntermediateFieldCondition) (f1 : ThetaFunctions.hcoordEach) {M : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) :
    ∃ C : ℕ, ∀ (τ : Pt g) (k : snocLast) (S : Finset (Pt g)), FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
      (∀ σ, submoduleMatrix_2 k σ → ∃ (τ' : Pt g) (u : _) (γ : submoduleAddSubmonoid g), SrcTgtCoreConditionToRData σ τ τ' u ∧ arithmeticActionImpl γ.1 τ' ∈ S) →
        ∃ k₁, k ≤ k₁ ∧ subalgebraInProof M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card) := by
  classical
  have MvPolynomialCondition_2 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (toLexInProof g M → toLexInProof g M)) ×ˢ
    Fintype.piFinset fun _ : toLexInProof g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, a4Impl⟩ := f1 k (toLexInProof g M × toLexInProof g M) (fun p => matrixIdentity_3 M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * spanBound M w.2 (w.1.1 p.2) / (w.1.2 p.1 * spanBound M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, padicAlgCl_21, v⟩ := m.val
      obtain ⟨π, ζ, z1Impl, -, z2Impl⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := z2Impl τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff MvPolynomialCondition_2.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 x2Impl using fun c : toLexInProof g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (spanBound M τ c) = κ / s * (ξ c / ζ (f c) * spanBound M (arithmeticActionImpl γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using z1Impl (f c)
        rw [x2Impl] at this
        rw [s2, show σ (spanBound M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), arithmeticActionImpl γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset MvPolynomialCondition_2 _).2 (by rw [div_pow, x1, z1Impl, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [matrixIdentity_3, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero padicAlgCl_21 s0)]
  exact ⟨k₁, a2, ⟨m.src, a1, a2 hζ, fun c₀ c => a4Impl (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

open ThetaFunctions in
theorem subalgebraSubmoduleMatrix (l2Impl : TendstoFilterCondition) (base : SiegelModularVarieties.SubringBaseCondition) (a1 : FromBlocksUCondition) (a4Impl : CoreConditionRingEquivCondition) (d : StdIntermediateFieldCondition) (c2 : MatrixIntermediateFieldCondition) (g : ℕ) :
    PrimesPminLogPminData fun M => ∀ (τ : Pt g) k σ, subalgebraInProof M k τ → submoduleMatrix_2 k σ → ∃ u, SrcTgtCoreConditionToRData σ τ τ u ∧ SiegelModularVarieties.CoreCondition M (u M) 1 := by
  refine impInProof (dvdMulRightDvdMulLeftGt (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨modelInProof, 𝒯, B⟩, a1⟩ τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast isPrimitiveRoot (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (aMemAlgebraicClosure hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), powIdentity_37] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : SiegelModularVarieties.CoreCondition (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, padicAlgCl_21, h⟩ := mk.val
  replace h : ∀ c, σ (spanBound M τ c) = κ * spanBound M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [depEqAlgHom] at p
    rw [spanBoundEqFinrankIdentity d hk.1, spanBoundEqFinrankIdentity d mk.tgt, ← finrankIdentityIdentity_9 d hk.1, h M _ (by positivity) dvd_rfl, finrankIdentityIdentity_9 d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := ThetaFunctions.matrixIff.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, polynomialIdentity, polynomialIdentity, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, powerSeries⟩ := B.aevalIdentity_3 τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 powerSeries c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * spanBound M τ c₀ / σ (spanBound M τ c₀), div_ne_zero (mul_ne_zero padicAlgCl_21 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [matrixIdentity_3, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have hImpIdentity := (B.idealIdentity_2 γ hγ).imp (coreCondition (modelInProof.mul_left 2)) (coreCondition (modelInProof.mul_left 2))
  have mulLePow : M ∣ 2 * M ^ 2 := (dvd_pow_self M two_ne_zero).mul_left 2
  have u4 := (coreConditionIff.1 (mk.zModIdentity M _ (by positivity) mulLePow)).trans (coreConditionIff.1 (coreCondition mulLePow u1))
  have m1 := (a4Impl g).1 σ _ _ _ _ _ _ mk ((a4Impl g).2 γ τ' mk.tgt hImpIdentity)
  obtain e | e := (B.idealIdentity_2 γ hγ).imp (coreCondition (Dvd.intro_left 2 rfl)) (coreCondition (Dvd.intro_left 2 rfl))
  · exact ⟨_, m1, by simpa only [coreConditionIff, map_mul, u4, map_one, mul_one] using e⟩
  · have prodEqMul := (a4Impl g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr (coreConditionIff.2 rfl))
    rw [(l2Impl g).1 (Subtype.val (⟨-1, _⟩ : submoduleAddSubmonoid g)), show derivationInProof (-1 : matrixSymplecticGroup g ℤ) = -1 from (matrixMapApplyEq _).trans (congrArg _ matrixEqOne_17),
      ((l2Impl g).2.2.1 _).2] at prodEqMul
    exact ⟨_, (a4Impl g).1 σ _ _ _ _ _ _ m1 prodEqMul, by
      simp only [coreConditionIff, map_mul, u4, coreConditionIff.1 e, map_one, map_neg, mul_one, neg_mul_neg]⟩

theorem existsFiniteDimensionalArithmetic (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (base : SiegelModularVarieties.SubringBaseCondition) (a1 : FromBlocksUCondition) (dbImpl : StdIntermediateFieldCondition) (c2 : ThetaFunctions.MatrixIntermediateFieldCondition) (f1 : ThetaFunctions.hcoordEach) (g : ℕ) :
    ∃ C : ℕ, ∀ (k : snocLast) (τ : Pt g) (S : Finset (Pt g)), FiniteDimensional ℚ k →
      (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ (τ' : Pt g) (u : _) (γ : submoduleAddSubmonoid g), SrcTgtCoreConditionToRData σ τ τ' u ∧ arithmeticActionImpl γ.1 τ' ∈ S) →
        ∃ k' : snocLast, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ C * Module.finrank ℚ k * S.card ∧
          ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k', σ a = a) → ∃ v, SrcTgtCoreConditionToRData σ τ τ v ∧ SiegelModularVarieties.CoreCondition 3 (v 3) 1 := by
  obtain ⟨M₀, h0, H⟩ := dvdMulRightDvdMulLeftGt (base g 1 one_pos) (subalgebraSubmoduleMatrix l2Impl base a1 (ThetaGaloisAction.srcTgt l1 l2Impl) dbImpl c2 g)
  have hM : 0 < 3 * M₀ := by omega
  obtain ⟨⟨-, 𝒯, b⟩, continuousLinearMapInProof⟩ := H _ hM (Dvd.intro_left 3 rfl)
  have d3 : 3 ∣ 3 * M₀ := Dvd.intro _ rfl
  generalize 3 * M₀ = M at *
  obtain ⟨C, univPiFinset⟩ := arithmeticActionLeSubalgebra l2Impl dbImpl f1 b hM
  have existsEqNegOfNatSmul : IsIntegral ℚ _ := ((isPrimitiveRoot_2 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional existsEqNegOfNatSmul
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, fun k τ S f h => ?_⟩
  obtain ⟨k₁, a, b, c⟩ := univPiFinset τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) S inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => h σ fun a m => s a (le_sup_right (b := k) m)
  refine ⟨k₁, le_sup_right.trans a, b.2.1, c.trans ?_, fun σ s => ?_⟩
  · exact (Nat.mul_le_mul_right _ (finrank_sup_le _ k)).trans (le_of_eq (by ring))
  · obtain ⟨v, x, y⟩ := continuousLinearMapInProof τ k₁ σ b s
    exact ⟨v, x, coreConditionIff.2 ((coreConditionIff.1 (x.zModIdentity 3 M hM d3)).trans (coreConditionIff.1 (coreCondition d3 y)))⟩

end PureShimura.SymplecticEmbeddings
