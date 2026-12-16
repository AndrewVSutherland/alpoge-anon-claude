import P.SpecialClosureComplexity.AdicCongruenceSubgroups.DecMulVecMulVec
import P.PureShimuraVarieties.AdelicGaloisAction.Cardinal

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.genSubgroupEquiv
open Matrix NumberField Finset
open Module (finrank)
open L (MvPolynomialIsHomogeneousCondition matrixInProof_21 matrixCastEq comapIdentityEqOfRealHom matrixMapNegEq)
open E (snocLast)
open InvariantKernel (matrixInProof_8)

theorem supLeRingHom {E F : snocLast} {σ τ : ℂ ≃+* ℂ} (a : ValuationAlgebraMapCondition E σ τ) (b : ValuationAlgebraMapCondition F σ τ) : ValuationAlgebraMapCondition (E ⊔ F) σ τ := fun _ m =>
  sup_le (c := (RingHom.eqLocusField σ.toRingHom τ.toRingHom).toIntermediateField fun q => by
    show σ (algebraMap ℚ ℂ q) = τ (algebraMap ℚ ℂ q); simp) a b m
theorem subgroupEquiv_2 (F : snocLast) [FiniteDimensional ℚ F] (φ : F →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ y : F, σ y = φ y :=
  (SiegelModularVarieties.F.cardinalInProof F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
theorem logLeFinrank (E F : snocLast) [NumberField E] [NumberField ↥(E ⊔ F)] {c : ℕ} (hE : finrank ℚ E ≤ c) (hF : 20 * c ^ 6 ≤ finrank ℚ F)
    (s : Finset (ℂ ≃+* ℂ)) (hs : s.card ≤ c) (f : ℂ → ℝ) (pairIdentity : ∀ z, 0 ≤ f z) (ξ : ↥(E ⊔ F)) {A ρ : ℝ} (A1 : 1 ≤ A) (ackBound_4 : 0 ≤ ρ)
    (realInProof_96 : ρ ^ c ^ 3 ≤ A⁻¹) (h : ∀ σ : ℂ ≃+* ℂ, f (σ ξ) ≤ A ^ 8 ∧ ((¬ ∃ τ ∈ s, ValuationAlgebraMapCondition F σ τ) → f (σ ξ) ≤ 1 ∧
      (ValuationAlgebraMapCondition E σ (.refl ℂ) → f (σ ξ) ≤ ρ))) : ∏ φ : ↥(E ⊔ F) →+* ℂ, f (φ ξ) ≤ A⁻¹ := by
  classical
  choose e he using subgroupEquiv_2 (E ⊔ F)
  choose u hu using subgroupEquiv_2 E
  let res := fun φ : ↥(E ⊔ F) →+* ℂ => φ.comp (IntermediateField.inclusion (le_sup_left : E ≤ E ⊔ F)).toRingHom
  have re : ∀ φ z (m : z ∈ E), e φ z = res φ ⟨z, m⟩ := fun φ z m => he φ ⟨z, le_sup_left (a := E) m⟩
  obtain ⟨supportLeLog, hb⟩ : ∃ t : Finset _, ∀ φ, φ ∈ t ↔ ∃ τ ∈ s, ValuationAlgebraMapCondition F (e φ) τ := ⟨univ.filter _, fun _ => mem_filter_univ _⟩
  obtain ⟨fix, hx⟩ : ∃ t : Finset _, ∀ φ, φ ∈ t ↔ ValuationAlgebraMapCondition E (e φ) (.refl ℂ) := ⟨univ.filter _, fun _ => mem_filter_univ _⟩
  have subalgebraMatrixOfReal : (univ : Finset (E →+* ℂ)).card ≤ c := (Embeddings.card E ℂ).trans_le hE
  have c1 : 1 ≤ c := Module.finrank_pos.trans_le hE
  have h1 : supportLeLog.card ≤ c * c := by
    refine (card_le_card (t := s.biUnion fun τ => univ.filter fun φ => ValuationAlgebraMapCondition F (e φ) τ) fun φ m => by simpa using (hb φ).1 m).trans
      ((card_biUnion_le_card_mul _ _ c fun τ _ => (card_le_card_of_injOn res (fun _ _ => mem_univ _) fun φ a ψ b w =>
        RingHom.ext fun z => ?_).trans subalgebraMatrixOfReal).trans (by gcongr))
    rw [← he, ← he]
    exact supLeRingHom (fun z m => by rw [re φ z m, re ψ z m, w])
      (fun z m => ((mem_filter.1 a).2 z m).trans ((mem_filter.1 b).2 z m).symm) z z.2
  have h2 : 20 * c ^ 6 ≤ c * fix.card := by
    refine hF.trans ((IntermediateField.finrank_le_of_le_right (le_sup_right : F ≤ E ⊔ F)).trans ((Embeddings.card _ ℂ).ge.trans
      ((card_le_card_of_injOn (t := univ ×ˢ fix) (fun φ => (res φ, (u (res φ)).symm.toRingHom.comp φ)) (fun φ _ => ?_)
        fun φ _ ψ _ w => ?_).trans (by rw [card_product]; gcongr))))
    · exact mem_product.2 ⟨mem_univ _, (hx _).2 fun z m => (re _ z m).trans
        ((u (res φ)).symm_apply_eq.2 (hu (res φ) ⟨z, m⟩).symm)⟩
    · obtain ⟨a, b⟩ := Prod.mk.inj w
      rw [a] at b
      exact RingHom.ext fun z => (u (res ψ)).symm.injective (RingHom.congr_fun b z)
  have h3 : c ^ 3 * (8 * supportLeLog.card + 1) ≤ (fix \ supportLeLog).card := by
    have := le_card_sdiff supportLeLog fix
    have : 20 * c ^ 5 ≤ fix.card := Nat.le_of_mul_le_mul_left (le_of_eq_of_le (by ring) h2) c1
    have : c ^ 3 * (8 * supportLeLog.card + 1) ≤ 8 * c ^ 5 + c ^ 3 := le_of_le_of_eq (b := c ^ 3 * (8 * (c * c) + 1)) (by gcongr) (by ring)
    have : c ^ 3 ≤ c ^ 5 := pow_le_pow_right₀ c1 (by norm_num)
    have : c * c ≤ c ^ 5 := (pow_two c).ge.trans (pow_le_pow_right₀ c1 (by norm_num))
    omega
  have realInProof_37 : ρ ≤ 1 := (pow_le_one_iff_of_nonneg ackBound_4 (by positivity)).1 (realInProof_96.trans (inv_le_one_of_one_le₀ A1))
  calc _ ≤ ∏ φ, (if φ ∈ supportLeLog then A ^ 8 else 1) * (if φ ∈ fix \ supportLeLog then ρ else 1) := prod_le_prod₀ (fun _ _ => pairIdentity _) fun φ _ => by
        obtain ⟨a, b⟩ := h (e φ)
        rw [he] at a b
        rw [← hb, ← hx] at b
        by_cases w : φ ∈ supportLeLog
        · simpa [w] using a
        · by_cases w' : φ ∈ fix
          exacts [by simpa [w, w'] using (b w).2 w', by simpa [w, w'] using (b w).1]
    _ = (A ^ 8) ^ supportLeLog.card * ρ ^ (fix \ supportLeLog).card := by simp only [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]
    _ ≤ (A ^ 8) ^ supportLeLog.card * A⁻¹ ^ (8 * supportLeLog.card + 1) := mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one ackBound_4 realInProof_37 h3).trans
        ((pow_mul _ _ _).trans_le (pow_le_pow_left₀ (by positivity) realInProof_96 _))) (by positivity)
    _ = A⁻¹ := by rw [pow_succ A⁻¹, ← pow_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul]

section
variable {n m : ℕ} {L : LieLattice n} {L₁ : LieLattice m} {ι κ μ : Type} {F : snocLast}
theorem matrixIdentity_1085 (x : MatrixMvPolynomialCondition n ℝ) : matrixInProof_21 L (comapIdentity x) = (matrixInProof_21 L x).map (↑) := by
  show _ = Complex.ofRealHom.mapMatrix _
  rw [matrixInProof_21, matrixInProof_21, two_smul, two_smul, comapIdentityEqOfRealHom]
  simp only [map_add, map_one, map_pow]; rfl
theorem triImpl {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} {ε π : FlipCondition n ℂ} (p : MatrixCenDecData L L₁ J J' ε) (hJBound_3 : Jᴴ = Jᵀ)
    (hEqInProof_79 : J'ᴴ = J'ᵀ) {x : MatrixMvPolynomialCondition n ℂ} {x₁ : MatrixMvPolynomialCondition m ℂ} (e : J' *ᵥ x₁ = ε *ᵥ x) (i : π * ε * π = π * ε ∨ π * ε * π = ε * π)
    (k : πᴴ * isKillingDistinct L ℂ = isKillingDistinct L ℂ * π) (t : matrixInProof_21 L x * π = π ∨ matrixInProof_21 L x * π = -π) (a : FlipCondition m ℂ) (h : a = J * π * J') :
    a * a = a ∧ aᴴ * isKillingDistinct L₁ ℂ = isKillingDistinct L₁ ℂ * a ∧ (matrixInProof_21 L₁ x₁ * a = a ∨ matrixInProof_21 L₁ x₁ * a = -a) := by
  subst h
  have u : ad L₁ ℂ x₁ * J = J * ad L ℂ x := by rw [← p.mulIdentity_162, e, depIdentity_8 p.e, ← Matrix.mul_assoc, p.b]
  have w : matrixInProof_21 L₁ x₁ * (J * π * J') = J * (matrixInProof_21 L x * π) * J' := by
    simp only [matrixInProof_21, pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← u]
    simp only [Matrix.mul_assoc, ← u]
  have k' := congrArg transpose p.isKillingDistinct
  simp only [transpose_mul, transpose_transpose, matrixCastEq] at k'
  refine ⟨?_, ?_, t.imp (fun t => by rw [w, t]) fun t => by rw [w, t, Matrix.mul_neg, Matrix.neg_mul]⟩
  · rw [show J * π * J' * (J * π * J') = J * (π * (J' * J) * π) * J' by simp only [Matrix.mul_assoc], p.a]
    obtain i | i := i <;> rw [i]
    exacts [by simp only [Matrix.mul_assoc, p.c], by simp only [← Matrix.mul_assoc, p.b]]
  · rw [conjTranspose_mul, conjTranspose_mul, hJBound_3, hEqInProof_79, Matrix.mul_assoc, Matrix.mul_assoc, p.isKillingDistinct, ← Matrix.mul_assoc _ _ J', k]
    simp only [← Matrix.mul_assoc, k']
theorem sumMemMulMem [Fintype κ] {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ} (a : IntegralBoundLieCondition F A) (b : IntegralBoundLieCondition F B) : IntegralBoundLieCondition F (A * B) :=
  fun i j => sum_mem fun k _ => mul_mem (a i k) (b k j)
theorem matrixInProof_598 (A : Matrix ι κ ℚ) : IntegralBoundLieCondition F (matrixInProof_8 A) := fun _ _ => SubfieldClass.ratCast_mem F _
theorem subMemOneApply [Fintype ι] {π : ι → FlipCondition n ℂ} (a : ∀ i, IntegralBoundLieCondition F (π i)) : IntegralBoundLieCondition F (1 - ∑ i, π i) := fun i j =>
  sub_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (by rw [Matrix.sum_apply]; exact sum_mem fun k _ => a k i j)
theorem matrixSubmoduleEq (t : subringInProof_7 F) {A : Matrix ι κ ℂ} (a : IntegralBoundLieCondition F A) (σ : ℂ ≃+* ℂ) : (A.map σ)ᴴ = (A.map σ)ᵀ :=
  Matrix.ext fun i j => (t.2 _ (t.2 _ (a j i) σ).1 σ).2
theorem comapIdentityIffSubmodule {U : CoeffConstantZeroCondition n} {x : MatrixMvPolynomialCondition n ℝ} (a : x ∈ submoduleInProof_2 U) : comapIdentity x ∈ integralBound U :=
  L.toCMemIntegralBound.2 fun φ => L.toRMemSubmodule.1 a (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap)
end

section
variable {D D' : Dt} {i : subalgebraInProof D D'} {c q c₁ C C' q₁ : ℕ} {s : EmbeddingDimAddSubgroupToOverData i c q} {τ : periodPair_4 s} (κ : SubalgebraSubgroupFactorizationData τ c₁ C C' q₁)
def xiImpl (j : Fin s.R'.m) (g : subalgebraInProof_2 κ.D₁.n) : ℂ :=
  (s.R'.π j * κ.b.J' * matrixInProof_8 g.1 * κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J' * matrixInProof_8 g⁻¹.1 * κ.b.J).trace
theorem comapIdentityIdentity_68 (σ : ℂ ≃+* ℂ) : κ.b.J'.map σ *ᵥ comapIdentity κ.x' = s.ε.map σ *ᵥ comapIdentity i.x' := by
  have : κ.b.J' * idealEqTop ℂ κ.b.ι = s.ε := by
    have := congrArg (κ.b.J' * ·) κ.b.jjImpl.2.2.2.1
    simpa only [← Matrix.mul_assoc, κ.b.jjImpl.1, κ.b.jjImpl.2.2.1] using this
  rw [← congrArg (·.map σ) this, valuationSubringGtMul, ← mulVec_mulVec, SubalgebraSubgroupFactorizationData.x', W.aevalIff_2, L.comapIdentityEqOfReal]
  congr 2
  exact Matrix.ext fun a b => by simp [idealEqTop]
theorem valuationBound_14 (constantCoeffEqAlgebraMap : UltrafilterDerivationCondition_2) (g : subalgebraInProof_2 κ.D₁.n) (hg : MvPolynomialIsHomogeneousCondition κ.D₁.L g.1) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) : ‖σ (xiImpl κ j g)‖ ≤ mvPowerSeriesDvdDiagonal κ.D₁ κ.x' g ∧
    (σ (xiImpl κ j g) = 0 → κ.b.J.map σ * (s.R'.π j).map σ * κ.b.J'.map σ * matrixInProof_8 g.1 *
      (κ.b.J.map σ * (1 - ∑ j, s.R'.π j) * κ.b.J'.map σ) = 0) := by
  have rtImpl := s.rtImpl.2.1
  have jp := (integralBound_2 κ.b s.detBound.1.fa.2.2.1).map σ
  obtain ⟨k, e⟩ := (rtImpl.pr j).2.2.2.2.2 σ
  have hx := comapIdentityIffSubmodule rtImpl.pt.1.2.2
  have kkImpl : ∀ k, (s.R'.π k)ᴴ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * s.R'.π k := fun k => by
    rw [← valuationSubringEqMul, ← (rtImpl.pr k).2.2.2.2.1]; rfl
  have T := fun π => triImpl (π := π) jp (matrixSubmoduleEq s.fl.1 κ.b.rat.1 σ) (matrixSubmoduleEq s.fl.1 κ.b.rat.2.1 σ) (comapIdentityIdentity_68 κ σ)
  have := constantCoeffEqAlgebraMap κ.D₁ g (κ.b.J.map σ * s.R'.π k * κ.b.J'.map σ) (κ.b.J.map σ * (1 - ∑ j, s.R'.π j) * κ.b.J'.map σ) _ κ.x'
    (κ.b.toAffinePoint.2.2.1.2.2.2.1 _ rtImpl.pt.1.1) hg (matrixIdentity_1085 _) fun a m => (List.mem_pair.1 m).elim
    (T _ (.inl (mulIdentity_293 s.R' k jp.e)) (kkImpl k) ?_ a) (T _ (.inr (aEqB_2 fun y => ?_)) ?_ (.inl (aEqB_2 fun y => ?_)) a)
  · rw [xiImpl, trace_mul_comm, traceIdentity_11]
    simpa only [valuationSubringGtMul, matrixIdentity_80, sumIdentity_173 σ rtImpl, e, Matrix.mul_assoc] using this
  · obtain ⟨β, w⟩ : ∃ β : ℂ, matrixInProof_21 D.L (comapIdentity i.x') * s.R'.π k = β • s.R'.π k := ⟨1 + 2 * (s.R'.α k (comapIdentity i.x') * s.R'.α k (comapIdentity i.x')), by
      rw [matrixInProof_21, pow_two, add_mul, one_mul, smul_mul_assoc, mul_assoc, sumIdentity_85 s.R' k hx, mul_smul_comm, sumIdentity_85 s.R' k hx, add_smul,
        one_smul, mul_smul, mul_smul]⟩
    have := congrArg (HMul.hMul (matrixInProof_21 D.L (comapIdentity i.x'))) w
    rw [← mul_assoc, L.matrixEqOne_6 (L.comapIdentityIdentity (connectedComponentIn_subset _ _ rtImpl.pt.1.1)), one_mul, mul_smul_comm, w] at this
    have : ((β - 1) * (β + 1)) • s.R'.π k = 0 := by
      rw [show (β - 1) * (β + 1) = β * β - 1 by ring, sub_smul, mul_smul, ← this, one_smul, sub_self]
    rw [w]
    obtain z | z := smul_eq_zero.1 this
    · exact (mul_eq_zero.1 z).imp (fun z => by rw [sub_eq_zero.1 z, one_smul]) fun z => by
        rw [eq_neg_of_add_eq_zero_left z, neg_smul, one_smul]
    · exact .inl (by rw [z, smul_zero])
  · simp only [← mulVec_mulVec]
    exact sumEqA_2 s.R' (xMembership_12 s.R' jp.e (sumMemT s.R' y))
  · rw [conjTranspose_sub, conjTranspose_one, conjTranspose_sum, sub_mul, mul_sub, sum_mul, mul_sum, one_mul, mul_one]
    simp only [kkImpl]
  · rw [← mulVec_mulVec, matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec _ (ad _ _ _),
      (s.R'.mulEqDiagonal_2 _ hx).1 _ (sumMemT s.R' y), mulVec_zero, smul_zero, add_zero]
theorem normEqPow_5 (τ : periodPair_4 s) (l : PrImpl) : ‖(τ.N : ℚ_[l])‖ = if l ∈ τ.𝓛 then ((l.1 : ℝ) ^ τ.a l)⁻¹ else 1 := by
  rw [periodPair_4.N, Nat.cast_prod, norm_prod, ← prod_ite_eq' τ.𝓛 l fun l' => ((l.1 : ℝ) ^ τ.a l')⁻¹]
  refine prod_congr rfl fun l' _ => ?_
  rw [idealEqLog l (pow_pos l'.2.pos _), l'.2.factorization_pow, Finsupp.single_apply]
  by_cases e : l' = l
  · rw [if_pos e, if_pos (show l'.1 = l.1 from e ▸ rfl)]
  · rw [if_neg e, if_neg fun z => e (Subtype.ext z), pow_zero, inv_one]
theorem cardBound (idealSpan_3 : ContinuousFderivCondition) (τ : periodPair_4 s) {A : FlipCondition D.n ℂ} (hA : IntegralBoundLieCondition i.F A) (h : ∀ j, s.R'.z j ∈ lo D.L (-τ.hw) (-1) →
    s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0) (j : Fin s.R'.m) (hj : ad D.L ℂ (s.R'.z j) * i.e ≠ 0) :
    s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0 := by
  have rtImpl := s.rtImpl.2.1
  obtain ⟨w₁, w₂, w₃, w₄⟩ := τ.evalEqSuccAbove.w
  have cjImpl : ∀ σ, ValuationAlgebraMapCondition i.F σ (.refl ℂ) → ∀ j k, (s.R'.π k).map σ = s.R'.π j → s.R'.π k * A * (1 - ∑ j, s.R'.π j) = 0 →
      s.R'.π j * A * (1 - ∑ j, s.R'.π j) = 0 := fun σ a j k e z => by
    rw [← e, ← aIdentity_26 σ hA a, ← sumIdentity_173 σ rtImpl, ← valuationSubringGtMul, ← valuationSubringGtMul, z]; exact Matrix.map_zero _ (map_zero σ)
  obtain ⟨σ, hσ, w⟩ : ∃ σ, ValuationAlgebraMapCondition i.F σ (.refl ℂ) ∧ s.R'.α j (σ ∘ τ.hw) ≠ 0 := by
    by_contra! w
    exact hj (((idealSpan_3 _ _ D.L D'.L ℂ _ s.R' _ _ _ (L.detNeZero D.mem) (L.detNeZero D'.mem) s.detBound.2.2.1 s.detBound.2.2.2.2.1).2.2.2 j).2.1
      fun a m => Submodule.span_le (p := LinearMap.ker (s.R'.α j)).2 (by rintro _ ⟨σ, p, rfl⟩; exact w σ p)
        (s.hy.2.2.2.2.2.2.2.1 _ w₁ w₂ w₃ (fun z m => let ⟨k, e⟩ := spec w₄ m; ⟨k, by simpa using e⟩) a m))
  obtain ⟨k, e⟩ := (rtImpl.pr j).2.2.2.2.2 σ.symm
  replace e : (s.R'.π k).map σ = s.R'.π j := e ▸ Matrix.ext fun a b => σ.apply_symm_apply _
  refine cjImpl σ hσ j k e ?_
  obtain ⟨m, hm⟩ := subringInProof_14 s.R' k w₁ w₄
  obtain l | rfl | l := lt_trichotomy m 0
  · refine cjImpl starRingAut (fun z m => (s.fl.1.2 z m (.refl ℂ)).2) k (s.R'.valuationSubringInProof_2 k) ((rtImpl.pr _).2.2.2.2.1.trans (by rw [valuationSubringEqK]))
      (h _ (yMembership_2 (j := m) (by omega) (addLeN.2 ?_)))
    rw [matrixMapNegEq, neg_mulVec, ((s.R'.mulEqDiagonal_2 _ w₁).2 _).1, ((s.R'.mulEqDiagonal_2 _ w₁).2 _).2, hm, neg_smul, neg_neg]
  · have := congrArg (·.map σ) (sumIdentity_85 s.R' k w₁)
    simp only [valuationSubringGtMul, algebraMapIdentity_2, e, sumIdentity_85 s.R' j (integralBoundBound σ w₁), hm, Int.cast_zero, zero_smul, Matrix.map_zero _ (map_zero σ)] at this
    exact absurd ((s.R'.continuousLinearMapProj j).2.1.symm.trans (by rw [(smul_eq_zero.1 this).resolve_left w, zero_mulVec])) (s.R'.continuousLinearMapProj j).1
  · refine h _ (yMembership_2 (j := -m) (by omega) (addLeN.2 ?_))
    rw [matrixMapNegEq, neg_mulVec, ((s.R'.mulEqDiagonal_2 _ w₁).2 _).1, hm, Int.cast_neg, neg_smul]
end

theorem mulBoundInProof (polynomialIdentityLog : MatrixSubalgebraCondition) (matrixMembership_15 : SubringMatrixCondition_8) (constantCoeffEqAlgebraMap : UltrafilterDerivationCondition_2) (normBoundInProof_10 : NumberFieldPrimeCondition_8) (idealSpan_3 : ContinuousFderivCondition) : aevalIdentityEqArithmeticAction := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := matrixMembership_15 c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨k, hk⟩ := h₀ C C' hC
  clear h₀
  refine ⟨(k + 11) * (c * c₁), fun D D' i q s τ q₁ κ hf q₂ H a a' ta hLamEqHa hH hN j hj y hy => ?_⟩
  replace hk := hk D D' i q s τ q₁ κ q₂ a a' ta hLamEqHa
  have rtImpl := s.rtImpl.2.1
  have jp := integralBound_2 κ.b s.detBound.1.fa.2.2.1
  have := congrArg (· *ᵥ y) (cardBound idealSpan_3 τ (sumMemMulMem (sumMemMulMem κ.b.rat.2.1 (matrixInProof_598 (a * a'⁻¹).1)) κ.b.rat.1) (fun j hj => ?_) j hj)
  · simpa only [← mulVec_mulVec, sumEqA_2 s.R' hy, zero_mulVec] using this
  have ar := fun σ => valuationBound_14 κ constantCoeffEqAlgebraMap (a * a'⁻¹) (mul_mem ta.1 (inv_mem hLamEqHa.1)).1.1.1 σ j
  by_contra ne
  have x0 : xiImpl κ j (a * a'⁻¹) ≠ 0 := fun z => ne (aEqB_2 fun y => by
    have e : κ.b.J * s.R'.π j * κ.b.J' * matrixInProof_8 (a * a'⁻¹).1 * (κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J') = 0 := (ar (.refl ℂ)).2 z
    have := congrArg (fun X => (s.R'.π j * κ.b.J' * X * κ.b.J) *ᵥ (1 - ∑ j, s.R'.π j) *ᵥ y) e
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ κ.b.J' κ.b.J, jp.a, mulIdentity_293 s.R' j jp.e, Matrix.mul_assoc _ s.ε κ.b.J', jp.c,
      Matrix.mul_zero, Matrix.zero_mul, zero_mulVec] at this ⊢
    rwa [← mulVec_mulVec, ← mulVec_mulVec, sumEqA_2 s.R' (xMembership_12 s.R' jp.e (sumMemT s.R' y)), mulVec_mulVec, Matrix.mul_assoc, jp.b,
      mulVec_mulVec] at this)
  have q0 := κ.b.toAffinePoint.2.1
  have p0 := ta.2.1
  have := s.rtImpl.1.pt.2.2.1
  have := rtImpl.pt.2.2.1
  have := s.fl.1.1
  have : NumberField ↥(s.L ⊔ s.L') := {}
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have hToVal : ∀ j, IntegralBoundLieCondition (s.L ⊔ s.L' ⊔ i.F) (s.R'.π j) := fun j p r =>
    le_sup_left (a := s.L ⊔ s.L') (le_sup_right (a := s.L) ((rtImpl.pr j).2.2.1 p r))
  have prodApply : IntegralBoundLieCondition (s.L ⊔ s.L' ⊔ i.F) κ.b.J := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 p r)
  have hLeSupRightIdentity_2 : IntegralBoundLieCondition (s.L ⊔ s.L' ⊔ i.F) κ.b.J' := fun p r => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 p r)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ↥(s.L ⊔ s.L' ⊔ i.F), ξ.1 = xiImpl κ j (a * a'⁻¹) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := ⟨⟨_, sum_mem fun p _ =>
    sumMemMulMem (sumMemMulMem (sumMemMulMem (sumMemMulMem (sumMemMulMem (sumMemMulMem (sumMemMulMem (hToVal j) hLeSupRightIdentity_2) (matrixInProof_598 _)) prodApply) (subMemOneApply hToVal)) hLeSupRightIdentity_2) (matrixInProof_598 _)) prodApply p p⟩ *
      q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4), by push_cast; rfl⟩
  have hEquiv : ∀ σ : ℂ ≃+* ℂ, σ ξ = σ (xiImpl κ j (a * a'⁻¹)) * q₁ ^ k * (q₁ ^ 6 * q₂ ^ 4) := fun σ => by simp [hξ]
  have hMap_4 : 1 ≤ q₁ + q₂ + H := by omega
  have := normBoundInProof_10 _ ξ τ.N ((q₁ + q₂ + H : ℕ) ^ (k + 11)) (fun z => by
      have := congrArg Subtype.val z
      rw [hξ] at this
      simp [x0, q0.ne', p0.ne'] at this)
    (Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hN)) (fun φ => ?_) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, ?_⟩
  · rw [← pow_mul] at this
    norm_cast at this
    exact hN.not_ge (this.trans (Nat.pow_le_pow_right hMap_4 (Nat.mul_le_mul_left _
      ((IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul s.rtImpl.2.2 κ.num.2.2.1)))))
  · obtain ⟨σ, e⟩ := subgroupEquiv_2 _ φ
    have := (ar σ).1.trans hH
    simp only [← e, hEquiv, norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ ((q₁ + q₂ + H : ℕ) : ℝ) * (q₁ + q₂ + H : ℕ) ^ k * ((q₁ + q₂ + H : ℕ) ^ 6 * (q₁ + q₂ + H : ℕ) ^ 4) := by
          gcongr
          exacts [this.trans (Nat.cast_le.2 (by omega)), by omega, by omega, by omega]
      _ = _ := by ring
  obtain ⟨l, rfl⟩ : ∃ l' : PrImpl, l'.1 = l := ⟨⟨l, Fact.out⟩, rfl⟩
  show ∏ φ : _ →+* ℂ, (τ.v l).ν (φ ξ) ≤ _
  have n1 : ∀ N : ℕ, (τ.v l).ν N ≤ 1 := fun N => (polynomialIdentityLog 2).2.1 _ _ (isIntegral_natCast N)
  rw [Rat.cast_natCast, normEqPow_5]
  split_ifs with hl
  · obtain ⟨S, hS, cS⟩ := s.fl.2.2.2.2.2.1 l (τ.v l)
    obtain ⟨-, -, -, tendstoGtAtTop, -, rc, -⟩ := τ.pl l hl
    have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (expLeY l)
    have c1 : 0 < c := Module.finrank_pos.trans_le s.rtImpl.2.2
    refine logLeFinrank _ _ s.rtImpl.2.2 hf S hS _ (τ.v l).ν.nonneg ξ A1 (ρ := max (τ.r l) (l.1 ^ τ.a l)⁻¹) (by positivity) ?_ fun σ => ?_
    · obtain e | e := max_choice (τ.r l) (l.1 ^ τ.a l)⁻¹ <;> rw [e]
      exacts [by rwa [← one_div, le_div_iff₀ (by positivity)],
        pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ A1) (by positivity)]
    have u : (τ.v l).ν (σ ξ) ≤ (τ.v l).ν (σ (xiImpl κ j (a * a'⁻¹)) * q₁ ^ k) := by
      rw [hEquiv, map_mul]; exact mul_le_of_le_one_right ((τ.v l).ν.nonneg _) (by exact_mod_cast n1 (q₁ ^ 6 * q₂ ^ 4))
    obtain ⟨u₁, lamSubmodule⟩ := hk j hj l hl σ
    exact ⟨u.trans (u₁.trans_eq (pow_mul' _ _ _)), fun nb => (lamSubmodule fun ⟨ρ, p, e⟩ => nb ((cS ρ p).imp fun _ w =>
      ⟨w.1, fun z m => (e z m).trans (w.2 z m)⟩)).imp u.trans fun w e => u.trans (w e)⟩
  · refine prod_le_one₀ (fun _ _ => (τ.v l).ν.nonneg _) fun φ _ => ?_
    obtain ⟨σ, e⟩ := subgroupEquiv_2 _ φ
    have psImpl : ∀ N : ℕ, 0 < N → 0 < (τ.v l).ν N := fun N p => (τ.v l).ν.pos (Nat.cast_ne_zero.2 p.ne')
    have u₁ := psImpl _ q0
    have lamSubmodule := psImpl _ p0
    have matrixInProof_966 := fun j => matrixInProof_180 σ polynomialIdentityLog (τ.v l).toVal (rtImpl.pr j).2.1 κ.num.1 q0
    have rangeInProof_5 := matrixInProof_180 σ polynomialIdentityLog (τ.v l).toVal κ.b.rat.2.2.1 dvd_rfl q0
    have matrixInProof_969 := matrixInProof_180 σ polynomialIdentityLog (τ.v l).toVal κ.b.rat.2.2.2.1 dvd_rfl q0
    have b0Impl := matrixInProof_316 ((one_le_inv₀ u₁).2 (n1 _)) matrixInProof_966
    have G : ∀ a a', κ.subringInProof_7 q₂ a → κ.subringInProof_7 q₂ a' → matrixInProof_25 (τ.v l).toVal (((τ.v l).ν q₂)⁻¹ * ((τ.v l).ν q₂)⁻¹) (matrixInProof_8 (a * a'⁻¹).1) :=
      fun a a' p p' => by
        rw [← matrixIdentity_126 (τ.v l), map_mul, map_inv, normIdentity_8]
        exact matrixToVal_2 _ (((p.2.2 l).1 hl).1.mul ((p'.2.2 l).1 hl).2 (by positivity) (by positivity))
    have := traceLeR ((((((((matrixInProof_966 j).mul matrixInProof_969 (by positivity) (by positivity)).mul (G a a' ta hLamEqHa) (by positivity) (by positivity)).mul rangeInProof_5
      (by positivity) (by positivity)).mul b0Impl (by positivity) (by positivity)).mul matrixInProof_969 (by positivity) (by positivity)).mul
      (G a' a hLamEqHa ta) (by positivity) (by positivity)).mul rangeInProof_5 (by positivity) (by positivity)) (by positivity)
    rw [← e, hEquiv, mul_right_comm, map_mul, map_mul, xiImpl, traceIdentity_11, show (a * a'⁻¹)⁻¹ = a' * a⁻¹ by group]
    simp only [valuationSubringGtMul, matrixIdentity_80, aevalInProof, matrixEqOne_19, rootMultiplicityEqD, map_mul, map_pow]
    refine mul_le_one₀ ((mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by field_simp)) (by positivity)
      (pow_le_one₀ u₁.le (n1 _))
end PureShimura.AdicIndexBounds.genSubgroupEquiv
