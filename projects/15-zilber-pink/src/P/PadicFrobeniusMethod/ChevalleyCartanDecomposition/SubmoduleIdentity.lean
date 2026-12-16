import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ToLocAbsLe
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.EbConjEqIffReal

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.SplitTorusWeights
open Matrix PureShimura.L PureShimura.ChevalleyGroups PureShimura.LT.A PadicFrobenius PadicFrobenius.K PadicFrobenius.A Complex IsLocalRing
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (subMemSubmodule logBound_4)
open matrixInProof_3 (idealEqFinrank algebraicIndependentEqZero DenEqvCondition)
variable {D : Dt} {l p : ℕ} {𝔱 T : CoeffConstantZeroCondition D.n} {H : SingleSubmoduleSpanCoprimeData D.n l} {P : FlipCondition D.n ℂ} {k : Fin D.n} {θ : FlipCondition D.n ℚ}

theorem comapIdentityIdentity_7 (x) : comapIdentity (matrixInProof_3.algebraicIndependentEqZero θ x) = idealEqFinrank θ *ᵥ comapIdentity x := funext fun i => by simp [idealEqFinrank, matrixInProof_3.algebraicIndependentEqZero, comapIdentity, mulVec, dotProduct]
theorem logBoundEqX {u x} (h : x ∈ MatrixConditionCondition H) : logBound_4 H u *ᵥ x = x := funext fun i => by
  by_cases e : H.wt i = 0
  · simp [logBound_4, mulVec_diagonal, e, Decompositions.oneIdentity_16]
  · simp [logBound_4, mulVec_diagonal, h i e]
theorem injectiveInProof_12 {n} : Function.Injective (idealEqFinrank (n := n)) := Matrix.map_injective Rat.cast_injective
theorem prodIdentity_43 {R ι : Type} [CommRing R] (s : Finset ι) (ζ : ι → Rˣ) (ν : ι → Fin l → ℤ) (w) :
    subMemSubmodule (fun k => ∏ o ∈ s, ζ o ^ ν o k) w = ∏ o ∈ s, ζ o ^ (w ⬝ᵥ ν o) := by
  simp only [subMemSubmodule, ← Finset.prod_zpow]
  exact Finset.prod_comm.trans (Finset.prod_congr rfl fun o _ => Decompositions.powIdentity_27 (ν o) w (ζ o))
theorem AlgebraicNumbersMatrixIntermediate.polynomialMvPolynomial {s op m ν h u measureInProof_22} (d : AlgebraicNumbersMatrixIntermediate D 𝔱 H P) (r : StdProjectionData H s op m ν h) (rangeLeStar : ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, subalgebraInProof_9 P σ a k)
    (f : H.wt k ≠ 0) (hT : integralBound T = Submodule.span ℂ {v | ∃ o ∈ s, v = P *ᵥ h o ∨ v = P *ᵥ evalIdentity o ∨ v = P *ᵥ evalIdentity (op o)})
    (a : idealEqFinrank θ * P = P * logBound_4 H u) (z : ∀ a σ, subalgebraInProof_9 P σ a k → H.wt a ⬝ᵥ measureInProof_22 = 0)
    (b : ∀ w, (∀ (σ : valuationSubringArithmeticAction) V, arithmeticRoth H H (P⁻¹ * P.map σ) V → (w ᵥ* V) ⬝ᵥ measureInProof_22 = 0) → subMemSubmodule u w = 1) :
    subMemSubmodule u (H.wt k) = 1 ∧ (∀ g ∈ U H ⊤ {v | ∃ a σ, subalgebraInProof_9 P σ a k ∧ H.wt a = v}, Commute (logBound_4 H u) g) ∧ (∀ x ∈ D.submoduleSubmodule T D.y₀, matrixInProof_3.algebraicIndependentEqZero θ x = x) ∧
      ∀ r M α, matrixInProof_3.StepSubmoduleSystemCondition D r M T α → Commute α θ := by
  have z1Impl : ∀ (σ : valuationSubringArithmeticAction) V, arithmeticRoth H H (P⁻¹ * P.map σ) V → ∀ a τ, subalgebraInProof_9 P τ a k → H.wt a ⬝ᵥ V *ᵥ measureInProof_22 = 0 := fun σ V w a τ e => by
    obtain ⟨j, c⟩ := (d.sj σ).row a
    rw [← w.inlIdentity_2 c, z j _ (d.subalgebraInProof_79 (d.subalgebraInProof_67 c ((d.sj σ).countableInProof c ((d.sj τ).valueNeZero_45 e f))) e f)]
  have z2Impl : ∀ a, (∃ τ, subalgebraInProof_9 P τ a k) → subMemSubmodule u (H.wt a) = 1 := fun a ⟨τ, e⟩ => b _ fun σ V w => by rw [← dotProduct_mulVec, z1Impl σ V w a τ e]
  have sp : ∀ W : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ), (∀ x ∈ MatrixConditionCondition H, P *ᵥ x ∈ W) → (∀ a, (∃ τ, subalgebraInProof_9 P τ a k) → P *ᵥ evalIdentity a ∈ W) → integralBound T ≤ W := fun W c e =>
    hT ▸ Submodule.span_le.2 (by
      rintro _ ⟨o, u, rfl | rfl | rfl⟩
      exacts [c _ (r.co o).1, e _ ((rangeLeStar _).1 ⟨o, u, .inl rfl⟩), e _ ((rangeLeStar _).1 ⟨o, u, .inr rfl⟩)])
  have fx : ∀ x ∈ MatrixConditionCondition H, idealEqFinrank θ *ᵥ P *ᵥ x = P *ᵥ x := fun x c => by rw [mulVec_mulVec, a, ← mulVec_mulVec, logBoundEqX c]
  refine ⟨z2Impl k ⟨_, d.subalgebraInProof_86 (σ := .refl ℂ) rfl⟩, fun g => Decompositions.submonoidClosureLe (Commute.one_right _) (fun i _ ⟨c, τ, e, v⟩ x _ => ?_) fun _ _ => Commute.mul_right,
    fun x c => injectiveComapIdentity ?_, fun _ _ α ⟨⟨j, hk⟩, _, _, c⟩ => injectiveInProof_12 ?_⟩
  · exact (Decompositions.logBoundIdentity_5 u i x).trans (by rw [← v, z2Impl c ⟨τ, e⟩, Units.val_one, one_mul])
  · have := sp (LinearMap.eqLocus (idealEqFinrank θ).mulVecLin LinearMap.id) fx (fun a' e => show idealEqFinrank θ *ᵥ _ = P *ᵥ _ by
      rw [mulVec_mulVec, a, ← mulVec_mulVec, logBound_4, Decompositions.diagonalEqSingle, z2Impl a' e, Units.val_one, one_smul]) (M.comapIdentityMemIntegralBound c.2)
    have t := fx _ (d.caImpl (M.comapIdentityMemIntegralBound d.factorialBound.1.2.2))
    rw [d.zMod_7] at t
    rw [show comapIdentity (x - D.y₀) = comapIdentity x - comapIdentity D.y₀ from funext fun i => ofReal_sub _ _] at this
    rw [comapIdentityIdentity_7, ← sub_left_inj (a := comapIdentity D.y₀)]
    exact (by rw [mulVec_sub, t] : _ = idealEqFinrank θ *ᵥ (comapIdentity x - comapIdentity D.y₀)).trans this
  · have k : P⁻¹ * (idealEqFinrank α * P) * logBound_4 H u = logBound_4 H u * (P⁻¹ * (idealEqFinrank α * P)) := mvPolynomialEqInr.2 fun i j e => by
      rw [← sub_add_cancel (H.wt i) (H.wt j), Decompositions.addEqMul_4, b (H.wt i - H.wt j) fun σ V w => ?_, one_mul]
      obtain ⟨y, co⟩ := existsMvPolynomialValuationBound d.σ (V *ᵥ measureInProof_22)
      have t := sp (LinearMap.ker (B D.L (P *ᵥ y))) (fun x c => show B D.L _ _ = 0 by rw [← d.valGt, valueEqZero_151 d.σ co.1 c, mulVec_zero])
        fun a ⟨τ, e⟩ => show B D.L _ _ = 0 by rw [← d.valGt, evalIdentityEqCoeffGt co.1, co.2, z1Impl σ V w a τ e, Int.cast_zero, zero_smul, mulVec_zero]
      have t2 : idealEqFinrank α *ᵥ P *ᵥ y = P *ᵥ y := M.integralBoundLeLinearMap (𝔱 := LinearMap.eqLocus α.mulVecLin LinearMap.id)
        (W := LinearMap.eqLocus (idealEqFinrank α).mulVecLin LinearMap.id) (fun t b =>
          funext fun i => ((Rat.castHom ℂ).map_mulVec α t i).symm.trans (congrArg _ (congrFun b i))) (toCMemIntegralBound.2 fun φ => c _ fun x v => by
            rw [mulVecDotProductEq, ← M.algebraMapIdentity_35, ← LT.algebraMapIdentity_14, ← fderivIdentityEvalEq, evalEqCoeff_2, show B D.L _ _ = 0 from t (M.qParamIff v), neg_zero]
            exact funext fun _ => neg_eq_zero.2 (map_zero φ))
      have t3Impl := matrixIff_3.1 ((d.valGt.fderivIdentity d.r).mul ((matrixInProof_422 hk).mul d.valGt)) y
      rw [← mulVec_mulVec, ← mulVec_mulVec, t2, d.mvPolynomialInProof_3, diagonalIdentity_3 co.1] at t3Impl
      have := mvPolynomialEqInr.1 t3Impl i j e
      rw [← dotProduct_mulVec, sub_dotProduct, sub_eq_zero]
      exact Int.cast_injective (((co.2 i).symm.trans this.symm).trans (co.2 j))
    have e : idealEqFinrank θ = P * logBound_4 H u * P⁻¹ := by rw [← a, mul_assoc, d.r, mul_one]
    rw [castEqMatrix, castEqMatrix, e]
    linear_combination (norm := noncomm_ring) P * k * P⁻¹ - d.r * idealEqFinrank α * P * logBound_4 H u * P⁻¹ + P * logBound_4 H u * P⁻¹ * idealEqFinrank α * d.r

theorem valueNeZero_142 {F : Type} [Field F] (h : p.Prime) (z : (p : F) = 0) {m : ℤ} (a : m ≠ 0) (b : m.natAbs < p) : (m : F) ≠ 0 := fun e => by
  obtain ⟨x, y, t⟩ := (Int.isCoprime_iff_gcd_eq_one.2 (Nat.coprime_of_lt_prime (Int.natAbs_ne_zero.2 a) b h) : IsCoprime (p : ℤ) m).map
    (Int.castRingHom F)
  simp [z, e] at t
theorem aevalIdentity_36 {ι : Type} [Fintype ι] (v : ι → Fin l → ℤ) : ∃ ν c, ∀ i, v i ≠ 0 → ∀ (F : Type) [Field F] (p : ℕ), p.Prime → c < p → (p : F) = 0 →
    (2 : F) ^ (v i ⬝ᵥ ν) ≠ 1 := by
  obtain ⟨ν, h⟩ := ChevalleyGroups.gen (fun i : {i // v i ≠ 0} => v i.1) fun i => i.2
  obtain ⟨c, g⟩ := Finite.exists_le fun i => ((2 : ℤ) ^ (v i ⬝ᵥ ν).natAbs - 1).natAbs
  refine ⟨ν, c, fun i a F _ p b d z e => valueNeZero_142 b z (sub_ne_zero.2 (one_lt_pow₀ one_lt_two (Int.natAbs_ne_zero.2 (h ⟨i, a⟩))).ne') ((g i).trans_lt d) ?_⟩
  rcases (v i ⬝ᵥ ν).natAbs_eq with t | t <;> rw [t] at e <;> simpa [sub_eq_zero, -Nat.cast_natAbs] using e
variable (w : SubringCountableCondition) (e : Loc p)
include w
theorem isLocalRingIffValuation {a : e.W} : residue e.W a = 0 ↔ (p : e.W) ∣ a := by
  rw [residue_eq_zero_iff, ← eq_maximalIdeal (valuationSubringInProof_3 w e).2.2.1]; exact Ideal.mem_span_singleton
theorem residueIffSub_2 {a b : e.W} : residue e.W a = residue e.W b ↔ (p : e.W) ∣ a - b := by rw [← isLocalRingIffValuation w, map_sub, sub_eq_zero]
theorem residueIdentity_6 {a b : e.W} (h : residue e.W a = residue e.W b) : residue e.W (e.toRingHomSubtype a) = residue e.W (e.toRingHomSubtype b) :=
  (residueIffSub_2 w e).2 (map_sub e.toRingHomSubtype a b ▸ mapDvdIsSaturatedDvd e.toRingHomSubtype ((residueIffSub_2 w e).1 h))
theorem residueEqZero_3 : (p : ResidueField e.W) = 0 := (map_natCast (residue e.W) p).symm.trans ((isLocalRingIffValuation w e).2 dvd_rfl)
theorem submoduleIdentity_50 (k : IsAlgebraicLocCondition) (l : 2 < p) (t : e.Wˣ) (η : ℤˣ) (a : e.toRingHomSubtype t = (t ^ (η : ℤ)).1) (b : residue e.W t ^ 4 ≠ 1) : ∃ d, e.toRingHomSubtype d = d ∧
    ∀ d' s, e.toRingHomSubtype d' = d' → residue e.W d' = residue e.W d → s ^ 2 = submoduleInProof_37 e d' → ∃ (z ζ : e.Wˣ) (ε : ℤˣ), submoduleInProof_37 e z = s ∧
      submoduleInProof_37 e ζ = (1 + s) / (1 - s) ∧ residue e.W ζ = residue e.W t ^ (ε : ℤ) ∧ e.toRingHomSubtype ζ = (ζ ^ (η : ℤ)).1 := by
  have two : (2 : ResidueField e.W) ≠ 0 := by simpa using valueNeZero_142 e.v.hp.1 (residueEqZero_3 w e) two_ne_zero l
  have t0 := (t.isUnit.map (residue e.W)).ne_zero
  have t1 : residue e.W t - 1 ≠ 0 := fun z => b (by rw [sub_eq_zero.1 z, one_pow])
  have t2 : residue e.W t + 1 ≠ 0 := fun z => b (by rw [eq_neg_of_add_eq_zero_left z]; norm_num)
  obtain ⟨c, hc⟩ := (residue_ne_zero_iff_isUnit (t.1 + 1)).1 (by simpa using t2)
  have s1 : ∀ {F : Type} [Field F] (φ : e.W →+* F), φ ((t - 1) * c⁻¹.1) = (φ t - 1) / (φ t + 1) := fun φ => by simp [hc, div_eq_mul_inv]
  have s2 : e.toRingHomSubtype ((t - 1) * c⁻¹.1) = (η : ℤ) * ((t - 1) * c⁻¹.1) := injectiveSubmodule e ((s1 ((submoduleInProof_37 e).comp e.toRingHomSubtype)).trans (by
    have u0 := (t.isUnit.map (submoduleInProof_37 e)).ne_zero
    have u1 : submoduleInProof_37 e t + 1 ≠ 0 := by simpa [hc] using (c.isUnit.map (submoduleInProof_37 e)).ne_zero
    have primrecGtUnpair : 1 + submoduleInProof_37 e t ≠ 0 := add_comm _ (1 : ℂ) ▸ u1
    rw [map_mul, s1, RingHom.comp_apply, a]
    rcases Int.units_eq_one_or η with rfl | rfl <;> simp
    field_simp; ring))
  have s3Impl := s1 (residue e.W)
  generalize (t - 1) * c⁻¹.1 = s₀ at *
  have hPowEqMulLeMulOfNonnegRight_3 : ((η : ℤ) : e.W) ^ 2 = 1 := by rcases Int.units_eq_one_or η with rfl | rfl <;> simp
  refine ⟨s₀ ^ 2, by rw [map_pow, s2, mul_pow, hPowEqMulLeMulOfNonnegRight_3, one_mul], fun d' s f g h => ?_⟩
  obtain ⟨z, rfl, o⟩ := (k.2 p e l).2.1 s₀ d' s ((residue_ne_zero_iff_isUnit _).1 (s3Impl ▸ div_ne_zero t1 t2)) ((residueIffSub_2 w e).1 g) h
  obtain ⟨ε, o⟩ : ∃ ε : ℤˣ, residue e.W z = residue e.W ((ε : ℤ) * s₀) := o.elim (fun o => ⟨1, (residueIffSub_2 w e).2 (by simpa using o)⟩)
    fun o => ⟨-1, (residueIffSub_2 w e).2 (by simpa using o)⟩
  have powBoundInProof := residueIdentity_6 w e o
  rw [map_mul e.toRingHomSubtype, s2, map_intCast, mul_left_comm, map_mul, ← o, map_intCast] at powBoundInProof
  rw [map_mul, s3Impl, map_intCast] at o
  have n : residue e.W z ≠ 0 ∧ 1 + residue e.W z ≠ 0 ∧ 1 - residue e.W z ≠ 0 ∧
      (1 + residue e.W z) / (1 - residue e.W z) = residue e.W t ^ (ε : ℤ) := by
    have q1Impl : 1 + (residue e.W t - 1) / (residue e.W t + 1) = 2 * residue e.W t / (residue e.W t + 1) := by field_simp; ring
    have q2Impl : 1 - (residue e.W t - 1) / (residue e.W t + 1) = 2 / (residue e.W t + 1) := by field_simp; ring
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [o, q1Impl, q2Impl, ← sub_eq_add_neg, two, t0, t1, t2] <;> field_simp
  obtain ⟨z, rfl⟩ := (residue_ne_zero_iff_isUnit z).1 n.1
  obtain ⟨x, hx⟩ := (residue_ne_zero_iff_isUnit (1 + z.1)).1 (by simpa using n.2.1)
  obtain ⟨y, hy⟩ := (residue_ne_zero_iff_isUnit (1 - z.1)).1 (by simpa using n.2.2.1)
  have s4Impl : ∀ {F : Type} [Field F] (φ : e.W →+* F), φ (x * y⁻¹).1 = (1 + φ z) / (1 - φ z) := fun φ => by simp [hx, hy, div_eq_mul_inv]
  have cardGt : e.toRingHomSubtype z = (η : ℤ) * z := (sq_eq_sq_iff_eq_or_eq_neg.1 (by
    rw [mul_pow, hPowEqMulLeMulOfNonnegRight_3, one_mul, ← map_pow, injectiveSubmodule e ((map_pow _ _ _).trans h), f])).resolve_right fun q => by
      rw [q, map_neg, map_mul, map_intCast, neg_eq_iff_add_eq_zero, ← two_mul] at powBoundInProof
      rcases Int.units_eq_one_or η with rfl | rfl <;> simp [two, n.1] at powBoundInProof
  refine ⟨z, x * y⁻¹, ε, rfl, s4Impl _, (s4Impl _).trans n.2.2.2, injectiveSubmodule e ((s4Impl ((submoduleInProof_37 e).comp e.toRingHomSubtype)).trans ?_)⟩
  rw [RingHom.comp_apply, cardGt]
  rcases Int.units_eq_one_or η with rfl | rfl
  · simpa using (s4Impl (submoduleInProof_37 e)).symm
  · simp [hx, hy, div_eq_mul_inv, sub_eq_add_neg]

end PureShimura.PadicEtaleCharts.SplitTorusWeights
