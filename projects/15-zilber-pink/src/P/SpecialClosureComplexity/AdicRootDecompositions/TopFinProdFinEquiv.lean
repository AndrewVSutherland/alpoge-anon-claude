import P.SpecialClosureComplexity.AdicCongruenceSubgroups.NumberFieldIsTotallyRealCondition
import P.PureShimuraVarieties.HermitianSymmetricDomains.CardGtPts

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
open Matrix Module PureShimura.L PureShimura.Top.U NumberField PureShimura.E.TraceCompCommExtIffMulVecTheory

theorem valueEqZero_104 : NumberFieldIsTotallyRealCondition := by
  intro F _ _ _ D₀ ε s c id ε0 e2
  replace c := mvPolynomialIff_2.2 c
  obtain ⟨m, P, hm, h⟩ := weierstrassPIdentity c id
  obtain ⟨L', l⟩ := h.lieSub
  obtain ⟨ω, hω⟩ := h.subringIdentity
  obtain ⟨ι, hι⟩ := h.mvPolynomialEqElimSubmodule (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ pts D₀.L) => h.mvPolynomialEqAeval l hι p
  have gen : ∀ f x, P *ᵥ Top.U.subIffIdeal F (ω f *ᵥ isAlgebraicIff ι *ᵥ x) = ε *ᵥ (f • Top.U.subIffIdeal F x) := fun f x => by
    rw [← mvPolynomialIdentity_22, ← mvPolynomialIdentity_22, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have supportEqUpdate : ∀ x w, P *ᵥ Top.U.subIffIdeal F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ isAlgebraicIff ι *ᵥ Pi.single i 1 := fun x w q => h.xEqY_12 (by
    rw [show Top.U.subIffIdeal F (∑ i, ω (w i) *ᵥ isAlgebraicIff ι *ᵥ Pi.single i 1) = ∑ i, Top.U.subIffIdeal F (ω (w i) *ᵥ isAlgebraicIff ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [Top.U.subIffIdeal, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, singleIdentity_27])
  have dq := fun x => supportEqUpdate x (P *ᵥ Top.U.subIffIdeal F x) (by rw [mulVec_mulVec, h.aevalEqU])
  have addLtR : ∀ x, P * mvPolynomialInProof_5 F (ad L' ℚ (isAlgebraicIff ι *ᵥ x)) = mvPolynomialInProof_5 F (ad D₀.L ℚ x) * P := fun x => by
    rw [← mvPolynomialIdentity_24, l, ← mvPolynomialIdentity_22, mulVec_mulVec, hι, h.mulIdentity_295, mvPolynomialIdentity_24]
  have varLocalHeight : ∀ x, isAlgebraicIff ι * ad D₀.L ℚ x = ad L' ℚ (isAlgebraicIff ι *ᵥ x) * isAlgebraicIff ι := fun x => h.injectiveMatrixZMod (by
    rw [mvPolynomialIdentity_15, mvPolynomialIdentity_15, ← Matrix.mul_assoc, ← Matrix.mul_assoc, addLtR, Matrix.mul_assoc _ P, hι, ← mvPolynomialIdentity_24, mvPolynomialIff_2.1 c])
  have ker := (s.2 (LinearMap.ker (isAlgebraicIff ι).mulVecLin) fun x y (e : isAlgebraicIff ι *ᵥ y = 0) => show isAlgebraicIff ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, varLocalHeight, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show isAlgebraicIff ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        mvPolynomialEqZero_4, Matrix.mul_zero])
  have hProdGtIdentity_2 : ∀ (f : F) (A : FlipCondition m ℚ), P * mvPolynomialInProof_5 F A = f • P → A ∈ prodGt L' ℚ := fun f A e => mvPolynomialIff_2.2 fun z => h.injectiveMatrixZMod (by
    rw [mvPolynomialIdentity_15, mvPolynomialIdentity_15, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, ← mvPolynomialIdentity_24, Matrix.smul_mul, l, Matrix.mul_assoc, e, Matrix.mul_smul])
  have optionEquivLeftEqPolynomial := fun f => hProdGtIdentity_2 f _ (hω f)
  have cn : ∀ ψ ∈ prodGt L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * mvPolynomialInProof_5 F (ψ * isAlgebraicIff ι) ∈ prodGt D₀.L F := xMemProdGt fun x => by
      rw [Matrix.mul_assoc, ← mvPolynomialIdentity_15, Matrix.mul_assoc, varLocalHeight, ← Matrix.mul_assoc ψ, mvPolynomialIff_2.1 a, Matrix.mul_assoc, mvPolynomialIdentity_15,
        ← Matrix.mul_assoc, addLtR, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ (mvPolynomialIff_2.1 b)
    rw [← Matrix.mul_assoc, h.aevalEqU, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← mvPolynomialIdentity_15] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, mulIdentity_40 (pt _ D₀.mem) (optionEquivLeftEqPolynomial t) (optionEquivLeftEqPolynomial _), mulIdentity_40 (pt _ D₀.mem) a (optionEquivLeftEqPolynomial _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.injectiveMatrixZMod q, ← mulVec_mulVec]
  obtain ⟨P₀, q⟩ := h.int
  choose O hO using fun f : 𝓞 F => h.mvPolynomialEqElimSubmodule (f • P₀)
  replace hO (f : 𝓞 F) : P * mvPolynomialInProof_5 F (isAlgebraicIff (O f)) = (f : F) • P := by
    rw [hO, q, ← Matrix.mul_smul]; exact congrArg _ (Matrix.ext fun _ _ => map_mul (elimSubmodule F) _ _)
  have existsEqNegOfNatSmul {a b : ℕ} {A B : Matrix (Fin a) (Fin b) ℤ} (e : A.map (Int.castRingHom ℚ) = B.map (Int.castRingHom ℚ)) : A = B :=
    Matrix.map_injective Int.cast_injective e
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, P, ι, D₀.n * m, fun i => O (P₀ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2),
    fun i => single (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 1, ⟨memConnectedComponentInMem_2 (fun z => s.1 ?_) fun a u z => ?_, hm,
    ⟨⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, varLocalHeight, fun y a => hyConnectedComponentInMem pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, h.bound l D₀.mem, fun a u => ?_⟩, ⟨existsEqNegOfNatSmul (h.injectiveMatrixZMod ?_), fun i a _ => ⟨trivial, fun b _ => ?_⟩⟩, h.aevalEqU,
    (congrArg _ (mvPolynomialCast_3 ι).symm).trans hι, l, fun f => ⟨ω f, mvPolynomialIff_2.1 (optionEquivLeftEqPolynomial f), hω f⟩, Matrix.ext fun i k => ?_, fun i k => ?_⟩
  · have : D₀.y₀ ∈ submoduleInProof_2 ((⊥ : CoeffConstantZeroCondition m).comap (isAlgebraicIff ι).mulVecLin) := submoduleIffMatrix.2 ((show matrixInProof_4 (isAlgebraicIff ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (submoduleIff (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := cn a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, mvPolynomialIff_2.1 (optionEquivLeftEqPolynomial _), rfl⟩
  · obtain ⟨t, e⟩ := e2 _ (mvPolynomialIff_2.1 (mvPolynomialMemProdGt (R := F) (mvPolynomialIff_2.2 u)))
    refine ⟨ω t, mvPolynomialIff_2.1 (optionEquivLeftEqPolynomial t), h.injectiveMatrixZMod (A := isAlgebraicIff ι * a) (B := ω t * isAlgebraicIff ι) ?_⟩
    rw [mvPolynomialIdentity_15, mvPolynomialIdentity_15, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, Matrix.smul_mul, hι, e]
  · have e (p : Fin D₀.n × Fin m) : P * mvPolynomialInProof_5 F ((Int.castRingHom ℚ).mapMatrix (O (P₀ p.1 p.2) * ι * single p.1 p.2 (1 : ℤ))) =
        ε * single p.1 p.2 (P₀.map (elimSubmodule F) p.1 p.2) := by
      rw [RingHom.mapMatrix_apply, ofRealIdentity_4, ofRealIdentity_4, mvPolynomialIdentity_15, mvPolynomialIdentity_15, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      erw [hO, Matrix.smul_mul, hι]
      rw [Matrix.smul_mul, ← Matrix.mul_smul]
      refine congrArg _ (Matrix.ext fun a b => ?_)
      simp only [Matrix.smul_apply, mvPolynomialInProof_5, map_apply, single, of_apply]
      split_ifs <;> simp
    rw [matrixEqOne_4, mvPolynomialEqOne, Matrix.mul_one, ← RingHom.mapMatrix_apply, map_sum, mvPolynomialIdentity_51, Matrix.mul_sum]
    refine ((finProdFinEquiv.symm.sum_comp fun p => P * mvPolynomialInProof_5 F ((Int.castRingHom ℚ).mapMatrix
      (O (P₀ p.1 p.2) * ι * single p.1 p.2 (1 : ℤ)))).trans (Finset.sum_congr rfl fun p _ => e p)).trans ?_
    rw [← Matrix.mul_sum, Fintype.sum_prod_type]
    exact (congrArg _ (matrix_eq_sum_single _).symm).trans q.symm
  · rw [mulVec_mulVec, mulVec_mulVec]
    exact congrArg (· *ᵥ b) (existsEqNegOfNatSmul (by rw [ofRealIdentity_4, ofRealIdentity_4, subIff_2]; exact mvPolynomialIff_2.1 (hProdGtIdentity_2 _ _ (hO _)) _))
  · have := h.algebraMapMemV l (Pi.single i 1) (Pi.single k 1)
    rw [singleIdentity_27, singleIdentity_27, ← vecMul_transpose P (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      single_one_dotProduct, single_one_dotProduct, mulVec_single_one, mulVec_single_one] at this
    rw [← aevalMatrixEq (algebraMap ℚ ℂ), Matrix.sum_apply]
    exact ((congrArg (algebraMap ℚ ℂ) this).trans (trace_eq_sum_embeddings ℂ)).trans
      (Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ).symm _ _ fun _ => rfl)
  · obtain ⟨b, e⟩ := isIntegralFinrank (t := (isKillingDistinct D₀.L F *ᵥ P *ᵥ Top.U.subIffIdeal F (Pi.single k 1)) i) fun b => by
      obtain ⟨u, hu⟩ := h.gEqInl (Pi.single i b)
      rw [show elimSubmodule F ∘ Pi.single i b = Pi.single i (b : F) from funext fun a => by
        by_cases q : a = i <;> simp [Pi.single_apply, q]] at hu
      exact ⟨u ⬝ᵥ (isKillingDistinct L' ℤ).col k, by rw [← h.evalIdentity_3 l hu, mulVec_single_one]; simp [dotProduct, zeroLocusGt, isKillingDistinct]⟩
    rw [singleIdentity_27, mulVec_mulVec, mulVec_single_one] at e
    exact (show _ = (b : F) from e) ▸ b.isIntegral_coe

theorem topInProof_19 (hA : SiegelModularVarieties.F.SubfieldCountableCondition) : NumberFieldSubringCondition_2 := detNatAbs_4 hA valueEqZero_104
end PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings
