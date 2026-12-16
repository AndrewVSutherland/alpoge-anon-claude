import P.PureShimuraVarieties.DerivativeEstimates.RatLog
import P.PureShimuraVarieties.HermitianSymmetricDomains.EvalIff
import P.PureShimuraVarieties.AdelicGaloisAction.DenMapMulVec
import P.PureShimuraVarieties.AdelicGaloisAction.NsmulApplyAddMonoidHom
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights
import P.PureShimuraVarieties.AdelicGaloisAction.SubalgebraBound
import P.PureShimuraVarieties.AdelicGaloisAction.ExtIffMulVecCancelLeft

set_option autoImplicit false
noncomputable section
namespace PureShimura.NumberFieldLamCondition
open Matrix Complex Module Polynomial NumberField PureShimura.L PureShimura.E.TraceCompCommExtIffMulVecTheory PureShimura.InvariantKernel.onePoint_31
open W (IsStarProjectionCondition TrdegOverCondition_2)
variable {D : Dt}

theorem detIdentity_2 (s : IsStarProjectionCondition D) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K) (ρ : K →+* FlipCondition D.n ℚ),
    Set.range ρ = TrdegOverCondition_2 D ∧ finrank ℚ K ≤ D.n ∧ (discr K).natAbs ≤ (isKillingDistinct D.L ℤ).det.natAbs ^ finrank ℚ K ∧ (isKillingDistinct D.L ℤ).det ≠ 0 ∧
      ∀ b, IsIntegral ℤ b → ∃ A : FlipCondition D.n ℤ, A.map (Int.cast : ℤ → ℚ) = ρ ((isKillingDistinct D.L ℤ).det • b) := by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (prodGt D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (mulIdentity_40 D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := detEqMatrix_2 s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  have e : TrdegOverCondition_2 D = prodGt D.L ℚ := Set.ext fun _ => mvPolynomialIff_2.symm
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* FlipCondition D.n ℚ), ∀ ω, ω ∈ prodGt D.L ℚ ↔ ∃ x, ρ x = ω :=
    ⟨prodGt D.L ℚ, f.toField, (prodGt D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  have : NumberField K := {}
  have m : ∀ x, ρ x ∈ prodGt D.L ℚ := fun x => (h _).2 ⟨x, rfl⟩
  let z : FlipCondition D.n ℤ →+* FlipCondition D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have existsEqNegOfNatSmul : ∀ A, IsIntegral ℤ (z A) := fun A => (Matrix.isIntegral A).map z.toIntAlgHom
  have mulLeCast : z (isKillingDistinct D.L ℤ) = isKillingDistinct D.L ℚ := Matrix.ext fun _ _ => rfl
  have d0 : (isKillingDistinct D.L ℤ).det ≠ 0 := fun q => detNeZero (R := ℚ) D.mem (by rw [← mulLeCast, ← RingHom.map_det, q, map_zero])
  have k : ∀ ξ : K, (∀ t, IsIntegral ℤ t → ∃ z : ℤ, Algebra.trace ℚ K (ξ * t) = z) → ∃ A, z A = ρ ((isKillingDistinct D.L ℤ).det • ξ) := fun ξ a => by
    have : ∀ i j, ∃ u : ℤ, (isKillingDistinct D.L ℚ * ρ ξ) i j = u := fun i j => by
      have c : ∀ i, ad D.L ℚ (Pi.single i 1) = z (D.L.c i) := fun i => by simp [ad, Pi.single_apply, z]
      obtain ⟨t, t1, t2⟩ := isIntegralEqTrace ρ (existsEqNegOfNatSmul (D.L.c i * D.L.c j)) fun x => by
        rw [map_mul, ← c, ← c, ← mul_assoc, mvPolynomialIff_2.1 (m x), mul_assoc, mvPolynomialIff_2.1 (m x), mul_assoc]
      refine (a t t1).imp fun u hu => Eq.trans ?_ ((t2 ξ).trans hu)
      rw [map_mul, ← c, ← c, ← mul_assoc, mvPolynomialIff_2.1 (m ξ), mul_assoc, ← polynomialEqCastHom (m ξ), ← traceIdentity, mulVec_mulVec]
      simp
    choose u hu using this
    refine ⟨(isKillingDistinct D.L ℤ).adjugate * of u, ?_⟩
    rw [map_mul, show z (of u) = z (isKillingDistinct D.L ℤ) * ρ ξ from Matrix.ext fun i j => (hu i j).symm, ← mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, map_zsmul, smul_mul_assoc, one_mul]
  have natDegreeBound := Int.natAbs_le_of_dvd_ne_zero (discrDvdFinrank _ fun ξ a => (k ξ a).elim fun A q =>
    (isIntegral_algHom_iff ρ.toIntAlgHom ρ.injective).1 (q ▸ existsEqNegOfNatSmul A :)) (pow_ne_zero _ d0)
  rw [Int.natAbs_pow] at natDegreeBound
  refine ⟨K, inferInstance, inferInstance, ⟨fun w => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => ?_))⟩,
    ρ, e ▸ Set.ext fun ω => (h ω).symm, ?_, natDegreeBound, d0, fun b i => k b fun t a => (IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (i.mul a))).imp fun _ => Eq.symm⟩
  · have h1 : aeval x (ρ x).charpoly = 0 := ρ.injective (((aeval_algHom_apply ρ.toRatAlgHom x _).symm.trans
      (aeval_self_charpoly _)).trans (map_zero ρ).symm)
    have h2 : aeval (w.embedding x) (ρ x).charpoly = 0 := (aeval_algHom_apply w.embedding.toRatAlgHom x _).trans (by rw [h1, map_zero])
    rw [aeval_def, eval₂_eq_eval_map, ← charpoly_map, eval_charpoly,
      show (ρ x).map (algebraMap ℚ ℂ) = (matrixInProof_4 (ρ x)).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm] at h2
    obtain ⟨r, e⟩ := rIdentity_11 (matrixPosDef D.mem) (matrixIdentity_424 (mvPolynomialMemProdGt (m x))) h2
    rw [ComplexEmbedding.conjugate_coe_eq, e, conj_ofReal]
  · exact (LinearMap.finrank_le_finrank_of_injective (f := (mulVecBilin ℚ ℚ).flip (1 : MatrixMvPolynomialCondition D.n ℚ) ∘ₗ ρ.toRatAlgHom.toLinearMap)
      ((injective_iff_map_eq_zero _).2 fun _ q => algebraMapEqSingle (ρ := ρ) q one_ne_zero)).trans_eq (finrank_fin_fun ℚ)
open AdelicGaloisAction.CastAddHomCompLeftTheory in
theorem mulIdentity_85 {M : ℕ} {γ : memPts D.n} (d : 3 ∣ M) (h : γ ∈ D.subMembership M) : ∀ ω ∈ TrdegOverCondition_2 D, ω * InvariantKernel.isAlgebraicIff γ = InvariantKernel.isAlgebraicIff γ * ω := fun ω w => by
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : Fin D.n × Fin D.n => ω p.1 p.2
  choose u hu using hq
  let f : FlipCondition D.n ℤ →+* FlipCondition D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  obtain ⟨z, hz⟩ : ∃ z, f z = q.1 • ω := ⟨of fun i j => u (i, j), Matrix.ext fun i j => hu (i, j)⟩
  have c : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z := fun x => Matrix.map_injective (Int.cast_injective (α := ℚ)) (show f _ = f _ by
    rw [map_mul, map_mul, hz, smul_mul_assoc, mul_smul_comm, show f (ad D.L ℤ x) = ad D.L ℚ _ from NumberFieldLamCondition.algebraMapIdentity_2 (c := D.L.c) _ x, w])
  obtain ⟨a, b⟩ := ((canonicalHeights D M).1 γ).1 h
  have k : ∀ z, ElimZeroCondition (fun _ => γ.1) z (γ.1 * z * γ⁻¹.1) := fun z N _ => by rw [← map_mul, ← map_mul, mul_assoc _ _ γ.1, γ.inv_mul, mul_one]
  have := intermediateFieldAdjoinSimpleLeIffEq AdelicGaloisAction.f3Impl (matrixPosDef D.mem) (u' := fun _ => γ⁻¹.1) (fun _ _ _ _ => AdelicGaloisAction.expSym_3) (fun _ _ => γ.mul_inv ▸ AdelicGaloisAction.expSym_3) (AdelicGaloisAction.expSym_4 d b)
    {z | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z} (fun z c => ⟨matrixIdentity_191 (cardIdentityIdentity_5 c) _, _, fun x => by
      rw [mul_assoc, L.MvPolynomialIsHomogeneousCondition.fderivIdentity a.1 γ.mul_inv x, ← mul_assoc, mul_assoc _ z, c, ← mul_assoc, a.1, mulVec_mulVec, γ.mul_inv, one_mulVec,
        mul_assoc _ _ z, mul_assoc], k z⟩) z c _ (k z)
  have : z * γ.1 = γ.1 * z := by conv_lhs => rw [← this, mul_assoc, γ.inv_mul, mul_one]
  have := congrArg f this
  rw [map_mul, map_mul, hz, ← Int.cast_smul_eq_zsmul ℚ, smul_mul_assoc, mul_smul_comm] at this
  exact (smul_right_inj (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero q))).1 this

end PureShimura.NumberFieldLamCondition
