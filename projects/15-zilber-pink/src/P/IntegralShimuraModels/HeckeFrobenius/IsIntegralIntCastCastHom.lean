import P.IntegralShimuraModels.HeckeFrobenius.MatrixCommute
import P.IntegralShimuraModels.HeckeFrobenius.IsAlgebraic
import P.PureShimuraVarieties.AdelicGaloisAction.Cardinal

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius.X
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.IntegralExpansions NumberField
open matrixInProof_3 (DenEqvCondition Eqv isAlgebraicIff idealEqFinrank)
open SubmoduleMatrixCondition_3 (submoduleInProof_28 basisFunMatrix)
variable {r m : ℕ} (K : dualNumber) [FiniteDimensional ℚ K]

theorem finrankBound (p : r.Prime) (z : 0 < m) : ∃ (F : Type) (_ : Finite F) (c : ℂ → F), ∀ x ∈ K, ∀ y ∈ K, x ∈ submoduleInProof_28 ℂ r → y ∈ submoduleInProof_28 ℂ r → c x = c y →
    (x - y) / m ∈ submoduleInProof_28 ℂ r := by
  haveI : NumberField K := {}
  have m0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z.ne'
  choose! t h using fun x (a : x ∈ K ∧ x ∈ submoduleInProof_28 ℂ r) => show ∃ t : 𝓞 K, (x - (t : K)) / m ∈ submoduleInProof_28 ℂ r by
    obtain ⟨a, k, b⟩ := a
    obtain ⟨e, s, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.ne' r p.one_lt.ne'
    obtain ⟨u, v, w⟩ := (Nat.isCoprime_iff_coprime.2 (p.coprime_iff_not_dvd.2 q)).pow_left (m := k)
    refine ⟨⟨⟨_, mul_mem (intCast_mem K u) (mul_mem (pow_mem (natCast_mem K r) k) a)⟩, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom)
      Subtype.val_injective).1 ((isIntegral_intCast u).mul b)⟩, k + e, ?_⟩
    convert (isIntegral_intCast v).mul b using 1
    have w := congrArg (Int.cast : ℤ → ℂ) w
    rw [← mul_div_assoc, div_eq_iff m0]
    change _ * (x - u * (r ^ k * x)) = _
    simp at w ⊢
    linear_combination -r ^ (k + e) * x * w
  refine ⟨_, Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {(m : 𝓞 K)}) (by simp [z.ne']), fun x => Ideal.Quotient.mk _ (t x),
    fun x a y b a' b' e => ?_⟩
  obtain ⟨s, e⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e)
  have e := congrArg (fun t : 𝓞 K => ((t : K) : ℂ)) e
  convert add_mem (sub_mem (h x ⟨a, a'⟩) (h y ⟨b, b'⟩)) (show ((s : K) : ℂ) ∈ submoduleInProof_28 ℂ r from ⟨0, by
    simpa using map_isIntegral_int K.val s.isIntegral_coe⟩) using 1
  simp at e
  field_simp; linear_combination e
theorem totalDegreeEqAeval : ∃ τ : (K →ₐ[ℚ] ℂ) → ℂ →+* ℂ, ∀ x ∈ K, (∀ ι, τ ι x = x) → ∃ q, Rat.castHom ℂ q = x := by
  haveI : NumberField K := {}
  choose τ h using fun ι : K →ₐ[ℚ] ℂ => SiegelModularVarieties.hPowIdentity_8.invMemNonunitsIff SiegelModularVarieties.F.cardinalInProof K.toSubfield (SiegelModularVarieties.hPowIdentity_8.countableInProof_2 _ fun _ => SiegelModularVarieties.hPowIdentity_8.isAlgebraicInProof K) ι.toRingHom
  refine ⟨fun ι => τ ι, fun x a e => ⟨Algebra.trace ℚ K ⟨x, a⟩ / Fintype.card (K →ₐ[ℚ] ℂ), ?_⟩⟩
  rw [map_div₀, show Rat.castHom ℂ _ = _ from trace_eq_sum_embeddings ℂ, Finset.sum_congr rfl fun ι _ => show ι ⟨x, a⟩ = x from (h ι ⟨x, a⟩).symm.trans (e ι)]
  simp [Module.finrank_pos.ne']

theorem ext (toPArithmeticAction : PolynomialSubringCondition) (starIdentity_2 : FiniteDimensionalValuationSubring_2) (pderivGt : matrixInProof_72) : PtsMatrixCondition := by
  intro D c 𝔱 U D₁ differentiableAtInProof_34 φ z r M f p q M0
  obtain ⟨K, d, _, d0, h⟩ := existsFiniteDimensionalSubgroup f toPArithmeticAction starIdentity_2 p q
  choose! g g1 g2 continuousLinearMapInProof subgroupInProof_2 using h
  obtain ⟨F, _, cl, hc⟩ := finrankBound K p (mul_pos M0 (mul_pos d0 d0))
  obtain ⟨τ, hτ⟩ := totalDegreeEqAeval K
  obtain ⟨-, -, e, -, he⟩ := pderivGt D c 𝔱 f.one.2.1
  have i := fun α a => (isUnitMemSubgroup (g1 α a)).2.1
  have st := matrixIdentity_407 (W := integralBound U) fun v a x b => Submodule.subset_span ⟨_, f.one.2.2.1.1.2.1 x b v a, rfl⟩
  have oneLtValuation := matrixIdentity_407 (W := integralBound U) fun v a x b => Submodule.subset_span ⟨_, (mulVecDotProductEq x v).symm ▸ neg_mem (f.one.2.2.2.1 v a x b), rfl⟩
  have idealIdentity := fun ι α a => evalIdentity_113 (g1 α a) (τ ι) fun x m => by
    obtain ⟨x, rfl⟩ := mulMemLinearMap f ▸ m
    exact mulMemLinearMap f ▸ ⟨τ ι ∘ x, .trans (by simp [Function.comp_def]) (valuationStrictBound (τ ι) (φ.map Int.cast) x)⟩
  let cs := fun α => (fun ι => (g α)⁻¹ * (g α).map (τ ι), fun i j => cl (d * g α i j))
  have fin : (cs '' {α | EqvCenCondition D₁ r 3 α}).Finite := ((Set.Finite.pi' fun _ => eigenspaceEqBot (L := D.L) (W := PureShimura.integralBound U) e).prod Set.finite_univ).subset (by
    rintro _ ⟨α, a, rfl⟩
    refine ⟨fun ι => ?_, trivial⟩
    have m := mul_mem (isUnitMemSubgroup (g1 α a)).2.2.1 (idealIdentity ι α a)
    have u : (g α)⁻¹ * (g α).map (τ ι) * φ.map (Int.cast : ℤ → ℂ) = φ.map (Int.cast : ℤ → ℂ) := by
      have := congrArg (·.map (τ ι)) (g2 α a)
      simp only [Matrix.map_mul, map_map, Function.comp_def, map_intCast, map_ratCast] at this
      rw [Matrix.mul_assoc, this, ← g2 α a, nonsing_inv_mul_cancel_left _ _ (i α a)]
    dsimp only [cs]
    generalize (g α)⁻¹ * (g α).map (τ ι) = w at m u
    have u' : ∀ x ∈ PureShimura.integralBound U, w *ᵥ x = x := fun x m => by
      obtain ⟨x, rfl⟩ := mulMemLinearMap f ▸ m
      exact (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) u)
    refine ⟨m, u', fun j => (he j).2 w (isUnitMemSubgroup m).1 fun y k => ?_⟩
    obtain ⟨v, b⟩ := mulMemLinearMap f ▸ rangeIdentityIffSubgroup m st y (oneLtValuation y k)
    rw [← sub_eq_zero, ← b, xEqZero_2 D₁.mem (x := v) (mulVec_injective (funext fun x => eq_zero_of_mulVec_eq_zero
      (M := (Int.castRingHom ℂ).mapMatrix (φᴴ * φ)) (fun o => ?_) ?_ |>.trans (zero_mulVec x).symm)), map_zero]
    · obtain ⟨v, v0, o⟩ := exists_mulVec_eq_zero_iff.2 (Int.cast_eq_zero.1 ((RingHom.map_det _ _).trans o))
      exact v0 (f.natDegreeEqQ.2.1 (((conjTranspose_mul_self_mulVec_eq_zero φ v).1 o).trans (mulVec_zero _).symm))
    have k' : φ.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ PureShimura.integralBound U := mulMemLinearMap f ▸ ⟨x, rfl⟩
    have := (isUnitMemSubgroup m).1.colIdentity y (φ.map Int.cast *ᵥ x)
    rw [u' _ k', u' _ ((mulVecDotProductEq y _).symm ▸ neg_mem (oneLtValuation y k _ k')), eq_comm, ← sub_eq_zero, ← sub_mulVec, ← subIdentity, ← b, mulVec_mulVec,
      mulVecLin_apply, ← lieSub f, ← mulVec_mulVec] at this
    rw [RingHom.mapMatrix_apply, Matrix.map_mul, ← mulVec_mulVec, Int.coe_castRingHom, this, mulVec_zero])
  have key : ∀ s t, EqvCenCondition D₁ r 3 s → EqvCenCondition D₁ r 3 t → cs s = cs t → ∃ α : FlipCondition D.n ℚ, α.map (Rat.castHom ℂ) = g s * (g t)⁻¹ ∧
      g s * (g t)⁻¹ ∈ SubmoduleMatrixCondition_3.subringMvPolynomial D.L ℂ (D.cenImpl U) r M ∧ α * φ.map (Int.cast : ℤ → ℚ) * t = φ.map (Int.cast : ℤ → ℚ) * s ∧
      (∀ x ∈ U, α *ᵥ x ∈ U) ∧ ∀ β, α * β = 1 → D.Hom D α := fun s t a b u => by
    obtain ⟨u, u'⟩ := Prod.ext_iff.1 u
    have m := mul_mem (g1 s a) (isUnitMemSubgroup (g1 t b)).2.2.1
    choose α hα using fun x y => hτ _ (show (g s * (g t)⁻¹) x y ∈ K by simpa using mul_mem (continuousLinearMapInProof s a).1 (continuousLinearMapInProof t b).2 x y) fun ι => padicIntIffValuation
      (show (g s * (g t)⁻¹).map (τ ι) = _ from ((isUnit_iff_isUnit_det _).2 (isUnitMemSubgroup (idealIdentity ι t b)).2.1).mul_right_cancel (by
        rw [← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (i t b), mul_assoc, ← show _ * _ = (g t)⁻¹ * _ from congrFun u ι,
          mul_nonsing_inv_cancel_left _ _ (i s a)])) x y
    replace hα : (of α).map (Rat.castHom ℂ) = _ := Matrix.ext hα
    generalize of α = α at hα
    have w : α * φ.map (Int.cast : ℤ → ℚ) * t = φ.map (Int.cast : ℤ → ℚ) * s := map_injective (Rat.castHom ℂ).injective (by
      simp only [Matrix.map_mul, hα, map_map, Function.comp_def, map_intCast]
      erw [Matrix.mul_assoc, ← g2 t b, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (i t b), g2 s a]; rfl)
    have k := fun α a x y => mul_mem (natCast_mem K d) (show g α x y ∈ K by simpa using (continuousLinearMapInProof α a).1 x y)
    refine ⟨α, hα, ⟨(isUnitMemSubgroup m).1, fun x n => aIdentity_21 m _ (Submodule.subset_span ⟨x, n, comapIdentityEqCastHom x⟩), _, ?_, mulMemO (A := ((M * (d * d) : ℕ) : ℂ)⁻¹ •
      (d : ℂ) • (g s - g t)) (fun x y => ?_) (subgroupInProof_2 t b).2⟩, w, fun x n => ?_, fun β o => ?_⟩
    · rw [smul_smul, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, show (_ * _ : ℂ) = 1 by
        have := Nat.cast_ne_zero (R := ℂ).2 M0.ne'; have := Nat.cast_ne_zero (R := ℂ).2 d0.ne'; push_cast; field_simp, one_smul, sub_mul,
        mul_nonsing_inv _ (i t b), add_sub_cancel]
    · convert hc _ (k s a x y) _ (k t b x y) ((subgroupInProof_2 s a).1 x y) ((subgroupInProof_2 t b).1 x y) (congrFun₂ u' x y) using 1
      simp [div_eq_inv_mul, mul_sub]
    · obtain ⟨π, o⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := subMemIffLeftEndMem m st _ (Submodule.subset_span ⟨x, n, comapIdentityEqCastHom x⟩)
      rw [← hα, valuationStrictBound] at this
      convert toCMemIntegralBound.1 this π using 1
      exact funext fun j => (LinearMap.congr_fun o _).symm
    have hm := AdelicGaloisAction.ExistsEvalEqIffExistsEqMulSelfTheory.mapMatrixInProof _ (hα ▸ (isUnitMemSubgroup m).1)
    have y : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
    refine ⟨hm, fun _ => GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.mvPolynomialIffMatrix (basisFunMatrix (Rat.castHom ℝ) hm) ((mulIdentity_4 α β).symm.trans ((congrArg matrixInProof_4 o).trans matrixEqOne))
      (f.natDegreeEqQ.1.mem _ (b.1.choose_spec.2.1.2 _ y)) (Set.mem_of_eq_of_mem ?_ (f.natDegreeEqQ.1.mem _ (a.1.choose_spec.2.1.2 _ y)))⟩
    have : comapIdentity (matrixInProof_4 α *ᵥ z) = comapIdentity z := (comapIdentityEqOfReal _ _).trans ((congrArg (· *ᵥ comapIdentity z) ((Matrix.ext fun _ _ => Complex.ofReal_ratCast _).trans hα)).trans
      (sub_eq_zero.1 (rangeIdentityIffSubgroup (W' := ⊥) m (by simp) _ fun x n => by
        obtain ⟨x, rfl⟩ := mulMemLinearMap f ▸ n
        have := congrArg (·.map Complex.ofRealHom) f.natDegreeEqQ.1.cenImpl.1
        simp only [Matrix.map_mul, matrixInProof_4, map_map, Function.comp_def, map_intCast, Rat.cast_intCast, Matrix.map_zero _ (map_zero _)] at this
        erw [mulVecDotProductEq, mulVec_mulVec, comapIdentityEqOfRealHom, this, zero_mulVec, neg_zero]; rfl)))
    change matrixInProof_4 α *ᵥ (_ *ᵥ matrixInProof_4 t *ᵥ _ + z) = _ *ᵥ matrixInProof_4 s *ᵥ _ + z
    rw [mulVec_add, show matrixInProof_4 α *ᵥ z = z from funext fun j => Complex.ofReal_injective (congrFun this j), mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, ← mulIdentity_4, ← mulIdentity_4, ← mulIdentity_4, w]
  refine ⟨_, fin.image (Function.invFunOn cs {α | EqvCenCondition D₁ r 3 α}), fun s a => ⟨_, ⟨_, ⟨s, a, rfl⟩, rfl⟩, ?_⟩⟩
  obtain ⟨b, u⟩ := Function.invFunOn_pos (f := cs) (s := {α | EqvCenCondition D₁ r 3 α}) ⟨s, a, rfl⟩
  obtain ⟨α, a1, a2, a3, a4Impl, ackBound_2⟩ := key _ _ a b u.symm
  obtain ⟨β, b1Impl, b2Impl, -, -, pointSubmoduleLePow⟩ := key _ _ b a u
  have lieLeNorm : α * β = 1 := map_injective (Rat.castHom ℂ).injective (by
    simp only [Matrix.map_mul, a1, b1Impl, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← mul_assoc, nonsing_inv_mul_cancel_right _ _ (i _ b), mul_nonsing_inv _ (i _ a)])
  have singleInProof_2 := mul_eq_one_comm.1 lieLeNorm
  obtain ⟨-, c2, c3Impl⟩ := SubmoduleMatrixCondition_3.filterEqMatrix M0 (a1 ▸ a2)
  obtain ⟨j, ⟨A, c3Impl, ofNatCond⟩, -, -, mulLePow⟩ := (c3Impl.and (SubmoduleMatrixCondition_3.filterEqMatrix M0 (b1Impl ▸ b2Impl)).2.2).exists
  exact ⟨b, α, ⟨⟨⟨j, pow_pos p.pos j, ackBound_2 _ lieLeNorm, β, pointSubmoduleLePow _ singleInProof_2, singleInProof_2, lieLeNorm, fun x y => ⟨ofNatCond x y, mulLePow y x⟩⟩, j, A, c3Impl⟩, a4Impl, c2⟩, a3⟩

end PureShimura.HeckeFrobenius.X
