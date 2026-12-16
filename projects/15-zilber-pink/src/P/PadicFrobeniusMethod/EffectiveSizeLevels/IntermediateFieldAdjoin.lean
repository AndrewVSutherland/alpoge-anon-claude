import P.PadicFrobeniusMethod.EffectiveSizeLevels.IntermediateFieldAdjoin2
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.PrimeSubalgebraCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius
open Matrix Dt
open Top (dualNumber)
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction)
open PadicFrobenius (DetTopCondition_2 DetTopCondition)
open SubgroupZModCondition (isAlgebraicIff)
theorem intermediateFieldAdjoin_28 : SubgroupZModModelCondition_5 := by
  intro hTendstoEqBy hIsSeparableEqBy memRootSet_2 memRootSet memRootSet_3 S hCardEqMono D hInrIdentity
  classical
  obtain ⟨g, c, ζ, hζ, hE⟩ := hCardEqMono D hInrIdentity
  obtain ⟨c₁, -, hF⟩ := memRootSet_3 D (S.C D) g hInrIdentity
  refine ⟨IntermediateField.adjoin ℚ {ζ}, IntermediateField.adjoin.finiteDimensional hζ.isIntegral,
    fun 𝔱 x δ₀ hm hs => ?_⟩
  obtain ⟨⟨hconstInProof, hdetImpl, hfix⟩, -, -, -⟩ := id hs
  have hu : IsUnit δ₀.det := isUnit_iff_ne_zero.2 hdetImpl
  have hX : x ∈ D.X := hm.1.1
  have htrImpl : matrixInProof_3.algebraicIndependentEqZero δ₀ x = x := matrixEqX_7 hm hfix
  have hMulIdentity_16 : ∀ a, δ₀⁻¹ * ad D.L ℚ a = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := fun a => by
    have h := hconstInProof.1 (δ₀⁻¹ *ᵥ a)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at h
    calc δ₀⁻¹ * ad D.L ℚ a = δ₀⁻¹ * (ad D.L ℚ a * δ₀) * δ₀⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = δ₀⁻¹ * (δ₀ * ad D.L ℚ (δ₀⁻¹ *ᵥ a)) * δ₀⁻¹ := by rw [h]
      _ = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := by
          rw [← Matrix.mul_assoc δ₀⁻¹ δ₀, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hx1 : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by
    have h : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := htrImpl
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (Matrix.nonsing_inv_mul δ₀ hu)
    rw [map_mul, map_one] at h2
    have h2' : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) * δ₀.map (Rat.cast : ℚ → ℝ) = 1 := h2
    calc δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x
        = δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ (δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x) := by rw [h]
      _ = x := by rw [Matrix.mulVec_mulVec, h2', Matrix.one_mulVec]
  have hCoeffAdd : D.Hom D δ₀⁻¹ :=
    (memRootSet_2 D x hX δ₀⁻¹ hMulIdentity_16 (Matrix.isUnit_nonsing_inv_det δ₀ hu).ne_zero hx1).1.2.2
  obtain ⟨d₀, hd₀, hdd⟩ : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ i j, (δ₀ i j).den ∣ d₀ ∧ (δ₀⁻¹ i j).den ∣ d₀ :=
    ⟨∏ i, ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      Nat.mul_pos (δ₀ i j).den_pos (δ₀⁻¹ i j).den_pos, fun i j =>
    ⟨(dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i))),
     (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i)))⟩⟩
  have hmult : ∀ y : ℂ, ∃ m : ℕ, 0 < m ∧ (IsIntegral ℚ y → IsIntegral ℤ ((m : ℂ) * y)) := fun y => by
    by_cases h : IsIntegral ℚ y
    · obtain ⟨m, hm0, hmi⟩ := isIntegralPos_4 h; exact ⟨m, hm0, fun _ => hmi⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose ddImpl hPowerSeriesIdentity_4 hmult_2 using hmult
  obtain ⟨P, hP, hNatDegreeLeN⟩ : ∃ P : ℕ, 0 < P ∧ ∀ b ∈ rtImpl δ₀, ∀ b' ∈ rtImpl δ₀, ddImpl (b - b')⁻¹ ∣ P := by
    refine ⟨∏ b ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset,
      ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, ddImpl (b - b')⁻¹,
      Finset.prod_pos fun b _ => Finset.prod_pos fun b' _ => hPowerSeriesIdentity_4 _, fun b hb b' hb' => ?_⟩
    exact (Finset.dvd_prod_of_mem (fun b' => ddImpl (b - b')⁻¹) ((Set.Finite.mem_toFinset _).2 hb')).trans
      (Finset.dvd_prod_of_mem (fun b => ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, ddImpl (b - b')⁻¹)
        ((Set.Finite.mem_toFinset _).2 hb))
  refine ⟨(c + c₁ + 1).factorial * d₀ * P, Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hd₀) hP,
    fun q w u hq hw hmarkImpl => ?_⟩
  have hqp : q.Prime := w.hp.1
  have : Fact q.Prime := ⟨hqp⟩
  have hNatDegreeBound : ∀ m, m ∣ (c + c₁ + 1).factorial * d₀ * P → ¬ q ∣ m := fun m hm' h => hq (h.trans hm')
  have hByIdentity_39 : c + c₁ + 1 < q := by
    by_contra hle
    exact hNatDegreeBound _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ((Nat.Prime.dvd_factorial hqp).2 (by omega))
  have hk1Impl : One w (IntermediateField.adjoin ℚ {ζ}) := ⟨hw.1, fun a ha => hw.2 a
    ((le_sup_left : IntermediateField.adjoin ℚ {ζ} ≤
      IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (rtImpl δ₀)) ha)⟩
  have hIntermediateFieldIdentity_6 : w.σ ζ = ζ := aIdentity_104 hk1Impl ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  obtain ⟨e, rfl, equivFinInProof_5⟩ := hE q w (by omega) hw.1 hIntermediateFieldIdentity_6
  have hstalk := hF q e equivFinInProof_5 (by omega)
  have updateInProof_19 : CoeffEvalCondition e x δ₀ := by
    obtain ⟨wt, hwt⟩ := comapIdentityIdentity_42 hm hs
    refine ⟨e.cm x hX (valueEqZero_515 hm), ⟨d₀, Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2
      (hNatDegreeBound d₀ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))), hd₀, hconstInProof, δ₀⁻¹, hCoeffAdd, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_nonsing_inv _ hu, fun i j => ⟨denEqOne_4 _ (hdd i j).1, denEqOne_4 _ (hdd j i).2⟩⟩, htrImpl, wt, hwt,
      fun b hb => ⟨fun ε hε => hw.2 b ((le_sup_right : IntermediateField.adjoin ℚ (rtImpl δ₀) ≤
        IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (rtImpl δ₀))
          (IntermediateField.subset_adjoin ℚ (rtImpl δ₀) hb)) ε hε, fun b' hb' hlt => ?_⟩⟩
    by_cases hbbImpl : b = b'
    · rw [hbbImpl]
    · exfalso
      have hib : IsIntegral ℚ b := (show IsAlgebraic ℚ b from ⟨_, (Polynomial.mem_rootSet.1 hb).1, (Polynomial.mem_rootSet.1 hb).2⟩).isIntegral
      have hib' : IsIntegral ℚ b' := (show IsAlgebraic ℚ b' from ⟨_, (Polynomial.mem_rootSet.1 hb').1, (Polynomial.mem_rootSet.1 hb').2⟩).isIntegral
      have hint : IsIntegral ℚ (b - b')⁻¹ := (hib.sub hib').isAlgebraic.inv.isIntegral
      have h1 := oneBound_197 e.v.sumLeMul (hmult_2 _ hint)
      have h2 := oneIdentity_138 e.v (hNatDegreeBound _ ((hNatDegreeLeN b hb b' hb').trans (dvd_mul_left _ _)))
      rw [map_mul, h2, one_mul, map_inv₀] at h1
      have hpos : 0 < e.v.ν (b - b') := e.v.ν.pos (sub_ne_zero.2 hbbImpl)
      have := (inv_le_one₀ hpos).1 h1
      linarith
  obtain ⟨α, ⟨j, hLinearMapEqInfEqRight⟩, hαx, eqvInProof_55, equationInProof⟩ := hstalk x δ₀ updateInProof_19 x u hmarkImpl
  refine ⟨α, ⟨hLinearMapEqInfEqRight.2.1, ?_, ?_⟩, eqvInProof_55, fun z k a hz0Impl hzkImpl hza => ?_⟩
  · obtain ⟨-, -, β, -, hβα, -, -⟩ := hLinearMapEqInfEqRight
    intro h0
    have := congrArg Matrix.det hβα
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  · intro a ha
    obtain ⟨m, hm0, hmdImpl⟩ : ∃ m : ℕ, 0 < m ∧ ∀ i, (a i).den ∣ m :=
      ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
        fun i => Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : MatrixMvPolynomialCondition D.n ℤ, zeroLocusGt a' = (m : ℚ) • a := by
      refine ⟨fun i => ((m : ℚ) * a i).num, ?_⟩
      funext i
      show ((((m : ℚ) * a i).num : ℤ) : ℚ) = ((m : ℚ) • a) i
      rw [Pi.smul_apply, smul_eq_mul]
      exact Rat.coe_int_num_of_den_eq_one (denEqOne_4 _ (hmdImpl i))
    have hkill : ad D.L ℝ x *ᵥ isAdicCompleteIdeal (zeroLocusGt a') = 0 := by
      rw [ha']; exact valueEqZero_777 hm (Submodule.subset_span ⟨_, 𝔱.smul_mem _ ha, rfl⟩)
    have hT := hTendstoEqBy D (S.C D) e.v.σ x u hmarkImpl a' hkill
    suffices hs' : α *ᵥ zeroLocusGt a' = zeroLocusGt a' by
      rw [ha', Matrix.mulVec_smul] at hs'
      exact smul_right_injective _ (Nat.cast_ne_zero.2 hm0.ne') hs'
    funext i
    by_contra hNeInProof
    have hr : (α *ᵥ zeroLocusGt a') i - zeroLocusGt a' i ≠ 0 := sub_ne_zero.2 hNeInProof
    have hs0 : ((α *ᵥ zeroLocusGt a') i - zeroLocusGt a' i).num ≠ 0 := Rat.num_ne_zero.2 hr
    obtain ⟨r, maxInProof_116⟩ : ∃ r : ℚ, r = (α *ᵥ zeroLocusGt a') i - zeroLocusGt a' i := ⟨_, rfl⟩
    rw [← maxInProof_116] at hs0
    obtain ⟨M, hMdefImpl⟩ : ∃ M : ℕ, M = q * r.num.natAbs + 1 := ⟨_, rfl⟩
    have := PureShimuraBounds.Y.RelativeInequalityAt.differentiableOnGtEval hMdefImpl.le
    have hM0Impl : 0 < M := by rw [hMdefImpl]; exact Nat.succ_pos _
    have hMq : M.Coprime q := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 fun h =>
      hqp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right q _)).1 (hMdefImpl ▸ h))))
    obtain ⟨jjImpl, A, hA⟩ := eqvInProof_55 M hM0Impl hMq
    obtain ⟨K1, hK1⟩ := hT M i hM0Impl
    have e1 := congrFun (congrArg (· *ᵥ zeroLocusGt a') hA) i
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, matrixMulVecEq_3, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e1
    have algebraMapInProof_176 : (((u M *ᵥ a') i : ℤ) : ℚ) - ((a' i : ℤ) : ℚ) = (M : ℚ) * K1 := by
      have := congrArg (Int.cast : ℤ → ℚ) hK1; push_cast [Pi.sub_apply] at this; exact this
    have hqr : (q : ℚ) ^ jjImpl * r = (M : ℚ) * ((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ jjImpl * K1) := by
      rw [maxInProof_116]
      have h0 : zeroLocusGt a' i = ((a' i : ℤ) : ℚ) := rfl
      have h2 : zeroLocusGt (u M *ᵥ a') i = (((u M *ᵥ a') i : ℤ) : ℚ) := rfl
      have h3 : zeroLocusGt (A *ᵥ a') i = (((A *ᵥ a') i : ℤ) : ℚ) := rfl
      rw [h2, h3] at e1
      rw [h0]
      linear_combination e1 + (q : ℚ) ^ jjImpl * algebraMapInProof_176
    have hZImpl : ((q : ℤ) ^ jjImpl * r.num : ℤ) = (M : ℤ) * (((A *ᵥ a') i + (q : ℤ) ^ jjImpl * K1) * r.den) := by
      have h4 : ((q : ℚ) ^ jjImpl * r.num : ℚ) = (M : ℚ) * (((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ jjImpl * K1) * r.den) := by
        rw [← Rat.mul_den_eq_num, ← mul_assoc, hqr]; ring
      exact_mod_cast h4
    have hRangeNotMem : M ∣ q ^ jjImpl * r.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 (Dvd.intro _ hZImpl.symm)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hNumEqPowRight : M ∣ r.num.natAbs := (hMq.pow_right jjImpl).dvd_of_dvd_mul_left hRangeNotMem
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hs0) hNumEqPowRight
    have h5 : r.num.natAbs ≤ q * r.num.natAbs := Nat.le_mul_of_pos_left _ hqp.pos
    have h6Impl : r.num.natAbs < M := by rw [hMdefImpl]; exact Nat.lt_succ_of_le h5
    exact absurd hle (not_le.2 h6Impl)
  · exact equationInProof 1 1 (Nat.coprime_one_left q) (matrixInProof_613 D)
      (by show (1 : FlipCondition D.n ℚ).map (Rat.cast : ℚ → ℝ) *ᵥ x = x
          rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec])
      z k a hz0Impl hzkImpl (by rw [Matrix.one_mul]; exact hza)
end PureShimura.SpecialPointFrobenius
