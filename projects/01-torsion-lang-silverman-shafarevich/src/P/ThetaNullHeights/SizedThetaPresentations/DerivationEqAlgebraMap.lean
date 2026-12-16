module
public import P.ThetaIntegralModels.ThetaFunctionCharts.Matrix
public import P.ThetaIntegralModels.ThetaConstants.AevalElim
public import P.ThetaNullHeights.SizedThetaPresentations.MvPolynomialEqAlgebraMap

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition_4

open MvPolynomial Arithmetic.AbelianHeights Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.CharZeroOpensCondition Matrix Complex

variable {g M : ℕ}

theorem castNeZeroNeMem (T : ConeConeFrameData g M) {N : ℕ} (hN : 0 < N) (hc : T.c ∣ N) (o : Fin T.r) :
    (T.c : SubalgebraOpensCarrier g)⁻¹ ∈ localizationAwayMap (SubalgebraOpensCarrier g) (T.polynomialMvPolynomial_5 N o) := by
  obtain ⟨q, hq⟩ := hc
  have hq0Impl : (q : SubalgebraOpensCarrier g) ≠ 0 := Nat.cast_ne_zero.2 fun h => by simp [h] at hq; omega
  have hcKImpl : (T.c : SubalgebraOpensCarrier g) ≠ 0 := Nat.cast_ne_zero.2 T.ofRealPosDef.ne'
  have hch := T.algebraMapNeZero_11 o
  have e : (T.c : SubalgebraOpensCarrier g)⁻¹ = (q : SubalgebraOpensCarrier g) *
      algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.ch o)) *
        (algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.polynomialMvPolynomial_5 N o))⁻¹ := by
    rw [T.algebraMapIdentity_110, hq]
    push_cast
    field_simp
  rw [e]
  exact mul_mem (mul_mem (Subalgebra.natCast_mem _ q) (Subalgebra.algebraMap_mem _ _))
    (Algebra.subset_adjoin (Set.mem_singleton _))

theorem subalgebraOpensMemAlgebraMap (T : ConeConeFrameData g M) {N : ℕ} (hN : 0 < N) (hc : T.c ∣ N) (o : Fin T.r)
    (f : Frame g M) :
    subalgebraOpens_7 g (subalgebraOpens_3 M f) ∈ (algebraMap (T.ConeCarrier N o) (SubalgebraOpensCarrier g)).range := by
  have hcKImpl : (T.c : SubalgebraOpensCarrier g) ≠ 0 := Nat.cast_ne_zero.2 T.ofRealPosDef.ne'
  refine ⟨⟨(T.c : SubalgebraOpensCarrier g)⁻¹, castNeZeroNeMem T hN hc o⟩ *
    algebraMap T.cone.subalgebraInProof_17 (T.ConeCarrier N o) (T.cone.zMod_22 (T.cone.W (T.hConeEquivFrame.symm f))), ?_⟩
  rw [map_mul, T.algebraMapIdentity_192]
  show (T.c : SubalgebraOpensCarrier g)⁻¹ * algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.cone.W (T.hConeEquivFrame.symm f))) = _
  rw [T.algebraMapIdentity_76, T.hConeEqAlgebraMap, Equiv.apply_symm_apply, algebraMapEqSubalgebraOpens, ← mul_assoc,
    inv_mul_cancel₀ hcKImpl, one_mul]

theorem algebraMapEqExp_2 (T : ConeConeFrameData g M) (a : T.cone.θ) :
    algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (X (.inl a))) = subalgebraOpens_7 g (expInProof_5 M (T.hConeEquiv a)) := by
  simpa using SizedThetaPresentations.ConeConeFrameData.algebraMapEqExp T (T.hConeEquiv a)

theorem algebraMapEqSubalgebraOpens_4 (T : ConeConeFrameData g M) (φ : T.cone.Φ) :
    algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.cone.W φ)) =
      T.c * subalgebraOpens_7 g (subalgebraOpens_3 M (T.hConeEquivFrame φ)) := by
  rw [T.algebraMapIdentity_76, T.hConeEqAlgebraMap, algebraMapEqSubalgebraOpens]

theorem sumIdentity_809 {ι : Type} [Fintype ι] (f : Frame g M) (i : arithmeticAbelianHeights_4 g) (w : ι → arithmeticAbelianHeights_4 g → SubalgebraOpensCarrier g) :
    elimLogMatrix f i (∑ c, w c) = ∑ c, elimLogMatrix f i (w c) := by
  simp only [mvPolynomialIdentity_255, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem algebraMapEqAeval_35 (T : ConeConeFrameData g M) (R : CharZeroDerivationRankGermData g M → EvenCarrier g M →
    EvenCarrier g M → CharZeroDerivationRankGermData g M → MvPolynomial (Option (CharZeroDerivationRankGermData g M)) ℤ)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (a : T.cone.θ) (e e' : EvenCarrier g M)
    (c : T.cone.θ) :
    algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (Ideal.Quotient.mk T.cone.I ((coneInProof_16 T R U).R a e e' c)) =
      aeval (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim (algebraMap ℂ (SubalgebraOpensCarrier g) (expInProof_7 M))
        fun b => subalgebraOpens_7 g (expInProof_5 M b)) (R (T.hConeEquiv a) e e' (T.hConeEquiv c)) := by
  show ((algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g)).comp (Ideal.Quotient.mk T.cone.I)) (aeval _ _) = _
  erw [aevalIdentity_194]
  congr 2
  funext o
  cases o with
  | none =>
    show algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 T.root) = _
    rw [T.algebraMapIdentity_151, T.hRootEqAlgebraMap, algebraMapIdentity_215]
    rfl
  | some b =>
    show algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (X (.inl (T.hConeEquiv.symm b)))) = _
    rw [algebraMapEqExp_2, Equiv.apply_symm_apply]
    rfl

theorem derivationEqAlgebraMap_6 (T : ConeConeFrameData g M) (hM : 0 < M) (h2 : 2 ∣ M) {N : ℕ} (hN : 0 < N) (hN2 : 2 * T.N₀ ∣ N)
    (hc : T.c ∣ N) {s : ℕ} {R : CharZeroDerivationRankGermData g M → EvenCarrier g M → EvenCarrier g M →
      CharZeroDerivationRankGermData g M → MvPolynomial (Option (CharZeroDerivationRankGermData g M)) ℤ} (hR : BoundedDegreeIsWeightedHomogeneous s R)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (c₀ : CharZeroDerivationRankGermData g M) (φ : T.cone.Φ)
    (i : arithmeticAbelianHeights_4 g) :
    ∃ (v : Matrix (Fin g) (Fin g) (SubalgebraOpensCarrier g)) (d : CharZeroDerivationRankGermData g M → Derivation ℤ (SubalgebraOpensCarrier g) (SubalgebraOpensCarrier g)),
      (∀ c j, d c (algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (X (.inl (T.hConeEquiv.symm (T.hConeEquivFrame φ j)))))) =
        if i = j then algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.cone.W φ)) else 0) ∧
      (∀ o c a, d c (algebraMapSubalgebraOpens M a / algebraMapSubalgebraOpens M c) ∈
        chartImpl (localizationAwayMap (SubalgebraOpensCarrier g) (T.polynomialMvPolynomial_5 N o)) (algebraMapSubalgebraOpens M) c) ∧
      (∀ c z, d c z = d c₀ z - ∑ j, ∑ l, v j l *
        (derivationInProof_9 l (algebraMapSubalgebraOpens M c / algebraMapSubalgebraOpens M c₀) /
          (algebraMapSubalgebraOpens M c / algebraMapSubalgebraOpens M c₀) * derivationInProof_9 j z)) ∧
      (∀ o (e e' : CharZeroDerivationRankGermData g M), subalgebraOpens_13 M e ⬝ᵥ v *ᵥ subalgebraOpens_13 M e' ∈
        localizationAwayMap (SubalgebraOpensCarrier g) (T.polynomialMvPolynomial_5 N o)) ∧
      ∀ a (e e' : EvenCarrier g M), 2 ^ g * algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g)
          (Ideal.Quotient.mk T.cone.I (X (.inl a))) ^ 2 * (subalgebraOpens_13 M e.1 ⬝ᵥ v *ᵥ subalgebraOpens_13 M e'.1) =
        ∑ c, algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (Ideal.Quotient.mk T.cone.I ((coneInProof_16 T R U).R a e e' c)) *
          d c₀ (algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (Ideal.Quotient.mk T.cone.I (X (.inl c)))) := by
  set f := T.hConeEquivFrame φ
  have B := fun o => (T.minorEqAlgebraMap (M := M) hN hN2 o).choose
  have hW := fun o => subalgebraOpensMemAlgebraMap T hN hc o
  let d : CharZeroDerivationRankGermData g M → Derivation ℤ (SubalgebraOpensCarrier g) (SubalgebraOpensCarrier g) :=
    fun c => (T.c : ℤ) • (derivationInProof_52 f i c).restrictScalars ℤ
  have hd : ∀ c z, d c z = (T.c : SubalgebraOpensCarrier g) * derivationInProof_52 f i c z := by
    intro c z
    show (T.c : ℤ) • derivationInProof_52 f i c z = _
    rw [zsmul_eq_mul, Int.cast_natCast]
  have hvImpl : ∀ e e' : CharZeroDerivationRankGermData g M, subalgebraOpens_13 M e ⬝ᵥ ((T.c : SubalgebraOpensCarrier g) • matrixInProof_390 f i) *ᵥ
      subalgebraOpens_13 M e' = (T.c : SubalgebraOpensCarrier g) * elimLogMatrix f i (subalgebraOpens_22 g • elimAlgebraMap_5 M e e') := by
    intro e e'
    rw [Matrix.smul_mulVec, dotProduct_smul, matrixEqSubalgebraOpens, smul_eq_mul]
  refine ⟨(T.c : SubalgebraOpensCarrier g) • matrixInProof_390 f i, d, fun c j => ?_, fun o c a => ?_, fun c z => ?_, fun o e e' => ?_,
    fun a e e' => ?_⟩
  · rw [hd, algebraMapEqExp_2, Equiv.apply_symm_apply, derivationEqSubalgebraOpens_2, algebraMapEqSubalgebraOpens_4]
    split_ifs
    · rfl
    · simp
  · rw [hd]
    exact mul_mem (Subalgebra.natCast_mem _ _) (derivationMemChart hM h2 (B o) (hW o) f i c a)
  · rw [hd, hd, derivationIdentity_54 f i c c₀ z, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [hvImpl]
    obtain ⟨b, hb⟩ := algebraMapMembership_27 (hW o) f i ((B o).subalgebraOpensMemSubmodule_2 hM h2 e e')
    rw [← hb]
    exact mul_mem (Subalgebra.natCast_mem _ _) b.2
  · have key := subalgebraOpensEqAeval hR (T.hConeEquiv a) e e'
    rw [hvImpl]
    simp only [algebraMapEqAeval_35, hd, algebraMapEqExp_2, derivationEqSubalgebraOpens_4]
    calc (2 : SubalgebraOpensCarrier g) ^ g * subalgebraOpens_7 g (expInProof_5 M (T.hConeEquiv a)) ^ 2 *
          ((T.c : SubalgebraOpensCarrier g) * elimLogMatrix f i (subalgebraOpens_22 g • elimAlgebraMap_5 M e.1 e'.1))
        = (T.c : SubalgebraOpensCarrier g) * elimLogMatrix f i
            (((2 : SubalgebraOpensCarrier g) ^ g * subalgebraOpens_7 g (expInProof_5 M (T.hConeEquiv a)) ^ 2) •
              (subalgebraOpens_22 g • elimAlgebraMap_5 M e.1 e'.1)) := by
          simp only [mulIdentity_464]
          ring
      _ = ∑ c', aeval (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim (algebraMap ℂ (SubalgebraOpensCarrier g) (expInProof_7 M))
            fun b => subalgebraOpens_7 g (expInProof_5 M b)) (R (T.hConeEquiv a) e e' c') *
              ((T.c : SubalgebraOpensCarrier g) * elimLogMatrix f i (subalgebraOpens_19 M c')) := by
          rw [key, sumIdentity_809, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c' _ => ?_
          rw [mulIdentity_464]
          ring
      _ = _ := (Equiv.sum_comp T.hConeEquiv fun c' => aeval (fun o : Option (CharZeroDerivationRankGermData g M) =>
            o.elim (algebraMap ℂ (SubalgebraOpensCarrier g) (expInProof_7 M)) fun b => subalgebraOpens_7 g (expInProof_5 M b))
              (R (T.hConeEquiv a) e e' c') * ((T.c : SubalgebraOpensCarrier g) * elimLogMatrix f i (subalgebraOpens_19 M c'))).symm

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition_4
