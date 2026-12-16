import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace isDiscreteValuationRingExists

open Module IntermediateField IsLocalRing

variable {M : ModelInProof}

def idealMvPolynomial_11 (ψ : M.K) (A : Subalgebra M.O M.K) : AddSubgroup M.K where
  carrier := {x | EvalCondition ψ A x}
  add_mem' {x y} hx hy := by
    have hx' : EvalCondition ψ A x := hx
    have hy' : EvalCondition ψ A y := hy
    intro P hP hA hψ
    rw [mul_add]
    exact add_mem (hx' P hP hA hψ) (hy' P hP hA hψ)
  zero_mem' := by
    intro P _ _ _
    rw [mul_zero]
    exact P.zero_mem
  neg_mem' {x} hx := by
    have hx' : EvalCondition ψ A x := hx
    intro P hP hA hψ
    rw [mul_neg]
    exact neg_mem (hx' P hP hA hψ)

lemma evalCondition_3 {ψ : M.K} {A : Subalgebra M.O M.K} {a x : M.K} (ha : a ∈ A)
    (hx : EvalCondition ψ A x) : EvalCondition ψ A (a * x) := by
  intro P hP hA hψ
  rw [mul_left_comm]
  exact mul_mem (hA ha) (hx P hP hA hψ)

lemma xEqMul_3 {Γ : ModelValuationSubringFieldAdjoinData M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    {ψ t x : M.K} (hA : ValuationSubringAbsoluteValueData Γ Q A) (ht : GroundMvPolynomialMonicDownData ψ A t) (hx : x ∈ A)
    (hvImpl : EvalCondition ψ A x) : ∃ a' ∈ A, x = t * a' := by
  refine (ht.2 x hx).1 ?_
  refine hA.normal (x * ψ) ?_
  intro P hP setInProof_2
  by_cases hψ : ψ ∈ P
  · exact mul_mem (setInProof_2 hx) hψ
  · rw [mul_comm]
    exact hvImpl P hP setInProof_2 hψ

lemma transcendentalInProof_2 {F K : Type} [Field F] [Field K] [Algebra F K] {ψ : K}
    (hψ : Transcendental F ψ) : Transcendental F ψ⁻¹ :=
  fun h => hψ (IsAlgebraic.inv_iff.mp h)

lemma evalCondition_2 (aevalSubalgebraCoe_3 : TranscendentalElimConditionCondition) {ψ : M.K} (hψ : Transcendental M.F ψ)
    (A : Subalgebra M.O M.K) {r : M.K} (hr : r ∈ existsCharZeroIsAlgClosed_2 M.F ψ⁻¹) :
    EvalCondition ψ A (ψ⁻¹ * r) := by
  intro P hP _ hAlgebraMapEqPolynomial
  have hinv : ψ⁻¹ ∈ P := (P.mem_or_inv_mem ψ).resolve_left hAlgebraMapEqPolynomial
  have hsub := ((aevalSubalgebraCoe_3 M.F M.K M.function.1 ψ⁻¹ (transcendentalInProof_2 hψ)).2.1 P hP).2 hinv
  rw [← mul_assoc, mul_inv_cancel₀ hψ.ne_zero, one_mul]
  exact hsub hr

lemma intermediateFieldIdentity_8 {F K : Type} [Field F] [Field K] [Algebra F K] (ψ : K) : F⟮ψ⁻¹⟯ = F⟮ψ⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact inv_mem (mem_adjoin_simple_self F ψ)
  · rw [adjoin_simple_le_iff]
    simpa using inv_mem (mem_adjoin_simple_self F ψ⁻¹)

lemma evalIff {O F ι : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Field F] [Algebra O F]
    [IsFractionRing O F] [Fintype ι] (g : ι → F) (hg : ∃ i, g i ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∃ d : ι → O, (∀ i, algebraMap O F (d i) = c * g i) ∧ ∃ i, IsUnit (d i) := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i => ValuationRing.valuation O F (g i)) ⟨hg.choose, Finset.mem_univ _⟩
  have hNeInProof : g i₀ ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := hg
    have h1 := hi₀ i (Finset.mem_univ _)
    rw [h, map_zero] at h1
    exact hi ((Valuation.zero_iff _).mp (le_antisymm h1 zero_le))
  have hint : ∀ i, ∃ d : O, algebraMap O F d = (g i₀)⁻¹ * g i := by
    intro i
    rw [← ValuationRing.mem_integer_iff, Valuation.mem_integer_iff, map_mul, map_inv₀]
    rw [inv_mul_le_one₀]
    · exact hi₀ i (Finset.mem_univ _)
    · exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hNeInProof)
  choose d hd using hint
  refine ⟨(g i₀)⁻¹, inv_ne_zero hNeInProof, d, hd, i₀, ?_⟩
  have h1 : algebraMap O F (d i₀) = algebraMap O F 1 := by
    rw [hd, inv_mul_cancel₀ hNeInProof, map_one]
  rw [IsFractionRing.injective O F h1]
  exact isUnit_one

lemma finrankEqGenus (hPl : primeAlgebraicNumbers) (leMaxRight : FilterCondition) {Γ : ModelValuationSubringFieldAdjoinData M} {Q : ValuationSubring Γ.L}
    {A : Subalgebra M.O M.K} {ψ : M.K} (hA : ValuationSubringAbsoluteValueData Γ Q A) (t : Γ.V) (ht : GroundMvPolynomialMonicDownData ψ A t.1)
    (π : M.O) (hπ : π ∈ maximalIdeal M.O) :
    ∃ α : Fin (finrankEqA M.AlgebraicClosureMvPolynomialCarrier Q (Γ.ρ t)) → Γ.V, (∀ j, (α j).1 ∈ A) ∧
      ∀ (d : Fin (finrankEqA M.AlgebraicClosureMvPolynomialCarrier Q (Γ.ρ t)) → M.O) (y : M.K), y ∈ A →
        EvalCondition ψ A (∑ j, algebraMap M.O M.K (d j) * (α j).1 + algebraMap M.O M.K π * y) →
          ∀ j, d j ∈ maximalIdeal M.O := by
  classical
  obtain ⟨-, -, -, hW⟩ := hPl M.AlgebraicClosureMvPolynomialCarrier Γ.L (leMaxRight M Γ).2.1
  have hball : ∀ σ f, f ∈ tailGt M.AlgebraicClosureMvPolynomialCarrier Q σ ↔ Q.valuation f ≤ Q.valuation σ :=
    fun σ => ((hW Q hA.base).2 σ).1
  obtain ⟨v, hvImpl⟩ : ∃ v : Fin (finrankEqA M.AlgebraicClosureMvPolynomialCarrier Q (Γ.ρ t)) → Quot (tailGt M.AlgebraicClosureMvPolynomialCarrier Q 1) (tailGt M.AlgebraicClosureMvPolynomialCarrier Q (Γ.ρ t)),
      LinearIndependent M.AlgebraicClosureMvPolynomialCarrier v := by
    by_cases hfin : FiniteDimensional M.AlgebraicClosureMvPolynomialCarrier (Quot (tailGt M.AlgebraicClosureMvPolynomialCarrier Q 1) (tailGt M.AlgebraicClosureMvPolynomialCarrier Q (Γ.ρ t)))
    · exact ⟨_, (Module.finBasis M.AlgebraicClosureMvPolynomialCarrier _).linearIndependent⟩
    · have h0 : finrankEqA M.AlgebraicClosureMvPolynomialCarrier Q (Γ.ρ t) = 0 := Module.finrank_of_not_finite hfin
      have : IsEmpty (Fin (finrankEqA M.AlgebraicClosureMvPolynomialCarrier Q (Γ.ρ t))) := by
        rw [h0]
        infer_instance
      exact ⟨fun j => (IsEmpty.false j).elim, linearIndependent_empty_type⟩
  have hlift : ∀ j, ∃ a : Γ.V, a.1 ∈ A ∧ ∃ h : Γ.ρ a ∈ tailGt M.AlgebraicClosureMvPolynomialCarrier Q 1,
      Submodule.Quotient.mk ⟨Γ.ρ a, h⟩ = v j := by
    intro j
    obtain ⟨⟨f, hf⟩, hfv⟩ := Submodule.Quotient.mk_surjective _ (v j)
    have hfQImpl : f ∈ (Q : Set Γ.L) := by
      have h1 := (hball 1 f).1 hf
      rw [map_one] at h1
      exact (Q.valuation_le_one_iff f).1 h1
    rw [← hA.image] at hfQImpl
    obtain ⟨a, haAImpl, rfl⟩ := hfQImpl
    exact ⟨a, haAImpl, hf, hfv⟩
  choose α hMulEqSubMem_2 hLogEqBy_14 hValuationEqExp using hlift
  refine ⟨α, hMulEqSubMem_2, fun d y hy hvan => ?_⟩
  have hxA : ∑ j, algebraMap M.O M.K (d j) * (α j).1 + algebraMap M.O M.K π * y ∈ A :=
    A.add_mem (A.sum_mem fun j _ => A.mul_mem (A.algebraMap_mem _) (hMulEqSubMem_2 j))
      (A.mul_mem (A.algebraMap_mem _) hy)
  obtain ⟨a', hHPHA, hxa⟩ := xEqMul_3 hA ht hxA hvan
  have hx1 : (∑ j, ⟨_, Γ.base (d j)⟩ * α j + ⟨_, Γ.base π⟩ * ⟨y, hA.le hy⟩ : Γ.V) =
      t * ⟨a', hA.le hHPHA⟩ := by
    apply Γ.V.subtype_injective
    simp only [map_add, map_sum, map_mul, ValuationSubring.subtype_apply]
    exact hxa
  have hx2 := congrArg Γ.ρ hx1
  simp only [map_add, map_sum, map_mul, Γ.const, (residue_eq_zero_iff π).mpr hπ, map_zero,
    zero_mul, add_zero] at hx2
  have hByIdentity_697 : Γ.ρ ⟨a', hA.le hHPHA⟩ ∈ Q := by
    have : Γ.ρ ⟨a', hA.le hHPHA⟩ ∈ (Q : Set Γ.L) := by
      rw [← hA.image]
      exact ⟨_, hHPHA, rfl⟩
    exact this
  have hmem : ∑ j, residue M.O (d j) • Γ.ρ (α j) ∈ tailGt M.AlgebraicClosureMvPolynomialCarrier Q (Γ.ρ t) := by
    rw [hball]
    simp only [Algebra.smul_def]
    rw [hx2, map_mul]
    exact mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 hByIdentity_697)
  have hzeroImpl : ∑ j, residue M.O (d j) • v j = 0 := by
    have h1 : ∑ j, residue M.O (d j) • v j = (((tailGt M.AlgebraicClosureMvPolynomialCarrier Q (Γ.ρ t)).submoduleOf
        (tailGt M.AlgebraicClosureMvPolynomialCarrier Q 1)).mkQ (∑ j, residue M.O (d j) • (⟨Γ.ρ (α j), hLogEqBy_14 j⟩ : tailGt M.AlgebraicClosureMvPolynomialCarrier Q 1))) := by
      simp only [map_sum, map_smul, Submodule.mkQ_apply, hValuationEqExp]
    rw [h1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    show ((∑ j, residue M.O (d j) • (⟨Γ.ρ (α j), hLogEqBy_14 j⟩ : tailGt M.AlgebraicClosureMvPolynomialCarrier Q 1) : tailGt M.AlgebraicClosureMvPolynomialCarrier Q 1) : Γ.L)
      ∈ tailGt M.AlgebraicClosureMvPolynomialCarrier Q (Γ.ρ t)
    rw [Submodule.coe_sum]
    exact hmem
  intro j
  exact (residue_eq_zero_iff _).mp (Fintype.linearIndependent_iff.mp hvImpl _ hzeroImpl j)

end isDiscreteValuationRingExists

theorem isDiscreteValuationRingExists : GroundLiftCondition := by
  intro iSupConstZero aevalSubalgebraCoe_3 hPl leMaxRight _ psumInProof_2 M ι _ Γ Q A ψ hA hinj hψ t ht
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hIsLocalRingIdentity_2 : π ∈ IsLocalRing.maximalIdeal M.O := (IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit
  have hValueNeZero : π ≠ 0 := hπ.ne_zero
  have hK0Membership : algebraMap M.O M.K π ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).mpr hValueNeZero)
  have hl := fun i => isDiscreteValuationRingExists.finrankEqGenus hPl leMaxRight (hA i) (t i) (ht i) π hIsLocalRingIdentity_2
  choose α hMulEqSubMem_2 hCardEqBy_37 using hl
  have happ : ∀ p : (Σ i, Fin (finrankEqA M.AlgebraicClosureMvPolynomialCarrier (Q i) ((Γ i).ρ (t i)))), ∃ b ∈ existsCharZeroIsAlgClosed_2 M.F ψ⁻¹,
      ∀ k, ∃ a' ∈ A k, EvalCondition ψ (A k) (b - (if k = p.1 then
        (algebraMap M.O M.K π)⁻¹ * (α p.1 p.2).1 else 0) - a') := by
    intro p
    refine psumInProof_2 M ι Γ Q A ψ hA hinj hψ _ (fun k => ⟨π, hValueNeZero, ?_⟩)
    split_ifs with h
    · subst h
      rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hK0Membership, one_mul]
      exact hMulEqSubMem_2 _ _
    · rw [smul_zero]
      exact (A k).zero_mem
  choose b finiteIndexInProof_16 w hwA hw using happ
  have hMem_36 : algebraMap M.O M.K π ∈ existsCharZeroIsAlgClosed_2 M.F ψ⁻¹ := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).algebraMap_mem _
  have hFinrankEqMemRange : ∀ p, algebraMap M.O M.K π * b p ∈ (existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).toSubmodule :=
    fun p => (existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).mul_mem hMem_36 (finiteIndexInProof_16 p)
  have injectiveInProof_268 := isDiscreteValuationRingExists.transcendentalInProof_2 hψ
  have hstdImpl := aevalSubalgebraCoe_3 M.F M.K M.function.1 ψ⁻¹ injectiveInProof_268
  have hrank := hstdImpl.2.2.2.2
  rw [isDiscreteValuationRingExists.intermediateFieldIdentity_8] at hrank
  have hind : LinearIndependent M.F (fun p => (Submodule.Quotient.mk
      (⟨algebraMap M.O M.K π * b p, hFinrankEqMemRange p⟩ : (existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).toSubmodule) :
      Quot (existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).toSubmodule
        ((existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹)))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hNeInProof
    push Not at hNeInProof
    obtain ⟨c, -, d, hd, ⟨k₀, j₀⟩, hu⟩ := isDiscreteValuationRingExists.evalIff (O := M.O) g hNeInProof
    have hg' : ((∑ p, g p • (⟨algebraMap M.O M.K π * b p, hFinrankEqMemRange p⟩ :
        (existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).toSubmodule) : (existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).toSubmodule) : M.K) ∈
        (existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹) := by
      have h1 : Submodule.mkQ (((existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).toSubmodule.map
          (LinearMap.mulLeft M.F ψ⁻¹)).submoduleOf
          (existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).toSubmodule) (∑ p, g p • (⟨algebraMap M.O M.K π * b p, hFinrankEqMemRange p⟩ :
          (existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).toSubmodule)) = 0 := by
        rw [map_sum]
        simpa only [map_smul, Submodule.mkQ_apply] using hg
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      exact h1
    rw [Submodule.coe_sum] at hg'
    obtain ⟨r, hr, hr'⟩ := Submodule.mem_map.mp hg'
    rw [LinearMap.mulLeft_apply] at hr'
    have hy : ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p) =
        ψ⁻¹ * (algebraMap M.F M.K c * r) := by
      rw [mul_left_comm, hr', Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [IsScalarTower.algebraMap_apply M.O M.F M.K, hd p, Submodule.coe_smul, Algebra.smul_def,
        map_mul, mul_assoc]
    have hcrImpl : algebraMap M.F M.K c * r ∈ existsCharZeroIsAlgClosed_2 M.F ψ⁻¹ :=
      (existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).mul_mem ((existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).algebraMap_mem c) hr
    have hvy := isDiscreteValuationRingExists.evalCondition_2 aevalSubalgebraCoe_3 hψ (A k₀) hcrImpl
    rw [← hy] at hvy
    have hErrBound : EvalCondition ψ (A k₀) (∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p
        - (if k₀ = p.1 then (α p.1 p.2).1 else 0) - algebraMap M.O M.K π * w p k₀)) := by
      refine (isDiscreteValuationRingExists.idealMvPolynomial_11 ψ (A k₀)).sum_mem fun p _ => ?_
      refine isDiscreteValuationRingExists.evalCondition_3 ((A k₀).algebraMap_mem _) ?_
      have h1 := isDiscreteValuationRingExists.evalCondition_3 ((A k₀).algebraMap_mem π) (hw p k₀)
      have he : algebraMap M.O M.K π * b p - (if k₀ = p.1 then (α p.1 p.2).1 else 0) -
          algebraMap M.O M.K π * w p k₀ = algebraMap M.O M.K π * (b p - (if k₀ = p.1 then
          (algebraMap M.O M.K π)⁻¹ * (α p.1 p.2).1 else 0) - w p k₀) := by
        split_ifs
        · rw [mul_sub, mul_sub, ← mul_assoc, mul_inv_cancel₀ hK0Membership, one_mul]
        · ring
      rw [he]
      exact h1
    have hsplit : ∑ p : (Σ i, Fin (finrankEqA M.AlgebraicClosureMvPolynomialCarrier (Q i) ((Γ i).ρ (t i)))),
        algebraMap M.O M.K (d p) * (if k₀ = p.1 then (α p.1 p.2).1 else 0) =
        ∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single k₀]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hx : EvalCondition ψ (A k₀) (∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 +
        algebraMap M.O M.K π * ∑ p, algebraMap M.O M.K (d p) * w p k₀) := by
      have h1 : EvalCondition ψ (A k₀) (_ - _) := (isDiscreteValuationRingExists.idealMvPolynomial_11 ψ (A k₀)).sub_mem hvy hErrBound
      have he : ∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 +
          algebraMap M.O M.K π * ∑ p, algebraMap M.O M.K (d p) * w p k₀ =
          ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p) -
          ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p
            - (if k₀ = p.1 then (α p.1 p.2).1 else 0) - algebraMap M.O M.K π * w p k₀) := by
        rw [← hsplit, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
      rw [he]
      exact h1
    have hyA : ∑ p, algebraMap M.O M.K (d p) * w p k₀ ∈ A k₀ :=
      (A k₀).sum_mem fun p _ => (A k₀).mul_mem ((A k₀).algebraMap_mem _) (hwA p k₀)
    have hmax := hCardEqBy_37 k₀ (fun j => d ⟨k₀, j⟩) _ hyA hx j₀
    exact ((IsLocalRing.mem_maximalIdeal _).mp hmax) hu
  have hfd : FiniteDimensional (IntermediateField.adjoin M.F {ψ}) M.K :=
    (iSupConstZero M.F M.K M.function.1).1 ψ hψ
  have hpos : 0 < Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K := Module.finrank_pos
  have : Module.Finite M.F (Quot (existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).toSubmodule
      ((existsCharZeroIsAlgClosed_2 M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹))) :=
    Module.finite_of_finrank_pos (hrank ▸ hpos)
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_sigma, hrank] at hcard
  simpa only [Fintype.card_fin] using hcard

end Arithmetic.SmoothCurve
