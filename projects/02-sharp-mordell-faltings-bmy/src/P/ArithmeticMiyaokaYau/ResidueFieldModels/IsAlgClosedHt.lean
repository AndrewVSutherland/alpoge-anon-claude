import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace isAlgClosedHt

theorem transcendentalInProof_67 {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k]
    (D : Derivation k L L) (y : L) (h : D y = 1) : Transcendental k y := by
  intro halg
  have hirr := minpoly.irreducible halg.isIntegral
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k y
    (IsAlgClosed.degree_eq_one_of_irreducible k hirr)
  rw [← hc, Derivation.map_algebraMap] at h
  exact zero_ne_one h

end isAlgClosedHt

theorem isAlgClosedHt : TowerConstantsCondition_5 := by
  intro cl sk hLogLePow_14
  intro E K₁ _ _ _ _ hff K _ _ _ _ _ _ _ _ X d hadj hx hd F _ _ n C σ m φ t hm ht hC hENNRealGt
  intro Y q p i hY hi hp
  have : IsAlgClosed AlgebraicClosureCarrier := IrreducibleSubmoduleCondition.isAlgClosedInProof (k := AlgebraicClosureCarrier) (F := K)
  obtain ⟨t', ht'⟩ := hC _ hY
  have hYX : Y.D = Y.D X.x • X.D := cl.derivationCondition AlgebraicClosureCarrier K X.D Y.D X.x X.hD
  have hdt : d t = 1 := by
    apply (algebraMap K₁ K).injective
    rw [← hd, ht, X.hD, map_one]
  have h1 : Y.D X.x * algebraMap K₁ K (d t') = 1 := by
    have := congrArg (fun D : Derivation AlgebraicClosureCarrier K K => D Y.x) hYX
    simp only [Derivation.smul_apply, smul_eq_mul] at this
    rw [← hd, ht', ← this, Y.hD]
  have hKaehlerDifferential_3 : d t' ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero] at h1
    exact zero_ne_one h1
  set ψ : K₁ := (d t')⁻¹ with hψ
  have hAlgebraicIndependentEqMap : algebraMap K₁ K ψ = Y.D X.x := by
    rw [hψ, map_inv₀]
    exact (eq_inv_of_mul_eq_one_left h1).symm
  have hd' : ∀ a, Y.D (algebraMap K₁ K a) = algebraMap K₁ K ((ψ • d) a) := by
    intro a
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, hAlgebraicIndependentEqMap, ← hd]
    conv_lhs => rw [hYX]
    rfl
  have hStarIdentity_2 : Y.x ∈ Set.range (algebraMap K₁ K) := ⟨t', ht'⟩
  have htrImpl : Transcendental E t' := by
    have h := isAlgClosedHt.transcendentalInProof_67 Y.D Y.x Y.hD
    rw [← ht'] at h
    exact (transcendental_algebraMap_iff (algebraMap K₁ K).injective).mp
      (Transcendental.of_tower_top E (L := AlgebraicClosureCarrier) h)
  have hp' : Polynomial.aeval (IntermediateField.AdjoinSimple.gen AlgebraicClosureCarrier Y.x) p =
      Algebra.trace AlgebraicClosureCarrier⟮Y.x⟯ K
        ((algebraMap K₁ K (φ * ψ ^ m) * Polynomial.aeval Y.x q ^ m) ^ i) := by
    rw [hp]
    congr 2
    rw [RingHom.map_mul, RingHom.map_pow, hAlgebraicIndependentEqMap]
    ring
  have hT := hLogLePow_14 E K₁ hff K Y (ψ • d) hadj hStarIdentity_2 hd' σ m i (φ * ψ ^ m) t' q p hm hi ht' hp'
  have hD : KaehlerDifferential.D E K₁ t = ψ • KaehlerDifferential.D E K₁ t' := by
    obtain ⟨-, ⟨s, hs⟩, hbij⟩ := sk.mvPolynomialInProof_17 E K₁ hff.1
    obtain ⟨a, ha⟩ := (hbij s hs).2 (KaehlerDifferential.D E K₁ t)
    obtain ⟨b, hb⟩ := (hbij s hs).2 (KaehlerDifferential.D E K₁ t')
    beta_reduce at ha hb
    have singleIdentity := congrArg d.liftKaehlerDifferential ha
    have evalIdentity := congrArg d.liftKaehlerDifferential hb
    simp only [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] at singleIdentity evalIdentity
    have hb0Impl : b ≠ 0 := by intro h0; rw [h0, zero_mul] at evalIdentity; exact hKaehlerDifferential_3 evalIdentity.symm
    have hMulLeMulOfNonnegLeftIdentity_21 : a = (d s)⁻¹ :=
      eq_inv_of_mul_eq_one_left (singleIdentity.trans hdt)
    rw [← ha, ← hb, smul_smul]
    congr 1
    rw [hMulLeMulOfNonnegLeftIdentity_21, hψ, ← evalIdentity, mul_inv, mul_comm b⁻¹, mul_assoc, inv_mul_cancel₀ hb0Impl, mul_one]
  have hMC := sk.fieldInProof_6 E K₁ hff (σ.comp (algebraMap E AlgebraicClosureCarrier)) m t' t φ ψ (by omega) htrImpl hD
  rw [hMC] at hENNRealGt
  exact hT.trans hENNRealGt

end Arithmetic.Parshin.Scheme
