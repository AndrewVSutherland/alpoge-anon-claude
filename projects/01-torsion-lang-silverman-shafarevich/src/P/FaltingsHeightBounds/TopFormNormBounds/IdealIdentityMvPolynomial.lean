module
public import P.FaltingsHeightBounds.HeightConjectureDefs.NumberFieldHeightCondition
import P.FaltingsHeightBounds.RelativeFaltingsHeight.ENNRealLeSum

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private theorem differentiableEval {k : Type} [Field k] (s : k →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (p : MvPolynomial (CharZeroDerivationRankGermData g M) k) :
    Differentiable ℂ (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => expInProof_2 M τ z c) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C]; exact differentiable_const (s a)
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p c hp =>
    rw [map_mul, eval₂Hom_X']
    exact hp.mul (ExistsPartitionApproximatesLinearTheory.differentiableGt hτ.2 c)

private theorem isPrimeInProof {k : Type} [Field k] (s : k →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) : (idealMvPolynomial_3 k s τ M).IsPrime := by
  refine ⟨fun h => ?_, fun {p q} hpq => ?_⟩
  · have h1 := congrFun (RingHom.mem_ker.mp ((Ideal.eq_top_iff_one _).mp h)) 0
    simp at h1
  · simp only [idealMvPolynomial_3, RingHom.mem_ker, map_mul] at hpq ⊢
    by_contra! h
    obtain ⟨hp, hq⟩ := h
    have ex : ∀ f : (Fin g → ℂ) → ℂ, f ≠ 0 → ∃ z, f z ≠ 0 := fun f hf => by
      by_contra! h'
      exact hf (funext h')
    have h1 := ExistsPartitionApproximatesLinearTheory.valueNeZero_42
      (differentiableEval s hτ p) (ex _ hp)
    have h2 := ExistsPartitionApproximatesLinearTheory.valueNeZero_42
      (differentiableEval s hτ q) (ex _ hq)
    obtain ⟨z, hz1Impl, hz2⟩ := (h1.and h2).exists
    exact mul_ne_zero hz1Impl hz2 (congrFun hpq z)

private theorem idealIdentity_106 {k : Type} [Field k] (s : k →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    idealMvPolynomial_3 k s τ M =
      Ideal.comap (MvPolynomial.map s) (idealMvPolynomial_3 ℂ (RingHom.id ℂ) τ M) := by
  ext p
  simp only [idealMvPolynomial_3, Ideal.mem_comap, RingHom.mem_ker, coe_eval₂Hom, eval₂_map,
    RingHom.comp_id]

private theorem toAlgebraIsAlgebraic_2 {L L₁ K K₁ : Type} [Field L] [NumberField L]
    [Field L₁] [NumberField L₁] [Field K] [Field K₁] [Algebra L L₁]
    (b : L →+* K) (c : L₁ →+* K₁) (φ : K →+* K₁) (hφ : φ.comp b = c.comp (algebraMap L L₁))
    (halg : ∀ k : K, (letI := b.toAlgebra; IsAlgebraic L k) → k ∈ Set.range b) :
    letI := b.toAlgebra; letI := c.toAlgebra
    ∀ (n : ℕ) (x : Fin n → K), LinearIndependent L x → LinearIndependent L₁ (φ ∘ x) := by
  let := b.toAlgebra
  let := c.toAlgebra
  intro n x hx
  let : Algebra L K₁ := (c.comp (algebraMap L L₁)).toAlgebra
  have : IsScalarTower L L₁ K₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let mvPolynomialEval_46 : K →ₐ[L] K₁ := { φ with commutes' := fun a => RingHom.congr_fun hφ a }
  let A : IntermediateField L K₁ := mvPolynomialEval_46.fieldRange
  have : FiniteDimensional L L₁ := Module.Finite.of_restrictScalars_finite ℚ L L₁
  let pb := Field.powerBasisOfFiniteOfSeparable L L₁
  have hint : IsIntegral L (algebraMap L₁ K₁ pb.gen) :=
    (Algebra.IsIntegral.isIntegral pb.gen).map (IsScalarTower.toAlgHom L L₁ K₁)
  have hintA : IsIntegral A (algebraMap L₁ K₁ pb.gen) := hint.tower_top
  have hdvd : minpoly A (algebraMap L₁ K₁ pb.gen) ∣
      (minpoly L pb.gen).map (algebraMap L A) := by
    rw [← minpoly.algHom_eq (IsScalarTower.toAlgHom L L₁ K₁) (algebraMap L₁ K₁).injective pb.gen]
    exact minpoly.dvd_map_of_isScalarTower L A _
  have hcoeff : ∀ j, (minpoly A (algebraMap L₁ K₁ pb.gen)).coeff j ∈
      Set.range (algebraMap L A) := by
    intro j
    have hj := Polynomial.isIntegral_coeff_of_dvd _ _
      (minpoly.monic (Algebra.IsIntegral.isIntegral pb.gen)) (minpoly.monic hintA) hdvd j
    obtain ⟨k, hk⟩ := AlgHom.mem_fieldRange.mp ((minpoly A (algebraMap L₁ K₁ pb.gen)).coeff j).2
    have hIntegrableOnEqBy_2 : IsIntegral L k := by
      rw [← isIntegral_algHom_iff mvPolynomialEval_46 mvPolynomialEval_46.injective, hk]
      exact hj.map A.val
    obtain ⟨a, rfl⟩ := halg k hIntegrableOnEqBy_2.isAlgebraic
    exact ⟨a, Subtype.ext ((mvPolynomialEval_46.commutes a).symm.trans hk)⟩
  obtain ⟨q₀, hPolynomialLiftsAndNatDegreeEqAnd_5, hPolynomialLiftsAndNatDegreeEqAnd_3, hPolynomialLiftsAndNatDegreeEqAnd_6⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).mpr hcoeff) (minpoly.monic hintA)
  have oneLeExpExp : Polynomial.aeval pb.gen q₀ = 0 := by
    apply (algebraMap L₁ K₁).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap A,
      hPolynomialLiftsAndNatDegreeEqAnd_5, minpoly.aeval]
  have hdegImpl : pb.dim ≤ (minpoly A (algebraMap L₁ K₁ pb.gen)).natDegree := by
    rw [← hPolynomialLiftsAndNatDegreeEqAnd_3, ← pb.natDegree_minpoly]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd L pb.gen oneLeExpExp) hPolynomialLiftsAndNatDegreeEqAnd_6.ne_zero
  have hli : LinearIndependent A (algebraMap L₁ K₁ ∘ pb.basis) := by
    have := (linearIndependent_pow (K := A) (algebraMap L₁ K₁ pb.gen)).comp (Fin.castLE hdegImpl)
      (Fin.castLE_injective hdegImpl)
    convert this using 1
    funext i
    simp [pb.coe_basis]
  have H : A.LinearDisjoint L₁ := IntermediateField.LinearDisjoint.of_basis_right' pb.basis hli
  have hxA : LinearIndependent L
      (fun j => (⟨φ (x j), AlgHom.mem_fieldRange.mpr ⟨x j, rfl⟩⟩ : A)) := by
    apply LinearIndependent.of_comp A.val.toLinearMap
    exact hx.map' mvPolynomialEval_46.toLinearMap (LinearMap.ker_eq_bot.mpr mvPolynomialEval_46.injective)
  exact H.linearIndependent_left hxA

theorem idealIdentityMvPolynomial : MatrixNumberFieldCondition_2 := by
  intro g M hM τ L _ _ i L₁ _ _ _ i₁ F _ _ ρ hτ hi hρ hdefImpl halg
  classical
  have hI₁ := idealIdentity_106 (M := M) i₁ τ
  have hI := idealIdentity_106 (M := M) i τ
  have hMvPolynomialIdentity_100 : (MvPolynomial.map i₁).comp (MvPolynomial.map (algebraMap L L₁)) =
      (MvPolynomial.map i : MvPolynomial (CharZeroDerivationRankGermData g M) L →+* _) := by
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply, MvPolynomial.map_map, hi]
  have hcontr : Ideal.comap (MvPolynomial.map (algebraMap L L₁)) (idealMvPolynomial_3 L₁ i₁ τ M) =
      idealMvPolynomial_3 L i τ M := by
    rw [hI₁, hI, Ideal.comap_comap, hMvPolynomialIdentity_100]
  have : (idealMvPolynomial_3 L₁ i₁ τ M).IsPrime := isPrimeInProof i₁ hτ
  let Q₁ := MvPolynomial (CharZeroDerivationRankGermData g M) L₁ ⧸ idealMvPolynomial_3 L₁ i₁ τ M
  let F₁ := FractionRing Q₁
  let ρ₁ : MvPolynomial (CharZeroDerivationRankGermData g M) L₁ →ₐ[L₁] F₁ :=
    (IsScalarTower.toAlgHom L₁ Q₁ F₁).comp (Ideal.Quotient.mkₐ L₁ _)
  have hSizeLePow : RingHom.ker ρ₁ = idealMvPolynomial_3 L₁ i₁ τ M := by
    ext p
    simp [ρ₁, RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hByIdentity_21 : IdealMvPolynomialCondition_10 L₁ i₁ τ M := by
    unfold IdealMvPolynomialCondition_10
    apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.mpr hI₁.le
    · rw [← hdefImpl, ← hMvPolynomialIdentity_100, ← Ideal.map_map]
      exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr hcontr.ge)
  have hC₁ : ∀ a : L₁, ρ₁ (C a) = algebraMap L₁ F₁ a := fun a => ρ₁.commutes a
  have hC : ∀ a : L, ρ (C a) = algebraMap L F a := fun a => ρ.commutes a
  let ψ : MvPolynomial (CharZeroDerivationRankGermData g M) L →+* F₁ :=
    (ρ₁ : MvPolynomial (CharZeroDerivationRankGermData g M) L₁ →+* F₁).comp (MvPolynomial.map (algebraMap L L₁))
  have hMvPolynomialEqAlgebraMap : ∀ a : L, ψ (C a) = algebraMap L₁ F₁ (algebraMap L L₁ a) := fun a => by
    simp only [ψ, RingHom.comp_apply, MvPolynomial.map_C, RingHom.coe_coe, hC₁]
  have hMvPolynomialIdentity_11 : ∀ c, ψ (X c) = ρ₁ (X c) := fun c => by
    simp only [ψ, RingHom.comp_apply, MvPolynomial.map_X, RingHom.coe_coe]
  have hψ : ∀ p, ψ p = 0 ↔ p ∈ idealMvPolynomial_3 L i τ M := fun p => by
    have h := RingHom.mem_ker (f := ρ₁) (r := MvPolynomial.map (algebraMap L L₁) p)
    rw [hSizeLePow] at h
    rw [← hcontr, Ideal.mem_comap, h]
    rfl
  have hAlgebraMapNeRoot_8 : ∀ p, ρ p = 0 ↔ p ∈ idealMvPolynomial_3 L i τ M := fun p => by
    rw [← hρ, RingHom.mem_ker]
  have : (idealMvPolynomial_3 L i τ M).IsPrime := hρ ▸ RingHom.ker_isPrime ρ
  let Q := MvPolynomial (CharZeroDerivationRankGermData g M) L ⧸ idealMvPolynomial_3 L i τ M
  let idealQuotient_21 : Q →ₐ[L] F := Ideal.Quotient.liftₐ _ ρ fun p hp => (hAlgebraMapNeRoot_8 p).mpr hp
  let derivationIdentity_7 : Q →+* F₁ := Ideal.Quotient.lift _ ψ fun p hp => (hψ p).mpr hp
  have hBoundedDegreeIdentity_4 : Function.Injective idealQuotient_21 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hAlgebraMapNeRoot_8 p).mp hx)
  have hIdealIdentity_7 : Function.Injective derivationIdentity_7 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hψ p).mp hx)
  let naturalInProof_48 := FractionRing Q
  let α : naturalInProof_48 →ₐ[L] F := IsFractionRing.liftAlgHom hBoundedDegreeIdentity_4
  let β : naturalInProof_48 →+* F₁ := IsFractionRing.lift hIdealIdentity_7
  let π : MvPolynomial (CharZeroDerivationRankGermData g M) L →+* naturalInProof_48 :=
    (algebraMap Q naturalInProof_48).comp (Ideal.Quotient.mk _)
  have hHintA : ∀ p, α (π p) = ρ p := fun p => by
    simp [α, π, idealQuotient_21, IsFractionRing.lift_algebraMap]
    rfl
  have hHintA_2 : ∀ p, β (π p) = ψ p := fun p => by
    simp [β, π, derivationIdentity_7, IsFractionRing.lift_algebraMap]
    rfl
  have derivationInProof_134 : ∀ x ∈ intermediateFieldInProof_4 hM ρ, ∃ y, β y ∈ intermediateFieldInProof_4 hM ρ₁ ∧ α y = x := by
    intro x hx
    have hle : (intermediateFieldInProof_4 hM ρ).toSubfield ≤
        ((intermediateFieldInProof_4 hM ρ₁).toSubfield.comap β).map (α : naturalInProof_48 →+* F) := by
      rw [intermediateFieldInProof_4, IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · refine Subfield.mem_map.mpr ⟨π (C a), ?_, ?_⟩
        · show β (π (C a)) ∈ intermediateFieldInProof_4 hM ρ₁
          rw [hHintA_2, hMvPolynomialEqAlgebraMap]
          exact (intermediateFieldInProof_4 hM ρ₁).algebraMap_mem _
        · show α (π (C a)) = _
          rw [hHintA, hC]
      · refine Subfield.mem_map.mpr ⟨π (X c) / π (X (arithmeticAbelianHeights_5 hM)), ?_, ?_⟩
        · show β (π (X c) / π (X (arithmeticAbelianHeights_5 hM))) ∈ intermediateFieldInProof_4 hM ρ₁
          rw [map_div₀, hHintA_2, hHintA_2, hMvPolynomialIdentity_11, hMvPolynomialIdentity_11]
          exact IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩
        · show α (π (X c) / π (X (arithmeticAbelianHeights_5 hM))) = _
          rw [map_div₀, hHintA, hHintA]
          rfl
    obtain ⟨y, hy, hxy⟩ := Subfield.mem_map.mp (hle hx)
    exact ⟨y, hy, hxy⟩
  have hHoIdentity_2 : ∀ x : intermediateFieldInProof_4 hM ρ, (x : F) ∈ α.range := fun x => by
    obtain ⟨y, -, hy⟩ := derivationInProof_134 x x.2
    exact ⟨y, hy⟩
  let e := AlgEquiv.ofInjectiveField α
  have he : ∀ y (h : α y ∈ α.range), e.symm ⟨α y, h⟩ = y := fun y h => by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  let ι : intermediateFieldInProof_4 hM ρ →+* α.range :=
    ((intermediateFieldInProof_4 hM ρ).val.toRingHom).codRestrict α.range hHoIdentity_2
  let φ' : intermediateFieldInProof_4 hM ρ →+* F₁ := β.comp (e.symm.toAlgHom.toRingHom.comp ι)
  have hIntermediateField : ∀ (y : naturalInProof_48) (x : intermediateFieldInProof_4 hM ρ), (x : F) = α y → φ' x = β y := by
    intro y x hxy
    have hι : ι x = ⟨α y, AlgHom.mem_range_self α y⟩ := Subtype.ext hxy
    show β (e.symm (ι x)) = β y
    rw [hι]
    exact congrArg β (he y _)
  have hAdjoinEqBy : ∀ x, φ' x ∈ intermediateFieldInProof_4 hM ρ₁ := fun x => by
    obtain ⟨y, hy, hxy⟩ := derivationInProof_134 x x.2
    rw [hIntermediateField y x hxy.symm]
    exact hy
  let φ : intermediateFieldInProof_4 hM ρ →+* intermediateFieldInProof_4 hM ρ₁ := φ'.codRestrict _ hAdjoinEqBy
  have hSubalgebraOpensEqMvPolynomial : ∀ (y : naturalInProof_48) (x : intermediateFieldInProof_4 hM ρ), (x : F) = α y → (φ x : F₁) = β y :=
    hIntermediateField
  have startInProof : φ.comp (algebraMap L (intermediateFieldInProof_4 hM ρ)) =
      (algebraMap L₁ (intermediateFieldInProof_4 hM ρ₁)).comp (algebraMap L L₁) := by
    ext a
    simp only [RingHom.comp_apply]
    rw [hSubalgebraOpensEqMvPolynomial (π (C a)) _ (by rw [hHintA, hC]; rfl), hHintA_2, hMvPolynomialEqAlgebraMap]
    rfl
  refine ⟨F₁, inferInstance, inferInstance, ρ₁, φ, hSizeLePow, hByIdentity_21, startInProof, ?_, ?_⟩
  · have hb : (algebraMap L (intermediateFieldInProof_4 hM ρ)).toAlgebra =
        (inferInstance : Algebra L (intermediateFieldInProof_4 hM ρ)) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    refine toAlgebraIsAlgebraic_2 _ _ φ startInProof fun k hk => halg k ?_
    rw [hb] at hk
    exact hk
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    have hle : (intermediateFieldInProof_4 hM ρ₁).toSubfield ≤
        (Subfield.closure (Set.range (algebraMap L₁ (intermediateFieldInProof_4 hM ρ₁)) ∪
          Set.range φ)).map (intermediateFieldInProof_4 hM ρ₁).val.toRingHom := by
      have hadj : (intermediateFieldInProof_4 hM ρ₁).toSubfield = Subfield.closure
          (Set.range (algebraMap L₁ F₁) ∪ Set.range fun c =>
            ρ₁ (X c) / ρ₁ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩))) :=
        IntermediateField.adjoin_toSubfield _ _
      rw [hadj]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · exact Subfield.mem_map.mpr
          ⟨algebraMap L₁ _ a, Subfield.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
      · refine Subfield.mem_map.mpr
          ⟨φ (expInProof_10 hM ρ c), Subfield.subset_closure (Or.inr ⟨_, rfl⟩), ?_⟩
        show (φ (expInProof_10 hM ρ c) : F₁) = _
        rw [hSubalgebraOpensEqMvPolynomial (π (X c) / π (X (arithmeticAbelianHeights_5 hM))) _
          (by rw [map_div₀, hHintA, hHintA]; rfl), map_div₀, hHintA_2, hHintA_2, hMvPolynomialIdentity_11, hMvPolynomialIdentity_11]
        rfl
    obtain ⟨y, hy, hyx⟩ := Subfield.mem_map.mp (hle hx)
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact this ▸ hy

end Arithmetic.AbelianHeights
