module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Derivation
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.DerivationEqAlgebraMap

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial

theorem lamHaveI_3 : CorollariesLogCotangentCondition_6 := by
  intro CountGeneralPositionCondition IdealIdentitySubalgebraCondition SL DifferentiableOnBallCondition_2 k _ _ r ι ρ hρ ω G hspImpl hclImpl E C K _ _ _ _ _ _ _ _ _ _ _ _ _ o ξ hξ hK hC m p e lam he hlam hej
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E K, IsScalarTower.algebraMap_apply E C K,
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨n, hLam_31, hLam_24, hn, hAlgebraMapIdentity_54, hψ⟩ := CountGeneralPositionCondition k r ι ρ hρ ω G hclImpl E C K o ξ hξ hK hC p lam hlam
  obtain ⟨P, hP⟩ := LogForms.Point.existsPoint (ω := ω) hρ hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  obtain ⟨ψ, hAlgebraMapEqPolynomial⟩ := LogForms.Point.existsPoint (ω := ω) hρ hAlgebraMapIdentity_54.2.2
    ⟨hLam_31, hAlgebraMapIdentity_54.1, by rw [hAlgebraMapIdentity_54.2.1]; exact one_ne_zero⟩
  obtain ⟨isOpenInProof_35, β, hβ, indepInProof_46⟩ := LogForms.Point.existsPointSmul hρ
    ((n • @id (G.Point K) P - G.map hρ (IsScalarTower.toAlgHom k C K) (@id (G.Point C) ψ) : G.Point K) : ω.Point K)
  have hMvPolynomialEqIsomorphic : ∀ a (D : Derivation k K K), ω.value a isOpenInProof_35 β D =
      n • ω.value a o ξ D - ω.value a hLam_31 (fun l => algebraMap C K (hLam_24 l)) D := by
    intro a D
    rw [← G.evalIdentity_11 hρ a D indepInProof_46 hβ, map_sub, map_nsmul]
    dsimp only [id]
    rw [G.evalIdentity_11 hρ a D hP hξ]
    exact congrArg _ (G.evalIdentity_11 hρ a D (G.pointGtHIdentityGt hρ (IsScalarTower.toAlgHom k C K) hAlgebraMapEqPolynomial)
      (CharZeroMvPolynomialCondition_6.mapOneMapZeroGt (IsScalarTower.toAlgHom k C K) hAlgebraMapIdentity_54))
  have hLamIdentity_43 : ∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.value a isOpenInProof_35 β D = 0 := by
    intro D i
    have hB : ∀ a, ω.value a isOpenInProof_35 β D =
        n • ω.value a o ξ D - ω.value a hLam_31 (fun l => algebraMap C K (hLam_24 l)) D := fun a =>
      hMvPolynomialEqIsomorphic a (D.restrictScalars k)
    have hB' : ∑ a, lam i a • ω.value a isOpenInProof_35 β D = n • ∑ a, lam i a • ω.value a o ξ D -
        ∑ a, lam i a • ω.value a hLam_31 (fun l => algebraMap C K (hLam_24 l)) D := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [hB a, smul_sub, smul_comm (lam i a) n]
    rw [hB', sub_eq_zero]
    obtain ⟨maxInProof_6, ofApplyExtIffEq_2, hyCImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.existsIsTranscendenceBasis_2 (C := C) hK
    obtain ⟨Dc, Dt, v, hDt, hD⟩ := CorollariesLogCotangentCondition_6.derivationEqAlgebraMap_5 hyCImpl D
    have intermediateFieldAdjoin_53 : ∀ (z : Fin (r + 1) → K) o', ∑ a, lam i a • ω.value a o' z D =
        ∑ j, D (algebraMap C K (ofApplyExtIffEq_2 j)) * ∑ a, lam i a • ω.value a o' z (Dt j) +
          ∑ a, lam i a • ω.value a o' z v := by
      intro z o'
      have hlinImpl : ∀ a, ω.value a o' z D =
          ∑ j, D (algebraMap C K (ofApplyExtIffEq_2 j)) * ω.value a o' z (Dt j) + ω.value a o' z v := by
        intro a
        simp only [LogForms.value]
        rw [Finset.sum_congr rfl fun l _ => congrArg (fun t => aeval z (ω.c a o' l) * t) (hD (z l))]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      simp only [hlinImpl, smul_add, Finset.sum_add_distrib, Finset.smul_sum, mul_smul_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    have incInProof_2 : ∑ a, lam i a • ω.value a hLam_31 (fun l => algebraMap C K (hLam_24 l)) v = 0 :=
      Finset.sum_eq_zero fun a _ => by
        simp only [LogForms.value, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, smul_zero]
    rw [intermediateFieldAdjoin_53, intermediateFieldAdjoin_53, incInProof_2, hlam v i, add_zero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← CorollariesLogCotangentCondition_6.algebraMapEqLam_2 ω lam hLam_31 hLam_24 (Dc j) (Dt j) (hDt j) i, hψ (Dt j) (Dc j) (hDt j) i,
      mul_smul_comm]
  have effectiveForm_25 : ∀ j, ∃ D : Derivation E K K, ∀ a, ω.value a isOpenInProof_35 β D = algebraMap E K (e j a) := by
    intro j
    obtain ⟨v, hvImpl⟩ := hej j
    refine ⟨((n : K)⁻¹ • v).restrictScalars E, fun a => ?_⟩
    have hB := hMvPolynomialEqIsomorphic a (((n : K)⁻¹ • v).restrictScalars k)
    have hscImpl : ∀ (z : Fin (r + 1) → K) o', ω.value a o' z (((n : K)⁻¹ • v).restrictScalars k) =
        (n : K)⁻¹ * ω.value a o' z v := by
      intro z o'
      simp only [LogForms.value, Derivation.coe_restrictScalars, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have finsuppSingle_54 : ω.value a hLam_31 (fun l => algebraMap C K (hLam_24 l)) v = 0 := by
      simp only [LogForms.value, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero]
    have hn0Impl : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine hB.trans ?_
    rw [hscImpl, hscImpl, finsuppSingle_54, hvImpl a, mul_zero, sub_zero, nsmul_eq_mul]
    field_simp
  obtain ⟨K₀, _, _, _, _, finiteIndexInProof_14, ζ, hζ, hSubfieldIdentity, hcov⟩ := DifferentiableOnBallCondition_2 k r ι ρ hρ ω G E K o ξ (P : G.Point K) hξ hP hK
  obtain ⟨q, hq, hslImpl⟩ := SL k r ι ρ hρ ω G hspImpl E K K₀ m p e lam he isOpenInProof_35 β hβ hLamIdentity_43 effectiveForm_25 finiteIndexInProof_14 ζ hζ hSubfieldIdentity
  obtain ⟨N, s, x, hx, hint⟩ := hcov q hq
  have hxc : ∀ j, ω.AevalCondition finiteIndexInProof_14 (x j) := fun j => by
    refine ⟨hζ.1, ?_, fun i => ?_⟩
    · have := (hx j).2.1 (X finiteIndexInProof_14 - 1) (by simp [hζ.2.1])
      simpa [sub_eq_zero] using this
    · have := (hx j).2.1 (map (algebraMap k E) (ρ i)) (by rw [aeval_map_algebraMap]; exact hζ.2.2 i)
      rwa [aeval_map_algebraMap] at this
  have hxj : ∀ j (D : Derivation k K K), (∀ c : E, D (algebraMap E K c) = 0) → ∀ a,
      ω.value a finiteIndexInProof_14 (x j) D = ω.value a o ξ D := by
    intro j D hDE a
    obtain ⟨hMap_291, spanUniv_3, hysImpl, hAevalIdentity_6⟩ := LogForms.Point.existsPointSmul hρ (s j : ω.Point E)
    rw [← G.evalIdentity_11 hρ a D (hx j).1 (hxc j)]
    erw [map_sub]
    rw [G.evalIdentity_11 hρ a D hP hξ,
      G.evalIdentity_11 hρ a D (G.pointGtHIdentityGt hρ (IsScalarTower.toAlgHom k E K) hAevalIdentity_6)
      (CharZeroMvPolynomialCondition_6.mapOneMapZeroGt (IsScalarTower.toAlgHom k E K) hysImpl)]
    have h0 : ω.value a hMap_291 (fun l => (IsScalarTower.toAlgHom k E K) (spanUniv_3 l)) D = 0 := by
      simp only [LogForms.value, IsScalarTower.coe_toAlgHom', hDE, mul_zero, Finset.sum_const_zero]
    rw [h0, sub_zero]
  have hj : ∀ j : Fin N, ∃ (nn : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < nn ∧ ω.AevalCondition o' y ∧
      (∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.value a o' y D') = nn • ∑ a, lam i a • ω.value a o ξ D) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, x j l ∈ O) → (aeval (x j) q)⁻¹ ∈ O →
        IntegralAtImpl ω.Λ O fun l => algebraMap C K (y l) := by
    intro j
    have logHeightLeFinrank : ∀ q' : MvPolynomial (Fin (r + 1)) E,
        aeval (fun l => algebraMap K (AlgebraicClosure K) (x j l)) q' =
          algebraMap K (AlgebraicClosure K) (aeval (x j) q') := fun q' =>
      CorollariesLogCotangentCondition_6.aevalIdentity_21 (IsScalarTower.toAlgHom E K (AlgebraicClosure K)) (x j) q'
    obtain ⟨finiteIndexInProof_20, η, hη, valuationSubringAlgebraicClosure, derivationAlgebraicClosure⟩ := hslImpl (AlgebraicClosure K) (fun l => algebraMap K _ (x j l))
      (fun q' h => by rw [logHeightLeFinrank, (hx j).2.1 q' h, map_zero])
      (by rw [logHeightLeFinrank]; exact (map_ne_zero _).2 (hx j).2.2)
    have hxv : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value a finiteIndexInProof_14 (x j) v = 0 := fun v i => by
      have := fun a => hxj j (v.restrictScalars k) (fun c => by
        rw [Derivation.coe_restrictScalars, IsScalarTower.algebraMap_apply E C K, Derivation.map_algebraMap]) a
      simp only [Derivation.coe_restrictScalars] at this
      rw [← hlam v i]
      exact Finset.sum_congr rfl fun a _ => by rw [this a]
    obtain ⟨nn, o', y, hnn, hy, hLam_52, hLam_47⟩ := CorollariesLogCotangentCondition_6.integralAtGtAlgebraMap hρ G hspImpl IdealIdentitySubalgebraCondition hC lam hxv
      (aeval (x j) q) hη (fun O h1 h2 h3 => valuationSubringAlgebraicClosure O h1 h2 (by rwa [logHeightLeFinrank])) derivationAlgebraicClosure
    refine ⟨nn, o', y, hnn, hy, fun D D' hDD' i => ?_, hLam_47⟩
    rw [hLam_52 D D' hDD' i]
    have := fun a => hxj j (D.restrictScalars k) (fun c => by
      rw [Derivation.coe_restrictScalars, Derivation.map_algebraMap]) a
    simp only [Derivation.coe_restrictScalars] at this
    simp only [this]
  choose nn o' y hnn hy hLam_52 hLam_47 using hj
  refine ⟨N, nn, o', y, fun j => ⟨hnn j, hy j, hLam_52 j⟩, fun O hE hValuationIdentity_10 => ?_⟩
  obtain ⟨j, hxO, hPolynomialIdentity_4⟩ := hint O hE hValuationIdentity_10
  exact ⟨j, hLam_47 j O hE hxO hPolynomialIdentity_4⟩

end Corollaries.LogCotangent
