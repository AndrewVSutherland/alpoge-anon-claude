module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Derivation2
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.RestrictScalarsSpecialises
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.AevalNeZero

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace CorollariesLogCotangentCondition_12

theorem aevalMemAdjoin {E L σ : Type} [Field E] [Field L] [Algebra E L] (O : ValuationSubring L)
    (hE : ∀ c, algebraMap E L c ∈ O) (y : σ → L) (hy : ∀ v, y v ∈ O) (P : MvPolynomial σ E) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hE a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy v)

theorem aevalIdentity_872 {E A : Type} [CommRing E] [CommRing A] [Algebra E A] {m n : ℕ} (c : Fin m → E)
    (y : Fin n → A) (F : MvPolynomial (Fin m ⊕ Fin n) E) :
    aeval y (aeval (Sum.elim (fun s => C (c s)) X) F) = aeval (Sum.elim (fun s => algebraMap E A (c s)) y) F := by
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext v
  cases v <;> simp

theorem valueNeZero_634 {E K₂ L : Type} [Field E] [Field K₂] [Field L] [Algebra E K₂] [Algebra E L]
    {S : Subalgebra E K₂} (ψ : S →ₐ[E] L) (s : S) (hs : (s : K₂)⁻¹ ∈ S) (h0 : (s : K₂) ≠ 0) : ψ s ≠ 0 := by
  intro h
  have h1 : s * ⟨_, hs⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  have h2 := congrArg ψ h1
  rw [map_mul, h, zero_mul, map_one] at h2
  exact zero_ne_one h2

theorem coefIdentity_2 {R' : Type} [CommRing R'] {n p m' : ℕ} (l : Fin n) (finiteIndexInProof_50 : Fin p → R')
    (coef : Fin p → Fin n → R') (σ : Fin m' → Fin n) (finiteIndexInProof_76 : Fin m' → R') (SizedSubringUnivDescPochhammerClass : Fin n → R') :
    ∑ l', ((if l' = l then 1 else 0) - ∑ j, finiteIndexInProof_50 j * coef j l' - ∑ s, if σ s = l' then finiteIndexInProof_76 s else 0) * SizedSubringUnivDescPochhammerClass l' =
      SizedSubringUnivDescPochhammerClass l - ∑ j, finiteIndexInProof_50 j * ∑ l', coef j l' * SizedSubringUnivDescPochhammerClass l' - ∑ s, finiteIndexInProof_76 s * SizedSubringUnivDescPochhammerClass (σ s) := by
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (f := fun l' j => finiteIndexInProof_50 j * (coef j l' * SizedSubringUnivDescPochhammerClass l'))]
  congr 1
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

theorem coefIdentity {E K₂ L : Type} [Field E] [Field K₂] [Field L] [Algebra E K₂] [Algebra E L]
    {n p m' : ℕ} (S : Subalgebra E K₂) (ψ : S →ₐ[E] L) (w : Fin n → K₂) (hw : ∀ l, w l ∈ S)
    (derivationInProof_135 : ∀ a : Fin n → S, (∀ D₀ : Derivation E K₂ K₂, ∑ l, (a l : K₂) * D₀ (w l) = 0) →
      ∀ D : Derivation E L L, ∑ l, ψ (a l) * D (ψ ⟨w l, hw l⟩) = 0)
    (l : Fin n) (finiteIndexInProof_50 : Fin p → S) (coef : Fin p → Fin n → S) (σ : Fin m' → Fin n) (finiteIndexInProof_76 : Fin m' → S)
    (hK : ∀ D₀ : Derivation E K₂ K₂, D₀ (w l) =
      ∑ j, (finiteIndexInProof_50 j : K₂) * ∑ l', (coef j l' : K₂) * D₀ (w l') + ∑ s, (finiteIndexInProof_76 s : K₂) * D₀ (w (σ s)))
    (D : Derivation E L L) :
    D (ψ ⟨w l, hw l⟩) = ∑ j, ψ (finiteIndexInProof_50 j) * ∑ l', ψ (coef j l') * D (ψ ⟨w l', hw l'⟩) +
      ∑ s, ψ (finiteIndexInProof_76 s) * D (ψ ⟨w (σ s), hw (σ s)⟩) := by
  classical
  let a' : Fin n → S := fun l' =>
    (if l' = l then 1 else 0) - ∑ j, finiteIndexInProof_50 j * coef j l' - ∑ s, if σ s = l' then finiteIndexInProof_76 s else 0
  have h := derivationInProof_135 a' (fun D₀ => ?_) D
  · have e := coefIdentity_2 l (fun j => ψ (finiteIndexInProof_50 j)) (fun j l' => ψ (coef j l')) σ (fun s => ψ (finiteIndexInProof_76 s))
      (fun l' => D (ψ ⟨w l', hw l'⟩))
    beta_reduce at e
    simp only [a', map_sub, map_sum, map_mul, apply_ite ψ, map_one, map_zero] at h
    linear_combination h - e
  · have e := coefIdentity_2 l (fun j => (finiteIndexInProof_50 j : K₂)) (fun j l' => (coef j l' : K₂)) σ (fun s => (finiteIndexInProof_76 s : K₂))
      (fun l' => D₀ (w l'))
    beta_reduce at e
    have hc : ∀ l', (a' l' : K₂) = (if l' = l then 1 else 0) - ∑ j, (finiteIndexInProof_50 j : K₂) * coef j l' -
        ∑ s, if σ s = l' then (finiteIndexInProof_76 s : K₂) else 0 := by
      intro l'
      simp [a', apply_ite Subtype.val]
    simp only [hc]
    linear_combination e + hK D₀

end CorollariesLogCotangentCondition_12

theorem lamHaveI_2 : CorollariesLogCotangentCondition_12 := by
  intro sumElimInProof_5 k _ _ r ι ρ hρ ω G hspImpl E K K₀ _ _ _ _ _ _ _ _ _ _ _ m p e lam hLamEqZero o β hβ h1 h2 finiteIndexInProof_14 ζ hζ _
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨K₂, _, _, _, _, i, β₂, z', o', j₀, m', σ, A, B, hOneBound_49, hHoIdentity, hB, hℓ, hPowEqMatrix, hinj, hidImpl⟩ :=
    CorollariesLogCotangentCondition_12.ncardEqAlgebraMap hρ G hspImpl e lam hLamEqZero hβ h1 h2 hζ
  set ζ₂ : Fin (r + 1) → K₂ := fun l => i (ζ l)
  have hζ₂ : ω.AevalCondition finiteIndexInProof_14 ζ₂ := CorollariesLogCotangentCondition_12.mapOneMapZeroGt (i.restrictScalars k) hζ
  set t : Fin m' → K₂ := fun s => z' (σ s)
  set ℓ := aeval (Sum.elim ζ₂ β₂) (G.law j₀ o')
  obtain ⟨hb, -, hCoef_4⟩ := CorollariesLogCotangentCondition_12.derivationEqZero_4 (E := E) β₂
  obtain ⟨hz, -, hCoef_5⟩ := CorollariesLogCotangentCondition_12.derivationEqZero_4 (E := E) z'
  let rangeEqTop : Set K₂ := Set.range ζ₂ ∪ Set.range β₂ ∪ Set.range z' ∪
    Set.range (fun x : Fin (r + 1) × Fin p => A x.1 x.2) ∪ Set.range (fun x : Fin (r + 1) × Fin m' => B x.1 x.2) ∪
    Set.range (fun l => (aeval β₂ (hb l))⁻¹) ∪ Set.range (fun l => (aeval z' (hz l))⁻¹) ∪ {ℓ⁻¹}
  let S : Subalgebra E K₂ := Algebra.adjoin E rangeEqTop
  have hgSImpl : ∀ x ∈ rangeEqTop, x ∈ S := fun x hx => Algebra.subset_adjoin hx
  have hCoef : ∀ l, ζ₂ l ∈ S := fun l => hgSImpl _ (by simp [rangeEqTop])
  have hWittVectorIdentity : ∀ l, β₂ l ∈ S := fun l => hgSImpl _ (by simp [rangeEqTop])
  have hCoeffMemS : ∀ l, z' l ∈ S := fun l => hgSImpl _ (by simp [rangeEqTop])
  have hASImpl : ∀ l j, A l j ∈ S := fun l j => hgSImpl _ (by simp [rangeEqTop])
  have hBS : ∀ l s, B l s ∈ S := fun l s => hgSImpl _ (by simp [rangeEqTop])
  have hbSImpl : ∀ l, (aeval β₂ (hb l))⁻¹ ∈ S := fun l => hgSImpl _ (by simp [rangeEqTop])
  have hAevalIdentity_211 : ∀ l, (aeval z' (hz l))⁻¹ ∈ S := fun l => hgSImpl _ (by simp [rangeEqTop])
  have hMulLeMulIdentity_2 : ℓ⁻¹ ∈ S := hgSImpl _ (by simp [rangeEqTop])
  have hfin : rangeEqTop.Finite :=
    (((((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_singleton _)
  haveI : Algebra.FiniteType E S := (Subalgebra.fg_iff_finiteType S).1 ⟨hfin.toFinset, by simp [S]⟩
  let R : Subalgebra E K₂ := (aeval (Sum.elim t ζ₂) : MvPolynomial (Fin m' ⊕ Fin (r + 1)) E →ₐ[E] K₂).range
  have hRS : R ≤ S := by
    rintro _ ⟨F, rfl⟩
    show aeval (Sum.elim t ζ₂) F ∈ S
    induction F using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact S.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul, aeval_X]
      refine S.mul_mem hp ?_
      rcases v with s | l
      · exact hCoeffMemS (σ s)
      · exact hCoef l
  letI : Algebra R S := (Subalgebra.inclusion hRS).toRingHom.toAlgebra
  haveI : IsScalarTower E R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType E R S
  obtain ⟨f, rEqZero, hf⟩ := sumElimInProof_5 R S (Subalgebra.inclusion_injective hRS)
  obtain ⟨F, hF⟩ := f.2
  have hF0 : aeval (Sum.elim t fun l => i (ζ l)) F ≠ 0 := fun h => rEqZero (Subtype.ext (hF.symm.trans h))
  obtain ⟨c, hc⟩ := CorollariesLogCotangentCondition_12.aevalNeZero_8 i t ζ F hF0
  refine ⟨aeval (Sum.elim (fun s => C (c s)) X) F, by rwa [CorollariesLogCotangentCondition_12.aevalIdentity_872], ?_⟩
  intro L _ _ _ _ _ x hx evalDerivative_2
  rw [CorollariesLogCotangentCondition_12.aevalIdentity_872] at evalDerivative_2 ⊢
  obtain ⟨φ, hφ⟩ := CharZeroMvPolynomialCondition.aevalXIdentity (E := E) (Sum.elim t ζ₂)
    (Sum.elim (fun s => algebraMap E L (c s)) x)
    fun G' hG' => CorollariesLogCotangentCondition_12.aevalEqZero_54 i t hinj ζ x hx c G' hG'
  have mvPolynomialInProof_1026 : ∀ G' : MvPolynomial (Fin m' ⊕ Fin (r + 1)) E,
      φ ((aeval (Sum.elim t ζ₂)).rangeRestrict G') = aeval (Sum.elim (fun s => algebraMap E L (c s)) x) G' := by
    intro G'
    rw [← AlgHom.comp_apply]
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun v => ?_) G'
    rw [AlgHom.comp_apply, aeval_X, ← hφ v]
    congr 1
    exact Subtype.ext (by simp)
  have hFMemIntermediateField : f = (aeval (Sum.elim t ζ₂)).rangeRestrict F := Subtype.ext hF.symm
  have hValueNeZero_30 : φ f = aeval (Sum.elim (fun s => algebraMap E L (c s)) x) F := by rw [hFMemIntermediateField, mvPolynomialInProof_1026]
  obtain ⟨ψ, hψ, zeroLocusInProof_2⟩ := hf L φ.toRingHom (by show φ f ≠ 0; rw [hValueNeZero_30]; exact evalDerivative_2)
  have hSubalgebraEqRingHom : ∀ y : R, ψ (Subalgebra.inclusion hRS y) = φ y := fun y => RingHom.congr_fun hψ y
  let hEqInProof_60 : S →ₐ[E] L :=
    { ψ with commutes' := fun a => (congrArg ψ (Subtype.ext rfl)).trans ((hSubalgebraEqRingHom (algebraMap E R a)).trans (φ.commutes a)) }
  let elimOfApply : Fin (r + 1) → S := fun l => ⟨ζ₂ l, hCoef l⟩
  let finiteIndexInProof_52 : Fin (r + 1) → S := fun l => ⟨β₂ l, hWittVectorIdentity l⟩
  let mulKroneckerMul : Fin (r + 1) → S := fun l => ⟨z' l, hCoeffMemS l⟩
  have hCoef_2 : ∀ l, hEqInProof_60 (elimOfApply l) = x l := by
    intro l
    have h := (hSubalgebraEqRingHom ((aeval (Sum.elim t ζ₂)).rangeRestrict (X (Sum.inr l)))).trans (mvPolynomialInProof_1026 _)
    rw [aeval_X, Sum.elim_inr] at h
    exact (congrArg ψ (Subtype.ext (by
      show ζ₂ l = aeval (Sum.elim t ζ₂) (X (Sum.inr l))
      rw [aeval_X]; rfl))).trans h
  have hAddEqSubmodule : ∀ s, hEqInProof_60 (mulKroneckerMul (σ s)) = algebraMap E L (c s) := by
    intro s
    have h := (hSubalgebraEqRingHom ((aeval (Sum.elim t ζ₂)).rangeRestrict (X (Sum.inl s)))).trans (mvPolynomialInProof_1026 _)
    rw [aeval_X, Sum.elim_inl] at h
    exact (congrArg ψ (Subtype.ext (by
      show z' (σ s) = aeval (Sum.elim t ζ₂) (X (Sum.inl s))
      rw [aeval_X]; rfl))).trans h
  have tr : ∀ {σ' : Type} (u : σ' → S) (P : MvPolynomial σ' k),
      hEqInProof_60 (aeval u (map (algebraMap k E) P)) = aeval (fun v => hEqInProof_60 (u v)) P := fun u P => by
    rw [← aeval_map_algebraMap E (fun v => hEqInProof_60 (u v)) P, CharZeroMvPolynomialCondition.aevalIdentity_21]
  have vIdentity_3 : ∀ {σ' : Type} (u : σ' → S) (P : MvPolynomial σ' k),
      ((aeval u (map (algebraMap k E) P) : S) : K₂) = aeval (fun v => (u v : K₂)) P := fun u P => by
    rw [← aeval_map_algebraMap E (fun v => (u v : K₂)) P]
    exact (CharZeroMvPolynomialCondition.aevalIdentity_21 S.val u _).symm
  have hchart : ∀ {finiteIndexInProof_20 : Fin (r + 1)} (u : Fin (r + 1) → S), ω.AevalCondition finiteIndexInProof_20 (fun l => (u l : K₂)) →
      ω.AevalCondition finiteIndexInProof_20 (fun l => hEqInProof_60 (u l)) := by
    intro finiteIndexInProof_20 u hu
    refine ⟨hu.1, ?_, fun j => ?_⟩
    · show hEqInProof_60 (u finiteIndexInProof_20) = 1
      rw [show u finiteIndexInProof_20 = 1 from Subtype.ext hu.2.1, map_one]
    · rw [← tr, show aeval u (map (algebraMap k E) (ρ j)) = 0 from
        Subtype.ext ((vIdentity_3 u (ρ j)).trans (hu.2.2 j)), map_zero]
  have hxc : ω.AevalCondition finiteIndexInProof_14 x := by
    have h := hchart elimOfApply hζ₂
    rwa [show (fun l => hEqInProof_60 (elimOfApply l)) = x from funext hCoef_2] at h
  have hbc : ω.AevalCondition o (fun l => hEqInProof_60 (finiteIndexInProof_52 l)) := hchart finiteIndexInProof_52 hOneBound_49
  have hPowerSeriesIdentity_3 : ω.AevalCondition o' (fun l => hEqInProof_60 (mulKroneckerMul l)) := hchart mulKroneckerMul hHoIdentity
  have hint : ∀ {finiteIndexInProof_20 : Fin (r + 1)} {v : Fin (r + 1) → L}, ω.AevalCondition finiteIndexInProof_20 v → Interior ω.Λ v :=
    fun h => ⟨_, h.1, by rw [h.2.1]; exact one_ne_zero⟩
  obtain ⟨pxImpl, hpx⟩ := LogForms.Point.existsPoint (ω := ω) hρ hxc.2.2 (hint hxc)
  obtain ⟨pb, hpb⟩ := LogForms.Point.existsPoint (ω := ω) hρ hbc.2.2 (hint hbc)
  let uS : Fin (r + 1) ⊕ Fin (r + 1) → S := Sum.elim elimOfApply finiteIndexInProof_52
  have hPMemS : (fun v => (uS v : K₂)) = Sum.elim ζ₂ β₂ := funext fun v => by cases v <;> rfl
  have hIntegrableIdentity : (fun v => hEqInProof_60 (uS v)) = Sum.elim x fun l => hEqInProof_60 (finiteIndexInProof_52 l) :=
    funext fun v => by cases v <;> simp [uS, hCoef_2]
  let aevalAlgebraMap_6 : Fin (r + 1) → S := fun l => aeval uS (map (algebraMap k E) (G.law j₀ l))
  have hAevalIdentity_93 : ∀ l, (aevalAlgebraMap_6 l : K₂) = aeval (Sum.elim ζ₂ β₂) (G.law j₀ l) := fun l => by
    rw [vIdentity_3, hPMemS]
  have hAevalIdentity_165 : ∀ l, hEqInProof_60 (aevalAlgebraMap_6 l) = aeval (Sum.elim x fun l => hEqInProof_60 (finiteIndexInProof_52 l)) (G.law j₀ l) := fun l => by
    rw [tr, hIntegrableIdentity]
  have hLe_97 : hEqInProof_60 (aevalAlgebraMap_6 o') ≠ 0 :=
    CorollariesLogCotangentCondition_12.valueNeZero_634 hEqInProof_60 (aevalAlgebraMap_6 o') (by rw [hAevalIdentity_93]; exact hMulLeMulIdentity_2) (by rw [hAevalIdentity_93]; exact hℓ)
  have hMulIdentity_524 : ∀ l, hEqInProof_60 (mulKroneckerMul l) * hEqInProof_60 (aevalAlgebraMap_6 o') = hEqInProof_60 (aevalAlgebraMap_6 l) := fun l => by
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hAevalIdentity_93, hAevalIdentity_93]
    exact hPowEqMatrix l
  have hsub := G.sound L pxImpl pb x _ hpx hpb j₀ o' (by rw [← hAevalIdentity_165]; exact hLe_97)
  have hη : ((G.group L).sub pxImpl pb).SrcCompatAevalIffTgtData fun l => hEqInProof_60 (mulKroneckerMul l) := by
    have h := hsub.smul (inv_ne_zero hLe_97)
    convert h using 1
    funext l
    show hEqInProof_60 (mulKroneckerMul l) = (hEqInProof_60 (aevalAlgebraMap_6 o'))⁻¹ * aeval (Sum.elim x fun l => hEqInProof_60 (finiteIndexInProof_52 l)) (G.law j₀ l)
    rw [← hAevalIdentity_165, ← hMulIdentity_524 l, mul_comm (hEqInProof_60 (mulKroneckerMul l)), ← mul_assoc, inv_mul_cancel₀ hLe_97, one_mul]
  have hValueIdentity_5 : ∀ (D : Derivation E L L) a, ω.value a o' (fun l => hEqInProof_60 (mulKroneckerMul l)) D =
      ω.value a finiteIndexInProof_14 x D - ω.value a o (fun l => hEqInProof_60 (finiteIndexInProof_52 l)) D :=
    fun D a => G.invariant L pxImpl pb x _ _ finiteIndexInProof_14 o o' hpx hpb hη hxc hbc hPowerSeriesIdentity_3 a (D.restrictScalars k)
  have hbL : ∀ (D : Derivation E L L) j, ∑ a, lam j a • ω.value a o (fun l => hEqInProof_60 (finiteIndexInProof_52 l)) D = 0 := by
    intro D j
    have hs := hCoef_4 S hWittVectorIdentity hbSImpl
      (fun l => ∑ a, lam j a • aeval finiteIndexInProof_52 (map (algebraMap k E) (ω.c a o l))) (fun D₀ => ?_) L hEqInProof_60 D
    · rw [CorollariesLogCotangentCondition_12.lamIdentity_49]
      simp only [map_sum, map_smul, tr] at hs
      exact hs
    · have h := hB D₀ j
      rw [CorollariesLogCotangentCondition_12.lamIdentity_49] at h
      simpa [vIdentity_3, finiteIndexInProof_52] using h
  have derivationAlgebraicClosure : ∀ (D : Derivation E L L) l, D (hEqInProof_60 (mulKroneckerMul l)) = ∑ j, hEqInProof_60 ⟨A l j, hASImpl l j⟩ *
      ∑ a, lam j a • ω.value a o' (fun l => hEqInProof_60 (mulKroneckerMul l)) D + ∑ s, hEqInProof_60 ⟨B l s, hBS l s⟩ * D (hEqInProof_60 (mulKroneckerMul (σ s))) := by
    intro D l
    let finiteIndexInProof_75 : Fin p → Fin (r + 1) → S := fun j l' =>
      ∑ a, lam j a • aeval mulKroneckerMul (map (algebraMap k E) (ω.c a o' l'))
    have h := CorollariesLogCotangentCondition_12.coefIdentity S hEqInProof_60 z' hCoeffMemS (fun a' ha' D => hCoef_5 S hCoeffMemS hAevalIdentity_211 a' ha' L hEqInProof_60 D) l
      (fun j => ⟨A l j, hASImpl l j⟩) finiteIndexInProof_75 σ (fun s => ⟨B l s, hBS l s⟩) (fun D₀ => ?_) D
    · simp only [finiteIndexInProof_75, map_sum, map_smul, tr] at h
      simp only [CorollariesLogCotangentCondition_12.lamIdentity_49]
      exact h
    · rw [hidImpl D₀ l]
      simp only [finiteIndexInProof_75, CorollariesLogCotangentCondition_12.lamIdentity_49, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, vIdentity_3]
      rfl
  refine ⟨o', fun l => hEqInProof_60 (mulKroneckerMul l), hPowerSeriesIdentity_3, fun O hE hxO hPolynomialIdentity_4 l => ?_, fun D => ⟨fun j => ?_, fun hD l => ?_⟩⟩
  · refine zeroLocusInProof_2 O (fun y => ?_) ?_ (mulKroneckerMul l)
    · obtain ⟨G', hG'⟩ := y.2
      have hy : y = (aeval (Sum.elim t ζ₂)).rangeRestrict G' := Subtype.ext hG'.symm
      show φ y ∈ O
      rw [hy, mvPolynomialInProof_1026]
      exact CorollariesLogCotangentCondition_12.aevalMemAdjoin O hE _ (fun v => by rcases v with s | l'; exacts [hE (c s), hxO l']) G'
    · show (φ f)⁻¹ ∈ O
      rw [hValueNeZero_30]
      exact hPolynomialIdentity_4
  · simp only [hValueIdentity_5, smul_sub, Finset.sum_sub_distrib, hbL D j, sub_zero]
  · have hθ : ∀ j, ∑ a, lam j a • ω.value a o' (fun l => hEqInProof_60 (mulKroneckerMul l)) D = 0 := fun j => by
      simp only [hValueIdentity_5, smul_sub, Finset.sum_sub_distrib, hbL D j, sub_zero]
      exact hD j
    have ht0Impl : ∀ s, D (hEqInProof_60 (mulKroneckerMul (σ s))) = 0 := fun s => by rw [hAddEqSubmodule s]; exact D.map_algebraMap _
    show D (hEqInProof_60 (mulKroneckerMul l)) = 0
    rw [derivationAlgebraicClosure D l]
    simp [hθ, ht0Impl]

end Corollaries.LogCotangent
