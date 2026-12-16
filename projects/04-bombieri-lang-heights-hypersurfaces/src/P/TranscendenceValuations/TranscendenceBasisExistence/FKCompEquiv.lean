import P.TranscendenceValuations.TranscendenceBasisExistence.ValuationIffUniformBoundsCondition
import P.TranscendenceValuations.TranscendenceBasisExistence.SumEraseFieldRange
import P.TranscendenceValuations.TranscendenceBasisExistence.ExistsIsTranscendenceBasis
import P.TranscendenceValuations.TranscendenceBasisExistence.MvPowerSeriesPowersHom

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformBounds.CompEquivIsTranscendenceBasisTheory
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set Module
variable {k F K L M σ τ ι : Type} [Field k] [CharZero k] [Field F] [Field K] [Field L] [Field M] [Algebra k K] [Algebra k L] [Fintype σ] [DecidableEq σ] {z : σ → K} {φ : K →ₐ[k] L}
theorem aevalElim (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (submoduleZMod_8 : IntermediateFieldCharZeroCondition k K) (tendstoGtAtTop_2 : IsTranscendenceBasis k z) (θ : Derivation k L L) (h : ∀ b, θ (φ (z b)) = 0) (a : K) : θ (φ a) = 0 := by
  obtain ⟨D, f⟩ := finrankIdentity vEqZero submoduleZMod_8 tendstoGtAtTop_2
  have := f.totalDegreeEqAeval_2
  simp [differentialEqAevalAeval f.dual φ θ a, h]
variable [Algebra k F] [Algebra F L] [IsScalarTower k F L] [Fintype τ] [DecidableEq τ] {t : τ → F} {D₀ : τ → Derivation k F F} {D : σ → Derivation F L L}
  {m c l r : ℕ} {b : Fin l → F} {x : Fin r → L}
variable (φ z t m c b x) in
def TotalDegreeCondition : Prop := ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : F), ∃ e : ℕ, CharZeroCondition_3 k F L (Λ × Fin r) fun M _ _ _ _ j => ∀ DDImpl, subringInProof_4 (k := k) (Z t (φ ∘ z) j) DDImpl →
  TwoFamGenSymData DDImpl m (fun O => ht (algebraMap F M ∘ b) O ^ c * ht (fun p : (Λ × Fin r) × σ => j p.1 (φ (z p.2))) O ^ e) (g • colIdentity x j)
variable (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (pow : UniformBounds.NumberFieldSubfieldCondition) (valuationBound_15 : UniformBounds.ValuationSubringMvPolynomial_2) (f₀ : subringInProof_4 t D₀) (subringInProof_8 : subringInProof_4 (φ ∘ z) D) (aMemIntermediateField : NumberFieldHeightOneSpectrum F L)
  (submoduleZMod_8 : IntermediateFieldCharZeroCondition k K) (dotProductInProof : NumberFieldHeightOneSpectrum k K) (ringHomEqMatrix : LeadInlCarrier F φ) (tendstoGtAtTop_2 : IsTranscendenceBasis k z) (m0 : 0 < m) (sz : TotalDegreeCondition z φ t m c b x)
include vEqZero uniformBounds valuationIff uniformBounds_2 pow valuationBound_15 f₀ subringInProof_8 aMemIntermediateField submoduleZMod_8 dotProductInProof ringHomEqMatrix tendstoGtAtTop_2 m0 sz
theorem lNeCard [Algebra F M] [Algebra k M] [IsScalarTower k F M] {j : Unit × Fin r → L →ₐ[F] M} (P : PadicAlgClCondition j) [Fintype ι] {p : ι → F} {κ : ι → intermediateFieldInProof_13 φ j} (li : LinearIndependent k κ)
    (eq : ∑ a, p a • (intermediateFieldInProof_13 φ j).val (κ a) = colIdentity x j) (N : ℕ) : ∃ g ≠ (0 : F), ∀ a a' i i', i + i' = N → TwoFamGenSymData D₀ m (fun O => ht b O ^ c) (g * (p a ^ i * p a' ^ i')) := by
  have := zeroLocusGt k F
  obtain ⟨M', _, _, j', P'⟩ := pow.1 F L subringInProof_8.fg (Fin N × Fin r)
  letI : Algebra k M' := ((algebraMap F M').comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F M' := .of_algebraMap_eq' rfl
  obtain ⟨ptsImage, -, -, tb, -⟩ := pow.2 F L subringInProof_8.fg aMemIntermediateField M' _ j' P'
  obtain ⟨-, -, -, -, -, -, emb⟩ := pow.2 F L subringInProof_8.fg aMemIntermediateField M _ j P
  have t1 := tb _ _ subringInProof_8.tb
  obtain ⟨fK', hSubalgebraIdentity_22, hSubMemKerIff, hFKSubmoduleZMod⟩ := kkImpl pow submoduleZMod_8 dotProductInProof ringHomEqMatrix P' tendstoGtAtTop_2 t1.1
  obtain ⟨DDImpl, mvPolynomialLam⟩ := finrankIdentity vEqZero (IntermediateFieldCharZeroCondition.trans f₀.fg ptsImage) (isTranscendenceBasisElim f₀.tb t1)
  obtain ⟨g, g0Impl, e, H⟩ := sz (Fin N)
  refine ⟨g, g0Impl, fun a a' i i' hi valuationSubringRatFunc_4 comapInProof_12 => ?_⟩
  rcases valuationIff k F f₀.fg τ t D₀ f₀ valuationSubringRatFunc_4 comapInProof_12 with h | ⟨u, i₀, hd₀, hUniformBoundsResolveLeft⟩
  · exact (relativeInequalityAt_11 h m0 _).mono (one_le_pow₀ (oneBound_2 _ _))
  obtain ⟨O, cp, hd, un, polynomialMvPolynomial_3⟩ := valuationBound_15 k F M' _ _ fK' f₀.fg hSubalgebraIdentity_22 hSubMemKerIff τ _ valuationSubringRatFunc_4 u i₀ _ hd₀ hUniformBoundsResolveLeft hFKSubmoduleZMod
  obtain ⟨comapInProof, mem, -⟩ := uniformBounds k M' mvPolynomialLam.fg _ O _ _ hd
  have q := ((uniformBounds_2 k M' mvPolynomialLam.fg _ _ DDImpl mvPolynomialLam O comapInProof).2.1 (Sum.elim (algebraMap F M' ∘ u) fun p => j' p.1 ((φ ∘ z) p.2)) (.inl i₀) m _ _ hd un).1 (H M' j' P' DDImpl mvPolynomialLam O comapInProof)
  rw [evalEqAlgebraMap_5 f₀ mvPolynomialLam, valuationLeOne_11 (D := DDImpl ∘ .inr) (matrixIdentity_10 mvPolynomialLam), mul_one] at q
  have v : O.valuation (colIdentity x j') = valueGroupInProof O (algebraMap F M' ∘ p) ^ N := by
    rw [colIdentity, map_prod]
    refine (Finset.prod_congr rfl fun n _ => ?_).trans (Fin.prod_const _ _)
    obtain ⟨α, hα⟩ := emb M' _ j' ⟨fun p => (n, p.2), fun _ _ h => Prod.ext rfl (Prod.ext_iff.1 h).2⟩ P'
    have le : intermediateFieldInProof_13 φ j ≤ (intermediateFieldInProof_13 φ j').comap (α.restrictScalars k) := iSup_le fun s => by
      rintro _ ⟨y, rfl⟩
      exact show α (j s (φ y)) ∈ intermediateFieldInProof_13 φ j' from (hα s _).symm ▸ intermediateFieldMembership_5 φ j' _ y
    let ρ : intermediateFieldInProof_13 φ j →ₐ[k] intermediateFieldInProof_13 φ j' := ((α.restrictScalars k).comp (intermediateFieldInProof_13 φ j).val).codRestrict (intermediateFieldInProof_13 φ j').toSubalgebra fun y => le y.2
    rw [← polynomialMvPolynomial_3 ι p _ (li.map' ρ.toLinearMap (LinearMap.ker_eq_bot.2 ρ.toRingHom.injective))]
    have : α (colIdentity x j) = _ := colIdentityEqAlgebraMap (fun p : Unit × Fin r => j' (n, p.2)) α.toRingHom j (ψ := x) (x := x) fun s _ => hα s _
    rw [← eq, map_sum, colIdentity, Fintype.prod_unique] at this
    exact congrArg _ (this.symm.trans (Finset.sum_congr rfl fun a _ => map_smul α _ _))
  obtain ⟨β, -, b0Impl, eβ⟩ := valuationDistinct b valuationSubringRatFunc_4
  obtain ⟨AddSubgroupCondition, primeInProof⟩ := finrankIdentity vEqZero f₀.fg hd₀.1
  refine ⟨u, (uniformBounds k F f₀.fg τ valuationSubringRatFunc_4 u i₀ hd₀).2.1, ?_⟩
  beta_reduce
  rw [← eβ, ← map_pow, ← map_pow, ← map_mul]
  refine valuationBound_23 _ cp (mul_ne_zero (pow_ne_zero _ b0Impl) (pow_ne_zero _ (matrixMvPolynomial vEqZero f₀ primeInProof).1)) ?_
  rw [Algebra.smul_def, map_mul, v.trans ((congrArg _ hi.symm).trans (pow_add _ _ _))] at q
  simp only [map_mul, map_pow]
  exact ((mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' (valuationBound_24 O (algebraMap F M' ∘ p) a) _) (pow_le_pow_left' (valuationBound_24 O (algebraMap F M' ∘ p) a') _))).trans q).trans
    (mul_le_mul' ((mul_le_of_le_one_right' (pow_le_one' (heightLogHeight le_rfl fun s => (O.valuation_le_one_iff _).2 (mem (.inr s))) _)).trans (pow_le_pow_left' (valuationBound_48 _ cp eβ.ge) c)) le_rfl)
theorem flat (rel : UniformBounds.MvPolynomialCardCondition) (fin : UniformBounds.MvPolynomialEvalCondition_4) (den : UniformBounds.IsAlgClosedMvPolynomialCondition_2) (equivFinInProof : NumberFieldHeightOneSpectrum k F) (li : LinearIndependent F x) {idealInProof_7 : τ ⊕ σ → Derivation k L L}
    (fL : subringInProof_4 (Sum.elim (algebraMap F L ∘ t) (φ ∘ z)) idealInProof_7) (i : τ) (a : Fin r) : idealInProof_7 (.inl i) (x a) ∈ span F (range x) := by
  have := zeroLocusGt k F
  obtain ⟨M, _, _, j, P⟩ := pow.1 F L subringInProof_8.fg (Unit × Fin r)
  letI : Algebra k M := ((algebraMap F M).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F M := .of_algebraMap_eq' rfl
  obtain ⟨ptsImage, -, -, tb, ind, -⟩ := pow.2 F L subringInProof_8.fg aMemIntermediateField M _ j P
  have t1 := tb _ _ subringInProof_8.tb
  obtain ⟨fK', hSubalgebraIdentity_22, hSubMemKerIff, hFKSubmoduleZMod⟩ := kkImpl pow submoduleZMod_8 dotProductInProof ringHomEqMatrix P tendstoGtAtTop_2 t1.1
  obtain ⟨E, submoduleZMod⟩ := finrankIdentity vEqZero ptsImage t1
  obtain ⟨DDImpl, mvPolynomialLam⟩ := finrankIdentity vEqZero (IntermediateFieldCharZeroCondition.trans f₀.fg ptsImage) (isTranscendenceBasisElim f₀.tb t1)
  obtain ⟨g, g0Impl, e, H⟩ := sz Unit
  obtain ⟨ι, _, p, κ, prodEqZero, p0, eq⟩ := xEqAlgebraMap_2 _ ((smul_mem_iff _ g0Impl).1 (den k F M _ _ hSubalgebraIdentity_22 hSubMemKerIff _ _ (fun p : (Unit × Fin r) × σ => ⟨_, intermediateFieldMembership_5 φ j p.1 (z p.2)⟩) E
    (fun p : (Unit × Fin r) × σ => ⟨_, intermediateFieldMembership_5 φ j p.1 (z p.2)⟩) m e _ fK' submoduleZMod fun O comapInProof => ((pderivGt rel submoduleZMod mvPolynomialLam).2 O comapInProof _ _ _).1 ((H M j P DDImpl mvPolynomialLam O comapInProof.transitionMapImpl).mono
      (mul_le_of_le_one_left' (pow_le_one' (heightLogHeight le_rfl fun i => (O.valuation_le_one_iff _).2 (comapInProof.2 _)) c)))))
  obtain ⟨μ, hμ⟩ : ∃ μ, ∀ a, D₀ i (p a) = μ * p a := by
    rcases isEmpty_or_nonempty ι with h | ⟨⟨a'⟩⟩
    · exact ⟨0, h.elim⟩
    refine ⟨D₀ i (p a') / p a', fun a => ?_⟩
    obtain ⟨δ, d0, c', n, ν, hδ⟩ := fin k F f₀.fg τ t D₀ f₀ _ b
    obtain ⟨g', mInProof_2, h⟩ := lNeCard vEqZero uniformBounds valuationIff uniformBounds_2 pow valuationBound_15 f₀ subringInProof_8 aMemIntermediateField submoduleZMod_8 dotProductInProof ringHomEqMatrix tendstoGtAtTop_2 m0 sz P prodEqZero eq (finrank k (span k (insert 1 (range t)) ^ (c' * (m + c + 1)) * aevalIdentity_2 k ν :))
    have n0 := p0 a'
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 (equivFinInProof (p a / p a') (mvPolynomialLeFinrank (((fg_span ((finite_range t).insert 1)).pow _).mul (aevalIdentity_58 ν))
      (mul_ne_zero (pow_ne_zero (m + c + 1) d0) (mul_ne_zero mInProof_2 (pow_ne_zero (finrank k (span k (insert 1 (range t)) ^ (c' * (m + c + 1)) * aevalIdentity_2 k ν :)) n0))) fun s hs => by
        obtain ⟨s', e⟩ := Nat.exists_eq_add_of_le hs
        convert hδ m c _ (h a a' s s' e.symm) using 1
        rw [e, pow_add (p a'), div_pow]
        field_simp))
    rw [← (eq_div_iff n0).1 hq, ← Algebra.smul_def, Derivation.map_smul, mul_smul_comm, div_mul_cancel₀ _ n0]
  have d1 : ∀ s y, DDImpl (.inl i) (j s (φ (z y))) = 0 := fun s y => (mvPolynomialLam.dual (.inl i) (.inr (s, y))).trans (by simp)
  refine adjoinLeSubmodule (j := fun a => j ((), a)) (θ := DDImpl (.inl i)) (μ := μ) (fun f => (coeffEqZero_7 ind fun s => f s.2).imp fun Φ h y => by
    simpa [Fintype.prod_prod_type] using h fun s => y s.2) (fun s y => ?_) li ?_ a
  · have := fL.totalDegreeEqAeval_2
    have d2 : ∀ y, DDImpl (.inl i) (algebraMap F M (t y)) = if i = y then 1 else 0 := fun y => (mvPolynomialLam.dual (.inl i) (.inl y)).trans (by simp)
    exact (differentialEqAevalAeval fL.dual ((j ((), s)).restrictScalars k) (DDImpl (.inl i)) y).trans (by simp [d1, d2])
  · rw [colIdentity, Fintype.prod_unique] at eq
    refine (congrArg (DDImpl (.inl i)) eq.symm).trans (Eq.trans ?_ (congrArg (μ • ·) eq))
    beta_reduce
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, aevalElim (φ := (intermediateFieldInProof_13 φ j).val) vEqZero fK' hFKSubmoduleZMod (DDImpl (.inl i)) (fun s => d1 s.1 s.2), (f₀.algebraMapIdentity mvPolynomialLam _).1, hμ, smul_zero, zero_add, smul_eq_mul, mul_comm]
end UniformBounds.CompEquivIsTranscendenceBasisTheory

open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set UniformBounds in
theorem UniformBounds.CompEquivIsTranscendenceBasisTheory.uniformBounds_75 (uniformBounds : UniformBounds.UpdateSubringCondition) : UniformBounds.SubmoduleIsAlgClosedCondition := by
  intro vEqZero valuationIff uniformBounds_2 rel evalEqSum pow fin den valuationBound_15 wp k F L _ _ _ _ _ _ _ _ K _ _ φ _ fkImpl submoduleZMod_2 equivFinInProof submoduleZMod_8 dotProductInProof ringHomEqMatrix W gt
  classical
  have := zeroLocusGt k F
  have := zeroLocusGt k K
  obtain ⟨aMemIntermediateField, -⟩ := evalEqSum.1 k F L K φ submoduleZMod_8 dotProductInProof ringHomEqMatrix
  obtain ⟨τ, _, t, tt⟩ := StopLinTheory.existsIsTranscendenceBasis submoduleZMod_2
  obtain ⟨κ, _, y, ty⟩ := StopLinTheory.existsIsTranscendenceBasis gt.1
  obtain ⟨σ, _, z, tendstoGtAtTop_2⟩ := StopLinTheory.existsIsTranscendenceBasis submoduleZMod_8
  have t' := (StopLinTheory.evalBoundInProof_3 φ tendstoGtAtTop_2 ringHomEqMatrix.1 ringHomEqMatrix.2).isTranscendenceBasis_iff_isAlgebraic.2 (StopLinTheory.vanishingIdealIff φ tendstoGtAtTop_2 ringHomEqMatrix.1)
  have := StopLinTheory.vanishingIdealIff (F := W) (AlgHom.id F L) t' (top_unique fun a _ => subset_adjoin _ _ ⟨a, rfl⟩)
  obtain ⟨s, hs, existsSubalgebraIsAlgebraic⟩ := exists_isTranscendenceBasis_subset (R := W) (range (AlgHom.id F L ∘ φ ∘ z))
  have := ((finite_range _).subset hs).fintype
  have := Fintype.ofFinite τ
  have := Fintype.ofFinite κ
  obtain ⟨ε⟩ := Cardinal.eq.1 ((isTranscendenceBasisElim ty existsSubalgebraIsAlgebraic).cardinalMk_eq_trdeg.trans t'.cardinalMk_eq_trdeg.symm)
  have fL : IntermediateFieldCharZeroCondition F L := by
    obtain ⟨T, e⟩ := submoduleZMod_8
    have e' : adjoin F (φ '' T) = ⊤ := top_unique (ringHomEqMatrix.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => InjectiveOfLinearIndependentIsTheory.tensorProductMemAdjoin φ T a (e.ge trivial))))
    exact show (⊤ : IntermediateField F L).FG from e' ▸ fg_adjoin_of_finite (F := F) (T.finite_toSet.image φ)
  have subalgebraEqTop : NumberFieldHeightOneSpectrum F W := fun a h => IntermediateField.mem_bot.2 ((IntermediateField.mem_bot.1 (aMemIntermediateField a h.algebraMap)).imp fun _ => Subtype.ext)
  obtain ⟨D₀, f₀⟩ := finrankIdentity vEqZero submoduleZMod_2 tt
  obtain ⟨algebraMapIdentity_8, xEqZero⟩ := finrankIdentity vEqZero gt.1 ty
  obtain ⟨D, subringInProof_8⟩ := finrankIdentity vEqZero fL (show IsTranscendenceBasis F (φ ∘ z ∘ ε) from t'.comp_equiv ε)
  obtain ⟨D', f'⟩ := finrankIdentity vEqZero fL (isTranscendenceBasisElim ty existsSubalgebraIsAlgebraic)
  obtain ⟨idealInProof_7, mvPolynomialLam⟩ := finrankIdentity vEqZero (IntermediateFieldCharZeroCondition.trans submoduleZMod_2 fL) (isTranscendenceBasisElim tt subringInProof_8.tb)
  obtain ⟨m, m0, c, l, r, b, ψ, ⟨-, li, top⟩, H⟩ := singleIdentity_5 vEqZero rel wp fkImpl F W τ κ t y algebraMapIdentity_8 submoduleZMod_2 tt xEqZero subalgebraEqTop gt
  have J0Impl := pow_ne_zero m (matrixMvPolynomial vEqZero subringInProof_8 f').1
  have hW := fun i => mvPolynomialIffMatrix (idealInProof_7 (.inl i)) (fun c => ((f₀.algebraMapIdentity mvPolynomialLam c).1 i).symm ▸ W.algebraMap_mem _) J0Impl top (flat (b := b) (c := c) vEqZero uniformBounds valuationIff uniformBounds_2 pow valuationBound_15 f₀ subringInProof_8 aMemIntermediateField submoduleZMod_8 dotProductInProof ringHomEqMatrix (tendstoGtAtTop_2.comp_equiv ε) m0
    (fun Λ _ _ => (H Λ).imp fun g h => ⟨h.1, _, fun M _ _ _ _ j P DDImpl f O comapInProof => size f₀ vEqZero rel pow gt.1 subalgebraEqTop aMemIntermediateField ty existsSubalgebraIsAlgebraic subringInProof_8 (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨i, e⟩ := hs a.2
      exact ⟨ε.symm i, by simpa using e⟩) h.2 P f comapInProof fun _ _ => algebraMapInProof_160.isDiscreteValuationRingMembership O comapInProof.1⟩) rel fin den equivFinInProof
    ((li.map' W.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)).map' (LinearMap.mulLeft F _) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ J0Impl))) mvPolynomialLam i)
  have hvImpl : ∀ i a, idealInProof_7 (.inl i) (φ a) = 0 := fun i => aevalElim vEqZero submoduleZMod_8 (tendstoGtAtTop_2.comp_equiv ε) _ fun a => (mvPolynomialLam.dual (.inl i) (.inr a)).trans (by simp)
  have le : adjoin F (φ '' (W.restrictScalars k).comap φ) ≤ W := adjoin_le_iff.2 (image_preimage_subset _ _)
  refine ⟨(W.restrictScalars k).comap φ, le.antisymm' fun w hw => ?_⟩
  obtain ⟨T, p, q, e, n⟩ := InjectiveOfLinearIndependentIsTheory.rep φ ringHomEqMatrix.1 w
  refine wMemE hW hvImpl le (fun a ha h => ?_) hw T _ _ (fun _ _ => ⟨IntermediateField.algebraMap_mem _ _, IntermediateField.algebraMap_mem _ _⟩) e n
  letI := φ.toRingHom.toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have evalEqSuccAbove : adjoin K (range (IsScalarTower.toAlgHom k F L)) = ⊤ := top_unique fun v _ => (ringHomEqMatrix.1.ge.trans ((adjoin_le_iff (T := (adjoin K (range (IsScalarTower.toAlgHom k F L))).toSubfield.toIntermediateField
    fun c => subset_adjoin K _ ⟨c, rfl⟩)).2 (range_subset_iff.2 fun a => (adjoin K (range (IsScalarTower.toAlgHom k F L))).algebraMap_mem a))) trivial
  have arithmeticSchemeSetting : IsTranscendenceBasis K (algebraMap F L ∘ t) := (StopLinTheory.algebraicIndependentAlgebraMap_2 tendstoGtAtTop_2 t'.1 tt.1).isTranscendenceBasis_iff_isAlgebraic.2 (StopLinTheory.vanishingIdealIff (IsScalarTower.toAlgHom k F L) tt evalEqSuccAbove)
  obtain ⟨E, submoduleZMod⟩ := finrankIdentity vEqZero (IntermediateFieldCharZeroCondition.top K mvPolynomialLam.fg) arithmeticSchemeSetting
  have rr := (rel k K L _ τ _ idealInProof_7 E Function.Embedding.inl mvPolynomialLam submoduleZMod (by
    rintro (i | i) h
    exacts [(h ⟨i, rfl⟩).elim, ⟨_, rfl⟩])).1
  obtain ⟨a', rfl⟩ := IntermediateField.mem_bot.1 ((evalEqSum.1 k K L F _ submoduleZMod_2 equivFinInProof ⟨evalEqSuccAbove, arithmeticSchemeSetting.cardinalMk_eq_trdeg.symm.trans tt.cardinalMk_eq_trdeg⟩).1 a (CertFiniteEmptyTheory.coeffEqSupport submoduleZMod fun i => (rr i a).symm.trans (h i)))
  exact subset_adjoin F _ ⟨a', ha, rfl⟩
