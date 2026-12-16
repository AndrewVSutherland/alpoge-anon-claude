import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.GeneralLinearGroupScalar

set_option autoImplicit false
namespace ProjectiveVarieties.E
open MvPolynomial NumberField IsDedekindDomain SmoothHypersurfaces

theorem cardFactorialMap_2 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → HeightOneSpectrumGoodReduction := by
  classical
  intro toLexIdentity elimIdentity_3
  have cardFactorial := toLexIdentity.toInrGtFlowData
  have ilImpl := toLexIdentity.smoothHypersurfaces_5
  have sh := toLexIdentity.smoothHypersurfaces_3
  have ge := toLexIdentity.globalInProof
  have primeInProof := toLexIdentity.globalInProof_2
  have starIdentity_2 := toLexIdentity.globalInProof_7
  have sz := toLexIdentity.hGGIndep
  obtain ⟨c, cc, existsCastSubmatrix⟩ := elimIdentity_3.searchInProof_11
  refine ⟨fun σ₀ => c σ₀ + c σ₀ + 1, Computable.succ.comp ((elimIdentity_3.searchInProof c c).2 cc cc).1,
    fun σ₀ s N n d a b K _ _ F₀ hValuationGt a0 hF₀ S hM grImpl => ?_⟩
  have g1 := existsCastSubmatrix σ₀ N (by omega) K
  have g2 := existsCastSubmatrix σ₀ 1 (by omega) K
  obtain ⟨c₃, h3⟩ := toLexIdentity.powDvdIdeal s N n d a b (Module.finrank ℚ K)
  obtain ⟨c₄, h4⟩ := sz.2 s N d
  obtain ⟨-, D1, -⟩ := SubgroupEqDivIffTheory.idealEqLog S
  obtain ⟨i1Impl, i2Impl⟩ := ilImpl.2 K
  have comb : ∀ (F : LieSubmoduleSubmoduleCondition_2 s N K) (u α : Kˣ) (g γ : GL (Fin N) K), C (α : K) * aevalInProof γ.val F =
      C ((α * u⁻¹ : Kˣ) : K) * aevalInProof (g⁻¹ * γ).val (C (u : K) * aevalInProof g.val F) := fun F u α g γ => by
    rw [(cardFactorial.aevalInProof s N K _).2.2.1, (cardFactorial.aevalInProof s N K F).2.1, ← Units.val_mul, mul_inv_cancel_left, ← mul_assoc, ← C_mul,
      ← Units.val_mul, inv_mul_cancel_right]
  obtain ⟨u₀, D, D0Impl, hD⟩ : ∃ (u : Kˣ) (D : ℕ), 0 < D ∧ ∀ O : ValuationSubring K, O.valuation (D : K) = 1 →
      SubgroupConditionIdealCondition n d a b O (C (u : K) * F₀) := by
    obtain ⟨H, hH⟩ := (insert 0 (F₀.support.image F₀.coeff)).finite_toSet.image
      (fun x => Real.exp (Height.logHeight₁ x)) |>.bddAbove
    obtain ⟨t, t0, -, ht⟩ := (h4 K F₀ (max 1 H) hF₀.valueEqZero_17 (le_max_left _ _)).2 hF₀.pos fun α => by
      have h1 : Real.exp (Height.logHeight₁ (F₀.coeff α)) ≤ max 1 H := le_max_of_le_right (hH ⟨_, Finset.mem_coe.2
        (Finset.mem_insert.2 (or_iff_not_imp_left.2 fun h => Finset.mem_image_of_mem _ (mem_support_iff.2 h))), rfl⟩)
      obtain ⟨⟨e, e0, e1, e2⟩, e3Impl⟩ := (sh K (F₀.coeff α)).1
      exact ⟨⟨e, e0, e1.trans h1, e2⟩, fun ι => (e3Impl ι).trans h1⟩
    let u := Units.mk0 ((t : K) ^ ((s + 1) * d)) (pow_ne_zero _ (Nat.cast_ne_zero.2 t0.ne'))
    obtain ⟨D, D0Impl, -, hD⟩ := h3 K (C (u : K) * F₀) (max 1 _) le_rfl (le_max_left _ _) (((ge s N n d a b K F₀).1 hF₀).2.1 u).1
      fun α => ⟨(ht α).1, fun ι => le_max_of_le_right ((ht α).2 ι)⟩
    exact ⟨u, D, D0Impl, hD⟩
  obtain ⟨hF, e0⟩ := ((ge s N n d a b K F₀).1 hF₀).2.1 u₀
  rw [← e0] at hM grImpl
  have e1 : ∀ (α : Kˣ) (γ : GL (Fin N) K), C ((α * u₀ : Kˣ) : K) * aevalInProof γ.val F₀ = C (α : K) * aevalInProof γ.val (C (u₀ : K) * F₀) :=
    fun α γ => by rw [(cardFactorial.aevalInProof s N K _).2.2.1, Units.val_mul, C_mul, mul_assoc]
  generalize C (u₀ : K) * F₀ = F at hD hF hM grImpl e1
  have powEqMul_8 : C ((1 : Kˣ) : K) * aevalInProof (1 : GL (Fin N) K).val F = F := by
    rw [Units.val_one, Units.val_one, C_1, one_mul, (cardFactorial.aevalInProof s N K F).1]
  have idealIdentity := fun g => (((ge s N n d a b K F).1 hF).1 g).1
  have aMemIntermediateField := fun u g => (((ge s N n d a b K _).1 (idealIdentity g)).2.1 u).1
  obtain ⟨S₀, h₀⟩ := SubgroupEqDivIffTheory.existsMvPolynomialAeval ({(D : K)⁻¹} : Finset K)
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (u : Kˣ) (g : GL (Fin N) K), (v ∉ S₀ → u = 1 ∧ g = 1) ∧
      (v ∉ S → SubgroupConditionComapCondition n d a b (v.valuation K).valuationSubring (C (u : K) * aevalInProof g.val F)) := fun v => by
    by_cases m' : v ∈ S
    · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
    obtain ⟨g, h⟩ := grImpl v m'
    obtain ⟨u, hu⟩ := ((primeInProof s N n d a b K (v.valuation K).valuationSubring _ (idealIdentity g).valueEqZero_17).1 (idealIdentity g).ne).1
    rw [← (primeInProof s N n d a b K ⊤ F hF.valueEqZero_17).2.1 u g] at h
    by_cases m : v ∈ S₀
    · exact ⟨u, g, fun h => (h m).elim, fun _ => ⟨hu, h⟩⟩
    refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
    have := sz.1 K (v.valuation K).valuationSubring
    have w := hD _ (SubgroupEqDivIffTheory.mvPolynomialIdentity _ (Nat.cast_ne_zero.2 D0Impl.ne') (natCast_mem _ D) (h₀ v m _ (Finset.mem_singleton_self _)))
    rw [← powEqMul_8] at w
    rw [comb F u 1 g 1] at w ⊢
    exact (starIdentity_2 s N n d a b K _ _ _ _ a0 hF.pos (aMemIntermediateField u g).valueEqZero_17 ⟨hu, h⟩ w).1
  choose u g oneMemPow powBoundInProof using ch
  obtain ⟨σ, hσ⟩ := SubgroupEqDivIffTheory.submoduleMemSubring K
  obtain ⟨γ, t, t0, tendstoGtCoeff, ht⟩ := g1 S₀ g fun v m => (oneMemPow v m).2
  obtain ⟨γ', t', hZeroLtOneDistinct, tl', ht'⟩ := g2 S₀ (fun v => σ (u v)) fun v m => (congrArg σ (oneMemPow v m).1).trans (map_one σ)
  obtain ⟨α, hα⟩ := hσ γ'
  refine ⟨α * u₀, γ, t * t', Nat.mul_pos t0 hZeroLtOneDistinct, ?_, fun O o => ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul tendstoGtCoeff tl' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans tendstoGtCoeff)).trans
      (elimIdentity_3.searchInProof_2 _ _ _ 0 0 _ 0 Module.finrank_pos D1).2.2.2.1
  rw [e1]
  obtain rfl | ⟨v, rfl⟩ := i1Impl O
  · exact ((primeInProof s N n d a b K ⊤ F hF.valueEqZero_17).2.2 (((primeInProof s N n d a b K ⊤ F hF.valueEqZero_17).1 hF.ne).2 hM)).2.1 _ γ
      (SubgroupEqDivIffTheory.mvPolynomialIdentity _ α.ne_zero (ValuationSubring.mem_top _) (ValuationSubring.mem_top _))
      fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩
  obtain ⟨p, p3Impl⟩ := SubgroupEqDivIffTheory.cardEqAlgebraMap _ o
  obtain ⟨p1, p2⟩ := SubgroupEqDivIffTheory.cardEqAlgebraMap _ p
  have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
  have w := ht' v 0 0
  simp only [(hα (u v)).1, (hα (u v)).2] at w
  rw [comb F (u v) α (g v) γ]
  refine ((primeInProof s N n d a b K _ _ (aMemIntermediateField (u v) (g v)).valueEqZero_17).2.2 (powBoundInProof v fun m => i2Impl S v m p3Impl)).2.1 _ _
    (SubgroupEqDivIffTheory.mvPolynomialIdentity _ (Units.ne_zero _) (mm _ w.1) (SubgroupEqDivIffTheory.addIdentity_21 _ p2 (mm _ w.2))) fun i j => ⟨mm _ (ht v i j).1, ?_⟩
  rw [mul_inv_rev, inv_inv]
  exact SubgroupEqDivIffTheory.addIdentity_21 _ p1 (mm _ (ht v i j).2)

end ProjectiveVarieties.E
