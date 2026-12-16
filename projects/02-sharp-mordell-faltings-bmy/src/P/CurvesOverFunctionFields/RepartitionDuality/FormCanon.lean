import P.CurvesOverFunctionFields.RepartitionDuality.CoeMrangeHomEval

noncomputable section

namespace Arithmetic.FunctionFieldCurves.PointsImpl

open Module IntermediateField Polynomial Arithmetic.FunctionFieldCurves CoeMrangeFiniteDimensionalToTheory

theorem formCanon : CombConditionCondition_3 := by
  intro evalEqPow form canon g hg Ω F _ _ _ _ hG n K _ _ hP
  obtain ⟨i, p, hip, hgen, hdescInProof_5⟩ := hP
  obtain ⟨hMU, -, hind⟩ := form g hg Ω F hG
  obtain ⟨t₀, ht₀, htrImpl, hdegImpl⟩ := canon g hg Ω F hG
  have := hG.aevalEqAlgebraMap
  have : FiniteDimensional Ω⟮t₀⟯ F :=
    (evalEqPow.aevalEqAlgebraMap.sumMax Ω F t₀ fun c hc => htrImpl (hc ▸ isAlgebraic_algebraMap c)).1
  have hU : ∀ μ : logBound_13 Ω F, algebraMap Ω F μ ∈ existsMvPolynomialAeval_3 Ω F := fun μ => (hMU μ).2 μ.2
  have hpi : ∀ l, (p l).comp (logBound_229 hU) = i.toRingHom := fun l => RingHom.ext fun μ => hip l μ _ rfl
  let L : IntermediateField ℂ K := adjoin ℂ (Set.range i ∪ ⋃ l : Fin n, Set.range (p l.castSucc))
  have hiL : ∀ μ, i μ ∈ L := fun μ => subset_adjoin _ _ (Or.inl ⟨μ, rfl⟩)
  have hgen' : adjoin ℂ ((L : Set K) ∪ Set.range (p (Fin.last n))) = ⊤ := by
    rw [eq_top_iff, ← hgen, adjoin_le_iff]
    rintro x (⟨μ, rfl⟩ | hx)
    · exact subset_adjoin _ _ (Or.inl (hiL μ))
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx
      induction l using Fin.lastCases with
      | last => exact subset_adjoin _ _ (Or.inr hl)
      | cast l =>
        exact subset_adjoin _ _ (Or.inl (subset_adjoin _ _ (Or.inr (Set.mem_iUnion.mpr ⟨l, hl⟩))))
  obtain ⟨hfd, hle⟩ := finrankBound_9 hU hind ht₀ htrImpl L (p (Fin.last n)) i.toRingHom (hpi _) hiL hgen'
  refine ⟨L, p (Fin.last n) ⟨t₀, ht₀⟩, ?_, Module.finrank_pos, hle.trans hdegImpl⟩
  intro halg
  let : Algebra (logBound_13 Ω F) K := i.toRingHom.toAlgebra
  have : IsScalarTower ℂ (logBound_13 Ω F) K := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  let s : Set K := Set.range fun l : Fin n => p l.castSucc ⟨t₀, ht₀⟩
  let R := Algebra.adjoin (logBound_13 Ω F) s
  have hR : ∀ x ∈ R, IsAlgebraic R x := fun x hx => isAlgebraic_algebraMap (⟨x, hx⟩ : R)
  have hCastSuccIdentity_2 : ∀ μ, i μ ∈ R := fun μ => R.algebraMap_mem μ
  let subringMvPolynomial_2 := intermediateFieldInProof_61 ℂ R K fun c => by rw [← i.commutes]; exact hR _ (hCastSuccIdentity_2 _)
  have elimCond_2 : ∀ μ, i μ ∈ subringMvPolynomial_2 := fun μ => hR _ (hCastSuccIdentity_2 μ)
  have hpts : ∀ l, p l ⟨t₀, ht₀⟩ ∈ subringMvPolynomial_2 → ∀ u, p l u ∈ subringMvPolynomial_2 := fun l ht u =>
    isAlgebraicValuationIdentity hU hind ht₀ htrImpl subringMvPolynomial_2.toSubfield (fun _ hx => hx) (p l) i.toRingHom (hpi l) elimCond_2 ht u
  have hcast : ∀ (l : Fin n) u, p l.castSucc u ∈ subringMvPolynomial_2 := fun l =>
    hpts _ (hR _ (Algebra.subset_adjoin ⟨l, rfl⟩))
  have locInProof_62 : L ≤ subringMvPolynomial_2 := by
    rw [adjoin_le_iff]
    rintro _ (⟨μ, rfl⟩ | hx)
    · exact elimCond_2 μ
    · obtain ⟨l, u, rfl⟩ := Set.mem_iUnion.mp hx
      exact hcast l u
  have ht : p (Fin.last n) ⟨t₀, ht₀⟩ ∈ subringMvPolynomial_2 := by
    obtain ⟨Q, hAevalGtElim, hQ⟩ := halg
    refine isAlgebraicInProof_30 (Q.map (algebraMap L K))
      ((Polynomial.map_ne_zero_iff (algebraMap L K).injective).mpr hAevalGtElim) (fun m => ?_)
      (by rw [eval_map, ← aeval_def, hQ])
    rw [coeff_map]
    exact locInProof_62 (Q.coeff m).2
  have hCtop : subringMvPolynomial_2 = ⊤ := by
    rw [eq_top_iff, ← hgen, adjoin_le_iff]
    rintro _ (⟨μ, rfl⟩ | hx)
    · exact elimCond_2 μ
    · obtain ⟨l, u, rfl⟩ := Set.mem_iUnion.mp hx
      induction l using Fin.lastCases with
      | last => exact hpts _ ht u
      | cast l => exact hcast l u
  have : Algebra.IsAlgebraic R K := ⟨fun x => (hCtop ▸ IntermediateField.mem_top : x ∈ subringMvPolynomial_2)⟩
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk (logBound_13 Ω F) s
  have h2 : Cardinal.mk s ≤ n := Cardinal.mk_range_le.trans (by simp)
  have h3 : Algebra.trdeg ℂ (logBound_13 Ω F) ≤ Algebra.trdeg ℂ Ω :=
    trdeg_le_of_injective (logBound_13 Ω F).val Subtype.val_injective
  have : FaithfulSMul ℂ (logBound_13 Ω F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ℂ (logBound_13 Ω F)).injective
  have : FaithfulSMul (logBound_13 Ω F) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap (logBound_13 Ω F) K).injective
  have h4 := trdeg_add_eq ℂ (logBound_13 Ω F) (A := K)
  rw [hdescInProof_5] at h4
  rw [hG.dim] at h3
  have h5 : ((3 * g - 3 + (n + 1) : ℕ) : Cardinal) ≤ ((3 * g - 3 + n : ℕ) : Cardinal) := by
    rw [← h4, Nat.cast_add]
    exact add_le_add h3 (h1.trans h2)
  norm_cast at h5
  omega

end Arithmetic.FunctionFieldCurves.PointsImpl
