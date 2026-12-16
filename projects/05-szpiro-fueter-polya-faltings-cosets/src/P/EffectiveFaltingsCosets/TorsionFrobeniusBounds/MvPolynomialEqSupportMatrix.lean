module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.HomogeneousIdentity
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ExceptionalNeZero
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.CardEqValue
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialLeExceptional
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AevalEqAlgebraMap
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.DEqZero
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.JMembership
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.Const
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.Point
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PointConditionCondition
open MvPolynomial Arithmetic.V.EffectiveForm

theorem aevalIdentity_153 {S : UltrafilterTendstoTendstoCharZero} {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R]
    [IsScalarTower S.k S.E R] (isAdicCompleteIdeal : Fin (S.r + 1) → S.E) (P : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    (u : Fin (S.r + 1) → R) :
    aeval u (aeval (Sum.elim X fun i => C (isAdicCompleteIdeal i)) P : MvPolynomial (Fin (S.r + 1)) S.E) =
      aeval (Sum.elim u fun i => algebraMap S.E R (isAdicCompleteIdeal i)) P := by
  rw [← AlgHom.restrictScalars_apply S.k, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun s => ?_)
  rcases s with i | i <;> simp

theorem exceptionalGt_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) {S : UltrafilterTendstoTendstoCharZero} {g M : ℕ} {θ : S.k}
    (hS : S.GenCardCondition g θ) (hGLeM : g ≤ M) {q : S.G.Point S.E} {totalDegreeGt : Fin (S.r + 1) → S.E} (hq : q.SrcCompatAevalIffTgtData totalDegreeGt)
    (hxq : ∀ l, Exceptional M fun _ : Unit => totalDegreeGt l) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E} (he : e o = 1)
    (h0 : (0 : S.G.Point S.E).SrcCompatAevalIffTgtData e) (l : Fin (S.r + 1)) : Exceptional (G^[2] M) fun _ : Unit => e l := by
  classical
  obtain ⟨_, ⟨-, ⟨μ, hμ0, arithmeticEffectiveForm_60, hAevalGt_4⟩, -⟩, hL⟩ := hS
  obtain ⟨j, l', hj⟩ := S.G.complete S.E q q totalDegreeGt totalDegreeGt hq hq
  have hz : (q - q).SrcCompatAevalIffTgtData fun l => aeval (Sum.elim totalDegreeGt totalDegreeGt) (S.G.law j l) := S.G.sound S.E q q totalDegreeGt totalDegreeGt hq hq j l' hj
  rw [sub_self] at hz
  obtain ⟨u, hu, maxInProof_112⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange h0 hz
  choose qq hqb hqe using hL
  set W : Option (Fin (S.r + 1)) → S.E := fun p => Option.elim p (algebraMap S.k S.E θ) totalDegreeGt with hWdef
  have hvalImpl : ∀ l, aeval (Sum.elim totalDegreeGt totalDegreeGt) (S.G.law j l) =
      aeval W (rename (Option.map (Sum.elim id id)) (qq j l)) := by
    intro l
    rw [aevalIdentity_169 S (hqe j l), aeval_rename]
    refine congrArg (fun f => aeval f (qq j l)) (funext fun p => ?_)
    rcases p with _ | (i | i) <;> rfl
  have hW : ∀ p, Exceptional M fun _ : Unit => W p := by
    rintro (_ | i)
    · refine ⟨μ, hμ0, arithmeticEffectiveForm_60.mono hGLeM, ?_⟩
      have h1 := aeval_algebraMap_apply (R := ℤ) S.E (fun _ : Unit => θ) μ
      rw [hAevalGt_4, map_zero] at h1
      exact h1
    · exact hxq i
  have hB : ∀ l, Bounded M (rename (Option.map (Sum.elim id id)) (qq j l)) := fun l =>
    ((boundedDegree_2 _ (Option (Fin (S.r + 1))) g g (qq j l) (qq j l)).2.2.2.2.2.2.2.2.2.1 (hqb j l) _).mono hGLeM
  have hlo : aeval (Sum.elim totalDegreeGt totalDegreeGt) (S.G.law j o) = u := by
    have := congrFun maxInProof_112 o
    simp only [Pi.smul_apply, smul_eq_mul, he, mul_one] at this
    exact this
  have hOneIdentity_13 : e l = aeval W (rename (Option.map (Sum.elim id id)) (qq j l)) /
      aeval W (rename (Option.map (Sum.elim id id)) (qq j o)) := by
    rw [← hvalImpl, ← hvalImpl, hlo]
    have := congrFun maxInProof_112 l
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ hu]
  have hB0 : aeval W (rename (Option.map (Sum.elim id id)) (qq j o)) ≠ 0 := by rw [← hvalImpl, hlo]; exact hu
  rw [hOneIdentity_13]
  exact exceptionalGtAeval hG hT W hW (hB l) (hB o) hB0

theorem mvPolynomialEqSupportMatrix {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) (errInProof_16 : MvPolynomialTotalDegreeCondition_14 G) (hSW : PointSupportMatrixCondition_3 G)
    (torsionPoints_3 : CharZeroIsAlgClosedCondition_39 G) (S : UltrafilterTendstoTendstoCharZero) {g : ℕ} {θ : S.k} (hA : S.PointSupportMatrixCondition_2 g θ) {L : Type} [Field L]
    [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] {δ : S.G.Point L} {finiteIndexInProof_48 : Fin (S.r + 1)}
    {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))} (hδ : S.AlgebraicIndependentAlgOfSize_2 g δ finiteIndexInProof_48 b T)
    {H : AddSubgroup (S.G.Point S.E)} (hH : S.supportMatrix δ = H) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E}
    (he : S.ω.AevalCondition o e) (h0 : (0 : S.G.Point S.E).SrcCompatAevalIffTgtData e) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω) (_ : IsScalarTower S.k S.E Ω)
      (Z Φ : S.G.Point Ω) (ζ : Fin (S.r + 1) → Ω) (n N : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E)
      (V : Finset S.E), Z.SrcCompatAevalIffTgtData ζ ∧ ζ o = 1 ∧ S.supportMatrix Z = Set.univ ∧ 0 < n ∧ n ≤ G^[5] g ∧
      CardExceptionalCondition (G^[3 * n + 30] g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, (f l).IsHomogeneous N) ∧
      (∀ l, eval e (f l) = e l) ∧ Φ.SrcCompatAevalIffTgtData (fun l => aeval ζ (f l)) ∧
      S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) (Φ - n • Z) ∧
      ∀ s ∈ H, ∃ σ : Ω ≃ₐ[S.E] Ω, S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Z = Z + S.const Ω s ∧
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Φ = Φ := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hS : S.GenCardCondition g θ := hA.1
  have hr : S.r + 1 ≤ g := by obtain ⟨_, hD, -⟩ := hS; exact hD.2.2.2.1
  have hΛ : ∀ b, S.ω.Λ b = ∅ := hA.2.1
  obtain ⟨K₀, _, _, _, _, Z, finiteIndexInProof_14, ζ, T₀, hZImpl, hZu, hgen⟩ := ncardEqAlgebraMap S hA
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  let Ω := AlgebraicClosure K₀
  set homogeneousToAlgHom := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z with hCastRingHomIdentity_6
  set ξ : Fin (S.r + 1) → Ω := fun l => algebraMap K₀ Ω (ζ l) with hξ
  have mvPowerSeries_47 : homogeneousToAlgHom.SrcCompatAevalIffTgtData ξ := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) hZImpl.2.1
  have hSupportMatrixEqUniv : S.supportMatrix homogeneousToAlgHom = Set.univ := by
    have h := S.supportMatrixIdentity (IsScalarTower.toAlgHom S.E K₀ Ω) Z
    rw [hZu] at h
    exact h
  obtain ⟨n, Ψ, o', y, hn0Impl, hAddSubgroupDistinct, hclImpl, hinv, hy, hahnSeries_9, hysImpl⟩ := cardEqValue hG hT hSW S hS hZImpl hZu hδ hH Ω
  set m₁ := G^[3 * n + 10] g with hm₁
  have hHomogeneous_3 : g ≤ m₁ := hG.bLePow _ g
  have hfix : ∀ σ : Ω ≃ₐ[S.E] Ω, (∀ l, σ (algebraMap K₀ Ω (ζ l)) = algebraMap K₀ Ω (ζ l)) →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ := by
    intro σ hσ
    refine hinv σ 0 H.zero_mem ?_
    rw [map_zero, add_zero]
    have h1 := S.G.pointGtHIdentityGt S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) mvPowerSeries_47
    have h2 : (fun l => ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) (ξ l)) = ξ := funext fun l => hσ l
    rw [h2] at h1
    exact LogForms.Point.SrcCompatAevalIffTgtData.ext h1 mvPowerSeries_47
  obtain ⟨κ, _, c, d, A, -, hc, hAb, coeffInProof_56, hTorsionPoints_2⟩ := mvPolynomialLeExceptional hG hT torsionPoints_3 S hHomogeneous_3 hr hZImpl Ω hy hahnSeries_9 hysImpl hfix
  set a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => aeval (Sum.elim X fun i => C (c i)) (A l)
    with ha
  have hAnalyticAtEqBy_3 : Ψ.SrcCompatAevalIffTgtData fun l => aeval ξ (a l) := by simpa only [ha, aevalIdentity_316] using hTorsionPoints_2
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, aeval ξ (a l₀) ≠ 0 := by
    by_contra h
    exact hAnalyticAtEqBy_3.lamNeZero (funext fun l => not_not.1 fun h' => h ⟨l, h'⟩)
  set m₂ := G^[6] m₁ with hm₂
  have hHomogeneous_5 : g ≤ m₂ := hHomogeneous_3.trans (hG.bLePow 6 m₁)
  have hF0 : aeval (Sum.elim ζ fun i => algebraMap S.E K₀ (c i)) (A l₀) ≠ 0 := by
    intro h0Impl
    apply hl₀
    rw [ha, aevalIdentity_316]
    have h1 : (Sum.elim ξ fun i => algebraMap S.E Ω (c i)) =
        algebraMap K₀ Ω ∘ Sum.elim ζ fun i => algebraMap S.E K₀ (c i) := by
      funext s
      rcases s with i | i
      · rfl
      · simp [IsScalarTower.algebraMap_apply S.E K₀ Ω]
    rw [h1, aeval_algebraMap_apply, h0Impl, map_zero]
  obtain ⟨q, totalDegreeGt, -, hq, hHomogeneous_19, hHomogeneous_24⟩ := exceptionalNeZero hG hT errInProof_16 S hHomogeneous_5 (hr.trans hHomogeneous_5) hZImpl c hc (A l₀) (hAb l₀) hF0
  have hEvalDistinct_20 : eval totalDegreeGt (a l₀) ≠ 0 := by
    rw [← coe_aeval_eq_eval]
    change aeval totalDegreeGt (aeval (Sum.elim X fun i => C (c i)) (A l₀) : MvPolynomial (Fin (S.r + 1)) S.E) ≠ 0
    rw [aevalIdentity_316]
    simpa using hHomogeneous_24
  have hZ0 : homogeneousToAlgHom.Specialises S.E (0 : S.G.Point S.E) := by
    have : (0 : S.G.Point S.E) ∈ S.supportMatrix homogeneousToAlgHom := by rw [hSupportMatrixEqUniv]; trivial
    exact this
  have he1 : e o = 1 := he.2.1
  have applyNonneg_2 : ξ o ≠ 0 := LogForms.Point.Specialises.lamNeZero hZ0 mvPowerSeries_47 h0 (by rw [he1]; exact one_ne_zero)
  set elimInProof_26 : Fin (S.r + 1) → Ω := (ξ o)⁻¹ • ξ with hIdealIdentity_8
  have hElimEqSmul : homogeneousToAlgHom.SrcCompatAevalIffTgtData elimInProof_26 := mvPowerSeries_47.smul (inv_ne_zero applyNonneg_2)
  have hElimIdentity_38 : elimInProof_26 o = 1 := by simp [hIdealIdentity_8, applyNonneg_2]
  have hAevalEqBy_17 : Ψ.SrcCompatAevalIffTgtData fun l => aeval elimInProof_26 (a l) := by
    have h1 : (fun l => aeval elimInProof_26 (a l)) = ((ξ o)⁻¹ ^ d) • fun l => aeval ξ (a l) := by
      funext l
      rw [hIdealIdentity_8, aevalEqAlgebraMap_2 (coeffInProof_56 l)]
      rfl
    rw [h1]
    exact hAnalyticAtEqBy_3.smul (pow_ne_zero _ (inv_ne_zero applyNonneg_2))
  obtain ⟨j₀, i₀, hMulLeAdd⟩ := S.G.complete S.E (0 : S.G.Point S.E) q e totalDegreeGt h0 hq
  set isAdicCompleteIdeal : Fin (S.r + 1) → S.E := fun i => aeval (Sum.elim e totalDegreeGt) (S.G.law j₀ i) with hcqImpl
  have hSubEqSound : (0 - q).SrcCompatAevalIffTgtData isAdicCompleteIdeal := S.G.sound S.E (0 : S.G.Point S.E) q e totalDegreeGt h0 hq j₀ i₀ hMulLeAdd
  obtain ⟨j₁, i₁, hj₁⟩ := S.G.complete S.E (0 : S.G.Point S.E) (0 - q) e isAdicCompleteIdeal h0 hSubEqSound
  set w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E :=
    fun l => aeval (Sum.elim X fun i => C (isAdicCompleteIdeal i)) (S.G.law j₁ l) with hw
  have hwe : ∀ l, eval e (w l) = aeval (Sum.elim e isAdicCompleteIdeal) (S.G.law j₁ l) := fun l => by
    have h := aevalIdentity_153 (R := S.E) isAdicCompleteIdeal (S.G.law j₁ l) e
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  have hqe : q.SrcCompatAevalIffTgtData fun l => eval e (w l) := by
    have h1 : (0 - (0 - q)).SrcCompatAevalIffTgtData fun l => aeval (Sum.elim e isAdicCompleteIdeal) (S.G.law j₁ l) :=
      S.G.sound S.E (0 : S.G.Point S.E) (0 - q) e isAdicCompleteIdeal h0 hSubEqSound j₁ i₁ hj₁
    rw [sub_sub_cancel] at h1
    simpa only [hwe] using h1
  obtain ⟨u₀, minimalPeriodInProof, hwx⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange hq hqe
  obtain ⟨hMap_310, hIdealIdentity_15⟩ := homogeneousIdentity_3 S hZImpl.1 hZImpl.2.1 hgen hZu Ω q
  have hInfinitePlaceIdentity_3 : (S.G.map S.homogeneous ((hMap_310 : Ω →ₐ[S.E] Ω).restrictScalars S.k) homogeneousToAlgHom).SrcCompatAevalIffTgtData
      fun l => aeval elimInProof_26 (w l) := by
    rw [hIdealIdentity_15]
    have hNeInProof : aeval elimInProof_26 (w i₁) ≠ 0 := fun h' =>
      hj₁ (by rw [← hwe i₁]; exact ArithmeticCondition_23.evalEqZero_9 S hElimEqSmul h0 hElimIdentity_38 he1 hZ0 h')
    have hc' : (S.const Ω (0 - q)).SrcCompatAevalIffTgtData fun i => algebraMap S.E Ω (isAdicCompleteIdeal i) :=
      S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) hSubEqSound
    have h1 : (homogeneousToAlgHom - S.const Ω (0 - q)).SrcCompatAevalIffTgtData
        fun l => aeval (Sum.elim elimInProof_26 fun i => algebraMap S.E Ω (isAdicCompleteIdeal i)) (S.G.law j₁ l) :=
      S.G.sound Ω homogeneousToAlgHom _ elimInProof_26 _ hElimEqSmul hc' j₁ i₁ (by rw [← aevalIdentity_153]; exact hNeInProof)
    have h2 : homogeneousToAlgHom - S.const Ω (0 - q) = homogeneousToAlgHom + S.const Ω q := by rw [map_sub, map_zero]; abel
    rw [h2] at h1
    simpa only [hw, aevalIdentity_153] using h1
  have toAffineInProof_6 := ArithmeticCondition_23.homogeneousGtAeval S hElimEqSmul (hMap_310 : Ω →ₐ[S.E] Ω) hInfinitePlaceIdentity_3 coeffInProof_56 hAevalEqBy_17
  obtain ⟨J₀, hAddEqMul_5, -, hArithmeticCondition⟩ := ArithmeticCondition_23.existsAddSubgroupPoint S hElimEqSmul hElimIdentity_38 h0 he1 hZ0
  have hvne : eval e (bind₁ w (a l₀)) ≠ 0 := by
    rw [evalIdentity_111 hwx (coeffInProof_56 l₀)]
    exact mul_ne_zero (pow_ne_zero _ minimalPeriodInProof) hEvalDistinct_20
  obtain ⟨hSAInProof, hValuationSubringHalfPos, hHomogeneous_18⟩ := hAddEqMul_5 _ _ toAffineInProof_6 l₀ (hΛ l₀) hvne
  set v : Fin (S.r + 1) → S.E := fun m => eval e (bind₁ w (a m)) with hvImpl
  obtain ⟨j₂, i₂, hj₂⟩ := S.G.complete S.E hSAInProof hSAInProof v v hValuationSubringHalfPos hValuationSubringHalfPos
  have hzzImpl : (hSAInProof - hSAInProof).SrcCompatAevalIffTgtData fun l => aeval (Sum.elim v v) (S.G.law j₂ l) :=
    S.G.sound S.E hSAInProof hSAInProof v v hValuationSubringHalfPos hValuationSubringHalfPos j₂ i₂ hj₂
  rw [sub_self] at hzzImpl
  obtain ⟨μ₀, hμ₀, hSingleEqFinsupp⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange h0 hzzImpl
  have hv' : ∀ m, v m = aeval (Sum.elim (fun l' => aeval (Sum.elim e isAdicCompleteIdeal) (S.G.law j₁ l')) c) (A m) := by
    intro m
    have h1 : v m = aeval (fun i => eval e (w i)) (a m) := by
      rw [hvImpl]
      exact (aeval_bind₁ e w (a m))
    rw [h1, ha]
    simp only
    rw [aevalIdentity_316]
    refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
    rcases s with i | i
    · exact hwe i
    · simp
  set W : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) → S.E :=
    fun p => Option.elim p (algebraMap S.k S.E θ) (Sum.elim c (Sum.elim totalDegreeGt e)) with hW
  obtain ⟨U, hUbImpl, boundedDegree_139, hHasSumIdentity⟩ := dEqZero_8 S hS hHomogeneous_5 (by omega) c A hAb j₀ j₁ j₂ totalDegreeGt e isAdicCompleteIdeal v
    (fun _ => rfl) hv' W (fun _ => rfl)
  have hinner : ∀ (R : Type) [Field R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (x : Fin (S.r + 1) → R), (fun m => aeval (Sum.elim (fun l' => aeval (Sum.elim x fun i => algebraMap S.E R (isAdicCompleteIdeal i))
        (S.G.law j₁ l')) fun i => algebraMap S.E R (c i)) (A m)) = fun m => aeval x (bind₁ w (a m)) := by
    intro R _ _ _ _ x
    funext m
    rw [aeval_bind₁, ha]
    simp only
    rw [aevalIdentity_316]
    refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
    rcases s with i | i
    · exact (aevalIdentity_153 isAdicCompleteIdeal _ x).symm
    · rfl
  have hUe : ∀ l, aeval (Sum.elim e W) (U l) = μ₀ * e l := by
    intro l
    have h1 := hHasSumIdentity S.E e l
    rw [hinner S.E e] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    have h2 := congrFun hSingleEqFinsupp l
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2]
    exact h1
  obtain ⟨submoduleInProof_69, hSubmodule_39, hPowEqMulLeMulOfNonnegRight_9⟩ := boundedDegree_139 o
  have hAevalEqCol : aeval W submoduleInProof_69 = μ₀ := by rw [hPowEqMulLeMulOfNonnegRight_9, hUe o, he1, mul_one]
  set M := G^[8] m₂ with hM
  have hAddEqFieldSimp_3 : m₂ ≤ M := hG.bLePow 8 m₂
  have hExceptionalEqBy : ∀ l, Exceptional M fun _ : Unit => e l := by
    intro l
    have h := exceptionalGt_2 hG hT hS (hHomogeneous_5.trans (hG.bLePow 6 m₂)) hq hHomogeneous_19 he1 h0 l
    rw [← Function.iterate_add_apply] at h
    exact h
  have hWs : ∀ p, Exceptional M fun _ : Unit => W p := by
    rintro (_ | (i | (i | i)))
    · obtain ⟨_, ⟨-, ⟨μ, hμ0, arithmeticEffectiveForm_60, hAevalGt_4⟩, -⟩, -⟩ := hS
      refine ⟨μ, hμ0, arithmeticEffectiveForm_60.mono (hHomogeneous_5.trans hAddEqFieldSimp_3), ?_⟩
      have h1 := aeval_algebraMap_apply (R := ℤ) S.E (fun _ : Unit => θ) μ
      rw [hAevalGt_4, map_zero] at h1
      exact h1
    · exact (hc i).mono hAddEqFieldSimp_3
    · exact (hHomogeneous_19 i).mono (hG.powLeSize (by norm_num) le_rfl)
    · exact hExceptionalEqBy i
  have extInProof_24 : 5 * m₂ ^ 4 ≤ M := by
    have h1 : m₂ ≤ G^[1] m₂ + 2 := by have := hG.bLePow 1 m₂; omega
    have h2 : 4 ≤ G^[1] m₂ + 2 := by have := hG.addBound_4 m₂; simp only [Function.iterate_one]; omega
    have h3 : m₂ ^ 4 ≤ G^[2] m₂ := hG.powBoundInProof_33 h1 h2
    have h4 : 5 ≤ G^[2] m₂ := le_trans (by norm_num) (hG.powBoundInProof_7 m₂)
    exact (hG.mulLeMax h4 h3).trans (hG.powLeSize (by norm_num) le_rfl)
  have hrM : S.r + 1 ≤ M := hr.trans (hHomogeneous_5.trans hAddEqFieldSimp_3)
  obtain ⟨N, f, V₀, locInl, hfVImpl, hfh, hDifferentiableAtIdentity_5⟩ := aevalEqAlgebraMap_27 hG hT W hWs U (fun l => (hUbImpl l).mono extInProof_24) hrM
    (hSubmodule_39.mono extInProof_24) (by rw [hAevalEqCol]; exact hμ₀) o
  have hfe : ∀ l, eval e (f l) = e l := by
    intro l
    have h := hDifferentiableAtIdentity_5 S.E e he1 l
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' : eval e (f l) = (aeval W submoduleInProof_69)⁻¹ * aeval (Sum.elim e W) (U l) := h
    rw [h', hAevalEqCol, hUe l, inv_mul_cancel_left₀ hμ₀]
  set Φ := S.G.map S.homogeneous ((hMap_310 : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ - S.const Ω hSAInProof with hΦ
  have hConstIdentity_7 : (S.const Ω hSAInProof).SrcCompatAevalIffTgtData fun m => algebraMap S.E Ω (v m) :=
    S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) hValuationSubringHalfPos
  have hAevalIdentity_181 : ∀ l, aeval (Sum.elim elimInProof_26 fun p => algebraMap S.E Ω (W p)) (U l) =
      aeval (Sum.elim (fun m => aeval elimInProof_26 (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) := by
    intro l
    have h := hHasSumIdentity Ω elimInProof_26 l
    rw [hinner Ω elimInProof_26] at h
    exact h
  have hUo : aeval (Sum.elim elimInProof_26 fun p => algebraMap S.E Ω (W p)) (U o) ≠ 0 := by
    intro h'
    have h'' : aeval elimInProof_26 (aeval (Sum.elim X fun i => C (W i)) (U o) : MvPolynomial (Fin (S.r + 1)) S.E) = 0 := by
      rw [aevalIdentity_316]
      exact h'
    have h2 := ArithmeticCondition_23.evalEqZero_9 S hElimEqSmul h0 hElimIdentity_38 he1 hZ0 h''
    have h3 : eval e (aeval (Sum.elim X fun i => C (W i)) (U o) : MvPolynomial (Fin (S.r + 1)) S.E) =
        aeval (Sum.elim e W) (U o) := by
      have := aevalIdentity_316 (K := S.E) W (U o) e
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
      exact this
    rw [h3, hUe o, he1, mul_one] at h2
    exact hμ₀ h2
  have castAddCard : Φ.SrcCompatAevalIffTgtData fun l =>
      aeval (Sum.elim (fun m => aeval elimInProof_26 (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) :=
    S.G.sound Ω _ _ _ _ toAffineInProof_6 hConstIdentity_7 j₂ o (by rw [← hAevalIdentity_181]; exact hUo)
  have hCoeffIdentity_2 : Φ.SrcCompatAevalIffTgtData fun l => aeval elimInProof_26 (f l) := by
    have h1 : (fun l => aeval elimInProof_26 (f l)) = (algebraMap S.E Ω μ₀)⁻¹ • fun l =>
        aeval (Sum.elim (fun m => aeval elimInProof_26 (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) := by
      funext l
      rw [hDifferentiableAtIdentity_5 Ω elimInProof_26 hElimIdentity_38 l, hAevalEqCol, map_inv₀, Pi.smul_apply, smul_eq_mul]
      congr 1
      exact hAevalIdentity_181 l
    rw [h1]
    exact castAddCard.smul (inv_ne_zero ((map_ne_zero _).2 hμ₀))
  have hPointIdentity_5 := homogeneousRestrictScalars_2 S (H : Set (S.G.Point S.E)) (hMap_310 : Ω →ₐ[S.E] Ω) hclImpl
  have hHomogeneousIdentity_8 : S.G.map S.homogeneous ((hMap_310 : Ω →ₐ[S.E] Ω).restrictScalars S.k) (n • homogeneousToAlgHom - Ψ) =
      n • homogeneousToAlgHom + n • S.const Ω q - S.G.map S.homogeneous ((hMap_310 : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ := by
    rw [map_sub, map_nsmul, hIdealIdentity_15, smul_add]
  set X₁ := S.G.map S.homogeneous ((hMap_310 : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ - n • homogeneousToAlgHom - n • S.const Ω q with hX₁
  have hPointEqBy_2 : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) X₁ := by
    have h1 := GCondition.OfIdApplyChooseBasisIndexTheory.pointInProof_2 S H
      (constInProof_5 S (H : Set (S.G.Point S.E)) (K := Ω) H.zero_mem) hPointIdentity_5
    have h2 : S.const Ω 0 - S.G.map S.homogeneous ((hMap_310 : Ω →ₐ[S.E] Ω).restrictScalars S.k) (n • homogeneousToAlgHom - Ψ) = X₁ := by
      rw [hHomogeneousIdentity_8, map_zero, hX₁]
      abel
    rwa [h2] at h1
  have dependsOnInProof_16 := jMembership hAddEqMul_5 hElimEqSmul h0 (hΛ o) he1
  have realInProof_60 := constMemJ hAddEqMul_5 q
  have hJX : (X₁, hSAInProof - n • q) ∈ J₀ := by
    have := J₀.sub_mem (J₀.sub_mem hHomogeneous_18 (J₀.nsmul_mem dependsOnInProof_16 n)) (J₀.nsmul_mem realInProof_60 n)
    simpa [Prod.smul_mk, Prod.mk_sub_mk, hX₁] using this
  have hmem : hSAInProof - n • q ∈ H := pMemH hH hPointEqBy_2 (hArithmeticCondition _ _ hJX)
  have hPointEqBy_4 : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) (Φ - n • homogeneousToAlgHom) := by
    have h1 := GCondition.OfIdApplyChooseBasisIndexTheory.pointInProof_2 S H hPointEqBy_2
      (constInProof_5 S (H : Set (S.G.Point S.E)) (K := Ω) hmem)
    have h2 : X₁ - S.const Ω (hSAInProof - n • q) = Φ - n • homogeneousToAlgHom := by
      rw [hX₁, hΦ, map_sub, map_nsmul]
      abel
    rwa [h2] at h1
  have hinv' : ∀ s ∈ H, ∃ σ : Ω ≃ₐ[S.E] Ω,
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) homogeneousToAlgHom = homogeneousToAlgHom + S.const Ω s ∧
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Φ = Φ := by
    intro s hs
    obtain ⟨σs, sizedInProof_31⟩ := homogeneousIdentity_3 S hZImpl.1 hZImpl.2.1 hgen hZu Ω s
    refine ⟨σs, sizedInProof_31, ?_⟩
    have hHomogeneousEqConst_3 : S.G.map S.homogeneous ((hMap_310.symm : Ω →ₐ[S.E] Ω).restrictScalars S.k) homogeneousToAlgHom = homogeneousToAlgHom - S.const Ω q := by
      have h := ArithmeticCondition_23.homogeneousEqP_3 S hMap_310 homogeneousToAlgHom
      rw [hIdealIdentity_15, map_add, ArithmeticCondition_23.wittVectorIdentity_12] at h
      exact eq_sub_of_add_eq h
    have hconj : S.G.map S.homogeneous
        (((hMap_310.trans (σs.trans hMap_310.symm) : Ω ≃ₐ[S.E] Ω) : Ω →ₐ[S.E] Ω).restrictScalars S.k) homogeneousToAlgHom = homogeneousToAlgHom + S.const Ω s := by
      rw [ArithmeticCondition_23.homogeneousIdentity, hIdealIdentity_15, ArithmeticCondition_23.homogeneousIdentity, map_add, sizedInProof_31, ArithmeticCondition_23.wittVectorIdentity_12, map_add,
        map_add, hHomogeneousEqConst_3, ArithmeticCondition_23.wittVectorIdentity_12, ArithmeticCondition_23.wittVectorIdentity_12]
      abel
    have h := hinv _ s hs hconj
    simp only [ArithmeticCondition_23.homogeneousIdentity] at h
    have h' := congrArg (S.G.map S.homogeneous ((hMap_310 : Ω →ₐ[S.E] Ω).restrictScalars S.k)) h
    rw [ArithmeticCondition_23.homogeneousEqP_2] at h'
    rw [hΦ, map_sub, h', ArithmeticCondition_23.wittVectorIdentity_12]
  have hVEqNatDegree : CardExceptionalCondition M (Finset.univ.image e) := by
    refine ⟨(Finset.card_image_le.trans (by simp)).trans hrM, fun t ht => ?_⟩
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ht
    exact hExceptionalEqBy l
  have hOneIdentity_15 := locInl.mvPolynomialNeAeval_2 hVEqNatDegree
  have hbound : G^[3] M + M ≤ G^[3 * n + 30] g := by
    have h1 : G^[3] M + M ≤ G^[4] M := hG.add_memInProof le_rfl (hG.bLePow 3 M)
    have h2 : G^[4] M = G^[4 + (8 + (6 + (3 * n + 10)))] g := by
      simp only [hM, hm₂, hm₁, Function.iterate_add_apply]
    rw [h2] at h1
    exact h1.trans (hG.powLeSize (by omega) le_rfl)
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, homogeneousToAlgHom, Φ, elimInProof_26, n, N, f,
    V₀ ∪ Finset.univ.image e, hElimEqSmul, hElimIdentity_38, hSupportMatrixEqUniv, hn0Impl, hAddSubgroupDistinct, hOneIdentity_15.mono hbound, fun l =>
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)),
        fun α => Finset.mem_union_left _ (hfVImpl l α)⟩, hfh, hfe, hCoeffIdentity_2, hPointEqBy_4, hinv'⟩

end Corollaries.LogCotangent.PointConditionCondition
