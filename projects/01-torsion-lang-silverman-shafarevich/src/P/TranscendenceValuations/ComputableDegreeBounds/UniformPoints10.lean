import P.TranscendenceValuations.ComputableDegreeBounds.ScalarColumnImage
import P.TranscendenceValuations.ComputableDegreeBounds.Val
import P.TranscendenceValuations.ComputableDegreeBounds.OptPderiv
import P.TranscendenceValuations.ComputableDegreeBounds.Hom

set_option autoImplicit false
namespace UniformPoints.RangeCompFgTopIffTheory
open MvPolynomial hiding funext
open IntermediateField Set UniformPoints.IrreducibleOrFactorSubsetSdiffTheory
open Filter hiding map
open SmoothHypersurfaces.EffectiveFormImpl (ValCondition AlgImpl)
section
variable {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ] {n s r m C N : ℕ} {y : ι → ℂ} {y' : ι' → ℂ}
theorem impAlg (h : ∀ t, AlgImpl n y t → AlgImpl n y' t) {P : MvPolynomial σ ℂ} (c : subringMvPolynomial_2 n y P) : subringMvPolynomial_2 n y' P := c.imp fun _ q => ⟨fun w => h _ (q.1 w), q.2⟩
theorem impAlgGrw (h : ∀ t, AlgImpl n y t → AlgImpl n y' t) {η : Fin s ⊕ Fin r → ℂ} {f : ℂ} (c : PbImpl n y η m f) : PbImpl n y' η m f := by
  obtain ⟨a, η', q, χ, A, B, i, v, h1, h2, h3, h4, h5, h6Impl, h7⟩ := c
  exact ⟨a, η', q, χ, A, B, i, v, fun l => h _ (h1 l), fun o => ⟨h _ (h2 o).1, (h2 o).2⟩, h3, impAlg h h4, impAlg h h5, impAlg h h6Impl, h7⟩
theorem valuationStrictBound (grw : UniformPoints.ValAlgCondition) {L : Type} [Field L] [CharZero L] (y₀ : Fin 0 → L) (z : ι → L) (t : L) : AlgImpl n (Sum.elim y₀ z) t → AlgImpl n z t :=
  ((grw L _ (Sum.elim y₀ z) t).1 _ z (Equiv.emptySum _ _).toEmbedding n n le_rfl (funext (Sum.forall.2 ⟨fun i => i.elim0, fun _ => rfl⟩))).2.2.1
variable {F L : Type} [Field F] [Field L] [Algebra F L] (φ : L →+* ℂ)
theorem atTopElim (wd : SmoothHypersurfaces.EffectiveFormImpl.MvPolynomialTotalDegreeCondition_9) (grw : UniformPoints.ValAlgCondition) {x : σ → L} {t : L} (h : t ∈ adjoin F (range x)) : ∀ᶠ T : Finset F in atTop, ∀ᶠ n in atTop,
    ∀ (a : Fin n → F) (s : T ↪ Fin n), (∀ c, a (s c) = c) → ValCondition n (Sum.elim (φ ∘ algebraMap F L ∘ a) (φ ∘ x)) (φ t) :=
  (UniformPoints.LiftsIffCoeffsSubsetRangeTheory.isHomogeneousEqEval h).mono fun T ⟨P, Q, p, q⟩ => ((wd _ P 0).2.1.and (wd _ Q 0).2.1).mono fun n w a s hs =>
    ((grw ℂ _ (φ ∘ UniformPoints.LiftsIffCoeffsSubsetRangeTheory.ofRealIdentity T x) (φ t)).1 _ _ (s.sumMap (.refl _)) n n le_rfl (funext (Sum.forall.2 ⟨fun c => congrArg (φ ∘ algebraMap F L) (hs c), fun _ => rfl⟩))).2.1
      ⟨φ (aeval (UniformPoints.LiftsIffCoeffsSubsetRangeTheory.ofRealIdentity T x) P), (_root_.map_ne_zero φ).2 p, ⟨P, w.1, (comp_aeval_apply _ φ.toIntAlgHom P).symm⟩, Q, w.2,
        (comp_aeval_apply _ φ.toIntAlgHom Q).symm.trans ((congrArg φ q).trans (map_mul φ _ _))⟩
theorem ackMembership (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (factorialBound : UniformBounds.NumberFieldFinrankCondition_2) (mvPolynomialIffValuation : UniformPoints.ValuationSubringComapCondition) (aMemE : UniformPoints.AlgebraMapAlgCondition) (uniformPoints_30 : UniformPoints.AdjoinRangeCondition_5) [CharZero F] [IsAlgClosed F] (y : ι → F) (e : ℕ → F)
    (relIntermediateField : Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) F) (κ : Fin C → F) (ξ : Fin N → L) {η : Fin s ⊕ Fin r → ℂ} {f : Option (Fin r) → ℂ}
    (hy : filterInProof_5 m (φ ∘ algebraMap F L ∘ κ) (φ ∘ ξ) η f) (no : ∀ᶠ n in atTop, ∀ z, z = Sum.elim (φ ∘ algebraMap F L ∘ y) (pre (φ ∘ algebraMap F L ∘ e) n) →
      ¬ ((∃ A ≠ 0, subringMvPolynomial_2 n z A ∧ eval (fun l => f (some l) / f none) A = 0) ∨ ∃ o, PbImpl n z η m (f o))) : ∃ x, φ ∘ x = η ∧ GT.GeneralType F (adjoin F (range x)) := by
  obtain ⟨tendstoGtAtTop, m0, pairIdentity, hη, hf⟩ := hy
  obtain ⟨W, χ, η, f, rfl, rfl, hCod, hχ⟩ := derivationEqTop φ κ ξ (fun o => (hη o).2) hf
  have h1 : ∀ c, φ.comp (algebraMap F L) c = χ (algebraMap F W c) := fun c => by rw [hχ]; rfl
  have ind : AlgebraicIndependent F fun i => f (some i) / f none := algebraicIndependent_iff.2 fun A q => by_contra fun u =>
    ((((aMemE F L φ _ y).2 _).2 e relIntermediateField A).and no).exists.elim fun n c =>
      c.2 _ rfl (.inl ⟨_, fun z => u (MvPolynomial.map_injective _ (RingHom.injective _) (z.trans (map_zero _).symm)), c.1, (evalEqMatrix χ h1 _ (fun i => (map_div₀ χ _ _).symm) A).2 q⟩)
  have gt : GT.GeneralType F W := inrGeneralType vEqZero factorialBound hCod (fun o => vanishingIdealIff χ (Sum.forall.2 ⟨fun i => ⟨algebraMap F _ (κ i), (h1 _).symm⟩, fun i => ⟨⟨_, subset_adjoin F _ ⟨i, rfl⟩⟩, rfl⟩⟩) (hη o).1)
    ((_root_.map_ne_zero χ).1 pairIdentity) ind m0 fun fg D isHomogeneousIdentity o => by_contra fun q => by
      obtain ⟨n, hn, c⟩ := ((uniformPoints_30 F W χ _ y s r η m (f o) _ hCod relIntermediateField (mvPolynomialIffValuation F W fg _ _ D isHomogeneousIdentity inferInstance m m0 _ q)).and no).exists
      subst hχ
      exact c _ rfl (.inr ⟨o, hn⟩)
  refine ⟨W.val ∘ η, by rw [hχ]; rfl, ?_⟩
  rw [show adjoin F (range (W.val ∘ η)) = W by rw [range_comp, ← adjoin_map, hCod, ← AlgHom.fieldRange_eq_map, fieldRange_val]]
  exact gt
end

theorem uniformPoints_135 (wd : SmoothHypersurfaces.EffectiveFormImpl.MvPolynomialTotalDegreeCondition_9) (tr : SmoothHypersurfaces.EffectiveFormImpl.HeightTransferImpl) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (factorialBound : UniformBounds.NumberFieldFinrankCondition_2) (uniformBounds_18 : UniformBounds.IntermediateFieldEncardCondition) (isSmoothForm : UniformBounds.IdealMvPolynomialBaseDenData) (grw : UniformPoints.ValAlgCondition) (mvPolynomialIffValuation : UniformPoints.ValuationSubringComapCondition) (aMemE : UniformPoints.AlgebraMapAlgCondition)
    (uniformPoints_30 : UniformPoints.AdjoinRangeCondition_5) : UniformPoints.ProConditionCondition_2 := by
  intro m C N s r e ξ η f
  by_contra no
  replace no := not_exists.1 no
  obtain ⟨Ω, F, L, _, _, _, _, _, _, _, _, _, _, φ, e₀, κ, ξ, he, -, rfl, -, relIntermediateField, hMonomialEqMemHomogeneousSubmodule⟩ := tow (Fin.elim0 : Fin 0 → ℂ) e ξ
  obtain ⟨e, rfl, relIntermediateField⟩ : ∃ e' : ℕ → F, φ ∘ algebraMap F L ∘ e' = e ∧ Algebra.IsAlgebraic (adjoin ℚ (range κ ∪ range e')) F := ⟨_, he, relIntermediateField⟩
  have fg : (⊤ : IntermediateField F L).FG := by
    rw [← hMonomialEqMemHomogeneousSubmodule]
    exact fg_adjoin_of_finite (finite_range ξ)
  choose x hx gt using fun i => ackMembership φ vEqZero factorialBound mvPolynomialIffValuation aMemE uniformPoints_30 κ e relIntermediateField (scalarColumnImage C e i) ξ (η := η i) (f := f i) (m := m) (by_contra fun q => no i ⟨i, le_rfl, .inl q⟩)
    ((eventually_ge_atTop i).mono fun n l z q c => no n ⟨i, l, .inr (by
      subst q
      exact c.imp (fun ⟨A, a, b, d⟩ => ⟨A, a, impAlg (valuationStrictBound grw _ _) b, d⟩) fun ⟨o, b⟩ => .inl ⟨o, impAlgGrw (valuationStrictBound grw _ _) b⟩)⟩)
  obtain ⟨i, j, ne, eq, h⟩ := fin x (uniformBounds_18 F L fg) gt fun W => isSmoothForm F L W fg
  obtain ⟨T, hT⟩ := (eventually_all.2 fun o => (atTopElim φ wd grw (eq.ge (subset_adjoin F _ (mem_range_self o)))).and (atTopElim φ wd grw (eq.le (subset_adjoin F _ (mem_range_self o))))).exists
  have al : ∀ c : F, ∀ᶠ n in atTop, AlgImpl n (pre (φ ∘ algebraMap F L ∘ e) n) (φ (algebraMap F L c)) := fun c =>
    (((grw F _ κ c).2 e).2 (relIntermediateField.isAlgebraic c)).mono fun n q => ((tr _ F ℂ (φ.comp (algebraMap F L)) 0 n 0 (pre e n)).1 c).2 (valuationStrictBound grw _ _ _ q)
  have h' : ∀ᶠ n in atTop, η i = η j ∨ ∃ P, subringMvPolynomial_2 n (pre (φ ∘ algebraMap F L ∘ e) n) P ∧ eval (η i) P = 0 ∧ eval (η j) P ≠ 0 := by
    rcases h with h | ⟨P, a, b⟩
    · exact .of_forall fun _ => .inl (by rw [← hx, ← hx, h])
    · have ev := fun i => evalEqMatrix φ (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) (x i) (z := η i) (fun o => (congrFun (hx i) o).symm) P
      exact (((aMemE F L φ _ κ).2 _).2 e relIntermediateField P).mono fun n c => .inr ⟨_, impAlg (valuationStrictBound grw _ _) c, (ev i).2 a, mt (ev j).1 b⟩
  obtain ⟨n, ⟨⟨li, valuationEqMatrix⟩, locInProof_64, hn⟩, q, a0, tMembership⟩ := ((((eventually_ge_atTop i).and (eventually_ge_atTop j)).and ((eventually_ge_atTop T.card).and h')).and
    ((eventually_all.2 fun o => (hT o).1.and (hT o).2).and ((al 0).and ((eventually_all_finset T).2 fun c _ => al c)))).exists
  obtain ⟨a, t, p, u⟩ := UniformPoints.LiftsIffCoeffsSubsetRangeTheory.mvPolynomialIdentity_6 T locInProof_64
  refine no n ⟨i, li, .inr (.inr (.inr ⟨j, valuationEqMatrix, ne, ⟨φ ∘ algebraMap F L ∘ a, fun l => ?_, fun o => ?_⟩, hn⟩))⟩
  · show AlgImpl n _ (φ (algebraMap F L (a l)))
    exact (u l).elim (fun z => by rw [z]; exact a0) (tMembership _)
  · rw [← hx i, ← hx j]
    exact ⟨(q o).1 a t p, (q o).2 a t p⟩
end UniformPoints.RangeCompFgTopIffTheory
