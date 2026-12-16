import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.SmallHeightTwists.FinsuppAntidiagEvalEq
import P.ShafarevichVarieties.AlternantForms.Mono
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces
namespace ProjectiveVarieties
open InjectiveOfMapAlgebraMapZeroExistTheory

theorem InjectiveOfMapAlgebraMapZeroExistTheory.memSupportIffCoeffSum {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : elimInr_3 s N d → A) (y : elimInr_3 s N d → B) (h : ∀ i, f (x i) = y i) :
    map f (elimInrMonomial x) = elimInrMonomial y := by
  unfold elimInrMonomial
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [map_monomial, h]

theorem InjectiveOfMapAlgebraMapZeroExistTheory.evalEqSuccAbove (k : ElimInrCoeffCondition) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : elimInr_3 s N d → A) (y : elimInr_3 s N d → B)
    (h : ∀ i, f (x i) = y i) : toAffinePoint f (valueEqZero_11 d (elimInrMonomial x)) = valueEqZero_11 d (elimInrMonomial y) := by
  obtain ⟨e, -, he⟩ := (k s N d).1
  funext β
  refine MvPolynomial.ext _ _ fun α => ?_
  unfold toAffinePoint
  rw [coeff_map, he, he, ← memSupportIffCoeffSum f x y h, coeff_map]

theorem smoothHypersurfacesLam : InrGtFlowData → SmoothHypersurfaces.CharZeroValuationSubringCondition → IsDomainCharZeroCondition → IsDomainIsLocalRingCondition_2 → NumberFieldCharZeroCondition_7 → lamInProof := by
  intro k ilImpl gg finsuppAntidiagIffDegree st s N n d a b r
  obtain ⟨c, hc⟩ := st (elimInr_3 s N d) (fun c L _ _ y => ∀ H : ℝ, Module.finrank ℚ L ≤ r → 1 ≤ H → ArithmeticActionMvPolynomial n d a b (elimInrMonomial y) → (∀ α, DerivationMvPolynomialCondition H (y α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, O.valuation (D : L) = 1 → SubgroupConditionIdealCondition n d a b O (elimInrMonomial y))
    (fun c c' l L _ _ y h H h1 h2 h3 h4 => (h H h1 h2 h3 h4).imp fun D p => ⟨p.1, p.2.1.trans (mono h2 l l), p.2.2⟩) fun K _ _ x hx => by
      obtain ⟨A₀, _, _, _, _, _, π, injectiveIdentity, p1, p2⟩ := algebraMapIdentity x hx
      have ne : ∀ P, π P ≠ 0 → aeval x (map (algebraMap ℤ ℚ) P) ≠ 0 := fun P h => by
        rw [aeval_map_algebraMap, ← p1]
        exact (map_ne_zero_iff _ (IsFractionRing.injective A₀ K)).2 h
      have rel : ∀ (L : Type) [Field L] [NumberField L] (y : elimInr_3 s N d → L), (∀ P : MvPolynomial (elimInr_3 s N d) ℚ, aeval x P = 0 → aeval y P = 0) →
          ∀ P : MvPolynomial (elimInr_3 s N d) ℤ, aeval x P = 0 → aeval y P = 0 := fun L _ _ y h P e =>
        (aeval_map_algebraMap ℚ y P).symm.trans (h _ ((aeval_map_algebraMap ℚ x P).trans e))
      have x0 : ∀ i, algebraMap A₀ K (π (X i)) = x i := fun i => (p1 _).trans (aeval_X _ _)
      by_cases g : ArithmeticActionMvPolynomial n d a b (elimInrMonomial x)
      swap
      · obtain ⟨u, u0, hu⟩ := gg s N n d a b A₀ K (elimInrMonomial fun i : elimInr_3 s N d => π (X i)) ((k.aevalInProof s N A₀ 0).2.2.2.2.1 d _).1
        obtain ⟨P, rfl⟩ := injectiveIdentity u
        refine ⟨_, 0, ne P u0, fun L _ _ y h1 h2 H _ _ h3 _ => (g ?_).elim⟩
        obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
        rw [aeval_map_algebraMap, ← hφ] at h2
        rw [← memSupportIffCoeffSum φ (fun i => π (X i)) y fun i => (hφ _).trans (aeval_X _ _)] at h3
        rw [← memSupportIffCoeffSum _ _ x x0]
        exact hu L φ h2 h3
      obtain ⟨T₁, f₁, t₁⟩ := k.hMap_13 N n d a b K _ _ g.nice.1
      obtain ⟨T₂, f₂, t₂⟩ := k.hMap_149 N K _ _ g.nice.2.1
      obtain ⟨α₀, a0⟩ : ∃ α, x α ≠ 0 := by_contra fun h => g.ne (Finset.sum_eq_zero fun α _ => by
        rw [not_not.1 fun e => h ⟨α, e⟩, monomial_zero])
      obtain ⟨u, u0, A, _, j, e, e1, e2, e3Impl, e4⟩ := detLog A₀ (insert (x α₀)⁻¹ (T₁ ∪ T₂)) ((f₁.union f₂).insert _)
      obtain ⟨P, rfl⟩ := injectiveIdentity u
      have x1 : ∀ i, e (j (π (X i))) = x i := fun i => (e3Impl _).trans (x0 i)
      have fa := t₁ A e _ e1 (fun t m => e2 (Or.inr (Or.inl m))) (evalEqSuccAbove k.valueEqZero_11 e _ x x1)
      have sp := t₂ A e _ e1 (fun t m => e2 (Or.inr (Or.inr m))) (evalEqSuccAbove k.valueEqZero_11 e _ x x1)
      obtain ⟨v, hvImpl⟩ := e2 (Set.mem_insert _ _)
      have un : j (π (X α₀)) * v = 1 := e1 (by rw [map_mul, x1, hvImpl, map_one, mul_inv_cancel₀ a0])
      obtain ⟨c, hc⟩ := valuationLePow P
      obtain ⟨c', hc'⟩ := ackBound c r
      refine ⟨_, c', ne P u0, fun L _ _ y h1 h2 H hr hH _ h4 => ?_⟩
      rw [aeval_map_algebraMap] at h2
      obtain ⟨B, B1Impl, B2Impl, MatrixDetCondition⟩ := hc' H hH
      have hB : ∀ ι : L →+* ℂ, ‖ι (aeval y P)‖ ≤ B := fun ι => by
        rw [contDiffAtEqFderiv_2]; exact (hc _ H hH fun i => (h4 i).2 ι).trans B2Impl
      obtain ⟨D, D0Impl, ⟨z, z1Impl, z2Impl⟩, D1⟩ := SmoothHypersurfaces.SpanBoundArithmeticActionCondition.idealEqLog hr (int (fun i => (h4 i).1) P) h2 B1Impl hB
      obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
      refine ⟨D, D0Impl, ((D1 ι).trans (mul_le_mul_of_nonneg_right (hB ι) (pow_nonneg (zero_le_one.trans B1Impl) r))).trans MatrixDetCondition, fun O hO => ?_⟩
      have mem : ∀ w : L, IsIntegral ℤ w → w ∈ O := fun w h =>
        (ilImpl.1 L 1 w one_pos).2 ⟨0, by rw [pow_zero, one_mul]; exact h⟩ O (by rw [Nat.cast_one, map_one])
      obtain ⟨y', hy⟩ : ∃ y' : elimInr_3 s N d → O, ∀ i, O.subtype (y' i) = y i := ⟨fun i => ⟨y i, mem _ (h4 i).1⟩, fun _ => rfl⟩
      have ev : ∀ Q : MvPolynomial (elimInr_3 s N d) ℤ, O.subtype (aeval y' Q) = aeval y Q := fun Q => by rw [contDiffAtEqFderiv_2, funext hy]
      obtain ⟨φ, hφ⟩ := p2 O y' fun Q q => O.subtype_injective ((ev Q).trans ((rel L y h1 Q q).trans (map_zero _).symm))
      obtain ⟨ψ, hψ⟩ := e4 O φ (by
        rw [z2Impl, ← ev] at hO
        rw [hφ]
        exact mvPolynomialIdentity O _ ⟨z, mem z z1Impl⟩ hO)
      have y1Impl : ∀ i, ψ (j (π (X i))) = y' i := fun i => (hψ _).trans ((hφ _).trans (aeval_X _ _))
      obtain ⟨g1, -, -, g2⟩ := (k.gen N A _ (valueEqZero_11 d (elimInrMonomial fun i : elimInr_3 s N d => j (π (X i))))).2.2.2 O ψ
      have fa' := g2 n d a b fa
      have hEqInProof_40 := ((k.sat N A _).2.2.2.2.2.2 O ψ).2.2.2.1 sp
      rw [← g1] at hEqInProof_40
      rw [evalEqSuccAbove k.valueEqZero_11 ψ _ y' y1Impl] at fa' hEqInProof_40
      have om : ∀ t : O, O.subtype t ∈ O ∧ (IsUnit t → O.valuation (O.subtype t) = 1) := fun t => ⟨t.2, (O.valuation_eq_one_iff t).1⟩
      refine ⟨⟨fun α => ?_, α₀.1, ?_⟩, gen (valueEqZero_11 d (elimInrMonomial y')), ?_, finsuppAntidiagIffDegree N _ O _ _ fa'.2.1 hEqInProof_40, fa'.2.2⟩
      · rw [← memSupportIffCoeffSum O.subtype y' y hy, coeff_map]
        exact (om _).1
      · rw [((k.aevalInProof s N L 0).2.2.2.2.1 d y).2, ← hy]
        exact (om _).2 (IsUnit.of_mul_eq_one (ψ v) (by rw [← y1Impl, ← map_mul, un, map_one]))
      · unfold colLeSpan
        rw [← ((k.gen N O _ (valueEqZero_11 d (elimInrMonomial y'))).2.2.2 L O.subtype).1, evalEqSuccAbove k.valueEqZero_11 O.subtype y' y hy]
  refine ⟨c, fun L _ _ F H h1 h2 h3 h4 => ?_⟩
  have e := ((k.aevalInProof s N L F).2.2.2.1 d h3.valueEqZero_17).2.2.2
  have := hc L (fun α : elimInr_3 s N d => F.coeff α.1) H h1 h2 (by rwa [e]) fun α => h4 α.1
  rwa [e] at this

end ProjectiveVarieties
