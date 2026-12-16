module
public import P.BombieriLangHeights.ExplicitHeights.AddBound
public import P.EffectiveVojtaInequality.UltrafilterFrames.NeIffCastNeZero
public import P.EffectiveVojtaInequality.UltrafilterFrames.FinrankIdentityFinitePlace

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.LiftLangCondition
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.PairForm

private theorem logHeightBound_70 {G' : ℕ → ℕ} {g : ℕ} {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : Specialises P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.heightOneSpectrumValuation y +
      (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
        (m * (Real.log |(discr F : ℝ)| / finrank ℚ F) + G' (g + finrank ℚ F)) := by
  have hzeroImpl : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [hzeroImpl, logHeight_zero, zero_div]
  have := (finrankIdentityFinitePlace P F y).2.1
  have := logHeight_nonneg y
  have := logNonneg F
  positivity

theorem exceptionalLeLogHeight_2 {G G' : ℕ → ℕ}
    (hL : Lift G G') (logHeightInProof_12 : SizeCalculus.ModelCondition G) (typCondition_2 : Field.FamGenCondition G) (logHeightInProof_16 : PairQuotOfSizeCondition_2 G)
    (posLogInProof_3 : EffectiveLogDerivatives.mvPolynomialMatrix.PairCardCondition_2 G)
    (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K) (hD : HeightBounds.ArithmeticEffectiveFormCondition P T)
    (hB : QuotOfSizeMatrixDetCondition g P T m k f)
    (hF : TagMatrixIccData g P m k f) (hq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : Specialises P.x y) :
    Exceptional (G' (g + finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
      m * P.heightOneSpectrumValuation y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
        (m * (Real.log |(discr F : ℝ)| / finrank ℚ F) + G' (g + finrank ℚ F)) := by
  classical
  have hG := hL.1
  set d := finrank ℚ F
  obtain ⟨hb1, hb2, coeffInProof_53, realInProof_35⟩ := addBound_348 hL g d
  by_cases hf : f = 0
  · exact Or.inr (logHeightBound_70 hf hq F y hy)
  have logHeightInProof_8 := hB.1
  have hmgImpl : m ≤ g := by have := hB.2.1; omega
  obtain ⟨n, R, u, comapBound_17, hnR, hBounds_2, hBounds_3, hR, hu, hJImpl, hBounds⟩ := logHeightInProof_16 g P T m k N f hf hD hB hF
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (addBound_4 hG g)
  have hg₂ : g ≤ G g + d := hg₁.trans (Nat.le_add_right _ _)
  obtain ⟨hBoundedDegree_2, hBoundedDegree_3, hLeAddLeftGtMemUnionRight⟩ := posLogInProof_3 (G g + d) P T (Fin n) u (boundedDegree_9 hg₂ logHeightInProof_8) hD
    (by rw [Fintype.card_fin]; omega) (fun β i => quotOfSize hg₂ (hu β i)) hJImpl
  let E : FieldCharZeroCharZeroQuotData := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := logHeightInProof_8.2.1 }
  have liftInProof_38 : G g + d ≤ G (G g + d) := (Nat.le_add_right _ 2).trans (addBound_4 hG _)
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (logHeightInProof_8.2.1.injective.of_comp)
  have hM : P.M + 1 ≤ G g := by have := logHeightInProof_8.1; have := addBound_4 hG g; omega
  have finInfLeD : E.FamImpl (G g + G (G g + d)) P.x :=
    ⟨by simp only [E, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega,
      fun l => algOfSize (by omega) (logHeightInProof_8.2.2.1 l)⟩
  have naturalInProof_44 : FormsNcardCondition (G g + G (G g + d)) E.y (comapBound_17 ∪ hBoundedDegree_2) := by
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add hBounds_2.1 hBoundedDegree_3.1), fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact algOfSize (by omega) (hBounds_2.2 a ha)
    · exact algOfSize (by omega) (hBoundedDegree_3.2 a ha)
  obtain ⟨h, hCardEqBy_2, listHeightLog, hBounds_4⟩ := typCondition_2 E _ (Fin (P.M + 1)) P.x (comapBound_17 ∪ hBoundedDegree_2) finInfLeD P.hIntermediateFieldEqTop naturalInProof_44
  by_cases hyh : aeval y h = 0
  · have hgEImpl : g ≤ G (G g + G (G g + d)) :=
      (hg₁.trans (Nat.le_add_right _ _)).trans ((Nat.le_add_right _ 2).trans (addBound_4 hG _))
    obtain ⟨H, hH0, independentInProof_2, cardFinset⟩ := logHeightInProof_12.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g + d)))
      (Fin (P.M + 1)) P.x T h rfl (fun l => algOfSize hgEImpl (logHeightInProof_8.2.2.1 l)) hCardEqBy_2 listHeightLog
    exact Or.inl ⟨H, hH0, boundedDegree hb2 independentInProof_2, cardFinset F y hy hyh⟩
  obtain ⟨z, hHbmax, hzx⟩ := hBounds_4 F y hy hyh
  have hvalImpl : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases hLeAddLeftGtMemUnionRight F z (Nat.le_add_left _ _) (fun a ha => hHbmax a (Finset.mem_union_right _ ha))
    with hE | flatAlgebraMap
  · refine Or.inl (exceptionalInProof hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, hJz, hDistLeO, hgzImpl, valuationSubringInProof_10, finitePlace_19, hlowerEq⟩ :=
    hBounds F z (fun a ha => hHbmax a (Finset.mem_union_left _ ha))
  rw [hvalImpl] at hlowerEq hgzImpl
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := neIffCastNeZero F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ valuationSubringInProof_10 finitePlace_19
    hR hfz hy0 hJz hDistLeO ((finrankIdentityFinitePlace P F y).2.2 hgzImpl) hlowerEq
  have hmem : ∀ i, f i ∈ z.A := fun i => hHbmax _ (Finset.mem_union_left _ (hBounds_3 i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine logHeightBound_4 hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hq i, ← hq j]
      ring
    have hi := mvPolynomialIdentity_16 z P.x hxA (p i)
    have hj := mvPolynomialIdentity_16 z P.x hxA (p j)
    rw [hvalImpl] at hi hj
    rw [← hi.2, ← hj.2, ← algebraMapInProof_2 z hi.1 (hmem j), ← algebraMapInProof_2 z hj.1 (hmem i), hK]
  have hSumGtMatrixDet : ∑ l : Fin m, infinitePlaceMult (fun a => z.val (P.matrixDet (u a)))
      (fun a i => z.val (u a i)) (valuationSubringInProof_10 l) (finitePlace_19 l) ≤
        m * ((1 / ((G g + d : ℕ) + 1) : ℝ) * logHeight y + Real.log |(discr F : ℝ)| +
          (G (G g + d) : ℝ)) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _
      fun l _ => flatAlgebraMap (valuationSubringInProof_10 l) (finitePlace_19 l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hvalImpl] at this
    exact_mod_cast this
  rw [(finrankIdentityFinitePlace P F y).1]
  exact addBound_418 (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) hR
    (by positivity) hpf hS hSumGtMatrixDet (realInProof_35 m hmgImpl) (by exact_mod_cast coeffInProof_53 m R hmgImpl (by omega))

end Arithmetic.ExplicitHeights.LiftLangCondition
