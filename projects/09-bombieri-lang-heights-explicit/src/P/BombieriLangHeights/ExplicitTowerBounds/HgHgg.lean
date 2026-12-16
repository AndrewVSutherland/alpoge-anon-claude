module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.Derivation
public import P.ArithmeticVariants.EtaleCoordinateSystems.SqrtBound

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights
open AbcStatement NumberField Height Module MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition

namespace PairLiftTheory

theorem xLeAdd_4 {X Y A t m R : ℝ} (E : ℝ) (hA : 0 < A) (ht : 0 ≤ t) (h1 : X ≤ A * (1 + Y))
    (h2 : Y ≤ m * t + 1 / (2 * A) * X + R) (hE : 2 * A * m ≤ E) : X ≤ E * t + 2 * A * (1 + R) := by
  have h3 : A * Y ≤ A * (m * t) + X / 2 + A * R := by
    have := mul_le_mul_of_nonneg_left h2 hA.le
    have e : A * (m * t + 1 / (2 * A) * X + R) = A * (m * t) + X / 2 + A * R := by field_simp
    linarith
  have h4 : 2 * A * m * t ≤ E * t := mul_le_mul_of_nonneg_right hE ht
  nlinarith

theorem valueNonneg_40 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.heightOneSpectrumValuation y := by
  unfold Pair.heightOneSpectrumValuation
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

theorem logNonneg_2 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem specialisesLeLogHeight {G : ℕ → ℕ} (hS : LangImpl.PairAlgebraicIndependentCondition_2 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {m : ℕ} {f : Fin (P.n + 1) → P.K} (hf : QuotOfSizeMatrixDetCondition g P T m 0 f)
    (hind : AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) :
    ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
      (∀ i, Bounded (G (2 * g)) (p i) ∧ q * f i = aeval P.x (p i)) ∧
      ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y →
        Exceptional (G (2 * g)) (y ∘ T) ∨
          logHeight y / finrank ℚ F ≤
            G (2 * g) * (1 + (logHeight fun i => aeval y (p i)) / finrank ℚ F) := by
  obtain ⟨p, q, hpq, hy⟩ := hS (2 * g) P T f (boundedDegree_9 (by omega) hf.1) hind
    (fun i => quotOfSize_2 (matrixDetNeZero hf.1) hf.2.2 i 0)
  refine ⟨p, q, hpq, ?_⟩
  intro F _ _ y hy'
  refine (hy F y hy').imp id fun h => ?_
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hd]
  calc logHeight y ≤ (G (2 * g) : ℝ) * ((finrank ℚ F : ℝ) + logHeight fun i => aeval y (p i)) := h
    _ = (G (2 * g) : ℝ) * (1 + (logHeight fun i => aeval y (p i)) / finrank ℚ F) * finrank ℚ F := by
      field_simp

theorem finrankBound_16 {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) :
    ∃ g', g' + 1 = 2 * G (2 * g) ∧ g ≤ g' ∧ G (2 * g) ≤ g' := by
  have h1 := powBoundInProof_195 hG (2 * g)
  have h2 := mulBoundInProof_125 hG (2 * g)
  exact ⟨2 * G (2 * g) - 1, by omega, by omega, by omega⟩

theorem hgHgg_2 {G G' : ℕ → ℕ} (hL : Lift G G') (hS : LangImpl.PairAlgebraicIndependentCondition_2 G)
    (hV : RegularConditionCondition G) : RegularCondition G' := by
  intro g P T m f distCone hLinearIndependentGt hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := specialisesLeLogHeight hS distCone hind
  obtain ⟨g', hg', hgg', hLtOfLeOfLtIdentity_6⟩ := finrankBound_16 hL.1 g
  have hmgImpl : m ≤ g := by have := distCone.2.1; omega
  obtain ⟨e1, e2, -, -, e5, e6⟩ := sqrtBound (d := finrank ℚ F) hL hmgImpl hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (exceptionalInProof e1 hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (hsizeExceptional hgg' distCone) (hframeInProof hgg' hLinearIndependentGt)
      (fun i => boundedDegree hLtOfLeOfLtIdentity_6 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl (exceptionalInProof e2 hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := powBoundInProof_195 hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (xLeAdd_4 (G' g) hA (valueNonneg_40 P y) hX hY (by exact_mod_cast e5)).trans ?_
  have hL0Impl := logNonneg_2 F
  have hFinrankEqBy_20 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast e6
  have h7 := mul_le_mul_of_nonneg_right hFinrankEqBy_20 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have h8Impl : (0 : ℝ) ≤ G (2 * g) * Real.log |(discr F : ℝ)| := mul_nonneg hA.le hL0Impl
  nlinarith

theorem hgHgg_3 {G G' : ℕ → ℕ} (hL : Lift G G') (hS : LangImpl.PairAlgebraicIndependentCondition_2 G)
    (hV : PairMvPolynomialCondition G) : RegularPairCondition G' := by
  intro g P T m f distCone hLinearIndependentGt hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := specialisesLeLogHeight hS distCone hind
  obtain ⟨g', hg', hgg', hLtOfLeOfLtIdentity_6⟩ := finrankBound_16 hL.1 g
  have hmgImpl : m ≤ g := by have := distCone.2.1; omega
  obtain ⟨-, -, e3Impl, e4, e5, e6⟩ := sqrtBound (d := finrank ℚ F) hL hmgImpl hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (exceptionalInProof (show G (2 * g) ≤ atSum G' g (finrank ℚ F) from e3Impl) hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (hsizeExceptional hgg' distCone) (hframeInProof hgg' hLinearIndependentGt)
      (fun i => boundedDegree hLtOfLeOfLtIdentity_6 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl
      (exceptionalInProof (show atSum G g' (finrank ℚ F) ≤ atSum G' g (finrank ℚ F) from e4) hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := powBoundInProof_195 hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (xLeAdd_4 (G' g) hA (valueNonneg_40 P y) hX hY (by exact_mod_cast e5)).trans ?_
  have hd : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| / finrank ℚ F :=
    div_nonneg (logNonneg_2 F) (Nat.cast_nonneg _)
  have hMulIdentity_74 : (2 * G (2 * g) * m : ℝ) ≤ G' g := by exact_mod_cast e5
  have hFinrankEqBy_20 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast e6
  have h7 := mul_le_mul_of_nonneg_right hMulIdentity_74 hd
  nlinarith

end PairLiftTheory

open PairLiftTheory

theorem hgHgg : LiftLangCondition_2 := fun _ _ hL hS => ⟨hgHgg_2 hL hS, hgHgg_3 hL hS⟩

end Arithmetic.ExplicitHeights
