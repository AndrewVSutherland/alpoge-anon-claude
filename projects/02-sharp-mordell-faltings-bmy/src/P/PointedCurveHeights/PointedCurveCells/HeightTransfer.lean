import P.PointedCurveHeights.MarkedCurveCells.TableLinear
import P.PointedCurveHeights.PointedCurveCells.MatrixNthLePow
import P.PointedCurveHeights.PointedCurveCells.PowStrictBound
import P.PointedCurveHeights.PointedCurveCells.CardBound
import P.PointedCurveHeights.PointedCurveCells.SurjectiveAeval
import P.PointedCurveHeights.PointedCurveCells.CoeffConditionLeRfl
import P.PointedCurveHeights.PointedCurveNormalForms.Preimage

noncomputable section

open MvPolynomial Arithmetic.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable
open GenusImpl GenusImpl.NormalForms GenusImpl.PointedCurveCells
open HahnSeries (single)

variable {g : ℕ}

section Maps

variable {A A' : Type} [CommRing A] [CommRing A']

private theorem hahnSeriesCoeffSumEq_2 (C : MvPolynomialPolynomialConstBallData A g) (ρ : A →+* A') {a : ℕ} (b : Fin a → A) :
    (C.map ρ).instMulIdentityCard (ρ ∘ b) = (C.instMulIdentityCard b).map ρ := by
  ext n
  simp [MvPolynomialPolynomialConstBallData.instMulIdentityCard, MvPolynomialPolynomialConstBallData.map, HahnSeries.coeff_sum, HahnSeries.coeff_smul, map_sum]

private theorem minpolyMembership (rootIff : NormedAddCommGroupInnerProduct_4) (ρ : A →+* A') {a : ℕ} (ha : 0 < a) (hu : IsUnit (a : A))
    {y : A⸨X⸩} (hy : CoeffCondition_2 a y) {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : CoeffCondition_4 1 Φ)
    (hSingleIdentity : Φ y = single (-(a : ℤ)) 1) {Ψ : A'⸨X⸩ ≃ₐ[A'] A'⸨X⸩} (hΨ : CoeffCondition_4 1 Ψ)
    (hahnSeries_9 : Ψ (y.map ρ) = single (-(a : ℤ)) 1) : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ := by
  obtain ⟨Φ', latticeInProof_18, hcomm⟩ := (((rootIff.genusInProof_2 A).2 1).2 Φ hΦ).2.2.1 A' ρ
  rw [map_one] at latticeInProof_18
  have hmonImpl : CoeffCondition_2 a (y.map ρ) :=
    ⟨by simp [HahnSeries.map_coeff, hy.1], fun n hn => by simp [HahnSeries.map_coeff, hy.2 n hn]⟩
  have hu' : IsUnit (a : A') := by simpa using hu.map ρ
  have h1 : Φ' (y.map ρ) = single (-(a : ℤ)) 1 := by
    rw [hcomm, hSingleIdentity, BaseChange.singleIdentity_28, map_one]
  have := (rootIff.root A' a (y.map ρ) ha hu' hmonImpl).unique ⟨hΨ, hahnSeries_9⟩ ⟨latticeInProof_18, h1⟩
  intro z
  rw [this, hcomm]

private theorem isUnitInProof_16 (hg : 0 < g) {t : A} (ht : (small g : A) * t = 1) :
    IsUnit ((2 * g : ℕ) : A) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (4 * g + 2))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < 2 * g) hle
  have hu : IsUnit ((small g : ℕ) : A) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  rw [small, hk, Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

private theorem aevalIdentity_351 {κ V R : Type} [CommRing R] (γ : κ → A) (e : κ → V) (v : V → R)
    (φ : A →+* R) (h : ∀ k, φ (γ k) = v (e k)) (Q : MvPolynomial κ ℤ) :
    aeval v (rename e Q) = φ (aeval γ Q) := by
  rw [aeval_rename]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, h]

end Maps

private theorem smallBound (g : ℕ) :
    small g ^ (ex^[20 * (5 * g + 2) + 8] g * (ex^[20 * (5 * g + 2) + 8] g + 1) + 1) ≤ 2 ^ powLeAck_2 g ∧
      (ex^[20 * (5 * g + 2) + 8] g * (ex^[20 * (5 * g + 2) + 8] g + 1) + 1) * (small g + 1) ≤ powLeAck_2 g := by
  set s := ex^[20 * (5 * g + 2) + 8] g with hs
  set A := ex s with hA
  have sq : ∀ n : ℕ, (n + 2) ^ 2 ≤ ex n := fun n => by
    unfold ex
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hB : s * (s + 1) + 1 ≤ A := by
    have := sq s
    nlinarith
  have hsmImpl : small g ≤ A := by
    refine (NthLtOfLtCountAndIffRightIffImpTheory.smallLePow_3 g).trans ?_
    have : ex^[3] g ≤ ex^[20 * (5 * g + 2) + 9] g := NthLtOfLtCountAndIffRightIffImpTheory.powLeMul_15 (by omega) g
    rwa [show 20 * (5 * g + 2) + 9 = 1 + (20 * (5 * g + 2) + 8) by omega, Function.iterate_add_apply] at this
  have hIntegrableGtMul_2 : ex A < powLeAck_2 g := by
    have e : ex A = ex^[20 * (5 * g + 2) + 10] g := by
      rw [hA, hs, show 20 * (5 * g + 2) + 10 = 20 * (5 * g + 2) + 8 + 1 + 1 by omega,
        Function.iterate_succ_apply' ex (20 * (5 * g + 2) + 8 + 1) g, Function.iterate_succ_apply' ex (20 * (5 * g + 2) + 8) g]
    rw [e]
    exact StrictMonoNatOfLtSuccIterateZeroTheory.powStrictBound_8 (by omega)
  constructor
  · calc small g ^ (s * (s + 1) + 1) ≤ A ^ A :=
          (Nat.pow_le_pow_left hsmImpl _).trans (Nat.pow_le_pow_right (by have := sq s; nlinarith) hB)
      _ ≤ (A + 2) ^ (A + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ = ex A := rfl
      _ ≤ powLeAck_2 g := hIntegrableGtMul_2.le
      _ ≤ 2 ^ powLeAck_2 g := Nat.lt_two_pow_self.le
  · calc (s * (s + 1) + 1) * (small g + 1) ≤ A * (A + 1) := Nat.mul_le_mul hB (by omega)
      _ ≤ (A + 2) ^ 2 := by nlinarith
      _ ≤ ex A := sq A
      _ ≤ powLeAck_2 g := hIntegrableGtMul_2.le

theorem heightTransfer_3 : HeightTransferCondition := by
  intro coreInProof_3 g N S co hg hS hcoImpl hrange
  obtain ⟨U, _, t, LinearIndependentEvalCondition, ht, hCuImpl, hHsurjHuniv, hsurj, huniv, hbdImpl⟩ := coreInProof_3.aevalEqAlgebraMap g N S co hg hS hrange
  have rootIff := coreInProof_3.cells.rootIff
  let ιB : U →+* MvPolynomial (Fin (2 * g)) U := MvPolynomial.C
  let CardBoxCondition := LinearIndependentEvalCondition.map ιB
  have hCB : CardBoxCondition.IsAdmissibleImpl := BaseChange.isAdmissibleInProof_2 ιB hCuImpl
  have htBImpl : (small g : MvPolynomial (Fin (2 * g)) U) * ιB t = 1 := by
    rw [← map_natCast ιB, ← map_mul, ht, map_one]
  have hMvPolynomialIdentity_61 : CoeffCondition_2 (2 * g) (CardBoxCondition.instMulIdentityCard (X : Fin (2 * g) → MvPolynomial (Fin (2 * g)) U)) :=
    CoprimeMulRightAddRightCoprimeOneTheory.coeffCondition_8 hCB le_rfl _
  obtain ⟨hRootIffRoot_2, ⟨hGraphMorphismToAffineSpaceDistinct, hRootIffRoot⟩, -⟩ := rootIff.root _ (2 * g) (CardBoxCondition.instMulIdentityCard X) (by omega) (isUnitInProof_16 hg htBImpl) hMvPolynomialIdentity_61
  let γ₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → MvPolynomial (Fin (2 * g)) U :=
    Sum.elim (fun p => ιB (LinearIndependentEvalCondition.imLmEqReLm co p)) (Sum.elim X fun _ => ιB t)
  have hMvPolynomialEqBy_18 : Function.Surjective (aeval γ₀ : MvPolynomial _ ℤ → MvPolynomial (Fin (2 * g)) U) := by
    refine InvSelfMulInvSelfTheory.surjectiveAeval γ₀
      (Sum.elim (fun o : Option (Fin N) => o.elim (Sum.inr (Sum.inr 0)) Sum.inl) fun h => Sum.inr (Sum.inl h)) ?_
      (InvSelfMulInvSelfTheory.surjectiveAeval_2 (W := Fin (2 * g)) hsurj)
    funext x
    rcases x with (_ | p) | h <;> rfl
  obtain ⟨measureInProof_22, hDivPosIdentity_3, linkInProof_2, hCoreNorm⟩ := coreInProof_3.norm.1 _ _ γ₀ hMvPolynomialEqBy_18
  have oneLeExpExp := (NthLtOfLtCountAndIffRightIffImpTheory.matrixNthLePow coreInProof_3.valuationLePow coreInProof_3.root LinearIndependentEvalCondition hg hCuImpl t ht co hbdImpl ιB X measureInProof_22 hRootIffRoot_2 hDivPosIdentity_3
    (linkInProof_2 (Sum.inr (Sum.inr 0))) (fun p => linkInProof_2 (Sum.inl p)) (fun h => linkInProof_2 (Sum.inr (Sum.inl h))) hGraphMorphismToAffineSpaceDistinct hRootIffRoot S).1
  set s := ex^[20 * (5 * g + 2) + 8] g with hs
  set B := s * (s + 1) + 1 with hBdefImpl
  have hP : ∀ l j : ℕ, ∃ P : MvPolynomial (Fin N ⊕ Fin (2 * g) ⊕ Fin 1) ℤ, Bounded B P ∧
      (l ≤ 4 * g + 1 → aeval γ₀ P = (hRootIffRoot_2 (CardBoxCondition.f l)).coeff (-(j : ℤ))) := by
    intro l j
    by_cases hl : l ≤ 4 * g + 1
    · have hB := oneLeExpExp l hl
      by_cases hj : j ≤ s
      · obtain ⟨P, hPb, hPe⟩ := hCoreNorm ((hRootIffRoot_2 (CardBoxCondition.f l)).coeff (-(j : ℤ))) (s * (s + 1)) (by
          have h2 := hB.2 (s - j)
          rw [show ((s - j : ℕ) : ℤ) - s = -(j : ℤ) by omega] at h2
          exact h2.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))))
        exact ⟨P, hPb, fun _ => hPe⟩
      · refine ⟨0, SupportMulXAddRightEmbeddingApplyTheory.boundedDegreeMvPolynomial_3 _, fun _ => ?_⟩
        rw [map_zero, hB.1 _ (by omega)]
    · exact ⟨0, SupportMulXAddRightEmbeddingApplyTheory.boundedDegreeMvPolynomial_3 _, fun h => absurd h hl⟩
  choose P hPb hPe using hP
  let e : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Option (Fin N ⊕ Fin (2 * g)) :=
    Sum.elim (fun p => some (Sum.inl p)) (Sum.elim (fun h => some (Sum.inr h)) fun _ => none)
  have he : Function.Injective e := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e] at hh ⊢
    · exact hh
    · exact hh
    · exact Subsingleton.elim i i'
  choose T hEqInProof_35 hT using fun l j =>
    coreInProof_3.norm.2 (Fin N ⊕ Fin (2 * g)) (small g) B (rename e (P l j)) (SupportMulXAddRightEmbeddingApplyTheory.boundedDegreeRename he (hPb l j))
  obtain ⟨hpowImpl, hsize⟩ := smallBound g
  refine ⟨B, T, hpowImpl, fun l j => SupportMulXAddRightEmbeddingApplyTheory.boundedDegree hsize (hEqInProof_35 l j), ?_⟩
  intro L R _ _ _ ρ C b Φ hC hΦ hSingleIdentity l hl j
  obtain ⟨hcoverAdm, -, shortInProof_3, hExpSymNonneg⟩ := hC
  have hsmImpl : (small g : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  obtain ⟨ρ₀, rfl⟩ := huniv L C hsmImpl hcoverAdm shortInProof_3 hExpSymNonneg
  let κ : MvPolynomial (Fin (2 * g)) U →+* R := eval₂Hom (ρ.comp ρ₀) b
  have hEvalIdentity_35 : κ ∘ X = b := funext fun h => eval₂Hom_X' _ _ h
  have hEvalIdentity_17 : ∀ x, κ (ιB x) = ρ (ρ₀ x) := fun x => eval₂Hom_C _ _ x
  have hWittVectorEqToRingHom : CardBoxCondition.map κ = (LinearIndependentEvalCondition.map ρ₀).map ρ := by
    show MvPolynomialPolynomialConstBallData.mk _ _ = MvPolynomialPolynomialConstBallData.mk _ _
    congr 1
    funext i
    ext n
    simp [CardBoxCondition, MvPolynomialPolynomialConstBallData.map, HahnSeries.map_coeff, hEvalIdentity_17]
  have hfnImpl : (CardBoxCondition.instMulIdentityCard X).map κ = ((LinearIndependentEvalCondition.map ρ₀).map ρ).instMulIdentityCard b := by
    rw [← hahnSeriesCoeffSumEq_2 CardBoxCondition κ X, hEvalIdentity_35, hWittVectorEqToRingHom]
  have hcomm := minpolyMembership rootIff κ (by omega) (isUnitInProof_16 hg htBImpl) hMvPolynomialIdentity_61 hGraphMorphismToAffineSpaceDistinct hRootIffRoot hΦ (by rw [hfnImpl]; exact hSingleIdentity)
  have hf : ((LinearIndependentEvalCondition.map ρ₀).map ρ).f l = (CardBoxCondition.f l).map κ := by rw [← hWittVectorEqToRingHom]; rfl
  have normAddLe : (small g : R) * ρ (ρ₀ t) = 1 := by
    rw [← map_natCast ρ, ← map_natCast ρ₀, ← map_mul, ← map_mul, ht, map_one, map_one]
  rw [hT l j R _ _ normAddLe, hf, hcomm, HahnSeries.map_coeff, ← hPe l j hl]
  congr 1
  refine aevalIdentity_351 γ₀ e _ κ ?_ (P l j)
  rintro (p | h | i)
  · exact hEvalIdentity_17 _
  · exact eval₂Hom_X' _ _ h
  · exact hEvalIdentity_17 _

end Arithmetic.MilnorWood.MarkedCurves.ProofTable
