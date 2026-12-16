import P.NumberFieldHouses.GaussianGeometryEstimates.SupportMonomialBelowCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesSupportMonomialCondition_5

theorem finrankBoundIdentity_10 (A : SubmoduleMaskElimMaskData) (π : A.PrImpl) {ι κ : Type} (t : Matrix κ ι ℤ) :
    (intMatrixCast (𝓞 A.F) t).map π.finrankBound = intMatrixCast _ t := by
  ext k i
  simp

theorem matrixIdentity_108 (A : SubmoduleMaskElimMaskData) {ι κ : Type} (t : Matrix κ ι ℤ) : mvPolynomialFractionRing (intMatrixCast (𝓞 A.F) t) = intMatrixCast A.F t := by
  ext k i
  simp

theorem redBound_2 (A : SubmoduleMaskElimMaskData) (π : A.PrImpl) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.red π S).map (intMatrixCast _ t) ≤ A.B.red π (S.map (intMatrixCast A.F t)) := by
  simpa only [finrankBoundIdentity_10, matrixIdentity_108] using A.B.pairMatrix π (intMatrixCast (𝓞 A.F) t) S

theorem grpOverBound_8 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.grpOver ℓ S).map t ≤ A.B.grpOver ℓ (S.map (intMatrixCast A.F t)) := by
  simpa only [A.B.matrixInProof_101, matrixIdentity_108] using A.B.matrixSub_2 ℓ (intMatrixCast (𝓞 A.F) t) S

theorem castRingHomEq_5 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : intMatrixCast R (matrixInProof_76 ℤ f) = matrixInProof_76 R f :=
  matrixIdentity_112 (Int.castRingHom R) f

theorem transposeIdentity_3 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    intMatrixCast R (matrixInProof_76 ℤ f).transpose = (matrixInProof_76 R f).transpose := by
  rw [← castRingHomEq_5 R]
  rfl

theorem castOneGt (R : Type) [CommRing R] (J : Type) :
    intMatrixCast R (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) = fun _ _ => 1 := by
  funext _ _
  exact Int.cast_one

theorem redLeSubmoduleSystem (A : SubmoduleMaskElimMaskData) (π : A.PrImpl) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) :
    A.B.red π (SubmoduleSystem.Sub.pi S) ≤ SubmoduleSystem.Sub.pi fun j => A.B.red π (S j) := by
  rw [SubmoduleSystem.Sub.productSubmodulesEqUniv fun j => A.B.red π (S j)]
  refine Finset.le_inf fun j _ => SubmoduleSystem.Sub.comapSubmoduleIff_3.1 ?_
  have h := redBound_2 A π (matrixInProof_76 ℤ fun i : Unit => (i, j)) (SubmoduleSystem.Sub.pi S)
  rw [castRingHomEq_5, castRingHomEq_5] at h
  refine h.trans ((A.B.red π).mono (SubmoduleSystem.Sub.comapSubmoduleIff_3.2 ?_))
  rw [SubmoduleSystem.Sub.productSubmodulesEqUniv S]
  exact Finset.inf_le (Finset.mem_univ j)

theorem grpOverBound_13 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) (j : J) :
    A.B.grpOver ℓ (S j) ≤ (A.B.grpOver ℓ (SubmoduleSystem.Sub.pi S)).map (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) := by
  classical
  have one : Matrix.of (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) * (matrixInProof_76 ℤ fun i : Unit => (i, j)).transpose = 1 := by
    ext a b
    simp [Matrix.mul_apply, matrixInProof_76]
  have inc : (S j).map (intMatrixCast A.F (matrixInProof_76 ℤ fun i : Unit => (i, j)).transpose) ≤ SubmoduleSystem.Sub.pi S := by
    rw [transposeIdentity_3]
    exact SubmoduleSystem.Sub.matrixLeProductSubmodules S j
  have key := SubmoduleSystem.Sub.monoIdentity (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ))
    ((grpOverBound_8 A ℓ _ (S j)).trans ((A.B.grpOver ℓ).mono inc))
  rwa [SubmoduleSystem.Sub.hIdentity, one, SubmoduleSystem.Sub.matrixEqS] at key

theorem resLeFinrank (A : SubmoduleMaskElimMaskData) (P : Nat.Primes) (s' : Finset (A.idealMvPowerSeries →+* WittVectorSubfieldCarrier P)) {J : Type} (s : Finset J)
    (S : J → A.M.Sub Unit) :
    ∑ τ ∈ s', (A.A₀.res P).M.rel (A.B.red ⟨P, τ⟩ (s.sup S)) (s.sup fun j => A.B.red ⟨P, τ⟩ (S j)) ≤
      Module.finrank ℚ A.F * (A.B.pl P).T.rel (A.B.grpOver P (s.sup S)) (s.sup fun j => A.B.grpOver P (S j)) := by
  have h := A.B.polynomialIdentityBound P s' (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (SubmoduleSystem.Sub.pi fun j : s => S j)
  rw [castOneGt, SubmoduleSystem.Sub.submoduleSystemEqUniv, Finset.univ_eq_attach, Finset.sup_attach s S, castOneGt] at h
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) (h.trans (mul_le_mul_of_nonneg_left ?_ zero_le))
  · refine (A.A₀.res P).M.relBound _ ((SubmoduleSystem.Sub.monoIdentity _ (redLeSubmoduleSystem A ⟨P, τ⟩ fun j : s => S j)).trans ?_)
    rw [SubmoduleSystem.Sub.submoduleSystemEqUniv, Finset.univ_eq_attach, Finset.sup_attach s fun j => A.B.red ⟨P, τ⟩ (S j)]
  · exact (A.B.pl P).T.relBound _ (Finset.sup_le fun j hj => grpOverBound_13 A P (fun j : s => S j) (⟨j, hj⟩ : s))

end PrimesSupportMonomialCondition_5

open PrimesSupportMonomialCondition_5 in
theorem stepSupportMonomial (fin : SupportMonomialSummableCondition) : PrimesSupportMonomialCondition_5 := by
  intro A y z R P s' i xEqZero subringInProof_8 hy hz
  have step : ∀ {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {y z : M.F}, BinaryForms.IsIntegerStepWithin y R → BinaryForms.IsIntegerStepWithin z R →
      (y ⊞₂ z).step (i : ℝ) =
        (Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ) := by
    intro K _ M y z hy hz
    simpa only [mul_one, div_one, Nat.floor_natCast] using
      (supportMonomialIff.2 hy).stepEqIcc one_pos (supportMonomialIff.2 hz) i
  have hfin := (fin A y z R i xEqZero subringInProof_8 hy hz).1 P
  rw [relGrpOver_6, step hy hz] at hfin ⊢
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin)
    (resLeFinrank A P s' (Finset.Icc (-(R : ℤ)) R) fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))
  rw [ENNReal.toReal_sum fun _ _ => FiniteMassSubmoduleSystem.relDistinct _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) real
  have low : ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => A.polynomialIdentity ⟨P, τ⟩ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))) ≤
      A.polynomialIdentity ⟨P, τ⟩ ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) :=
    Finset.sup_le fun j hj => (A.polynomialIdentity ⟨P, τ⟩).mono
      (Finset.le_sup (f := fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) hj)
  rw [SubmoduleMaskElimMaskData.resEqRed, step hy hz, step (SubmoduleMaskElimMaskData.supportMonomialRes _ hy) (SubmoduleMaskElimMaskData.supportMonomialRes _ hz)]
  simp only [SubmoduleMaskElimMaskData.resEqRed]
  refine (RealValuedLattice.relBound _ (Finset.sup_mono_fun fun j _ => (A.polynomialIdentity ⟨P, τ⟩).mono.map_inf_le _ _)).trans ?_
  rw [RealValuedLattice.rel, inf_eq_right.2 low, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq, ← FiniteMassSubmoduleSystem.relEqSub low]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.Box
