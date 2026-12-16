module
public import P.ThetaNullHeights.SiegelMatrices.Positivity
public import P.ThetaIntegralModels.ThetaFunctionCharts.Submodule
public import P.ThetaIntegralModels.ThetaConstants.DerivExpEqProdCexp

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition_4

open MvPolynomial Arithmetic.AbelianHeights Arithmetic.MatrixConditionSubmonoidSingleData Matrix Complex

variable {g M : ℕ}

theorem aevalIdentity_194 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : φ (aeval x P) = aeval (φ ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem aevalIdentity_134 {σ A : Type} [CommRing A] {w : σ → ℕ} {d : ℕ}
    {P : MvPolynomial σ ℤ} (hP : P.IsWeightedHomogeneous w d) (κ : A) (x : σ → A) :
    aeval (fun l => κ ^ w l * x l) P = κ ^ d * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : ∑ i ∈ m.support, w i * m i = d := by
    rw [← hP (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, hw]
  ring

private theorem fEqG_25 {ι : Type} [Fintype ι] {U : TopologicalSpace.Opens (ι → ℂ)} {F G : subalgebraInProof_12 U}
    (h : ∀ x, subalgebraInProof_12.valueImpl x F = subalgebraInProof_12.valueImpl x G) : F = G :=
  Subtype.ext (funext h)

def aevalElim_15 (R : CharZeroDerivationRankGermData g M → EvenCarrier g M → EvenCarrier g M → CharZeroDerivationRankGermData g M →
    MvPolynomial (Option (CharZeroDerivationRankGermData g M)) ℤ) (a : CharZeroDerivationRankGermData g M) (e e' : EvenCarrier g M)
    (c : CharZeroDerivationRankGermData g M) : SubalgebraOpensCarrier g :=
  aeval (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim (algebraMap ℂ (SubalgebraOpensCarrier g) (expInProof_7 M)) (subalgebraOpens_29 0 M))
    (R a e e' c)

theorem aevalElimEqSubalgebraOpens {s : ℕ} {R : CharZeroDerivationRankGermData g M → EvenCarrier g M → EvenCarrier g M →
    CharZeroDerivationRankGermData g M → MvPolynomial (Option (CharZeroDerivationRankGermData g M)) ℤ} (hR : BoundedDegreeIsWeightedHomogeneous s R)
    (a : CharZeroDerivationRankGermData g M) (e e' : EvenCarrier g M) :
    ∑ c, aevalElim_15 R a e e' c * subalgebraOpens_29 0 M c = 0 ∧
      ∀ j k, (2 : SubalgebraOpensCarrier g) ^ g * subalgebraOpens_29 0 M a ^ 2 *
        (subalgebraOpens_29 {j} M e.1 * subalgebraOpens_29 {k} M e'.1 + subalgebraOpens_29 {k} M e.1 * subalgebraOpens_29 {j} M e'.1) =
          ∑ c, aevalElim_15 R a e e' c * subalgebraOpens_29 {j, k} M c := by
  let subalgebraOpens_57 : CharZeroDerivationRankGermData g M → subalgebraOpens g := fun c =>
    aeval (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim (algebraMap ℂ (subalgebraOpens g) (expInProof_7 M)) (subalgebraOpens_9 0 M))
      (R a e e' c)
  have hρ : ∀ c, aevalElim_15 R a e e' c = subalgebraOpens_7 g (subalgebraOpens_57 c) := by
    intro c
    rw [aevalElim_15, show subalgebraOpens_7 g (subalgebraOpens_57 c) = (subalgebraOpens_7 g).toRingHom (subalgebraOpens_57 c) from rfl]
    dsimp only [subalgebraOpens_57]
    erw [aevalIdentity_194]
    congr 2
    funext o
    cases o with
    | none => exact ((subalgebraOpens_7 g).commutes _).symm
    | some b => rfl
  have hvalImpl : ∀ (x : opensInProof g) c, subalgebraInProof_12.valueImpl x (subalgebraOpens_57 c) =
      aeval (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim (expInProof_7 M) (expInProof M (matrixInProof_68 x.1)))
        (R a e e' c) := by
    intro x c
    rw [show subalgebraInProof_12.valueImpl x (subalgebraOpens_57 c) = (subalgebraInProof_12.valueImpl x).toRingHom (subalgebraOpens_57 c) from rfl]
    dsimp only [subalgebraOpens_57]
    erw [aevalIdentity_194]
    congr 2
    funext o
    cases o with
    | none => exact (subalgebraInProof_12.valueImpl x).commutes _
    | some b =>
      show prodCexp 0 M (matrixInProof_68 x.1) 0 b = expInProof M (matrixInProof_68 x.1) b
      rw [expInProof, tsumCongrMultisetEq]
  have mvPolynomialInProof_1019 : ∀ (x : opensInProof g) (s' : Multiset (Fin g)) (b : CharZeroDerivationRankGermData g M),
      subalgebraInProof_12.valueImpl x (subalgebraOpens_9 s' M b) = prodCexp s' M (matrixInProof_68 x.1) 0 b := fun _ _ _ => rfl
  obtain ⟨-, H⟩ := hR a e e'
  constructor
  · have key : ∑ c, subalgebraOpens_57 c * subalgebraOpens_9 0 M c = 0 := by
      refine fEqG_25 fun x => ?_
      simp only [map_sum, map_mul, map_zero, hvalImpl, mvPolynomialInProof_1019]
      have h := (H _ x.2).1
      simp only [expInProof, tsumCongrMultisetEq] at h ⊢
      exact h
    have := congrArg (subalgebraOpens_7 g) key
    simp only [map_sum, map_mul, map_zero] at this
    simp only [hρ]
    exact this
  · intro j k
    have key : (2 : subalgebraOpens g) ^ g * subalgebraOpens_9 0 M a ^ 2 *
        (subalgebraOpens_9 {j} M e.1 * subalgebraOpens_9 {k} M e'.1 + subalgebraOpens_9 {k} M e.1 * subalgebraOpens_9 {j} M e'.1) =
          ∑ c, subalgebraOpens_57 c * subalgebraOpens_9 {j, k} M c := by
      refine fEqG_25 fun x => ?_
      simp only [map_sum, map_mul, map_add, map_pow, map_ofNat, hvalImpl, mvPolynomialInProof_1019]
      have h := (H _ x.2).2 j k
      simp only [expInProof, tsumCongrMultisetEq, prodCexp_4] at h ⊢
      exact h
    have := congrArg (subalgebraOpens_7 g) key
    simp only [map_sum, map_mul, map_add, map_pow, map_ofNat] at this
    simp only [hρ]
    exact this

theorem subalgebraOpensEqAeval {s : ℕ} {R : CharZeroDerivationRankGermData g M → EvenCarrier g M →
    EvenCarrier g M → CharZeroDerivationRankGermData g M → MvPolynomial (Option (CharZeroDerivationRankGermData g M)) ℤ}
    (hR : BoundedDegreeIsWeightedHomogeneous s R) (a : CharZeroDerivationRankGermData g M) (e e' : EvenCarrier g M) :
    ((2 : SubalgebraOpensCarrier g) ^ g * subalgebraOpens_7 g (expInProof_5 M a) ^ 2) • (subalgebraOpens_22 g • elimAlgebraMap_5 M e.1 e'.1) =
      ∑ c, aeval (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim (algebraMap ℂ (SubalgebraOpensCarrier g) (expInProof_7 M))
        fun b => subalgebraOpens_7 g (expInProof_5 M b)) (R a e e' c) • subalgebraOpens_19 M c := by
  obtain ⟨H0, H2⟩ := aevalElimEqSubalgebraOpens hR a e e'
  have hhom : ∀ c, aeval (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim (algebraMap ℂ (SubalgebraOpensCarrier g) (expInProof_7 M))
      fun b => subalgebraOpens_7 g (expInProof_5 M b)) (R a e e' c) = subalgebraOpens_22 g ^ 3 * aevalElim_15 R a e e' c := by
    intro c
    rw [aevalElim_15, ← aevalIdentity_134 ((hR a e e').1 c).2]
    congr 2
    funext o
    cases o with
    | none => simp
    | some b => simp [expEqSubalgebraOpens_2]
  simp only [hhom]
  simp only [expEqSubalgebraOpens_2]
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  cases t with
  | none =>
    simp only [elimAlgebraMap_5, Option.elim_none, mul_zero, subalgebraOpensIdentity_3]
    have h' : ∑ c, subalgebraOpens_22 g ^ 3 * aevalElim_15 R a e e' c * subalgebraOpens_29 0 M c = 0 := by
      rw [← mul_zero (subalgebraOpens_22 g ^ 3), ← H0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    simp only [h', mul_zero]
  | some p =>
    simp only [elimAlgebraMap_5, Option.elim_some, subalgebraOpensEqAlgebraMap]
    have := congrArg (subalgebraOpens_22 g ^ 4 * algebraMapInProof_28 g * ·) (H2 p.1.1 p.1.2)
    simp only [Finset.mul_sum] at this
    convert this using 1
    · ring
    · exact Finset.sum_congr rfl fun c _ => by ring

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition_4
