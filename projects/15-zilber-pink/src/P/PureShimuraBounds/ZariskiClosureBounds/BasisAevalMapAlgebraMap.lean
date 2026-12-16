import P.PureShimuraBounds.ZariskiClosureBounds.MatrixEqSpan
import P.PureShimuraBounds.ZariskiClosureBounds.DenIsIntegral
import P.PureShimuraBounds.ZariskiClosureBounds.TrivSqZeroExtAway
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraBounds.PolydiscPointCounting.RelativeForm

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds.AnalyticAtCondition_3
open MvPolynomial ValInvImpTheory K K.OptMemAlgebraicClosureIffTheory
open AckLeAckLtAckRightTheory (subringMono sumMembership_3 prodIffFilter subringCard_2)
open scoped Classical
variable {R : ℕ} (b : ContainsSpecialLinearImpl R)
include b
theorem factorialIdentity_30 {E : Type} [Field E] [NumberField E] (p : PowerBasis ℚ E) (d : Module.finrank ℚ E ≤ R) (g : IsAlgebraicSubringCondition R p.gen) {a : E} (h : IsAlgebraicSubringCondition R a) (i) :
    ∃ y : ℤ, |y| ≤ A 5 R ∧ (y : ℂ) = (A 3 R).factorial * Algebra.trace ℚ E (a * p.basis i) := by
  have pAImpl : ∀ j, AckLeAckLtAckRightTheory.finrankEqSubmodule^[4] (A j R) ≤ A (j + 1) R := fun j => (AckLeAckLtAckRightTheory.powBoundUnfold (factorialBound b)).trans_eq addEqAck.symm
  have a1 := prodIffFilter (s := .range i) (f := fun _ => p.gen) ((Finset.card_range _).trans_le (i.2.le.trans (p.finrank.ge.trans d))) fun _ _ => g
  rw [Finset.prod_const, Finset.card_range, ← p.basis_eq_pow] at a1
  have a2 : IsAlgebraicSubringCondition (A 2 R) (a * p.basis i) := subringMono (subringCard_2 (subringMono h (powIdentity_2 le_rfl)) (subringMono a1 (pAImpl 0)) (coeffEqSupport b (by norm_num))) (pAImpl 1)
  have a3 : IsAlgebraicSubringCondition (A 3 R) (∑ ι : E →ₐ[ℚ] ℂ, ι (a * p.basis i)) :=
    subringMono (sumMembership_3 (powIdentity_2 ((AlgHom.card ℚ E ℂ).trans_le d)) fun (ι : E →ₐ[ℚ] ℂ) _ => algebraMapIff_2 ι.toRingHom a2) (pAImpl 2)
  obtain ⟨u, v⟩ := (denIsIntegral _ _ a3).2.2.2.2.2.2 (Algebra.trace ℚ E (a * p.basis i)) (trace_eq_sum_embeddings (K := ℚ) ℂ (x := a * p.basis i)).symm
  generalize Algebra.trace ℚ E (a * p.basis i) = x at u v
  obtain ⟨w, r⟩ := Nat.dvd_factorial x.pos u
  refine ⟨w * x.num, ?_, by rw [r, Int.cast_mul, ← Rat.cast_intCast x.num, ← Rat.den_mul_eq_num]; push_cast; ring⟩
  rw [abs_mul, Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left v w.cast_nonneg).trans ((Nat.cast_mul _ _).ge.trans (Int.ofNat_le.2
    (evalGtIdentity b ((Nat.le_of_dvd (Nat.factorial_pos _) (Dvd.intro_left _ r.symm)).trans (traceEqZero b le_rfl)) (up le_rfl))))
theorem gen (id : ContainsSpecialLinearCardCondition) (fl : ContainsSpecialLinearNcardCondition) {σ B L : Type} [Fintype σ] [CommRing B] [IsDomain B] [CharZero B] {ρ : σ → B} (n : Fintype.card σ ≤ R)
    (s : Subring.closure (Set.range ρ) = ⊤) (d : ElimCardValuationSubringCondition R fun ξ : σ → ℂ => ∃ x : B →+* ℂ, ξ = x ∘ ρ) [CommRing L] [Algebra ℂ L] (ξ : σ → L)
    (h : ∀ P ∈ {P : MvPolynomial σ ℤ | TotalDegreeCondition (A 15 R) P ∧ aeval ρ P = 0}, aeval ξ P = 0) :
    ∃ x : B →+* L, ∀ P : MvPolynomial σ ℤ, x (aeval ρ P) = aeval ξ P := by
  have e := ((id Unit σ R (fun a => ∃ x : B →+* ℂ, a.2 = x ∘ ρ) () b (Nat.zero_le R) n fun _ _ _ _ q => d _ _ _ _ (AckLeAckLtAckRightTheory.eqvInProof_15 q)).2 _
    (.inl rfl)).2 fun j => j.elim
  refine (mvPolynomialEqAeval s).2 ξ fun P z => (aeval_map_algebraMap ℂ ξ P).symm.trans ((e.le.trans ((Ideal.span_le (I := RingHom.ker (aeval (R := ℂ) ξ))).2 ?_))
    (show map (algebraMap ℤ ℂ) P ∈ _ by rintro _ ⟨x, rfl⟩; rw [aeval_map_algebraMap, avImpl, z, map_zero]))
  rintro g ⟨g1, g2⟩
  obtain ⟨-, -, ζ, z1Impl, z2Impl, powMemAddSubmonoid, -, finCasesExacts⟩ := fl _ {z | IsAlgebraicSubringCondition (A 9 R) z} (factorialBound b) fun _ h => h
  have m : ∀ a, g.coeff a ∈ IntermediateField.adjoin ℚ {ζ} := fun a => powMemAddSubmonoid.ge (IntermediateField.subset_adjoin ℚ _ (g2.2 a))
  rw [← powMemAddSubmonoid] at finCasesExacts
  let p := IntermediateField.adjoin.powerBasis (z2Impl.tower_top (A := ℚ))
  haveI := p.finite
  haveI : NumberField (IntermediateField.adjoin ℚ {ζ}) := {}
  choose y y1Impl y2 using fun i a => factorialIdentity_30 (factorialBound (factorialBound b)) p finCasesExacts.1 (memLiftsLiftsIffCoeffLifts (algebraMap _ ℂ) z1Impl) (a := ⟨_, m a⟩)
    (memLiftsLiftsIffCoeffLifts (algebraMap _ ℂ) (subringMono (g2.2 a) (powIdentity_2 le_rfl))) i
  have y0Impl : ∀ i a, (∑ a ∈ g.support, monomial a (y i a)).coeff a = y i a := fun i a => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with c
    exacts [rfl, Int.cast_injective (α := ℂ) (by
      rw [y2, show (⟨_, m a⟩ : IntermediateField.adjoin ℚ {ζ}) = 0 from Subtype.ext (notMem_support_iff.1 c)]; simp)]
  obtain ⟨t1, t2⟩ := totalDegreeEqTrace s p.basis m (fun x => g1 _ ⟨x, rfl⟩) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) fun i a =>
    (congrArg _ (y0Impl i a)).trans (y2 i a)
  refine Set.mem_of_eq_of_mem t2 (sum_mem fun i _ => (map_smul _ _ _).trans (smul_eq_zero_of_right _ ((aeval_map_algebraMap ℂ ξ _).trans
    (h _ ⟨⟨totalDegree_finsetSum_le fun a c => (totalDegree_monomial_le _ _).trans ((le_totalDegree c).trans (up g2.1)), fun a => ?_⟩, t1 i⟩))))
  rw [y0Impl, show A 15 R = A 5 (A 1 (A 9 R)) by rw [addIdentity_4, addIdentity_4]]
  exact y1Impl i a

end PureShimuraBounds.AnalyticAtCondition_3
