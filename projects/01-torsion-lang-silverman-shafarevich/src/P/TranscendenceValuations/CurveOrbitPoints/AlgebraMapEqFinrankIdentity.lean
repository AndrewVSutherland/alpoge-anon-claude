import P.TranscendenceValuations.CurveOrbitPoints.SequenceOfBlowups
import P.TranscendenceValuations.CurveOrbitPoints.POver
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.CurveOrbitUltraproduct.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open FunctionFieldHeights (AlgebraicClosureCarrier addSubmonoidInProof SubfieldWittVectorCondition)
open ProjectiveDynamics.FramePlaceDimDimData (subalgebraInProof IsAlgebraicSubfieldCondition MvPolynomialAevalCondition)
open scoped Classical
theorem cardGermEq {X : Type} {a : Germ filterInProof_6 X} {f : ℕ → X} (h : a = f) : ∀ᶠ n in filterInProof_6, residueEqZero a n = f n := h ▸ germIdentity_2 f
theorem germEqE {X : Type} [Nonempty X] {T : ℕ → Finset X} {e : ℕ} (h : ∀ᶠ n in filterInProof_6, (T n).card = e) :
    {x : Germ filterInProof_6 X | ∀ᶠ n in filterInProof_6, residueEqZero x n ∈ T n}.ncard = e := by
  obtain ⟨g, hg⟩ := (h.mono fun n h => show ∃ g : Fin e → X, g.Injective ∧ ∀ x, x ∈ T n ↔ ∃ i, x = g i from
    ⟨fun i => ((T n).equivFinOfCardEq h).symm i, Subtype.val_injective.comp (Equiv.injective _),
      fun x => ⟨fun m => ⟨(T n).equivFinOfCardEq h ⟨x, m⟩, by simp⟩, fun ⟨_, y⟩ => y ▸ Subtype.property _⟩⟩).choice
  have : {x : Germ filterInProof_6 X | ∀ᶠ n in filterInProof_6, residueEqZero x n ∈ T n} = Set.range fun i => ((fun n => g n i : ℕ → X) : Germ filterInProof_6 X) := by
    ext x
    refine (eventually_congr (hg.mono fun n a => a.2 _)).trans (Ultrafilter.eventually_exists_iff.trans
      (exists_congr fun i => ?_))
    exact ⟨fun a => ((germEqA x).symm.trans (Germ.coe_eq.2 a)).symm, fun a => cardGermEq a.symm⟩
  rw [this, Set.ncard_range_of_injective fun i j k => ((Germ.coe_eq.1 k).and hg).exists.elim fun n a => a.2.1 a.1]
  simp
theorem inlIdentityIff {x y : Fin 3 → Q} : (∃ c : Q, x = c • y) ↔ ∀ᶠ n in filterInProof_6, ∃ c : AlgebraicClosureCarrier, inlIdentity n x = c • inlIdentity n y := by
  refine ⟨fun ⟨c, e⟩ => (eventually_all.2 fun i => mulIdentity_94 c (y i)).mono fun n h => ⟨residueEqZero c n, e ▸ funext h⟩, fun h => ?_⟩
  obtain ⟨c, h⟩ := h.choice
  refine ⟨(c : Germ filterInProof_6 AlgebraicClosureCarrier), funext fun i => filterIff_5.2 ?_⟩
  filter_upwards [h, mulIdentity_94 (c : Germ filterInProof_6 AlgebraicClosureCarrier) (y i), germIdentity_2 c] with n a b d
  exact (congrFun a i).trans (b.trans (congrArg (· * _) d)).symm
theorem finrankIdentityMembership {κ : Type} [Field κ] {A B : addSubmonoidInProof κ 2} {d : ℕ} (a : A.IsHomogeneous d) (b : B.IsHomogeneous d) : finrankIdentity A B ∈ intermediateFieldFrame κ := by
  have x0 : algebraMap (addSubmonoidInProof κ 2) (frameInProof κ) (X 0) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero 0)
  have k : ∀ A : addSubmonoidInProof κ 2, A.IsHomogeneous d → ∃ y ∈ intermediateFieldFrame κ, algebraMap _ (frameInProof κ) A = algebraMap (addSubmonoidInProof κ 2) _ (X 0) ^ d * y :=
    fun A h => ⟨aeval (fun i => finrankIdentity (X i) (X 0)) A, Algebra.adjoin_le (S := (intermediateFieldFrame κ).toSubalgebra) (Set.range_subset_iff.2
      fun i => IntermediateField.subset_adjoin _ _ ⟨(i, 0), rfl⟩) ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨A, rfl⟩),
      (DFunLike.congr_fun (aeval_unique (IsScalarTower.toAlgHom κ _ (frameInProof κ))) A).trans ((congrArg (aeval · A)
        (funext fun i => (mul_div_cancel₀ _ x0).symm)).trans (FunctionFieldHeights.mvPolynomialIdentity_14 h _ _))⟩
  obtain ⟨y, y1Impl, y2⟩ := k A a
  obtain ⟨z, z1Impl, z2Impl⟩ := k B b
  rw [finrankIdentity, y2, z2Impl, mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  exact div_mem y1Impl z1Impl
theorem aevalIdentity_4 {κ W : Type} [Field κ] [Field W] (Θ : addSubmonoidInProof κ 2 →+* W) (h : ∀ A d, A.IsHomogeneous d → Θ A = 0 → A = 0) :
    ∃ θ : frameInProof κ →+* RatFunc W, ∀ A B d, A.IsHomogeneous d → B.IsHomogeneous d → θ (finrankIdentity A B) = RatFunc.C (Θ A / Θ B) := by
  obtain ⟨g, g1, g2⟩ : ∃ g : addSubmonoidInProof κ 2 →+* RatFunc W, Function.Injective g ∧ ∀ A d, A.IsHomogeneous d →
      g A = RatFunc.C (Θ A) * RatFunc.X ^ d := by
    refine ⟨(algebraMap _ _).comp ((Polynomial.mapRingHom Θ).comp FunctionFieldHeights.mvPolynomialPolynomial_8.toRingHom), (IsFractionRing.injective _ _).comp
      ((injective_iff_map_eq_zero _).2 fun A z => ?_), fun A d a => by simp [FunctionFieldHeights.polynomialIdentity_23 a]⟩
    rw [← sum_homogeneousComponent A]
    exact Finset.sum_eq_zero fun d _ => h _ d (homogeneousComponent_isHomogeneous _ _) (by
      simpa [FunctionFieldHeights.coeffEqHomogeneousComponent] using congrArg (·.coeff d) z)
  refine ⟨IsFractionRing.lift g1, fun A B d a b => ?_⟩
  rw [finrankIdentity, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, g2 A d a, g2 B d b,
    mul_div_mul_right _ _ (pow_ne_zero _ RatFunc.X_ne_zero), map_div₀]
theorem algebraMapEqFinrankIdentity {κ : Type} [Field κ] (c : κ) : algebraMap κ (frameInProof κ) c = finrankIdentity (C c) 1 := by rw [finrankIdentity, map_one, div_one]; rfl

end ProjectiveDynamics.CurveOrbitUltraproduct.U
