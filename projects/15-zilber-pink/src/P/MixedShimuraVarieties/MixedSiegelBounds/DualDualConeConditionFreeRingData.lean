import P.MixedShimuraVarieties.MixedSiegelBounds.SubringValuationConditionCondition
import P.MixedShimuraVarieties.MixedLieSubalgebras.InfinitePlace
import P.MixedShimuraVarieties.MixedSiegelBounds.InfinitePlaceSymCondition
import P.SiegelModularVarieties.UniformizingMaps.MaxFactorial
import P.MixedShimuraVarieties.MixedSiegelBounds.CutOutInWeight2

set_option autoImplicit false

noncomputable section
namespace MixedSiegelBounds.G
open SiegelModularVarieties SiegelModularVarieties.N SiegelOptimalBounds SiegelOptimalBounds.G

theorem valuationConditionPolynomial_2 {g M b : ℕ} (h : subringInProof 2 g M) (valuationLtOne : SiegelOptimalBounds.ValuationCondition g M b) : OptimalSubvarieties.ValuationCondition g M (1 / polynomialIdentity g) (univFilter_2 g M) := by
  have hg : g ≤ g + 65536 := Nat.le_add_right _ _
  have r1 := mulBoundInProof_14 (subringInProof.factorialBound g) hg
  have w1Impl := (expBound_110 (D := polynomialIdentity g) ((subringInProof.factorialBound g).E 1) (cardLeMinpoly 1 hg) (by omega)).1
  rw [addIdentity_3] at w1Impl
  exact ⟨valuationLtOne.maxIdentity, ⟨one_div_pos.2 (Nat.cast_pos.2 (polynomialIdentityPos g)), fun τ hτ => (valuationLtOne.red.1 τ hτ).imp fun γ h => valuationLtOne.red.2.1 _ h⟩,
    valuationLtOne.base, ⟨_, Nat.cast_pos.2 (Nat.succ_pos _), HMFractAddFloorTheory.expCondition_4 (polynomialIdentityPos g) (w1Impl.trans h.le) le_rfl⟩, valuationLtOne.overSpec⟩

theorem monoLeRfl_8 (h : SubringValuationConditionCondition_2) {k : ℕ} (hk : 5 ≤ k) : OptimalSubvarieties.InfinitePlaceValuationCondition k := fun g M l =>
  ⟨_, _, valuationConditionPolynomial_2 (l.mono (by omega) le_rfl) (h g M (l.mono hk le_rfl))⟩

theorem subringValuationCondition (h : SubringValuationConditionCondition_2) (hq : ∀ g M, 0 < M → ∀ T, T ∈ univFilter_2 g M ↔ GaloisOrbitLemmas.CardSubalgebraCondition T) {g M : ℕ} (l : subringInProof 6 g M)
    (lc : OptimalSubvarieties.ThetaGaloisOrbits.NumberFieldFinrankCondition_74 (g + g) M) : OptimalSubvarieties.ThetaGaloisOrbits.Lw g M := by
  have k : ∀ G, subringInProof 5 G M → ∃ c 𝒯, OptimalSubvarieties.ValuationCondition G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ GaloisOrbitLemmas.CardSubalgebraCondition U := fun G l =>
    ⟨_, _, valuationConditionPolynomial_2 (l.mono (by norm_num) le_rfl) (h G M l), hq G M l.1⟩
  refine ⟨(h g M (l.mono (by norm_num) le_rfl)).dvd, ?_, lc⟩
  rintro G (rfl | rfl)
  exacts [k _ (l.mono (by norm_num) le_rfl), k _ l.adjoinIdentity_2]

structure DualDualConeConditionFreeRingData (k : ℕ) : Prop where
  good : OptimalSubvarieties.InfinitePlaceValuationCondition k
  valueEqZero_17 : OptimalSubvarieties.InfinitePlaceSubCondition k
  alg : OptimalSubvarieties.InfinitePlaceSpecCondition k
  pair : OptimalSubvarieties.InfinitePlaceLieCondition_2 k
  as : OptimalSubvarieties.InfinitePlaceMetricCondition k
  fpImpl : OptimalSubvarieties.InfinitePlaceClosedCondition_7 k
  jumpImpl : OptimalSubvarieties.InfinitePlaceClosedCondition_6 k
  jt : OptimalSubvarieties.InfinitePlaceClosedCondition_5 k
  mvPolynomialDivisibility_2 : OptimalSubvarieties.InfinitePlaceClosedCondition_4 k
  redInProof_8 : OptimalSubvarieties.ThetaGaloisOrbits.InfinitePlaceMvPolynomialCondition_2 k

theorem algebraMapMapRingHom (h : SubringValuationConditionCondition_2) (c : SequenceOfBlowupsCondition.Core) (m : SequenceOfBlowupsCondition.ModelInProof) (G : OptimalSubvarieties.DomIntegralIdentityFinFaceData) (l : OptimalSubvarieties.submoduleFrame) (k : OptimalSubvarieties.ConjData) (b : OptimalSubvarieties.MvPolynomialSubringCondition_2) {n : ℕ}
    (hn : 5 ≤ n) : DualDualConeConditionFreeRingData (n + 1) :=
  have go := monoLeRfl_8 h (hn.trans n.le_succ)
  have al := OptimalSubvarieties.C.infinitePlaceInProof_25 G l b.hB1 go b.extInProof_2 b.conjInProof_29 b.conjInProof b.conjInProof_28 b.extInProof_5 b.conjInProof_4
  have fa := OptimalSubvarieties.UniformizingMaps.infinitePlaceInProof_22 OptimalSubvarieties.UniformizingMaps.mvPolynomialIffEval (OptimalSubvarieties.UniformizingMaps.algebraMapIdentity_23 c m G l k b) go
  have ju := OptimalSubvarieties.infinitePlaceInProof_18 G l k b (OptimalSubvarieties.UniformizingMaps.maxFactorial c m G l k b).1 go al fa.1
  have jt := OptimalSubvarieties.infinitePlaceInProof_17 G l b go al
  ⟨go, OptimalSubvarieties.C.infinitePlaceInProof_21 G l b.hB1 go b.extInProof_2 b.extInProof_5, al, OptimalSubvarieties.C.infinitePlaceInProof_19 G l b.hB1 (monoLeRfl_8 h hn) b.extInProof_2 b.conjInProof b.extInProof_5, fa.1, fa.2,
    ju, jt, OptimalSubvarieties.infinitePlaceInProof_20 G l b go ju jt, OptimalSubvarieties.ThetaGaloisOrbits.K.infinitePlaceInProof_24 _⟩

end MixedSiegelBounds.G
