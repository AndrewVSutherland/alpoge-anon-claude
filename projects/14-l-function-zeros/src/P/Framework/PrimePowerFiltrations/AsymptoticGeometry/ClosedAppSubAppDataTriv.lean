module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.SubmoduleSystemSub
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.DistIdentity
import P.Framework.SubmoduleSystems.FiniteMassSystems.UltrafilterLeAtTop

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R]
open RadialMetricAction

theorem distIdentity_62 {M : FiniteMassSubmoduleSystem.{u} R} {V x y : M.F} (e : conePairing V (x ⊞₂ y) = conePairing V x + conePairing V y)
    (t : ℝ≥0) :
    dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := by
  exact distIdentity_54 (by simp only [matrixIdentity_4, e, mul_add])

private theorem tendstoDist_2 {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteRankLattice (L i)]
    {N : Type u} [CompleteRankLattice N] (U : CompleteRankLattice.UltrafilterSubmoduleSystemProduct 𝒰 L N) {x x' : ∀ i, L2Filtration (L i)} (hx : L2Filtration.FilterDistCondition 𝒰 x)
    (hx' : L2Filtration.FilterDistCondition 𝒰 x') (h : ∀ᶠ i in (𝒰 : Filter I), L2Filtration.IsOpposite (x i) (x' i)) :
    L2Filtration.IsOpposite (U.mvPolynomialIffHyperfilter x) (U.mvPolynomialIffHyperfilter x') := by
  classical
  let y : ∀ i, L2Filtration (L i) := fun i => if L2Filtration.IsOpposite (x i) (x' i) then x i else 0
  let y' : ∀ i, L2Filtration (L i) := fun i => if L2Filtration.IsOpposite (x i) (x' i) then x' i else 0
  have t : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun i hi => by simp [y, hi])
  have t' : Tendsto (fun i => dist (x' i) (y' i)) 𝒰 (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun i hi => by simp [y', hi])
  rw [U.distEqZeroTendstoNhdsUniqueEq hx t, U.distEqZeroTendstoNhdsUniqueEq hx' t']
  refine U.limIdentityConstIdentity (hx.rootFilterEventuallyLeConst t) fun i => ?_
  dsimp only [y, y']
  split_ifs with hi
  exacts [hi, RadialMetricAction.boxEqTop 0]

theorem ultrafilterLeAtTop (M : FiniteMassSubmoduleSystem.{u} R) (V : M.F) {G : Type} [Group G] (a : ClosedAppSubAppData G M)
    (hV : ∀ g, a.linearMapIff g V = V) : ∃ (C : ℕ → M.SubAntiAntitoneCastSuccLeSuccData) (𝒰 : Ultrafilter ℕ) (N : FiniteMassSubmoduleSystem.{u} R)
      (U : UltrafilterSubmoduleSystemProduct 𝒰 (fun i => (C i).grImpl) N) (V' : N.F) (b : ClosedAppSubAppData G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      TopComapBoundLowIdentityCastSuccLe (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe) V V' ∧ (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).SubAppCondition_2 a b ∧
      (∀ g, b.linearMapIff g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι),
        L2Filtration.PairingsCancelAt (subInProof_49 ι ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V)) (subInProof_49 ι V')
        ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).app ι S) :=
  ultrafilterLeAtTop_2 M V a hV

theorem UltrafilterSubmoduleSystemProduct.matrixIdentity_124 {M N : FiniteMassSubmoduleSystem.{u} R} {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteMassSubmoduleSystem.{u} R}
    (U : UltrafilterSubmoduleSystemProduct 𝒰 P N) (d : ∀ i, LaxHom M (P i)) {n n' : M.F}
    (h : ∀ᶠ i in (𝒰 : Filter I), L2Filtration.IsOpposite ((d i).mapFiltration n) ((d i).mapFiltration n')) :
    L2Filtration.IsOpposite ((U.valueNonnegPolynomialLe d).mapFiltration n) ((U.valueNonnegPolynomialLe d).mapFiltration n') := by
  rw [U.appGt, U.appGt]
  exact tendstoDist_2 (U.subInProof_35 Unit) (UltrafilterSubmoduleSystemProduct.ofForallGt (𝒰 := 𝒰) d n)
    (UltrafilterSubmoduleSystemProduct.ofForallGt (𝒰 := 𝒰) d n') h

theorem existsSub (M : FiniteMassSubmoduleSystem.{u} R) (V : M.F) {G : Type} [Group G] (a : ClosedAppSubAppData G M)
    (hV : ∀ g, a.linearMapIff g V = V) : ∃ (N : FiniteMassSubmoduleSystem.{u} R) (d : LaxHom M N) (V' : N.F) (b : ClosedAppSubAppData G N),
      TopComapBoundLowIdentityCastSuccLe d V V' ∧ d.SubAppCondition_2 a b ∧ (∀ g, b.linearMapIff g V' = V') ∧
      (∀ n n' : M.F, L2Filtration.IsOpposite n n' → L2Filtration.PairingsCancelOnSteps n n' V → L2Filtration.IsOpposite (d.mapFiltration n) (d.mapFiltration n')) ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), L2Filtration.PairingsCancelAt (subInProof_49 ι (d.mapFiltration V)) (subInProof_49 ι V') (d.app ι S) := by
  obtain ⟨C, 𝒰, N, U, V', b, hC, -, hg, he, hb, hk⟩ := ultrafilterLeAtTop M V a hV
  refine ⟨N, U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe, V', b, hg, he, hb, fun n n' hn hn' => ?_, hk⟩
  refine U.matrixIdentity_124 _ (Filter.Eventually.of_forall fun i => ?_)
  rw [SubAntiAntitoneCastSuccLeSuccData.appGt, SubAntiAntitoneCastSuccLeSuccData.appGt]
  refine (C i).stepCondition_8 hn fun j => ?_
  rcases hC i j with h | h | ⟨t, h⟩ <;> rw [h]
  exacts [hn.supClosedInclusion.2.1, hn.supClosedInclusion.1, hn' t]

def ClosedAppSubAppData.triv (G : Type) [Group G] (M : FiniteMassSubmoduleSystem.{u} R) : ClosedAppSubAppData G M :=
  ⟨⟨fun _ => SubmoduleSystem.Hom.idImpl _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩

theorem existsExistsSubTriv (M : FiniteMassSubmoduleSystem.{u} R) (V : M.F) :
    ∃ (N : FiniteMassSubmoduleSystem.{u} R) (d : LaxHom M N) (V' : N.F), TopComapBoundLowIdentityCastSuccLe d V V' := by
  obtain ⟨N, d, V', -, h, -⟩ := existsSub M V (ClosedAppSubAppData.triv Unit M) fun _ => rfl
  exact ⟨N, d, V', h⟩

namespace TopComapBoundLowIdentityCastSuccLe
variable {M N : FiniteMassSubmoduleSystem.{u} R} {d : LaxHom M N} {V : M.F} {V' : N.F} (h : TopComapBoundLowIdentityCastSuccLe d V V')
include h

theorem matrixIdentityLowIdentityEq (x : M.F) (t : ℝ≥0) : d.mapFiltration (x ⊞₂ t • V) = d.mapFiltration x ⊞₂ t • d.mapFiltration V := by
  have hs : conePairing (d.mapFiltration x) (d.mapFiltration (t • V)) = conePairing x (t • V) := by
    rw [d.continuousContinuousEq_2, matrixIdentity_2, matrixIdentity_2, h.lowIdentity]
  rw [d.continuousContinuousEq hs, d.continuousContinuousEq_2]

theorem distIdentity_59 (x y : M.F) :
    dist (d.mapFiltration x) (d.mapFiltration y) = ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  tendsto_nhds_unique (h.dist_eq x y) (tendstoGeDist_3 V x y)

theorem distIdentity_6 {x y : M.F} (e : conePairing V (x ⊞₂ y) = conePairing V x + conePairing V y) :
    dist (d.mapFiltration x) (d.mapFiltration y) = dist x y := by
  rw [h.distIdentity_59]
  simp only [distIdentity_62 e, ciInf_const]
end TopComapBoundLowIdentityCastSuccLe

theorem SubAntiAntitoneCastSuccLeSuccData.distIdentity_6 {M : FiniteMassSubmoduleSystem.{u} R} (C : M.SubAntiAntitoneCastSuccLeSuccData) {V x y : M.F}
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
    (e : conePairing V (x ⊞₂ y) = conePairing V x + conePairing V y) :
    conePairing (C.stepCondition_4 x) (C.stepCondition_4 y) = conePairing x y := by
  have h1 := C.distGe hC x y
  simp only [distIdentity_62 e, ciInf_const] at h1
  have h2 := C.valueNonnegPolynomialLe.lipschitzWithInProof_2.dist_le_mul x y
  have n1 := C.valueNonnegPolynomialLe.matrixIdentityEq_3 x
  have n2Impl := C.valueNonnegPolynomialLe.matrixIdentityEq_3 y
  simp only [SubAntiAntitoneCastSuccLeSuccData.appGt, NNReal.coe_one, one_mul] at h2 n1 n2Impl
  simp only [conePairing, n1, n2Impl, le_antisymm h2 h1]
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
