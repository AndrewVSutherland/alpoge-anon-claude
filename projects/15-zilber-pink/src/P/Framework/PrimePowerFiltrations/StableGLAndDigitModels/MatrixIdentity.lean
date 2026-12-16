module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction
variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F}

theorem subfieldInvFunMem {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ w ∈ C.map (onePointEmbedding (K := PrimeFieldClosure p) p), P (Function.invFun (onePointEmbedding p) w) := by
  simpa [invFunEqU] using h

theorem memMapInvFunEq (h : ∀ v ∈ C, z v = z' v) (s) : fibZMod p C z s = fibZMod p C z' s :=
  rangeConditionOnePointEq p _ _ _ _ (subfieldInvFunMem h)

theorem sumBound_10 (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, conePairing (z v) u ≤ conePairing (fibZMod p C z s) u := by
  simpa [fibZMod, invFunEqU] using matrixBound_6 p (C.map (onePointEmbedding (K := PrimeFieldClosure p) p))
    (fun w => z (Function.invFun (onePointEmbedding p) w)) (onePointEmbedding p s) u

theorem emptyEqZero_2 (z : OnePoint (ZMod p) → M.F) (s) : fibZMod p ∅ z s = 0 :=
  (rangeConditionOnePointEq p _ _ (fun _ => 0) _ (by simp)).trans (valueEqZero_45 p _ _)

theorem invFunMemMapEq {a : OnePoint (ZMod p)} (ha : a ∈ C) (h0 : ∀ v ∈ C, v ≠ a → z v = 0) (s) :
    fibZMod p C z s = z a := by
  rw [fibZMod, offRangeConditionEq p _ _ (Finset.singleton_subset_iff.2 (Finset.mem_map_of_mem _ ha)),
    rangeConditionInjectiveOfEq, invFunEqU]
  simpa [invFunEqU] using h0

private theorem matrixIdentity_1140 {n n' : M.F} (hn : L2Filtration.IsOpposite n n') {N : Finset (OnePoint (PrimeFieldClosure p))}
    {y : OnePoint (PrimeFieldClosure p) → M.F} (hy : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (y v)) (t : OnePoint (PrimeFieldClosure p)) :
    L2Filtration.PairingsCancelOnSteps n n' (frobeniusLimit p N y t) ∧ conePairing (frobeniusLimit p N y t) n = ∑ v ∈ N, conePairing (y v) n := by
  have e : ∑ v ∈ N, (conePairing (y v) n + conePairing (y v) n') = 0 :=
    Finset.sum_eq_zero fun v hvImpl => (hn.sEqStep _).1 (hy v hvImpl)
  rw [Finset.sum_add_distrib] at e
  have := matrixNonpos_2 hn (frobeniusLimit p N y t)
  have := matrixBound_6 p N y t n
  have := matrixBound_6 p N y t n'
  exact ⟨(hn.sEqStep _).2 (by linarith), by linarith⟩

variable {n n' : M.F} (hn : L2Filtration.IsOpposite n n') (hk : ∀ v ∈ C, L2Filtration.PairingsCancelOnSteps n n' (z v))
include hn hk

theorem cardIdentityCard (s) : L2Filtration.PairingsCancelOnSteps n n' (fibZMod p C z s) :=
  (matrixIdentity_1140 hn (subfieldInvFunMem hk) _).1

theorem cardIdentity_13 (c : ℝ≥0) (s) :
    fibZMod p C (fun v => z v ⊞₂ c • n) s = fibZMod p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  have hy := subfieldInvFunMem hk
  set N := C.map (onePointEmbedding (K := PrimeFieldClosure p) p)
  set y : OnePoint (PrimeFieldClosure p) → M.F := fun w => z (Function.invFun (onePointEmbedding p) w)
  set η := BinaryForms.submonoidEnd.coeffEqSupport (BinaryForms.Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (((C.card : ℝ≥0) * c) • n)
  have hip (t) :
      conePairing ((submoduleInProof_34 p N y).ringHomBound t) (η.ringHomBound t) = ((C.card : ℝ≥0) * c : ℝ≥0) * ∑ v ∈ N, conePairing (y v) n := by
    rw [submoduleIdentity_2, BinaryForms.submonoidEnd.zIdentity_3, matrixIdentity_2, (matrixIdentity_1140 hn hy t).2]
  have hlim := BinaryForms.submonoidEnd.tendstoGtMatrix (submoduleInProof_34 p N y) η
  simp only [hip] at hlim
  show frobeniusLimit p N (fun w => y w ⊞₂ c • n) (onePointEmbedding p s) = frobeniusLimit p N y (onePointEmbedding p s) ⊞₂ _
  rw [← submoduleIdentity_2, submoduleIdentity_28 p N y hn hy (fun _ => c), Finset.sum_const, Finset.card_map, nsmul_eq_mul,
    BinaryForms.submonoidEnd.antisymmMatrixBoundEq_2 _ _ _ ((hip _).trans (tendsto_const_nhds_iff.1 hlim)).le, submoduleIdentity_2, BinaryForms.submonoidEnd.zIdentity_3]

theorem matrixIdentity_174 (s) : conePairing n (fibZMod p C z s) = ∑ v ∈ C, conePairing n (z v) := by
  simpa [fibZMod, invFunEqU, matrixIdentity n] using
    (matrixIdentity_1140 hn (subfieldInvFunMem hk) (onePointEmbedding p s)).2

end ArithmeticProofFramework.ResidueGeometry
