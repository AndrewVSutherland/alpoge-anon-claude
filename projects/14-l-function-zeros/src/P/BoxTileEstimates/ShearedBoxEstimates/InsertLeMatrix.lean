module

public import P.ResidueGeometry.SplittingSteps.OnePointCore

@[expose] public section

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.IdealMvPolynomialCondition_35

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.WiExistsFinSuccTheory

open Classical in
theorem insertLeMatrix (w : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) [Fact (P : ℕ).Prime] {k : ℕ} (ν : Fin k → ℤ) (s : ℤ)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F) (pointSubmodule_2 : (w.core P).W'.M.F) {b : ℝ}
    (hwit : b ≤ conePairing (fibZMod (P : ℕ) (insert OnePoint.infty
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) zc
        (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) pointSubmodule_2)
    (z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F) {δ δ' : ℝ}
    (hz : ∀ v, dist (z (onePoint_8 P ν v)) ((w.core P).evalEqZero_2 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ δ)
    (hzi : dist (z OnePoint.infty) ((w.core P).evalEqZero_2 (zc OnePoint.infty)) ≤ δ)
    (y : (w.A.res P).M.F) (hy : dist y ((w.core P).evalEqZero_2 pointSubmodule_2) ≤ δ') :
    b - ((k + 1) * δ * radius y + δ' * ∑ v ∈ insert OnePoint.infty
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))), radius (zc v)) ≤
      conePairing (frobeniusLimit (P : ℕ) (insert OnePoint.infty (Finset.univ.image (onePoint_8 P ν))) z
        ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) y := by
  set C : Finset (OnePoint (ZMod (P : ℕ))) := insert OnePoint.infty
    (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) with hCdef
  set submoduleInProof_18 : Finset (OnePoint (AlgebraicClosureZMod P)) := insert OnePoint.infty (Finset.univ.image (onePoint_8 P ν)) with integerInProof_15
  set r := ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ) (K := AlgebraicClosureZMod P) with hr
  have hinj : Function.Injective r := r.injective
  have hinv : ∀ x, Function.invFun r (r x) = x := fun x => Function.leftInverse_invFun hinj x
  have hZModIdentity_19 : ∀ v, r (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = onePoint_8 P ν v := fun v => by
    rw [hr, zModOnePoint]; rfl
  have hOnePointIdentity_9 : r OnePoint.infty = OnePoint.infty := by rw [hr]; simp [ArithmeticProofFramework.ResidueGeometry.onePointEmbedding]
  have hC : C.map r = submoduleInProof_18 := by
    rw [hCdef, integerInProof_15, Finset.map_insert, hOnePointIdentity_9, Finset.map_eq_image, Finset.image_image]
    congr 1
  set z' : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := fun t => (w.core P).evalEqZero_2 (zc (Function.invFun r t)) with hz'
  have hs : r (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) := by
    rw [hr, zModOnePoint]
  have e1 : conePairing (fibZMod (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) pointSubmodule_2 =
      conePairing (frobeniusLimit (P : ℕ) submoduleInProof_18 z' ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) ((w.core P).evalEqZero_2 pointSubmodule_2) := by
    rw [SubmoduleSystemSubCondition.matrixIdentity_308 w P C zc _ pointSubmodule_2, hC, hs]
  have hValueNonneg : 0 ≤ δ := dist_nonneg.trans hzi
  have hValueNonneg_5 : 0 ≤ δ' := dist_nonneg.trans hy
  have elimNode : ∀ t ∈ submoduleInProof_18, dist (z t) (z' t) ≤ δ := by
    intro t ht
    rw [integerInProof_15, Finset.mem_insert, Finset.mem_image] at ht
    rcases ht with rfl | ⟨v, -, rfl⟩
    · have : z' OnePoint.infty = (w.core P).evalEqZero_2 (zc OnePoint.infty) := by
        rw [hz', ← hOnePointIdentity_9]; beta_reduce; rw [hinv]
      rw [this]; exact hzi
    · have : z' (onePoint_8 P ν v) = (w.core P).evalEqZero_2 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
        rw [hz', ← hZModIdentity_19 v]; beta_reduce; rw [hinv]
      rw [this]; exact hz v
  have hcard : (submoduleInProof_18.card : ℝ) ≤ k + 1 := by
    have h1 : submoduleInProof_18.card ≤ (Finset.univ.image (onePoint_8 P ν)).card + 1 := Finset.card_insert_le _ _
    have h2 : (Finset.univ.image (onePoint_8 P ν)).card ≤ k := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := onePoint_8 P ν)
    exact_mod_cast (h1.trans (by omega))
  have hlip : dist (frobeniusLimit (P : ℕ) submoduleInProof_18 z ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)))
      (frobeniusLimit (P : ℕ) submoduleInProof_18 z' ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) ≤ (k + 1) * δ := by
    refine (distBound_8 _ _ _ _ _).trans ?_
    calc ∑ t ∈ submoduleInProof_18, dist (z t) (z' t) ≤ ∑ _t ∈ submoduleInProof_18, δ := Finset.sum_le_sum elimNode
      _ = submoduleInProof_18.card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k + 1) * δ := mul_le_mul_of_nonneg_right hcard hValueNonneg
  have hn' : radius (frobeniusLimit (P : ℕ) submoduleInProof_18 z' ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) ≤ ∑ v ∈ C, radius (zc v) := by
    refine (sumBound_5 _ _ _ _).trans (le_of_eq ?_)
    rw [← hC, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    show radius ((w.core P).evalEqZero_2 (zc (Function.invFun r (r v)))) = radius (zc v)
    rw [hinv]
    exact (Core.isometryDistEqEq_2 (w.core P) (zc v) (zc v)).2
  have m1 := matrixLeDist_2 y (frobeniusLimit (P : ℕ) submoduleInProof_18 z ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)))
    (frobeniusLimit (P : ℕ) submoduleInProof_18 z' ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)))
  have prodEqMul := matrixLeDist_2 (frobeniusLimit (P : ℕ) submoduleInProof_18 z' ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) y ((w.core P).evalEqZero_2 pointSubmodule_2)
  rw [matrixIdentity y, matrixIdentity y] at m1
  have a1 := neg_abs_le (conePairing (frobeniusLimit (P : ℕ) submoduleInProof_18 z ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) y -
    conePairing (frobeniusLimit (P : ℕ) submoduleInProof_18 z' ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) y)
  have a2 := neg_abs_le (conePairing (frobeniusLimit (P : ℕ) submoduleInProof_18 z' ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) y -
    conePairing (frobeniusLimit (P : ℕ) submoduleInProof_18 z' ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) ((w.core P).evalEqZero_2 pointSubmodule_2))
  have hny := valueNonneg y
  have b1Impl : radius y * dist (frobeniusLimit (P : ℕ) submoduleInProof_18 z ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)))
      (frobeniusLimit (P : ℕ) submoduleInProof_18 z' ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) ≤ radius y * ((k + 1) * δ) :=
    mul_le_mul_of_nonneg_left hlip hny
  have b2Impl : radius (frobeniusLimit (P : ℕ) submoduleInProof_18 z' ((s : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) * dist y ((w.core P).evalEqZero_2 pointSubmodule_2) ≤
      (∑ v ∈ C, radius (zc v)) * δ' :=
    mul_le_mul hn' hy dist_nonneg ((valueNonneg _).trans hn')
  rw [e1] at hwit
  nlinarith

end ArtinLSeries.BoxTileEstimates.IdealMvPolynomialCondition_35
