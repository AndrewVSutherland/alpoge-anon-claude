module
public import P.Framework.PointHyperplaneModels.SL2Representations.OnePointCondition
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.FlatSub
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DiracOneAddOneEqTwo

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
open RadialMetricAction BinaryForms SubmoduleSystem FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem mulIdentity_194 {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') {S T : M.Sub Unit} (hS : S ∈ 𝒰) (hT : T ∈ 𝒰') :
    rank (S ⊓ T) = rank S * rank T := by
  have e : S.rectProd T = (S ⊓ T).map (Matrix.of fun (_ : Unit × Unit) (_ : Unit) => (1 : K)) := by
    refine SubmoduleSystem.Sub.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨h1, h2⟩ := hx
      refine ⟨fun _ => x ((), ()), ⟨SubmoduleSystem.Sub.submoduleSystemIff.1 h1 (), ?_⟩, funext fun _ => by simp [arithmeticActionEqSum]⟩
      simpa [arithmeticAction, Fintype.sum_prod_type] using SubmoduleSystem.Sub.submoduleSystemIff.1 (SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.1 h2) ()
    · obtain ⟨y, ⟨h1, h2⟩, rfl⟩ := hx
      exact ⟨SubmoduleSystem.Sub.submoduleSystemIff.2 fun _ => by simpa [arithmeticActionEqSum] using h1,
        SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.2 (SubmoduleSystem.Sub.submoduleSystemIff.2 fun _ => by simpa [arithmeticAction, Fintype.sum_prod_type] using h2)⟩
  rw [← h S T (.gen hS) (.gen hT), e, submoduleSystemIdentity_12]
  intro x hx
  funext u
  simpa [arithmeticActionEqSum] using congrFun hx ((), ())

theorem ceilNonposCastOne (U : M.Sub Unit) : IsIntegerStepWithin (L2Filtration.ofLatticeElement U : M.F) 1 := by
  refine ⟨fun a => ?_, by norm_num [L2Filtration.stepEqBot_2], by norm_num [L2Filtration.stepEqBot_2]⟩
  have key (n : ℤ) : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le
  simp only [L2Filtration.stepEqBot_2, Int.cast_nonpos, Int.ceil_le, Int.cast_zero, by simpa using key 1]

theorem arithmeticActionIdentity_112 (v : OnePoint K) : ∃ c : K, c ≠ 0 ∧ ∀ y : Fin 2 → M.W,
    arithmeticAction M.W (monomialRow (homogeneousCoords v) 2) (arithmeticAction M.W (symPowMatrix (toZeroMatrix v) 2) y) = fun _ => c • y 0 := by
  induction v using OnePoint.rec <;> [refine ⟨-1, by simp, ?_⟩; refine ⟨1, one_ne_zero, ?_⟩] <;>
    exact fun y => funext fun _ => by
      simp [arithmeticActionEqSum, monomialRow, symPowMatrix, rowPolynomial, toZeroMatrix, homogeneousCoords, Fin.sum_univ_two, Polynomial.coeff_X,
        Polynomial.coeff_one]

theorem xLeStep {X : M.Sub (Fin 2)} {U : M.Sub Unit} {v : OnePoint K} (h : X.map (monomialRow (homogeneousCoords v) 2) ≤ U) :
    X ≤ (piSubspace fun j : Fin 2 => (L2Filtration.ofLatticeElement U).step ((1 : ℕ) - j)).map (symPowMatrix (toZeroMatrix v) 2) := by
  obtain ⟨c, hc, logHeightLeFinrank⟩ := arithmeticActionIdentity_112 (M := M) v
  have hs : symPowMatrix (toZeroMatrix v) 2 * (symPowMatrix (toZeroMatrix v) 2)⁻¹ = 1 := by
    refine Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ?_)
    induction v using OnePoint.rec <;> simp [Matrix.det_fin_two, symPowMatrix, rowPolynomial, toZeroMatrix,
        Polynomial.coeff_one]
  calc X = (X.map (symPowMatrix (toZeroMatrix v) 2)⁻¹).map (symPowMatrix (toZeroMatrix v) 2) := by
        rw [SubmoduleSystem.Sub.hIdentity, hs, SubmoduleSystem.Sub.matrixEqS]
    _ ≤ _ := SubmoduleSystem.Sub.monoIdentity _ (le_iInf fun j => ?_)
  refine SubmoduleSystem.Sub.comapSubmoduleIff.1 ?_
  fin_cases j
  · intro y hy
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
    have key : arithmeticAction M.W (symPowMatrix (toZeroMatrix v) 2)⁻¹ x 0 = c⁻¹ • arithmeticAction M.W (monomialRow (homogeneousCoords v) 2) x () := by
      have e := congrFun (logHeightLeFinrank (arithmeticAction M.W (symPowMatrix (toZeroMatrix v) 2)⁻¹ x)) ()
      rw [arithmeticActionIdentity_4 (symPowMatrix (toZeroMatrix v) 2), hs, arithmeticActionEqEval] at e
      rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul]
    convert U.1.smul_mem c⁻¹ (h ⟨x, hx, rfl⟩) using 1
    · norm_num [L2Filtration.stepEqBot_2]
    · funext u
      simpa [arithmeticAction, Fin.sum_univ_two] using key
  · simp [L2Filtration.stepEqBot_2]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K] [PerfectRing K p]

theorem stepBoundInProof_25 (N : Finset (OnePoint K)) (Λ : OnePoint K → M.Sub Unit) {X : M.Sub (Fin 2)}
    (h : ∀ v ∈ N, X.map (monomialRow (homogeneousCoords v) 2) ≤ Λ v) (s : OnePoint K) :
    X.map (monomialRow (homogeneousCoords s) 2) ≤ (frobeniusLimit p N (fun v => L2Filtration.ofLatticeElement (Λ v)) s).step (N.card - 1) := by
  let D : Data M N.card :=
    { g := fun i => toZeroMatrix (N.equivFin.symm i).1
      det := fun i => by induction (N.equivFin.symm i).1 using OnePoint.rec <;> simp [toZeroMatrix,
          Matrix.det_fin_two_of]
      pairwise_point_ne := pairwiseNeEquivFin N
      z := fun i => L2Filtration.ofLatticeElement (Λ (N.equivFin.symm i).1)
      R := fun _ => 1
      int := fun _ => ceilNonposCastOne _ }
  have hN : ∀ v, v ∈ N ↔ v ∈ Set.range fun i => (N.equivFin.symm i).1 := fun v =>
    ⟨fun hvImpl => ⟨N.equivFin ⟨v, hvImpl⟩, by simp⟩, fun ⟨i, e⟩ => e ▸ (N.equivFin.symm i).2⟩
  have hg : ∀ i, D.natDegreeNeEval i (homogeneousCoords (N.equivFin.symm i).1) = 0 := fun i => by
    simp only [Data.natDegreeNeEval, D]
    induction (N.equivFin.symm i).1 using OnePoint.rec <;> simp [toZeroMatrix, homogeneousCoords]
  have hidx : D.sectionCoeffCountAt (N.card - 1) = 2 := by
    simp [Data.sectionCoeffCountAt, Data.sumR, D]
  have hs : homogeneousCoords s ≠ 0 := by induction s using OnePoint.rec <;> simp [homogeneousCoords, Prod.ext_iff]
  rw [singleLeSumZeroLeEq p N _ s D _ hN hg (fun _ => rfl), Data.stepIdentity_4, hidx, Data.isSaturatedIdentity D 2 hs]
  exact SubmoduleSystem.Sub.monoIdentity _ (le_trans (le_iInf fun i => xLeStep (h _ (N.equivFin.symm i).2)) (D.leRflMonotoneLe le_rfl))

omit [Infinite K] [PerfectRing K p] [CharP K p] [Fact p.Prime]

def subInProof_138 (M : FiniteMassSubmoduleSystem.{0} K) : (finsuppEqAdd M).Sub (Fin 2) :=
  (flat (M := M.toSubmoduleSystem)).symm (Sub.columnImage (fun q : Fin 2 × Fin 2 => if q.1 = q.2 then 1 else 0) ⊤)

def aevalNeIdeal (M : FiniteMassSubmoduleSystem.{0} K) (s : OnePoint K) : (finsuppEqAdd M).Sub Unit := (subInProof_138 M).map (monomialRow (homogeneousCoords s) 2)

def inlIdentity (s : OnePoint K) : Fin 2 → K := ![(homogeneousCoords s).2, (homogeneousCoords s).1]

private theorem flatEqSub_3 (s : OnePoint K) : flat (aevalNeIdeal M s : (M.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent (Fin 2)).Sub Unit) =
    (⊤ : M.Sub Unit).columnImage fun q : Unit × Fin 2 => inlIdentity s q.2 := by
  refine (SubmoduleSystem.flat_map (M := M.toSubmoduleSystem) (monomialRow (homogeneousCoords s) 2) (subInProof_138 M)).trans ?_
  rw [subInProof_138, flat.apply_symm_apply, SubmoduleSystem.Sub.scalarColumnImageIdentity_3]
  congr 1
  funext ⟨u, k⟩
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, matrixInProof_307, monomialRow, inlIdentity, Fintype.sum_prod_type]

theorem inlIdentityIff_2 {s : OnePoint K} {x : Unit → Fin 2 → M.W} :
    x ∈ (aevalNeIdeal M s).1 ↔ ∃ w : M.W, x = fun _ k => inlIdentity s k • w := by
  show (fun p : Unit × Fin 2 => x p.1 p.2) ∈ (flat (aevalNeIdeal M s : (M.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent (Fin 2)).Sub Unit)).1 ↔ _
  rw [flatEqSub_3, SubmoduleSystem.Sub.scalarColumnImageIff]
  simp [funext_iff]

theorem inlIdentityNeZero {s s' : OnePoint K} (h : s ≠ s') : inlIdentity s 0 * inlIdentity s' 1 - inlIdentity s 1 * inlIdentity s' 0 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec <;> simp_all [inlIdentity, homogeneousCoords,
      sub_eq_zero, eq_comm]

theorem botIdentity_20 {s s' : OnePoint K} (h : s ≠ s') : aevalNeIdeal M s ⊓ aevalNeIdeal M s' = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨w, rfl⟩ := inlIdentityIff_2.1 hx.1
  obtain ⟨w', hw'⟩ := inlIdentityIff_2.1 hx.2
  have e0 := congrFun (congrFun hw' ()) 0
  have e1 := congrFun (congrFun hw' ()) 1
  have hw : (inlIdentity s 0 * inlIdentity s' 1 - inlIdentity s 1 * inlIdentity s' 0) • w = 0 := by
    rw [sub_smul, mul_smul, mul_smul, smul_comm (inlIdentity s 0), smul_comm (inlIdentity s 1), e0, e1,
      smul_comm (inlIdentity s' 1), sub_self]
  rw [smul_eq_zero_iff_right (inlIdentityNeZero h)] at hw
  exact SubmoduleSystem.Sub.subIff_3.2 (by simp [hw]; rfl)

theorem flatSubEq (hM : M.mass = 1) (s : OnePoint K) : rank (aevalNeIdeal M s) = 1 / 2 := by
  obtain ⟨k, hk⟩ : ∃ k, inlIdentity s k = 1 := by
    induction s using OnePoint.rec <;> simp [inlIdentity, homogeneousCoords, Fin.exists_fin_two]
  rw [show rank (M := finsuppEqAdd M) (aevalNeIdeal M s) = rank (M := M) (flat (aevalNeIdeal M s : (M.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent (Fin 2)).Sub Unit)) / 2
    from flatInProof_5 _, flatEqSub_3, SubmoduleSystem.Sub.columnImage, submoduleSystemIdentity_12, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, hM]
  · norm_num
  · intro x hx
    funext u
    simpa [arithmeticActionEqSum, hk] using congrFun hx ((), k)

theorem oneIdentity_43 (hM : M.mass = 1) : (finsuppEqAdd M).mass = 1 := by
  rw [FiniteMassSubmoduleSystem.mass, show rank (M := finsuppEqAdd M) (⊤ : (finsuppEqAdd M).Sub Unit) =
    rank (M := M) (flat (⊤ : (M.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent (Fin 2)).Sub Unit)) / 2 from flatInProof_5 _, OrderIso.map_top, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, hM]
  norm_num

theorem compLeftInProof (f : Module.End K M.W) (s : OnePoint K) : (aevalNeIdeal M s).DerivationIntermediateFieldCondition (f.compLeft (Fin 2)) := by
  intro x hx
  obtain ⟨w, rfl⟩ := inlIdentityIff_2.1 hx
  exact inlIdentityIff_2.2 ⟨f w, funext fun _ => funext fun k => map_smul f (inlIdentity s k) w⟩
end ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
