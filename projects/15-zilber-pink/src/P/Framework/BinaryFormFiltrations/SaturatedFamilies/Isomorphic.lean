module
public import P.Framework.SubmoduleSystems.L2Filtrations.ExistsLift2
public import P.Framework.SubmoduleSystems.L2Filtrations.MonotoneMapRelIff

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.OnePointHzTheory
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem genIdentity_14 {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) :
    submonoidEnd_2.hom φ hφ (submonoidEnd_2.gen Λ f 𝔟 h) = submonoidEnd_2.gen Λ f (𝔟.hom φ) ((𝔟.iffAlgebraMapISupCongr φ hφ).2.1.2 h) :=
  submonoidEnd_2.ext fun _ => (𝔟.appIdentity_5 φ hφ _).symm

section monotoneInProof_97
variable [DecidableEq K] (γ : GL (Fin 2) K)

omit [Infinite K] in
theorem existsOnePointRingHom (f : ℕ) : ∃ γ' : GL (Fin 2) K, ∀ s, Λ.down f (γ • s) = γ' • Λ.down f s := by
  refine ⟨Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ, fun s => ?_⟩
  have e := OnePoint.map_smul ((Λ.φ.symm : K →+* K) ^ f) γ s
  simp only [RingHom.coe_pow, RingEquiv.coe_toRingHom] at e
  exact e

theorem submonoidEndIdentity_10 {f : ℕ} {γ' : GL (Fin 2) K} (hγ : ∀ s, Λ.down f (γ • s) = γ' • Λ.down f s) (𝔟 : SaturatedFamily M)
    (h : 𝔟.HasFiniteDegree) : submonoidEnd_2.algebraMapInProof_7 γ (submonoidEnd_2.gen Λ f 𝔟 h) = submonoidEnd_2.gen Λ f (𝔟.algebraMapInProof_7 γ') ((𝔟.algebraMapIdentity_32 γ').2.1.2 h) := by
  refine submonoidEnd_2.ext fun t => ?_
  show 𝔟.fiber (homogeneousCoords (Λ.down f (γ • t))) = (𝔟.algebraMapInProof_7 γ').fiber (homogeneousCoords (Λ.down f t))
  obtain ⟨a, ha, e⟩ := depIdentityEq γ' (Λ.down f t)
  rw [hγ, SaturatedFamily.algebraMapEqAdd, e, SaturatedFamily.matrixMatrixIdentityEq _ _ ha]
end monotoneInProof_97

omit [Infinite K] in
theorem algebraMapNeZero_3 (i : ℕ) : Λ.q ^ i ≠ 0 := pow_ne_zero i Λ.q_pos.ne'

namespace OnePointSubmonoidEndSubGenData
variable {j : ℕ} {s : OnePoint K} {c c' : TopIntSmulSubData M} {F F' : submonoidEnd_2 Λ M →o M.Sub Unit} (hF : OnePointSubmonoidEndSubGenData j s c F)
include hF

theorem comapBound (x : submonoidEnd_2 Λ M) : L2Filtration.PairingsCancelAt c.z c.z' (F x) := by
  refine c.topInProof.supClosedInclusion.2.2.2.2 (show F x ∈ RealValuedLattice.isAlgClosedIsLocalRing _ from fun ε hε => ?_)
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, hy⟩ := xMembership_9 j x ε hε
  refine ⟨_, ?_, (hF.rankBound _ _).trans_lt hy⟩
  have hk := SaturatedFamily.submonoidEndComapBound (g := toZeroMatrix (Λ.down (j + i) s)) (matrixNeZero_3 _) 𝔟 (c.smul (Λ.q ^ i))
  rw [smulIdentity_3, smulIdentity_2] at hk
  unfold L2Filtration.PairingsCancelAt at hk
  rw [matrixIdentity_2, matrixIdentity_2, ← mul_add] at hk
  show L2Filtration.PairingsCancelAt c.z c.z' (F (submonoidEnd_2.gen Λ (j + i) 𝔟 h))
  rw [hF.gen]
  exact (mul_eq_zero.1 hk).resolve_left (by exact_mod_cast algebraMapNeZero_3 i)

theorem aevalIff (hz : c.z = 0) (x : submonoidEnd_2 Λ M) : F x = x.1 s :=
  xMembershipSubBoundEq j F.monotone (fun _ _ h => h s) hF.val (fun y => submonoidEnd_2.aevalEqEval_2 s y) (fun i 𝔟 h => by
    rw [hF.gen]
    show 𝔟.subInProof_12 (toZeroMatrix (Λ.down (j + i) s)) (c.smul (Λ.q ^ i)) = 𝔟.fiber (homogeneousCoords (Λ.down (j + i) s))
    rw [SaturatedFamily.submonoidEndAevalIffEq (matrixNeZero_3 _) _ _ (by rw [smulIdentity_3, hz, RadialMetricAction.valueEqZero_10])]
    rcases onePointAddNegEqZeroEq (Λ.down (j + i) s) with e | e
    · rw [e]
    · rw [e, ← neg_one_smul K (homogeneousCoords _), SaturatedFamily.matrixMatrixIdentityEq _ _ (neg_ne_zero.2 one_ne_zero)]) x

theorem succImpl : OnePointSubmonoidEndSubGenData (j + 1) s (c.smul Λ.q) F where
  val := hF.val
  gen i 𝔟 h := by
    rw [show j + 1 + i = j + (i + 1) by omega, hF.gen (i + 1)]
    exact (hzEq 𝔟 (by rw [smulIdentity_9, pow_succ]) (by rw [smulIdentity_5, pow_succ])).symm

theorem congr (m : ℤ) (hz : c'.z = c.z.shift m) (hz' : c'.z' = c.z'.shift (-m)) : OnePointSubmonoidEndSubGenData j s c' F where
  val := hF.val
  gen i 𝔟 h := by
    rw [hF.gen]
    refine (SaturatedFamily.submonoidEndIsomorphicEq (g := toZeroMatrix (Λ.down (j + i) s)) (matrixNeZero_3 _) 𝔟 (c.smul (Λ.q ^ i)) (matrixNeZero_3 _)
      (a := 1) (one_smul K _).symm (c'.smul (Λ.q ^ i)) ((Λ.q ^ i : ℕ) * m) ?_ ?_).symm
    · rw [smulIdentity_3, smulIdentity_3, hz, natAbsIdentity_9 (algebraMapNeZero_3 i)]; congr 1; push_cast; ring
    · rw [smulIdentity_2, smulIdentity_2, hz', natAbsIdentity_9 (algebraMapNeZero_3 i)]; congr 1; push_cast; ring

theorem isomorphicImpl (hF' : OnePointSubmonoidEndSubGenData j s c F') (x : submonoidEnd_2 Λ M) : F x = F' x :=
  xMembershipSubBoundEq j F.monotone F'.monotone hF.val hF'.val (fun i 𝔟 h => by rw [hF.gen, hF'.gen]) x

theorem algebraMapInProof_7 [DecidableEq K] (γ : GL (Fin 2) K) {t : OnePoint K} (hF' : OnePointSubmonoidEndSubGenData j t c F') (e : s = γ • t) (x : submonoidEnd_2 Λ M) :
    F' (submonoidEnd_2.algebraMapInProof_7 γ x) = F x := by
  refine xMembershipSubBoundEq j (F'.monotone.comp (submonoidEnd_2.algebraMapInProof_7 γ).monotone) F.monotone
    (fun y => (hF'.val _).trans (submonoidEnd_2.algebraMapIdentity_53 γ y)) hF.val (fun i 𝔟 h => ?_) x
  obtain ⟨γ', hγ⟩ := existsOnePointRingHom (Λ := Λ) γ (j + i)
  simp only [Function.comp_apply]
  rw [submonoidEndIdentity_10 γ hγ 𝔟 h, hF'.gen, hF.gen, e]
  unfold subInProof_82
  rw [hγ, algebraMapIdentity_29]

theorem hom {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) {d : TopIntSmulSubData N} {G : submonoidEnd_2 Λ N →o N.Sub Unit}
    (hG : OnePointSubmonoidEndSubGenData j s d G) (hz : d.z = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z) (hz' : d.z' = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z') (x : submonoidEnd_2 Λ M) :
    G (submonoidEnd_2.hom φ hφ x) = φ.app Unit (F x) := by
  refine xMembershipSubBoundEq j (G.monotone.comp (submonoidEnd_2.hom φ hφ).monotone) ((OrderHomClass.mono (φ.app Unit)).comp F.monotone)
    (fun y => (hG.val _).trans (submonoidEnd_2.submonoidEndAppEq φ hφ y)) (fun y => (hφ (F y)).trans (hF.val y)) (fun i 𝔟 h => ?_) x
  simp only [Function.comp_apply]
  rw [genIdentity_14 φ hφ, hG.gen, hF.gen]
  exact SaturatedFamily.appHz (matrixNeZero_3 _) 𝔟 _ φ hφ _ (by rw [smulIdentity_3, smulIdentity_3, hz, FiniteMassSubmoduleSystem.coneIdentity_2])
    (by rw [smulIdentity_2, smulIdentity_2, hz', FiniteMassSubmoduleSystem.coneIdentity_2])

theorem mulBoundInProof_54 (hF' : OnePointSubmonoidEndSubGenData j s c' F') {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, LowOrbitRangeActionData A B (c.z.step a) ∧ LowOrbitRangeActionData A B (c.z'.step a) ∧ LowOrbitRangeActionData A B (c'.z.step a) ∧
      LowOrbitRangeActionData A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x : submonoidEnd_2 Λ M) :
    RealValuedLattice.rankDistance (F x) (F' x) ≤ 4 * FiniteMassSubmoduleSystem.rank B := by
  have key : ∀ y ∈ aevalEqZero_3 Λ M j, RealValuedLattice.rankDistance (F y) (F' y) ≤ 4 * FiniteMassSubmoduleSystem.rank B := by
    rintro _ ⟨i, 𝔟, h, rfl⟩
    have hn : ((Λ.q ^ i : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast algebraMapNeZero_3 i
    rw [hF.gen, hF'.gen]
    refine SaturatedFamily.stepLeMul (matrixNeZero_3 _) 𝔟 _ _ hAB (fun a => ?_) (fun a => ?_)
    · simp only [smulIdentity_3, smulIdentity_2, L2Filtration.stepBoundInProof hn]; exact hs _
    · simp only [smulIdentity_3, smulIdentity_2, L2Filtration.stepBoundInProof hn]; exact he _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, hy, hxy⟩ := xMembership_9 j x (ε / 2) (half_pos hε)
  linarith [key y hy, RealValuedLattice.relBound_4 (F x) (F y) (F' x), RealValuedLattice.relBound_4 (F y) (F' y) (F' x),
    hF.rankBound x y, hF'.rankBound y x, RealValuedLattice.supCommInfCommEq y x]

end OnePointSubmonoidEndSubGenData

end BinaryForms.OnePointHzTheory
end ArithmeticProofFramework
