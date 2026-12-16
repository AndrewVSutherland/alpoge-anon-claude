module
public import P.ResidueGeometry.FiltrationSystems.SubmoduleZMod

@[expose] public section
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.InsertEraseMinSelfTheory
open ResidueGeometry
variable {p m : ℕ} {ι : ℕ ↪ ℕ} {g : stableGLModPow p m} {d : ℕ} {a : VectorModPow p m}

private def polynomialMvPolynomial_30 (ι : ℕ ↪ ℕ) (ω : MixedSampleSpace) : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) where
  toFun a := isHomogeneousIdentity ι a ω
  map_add' a b := congrFun (formEqSym ι a b) ω
  map_smul' c a := congrFun (mulEqMvPolynomial ι c a) ω

theorem valueEqZero_244 : a ∈ low p m d ↔ ∀ l, d ≤ l → a l = 0 := by
  simp only [low, Finsupp.mem_supported', Set.mem_Iio, not_lt]

theorem aEqSum_3 (h : a ∈ low p m d) : a = ∑ l : Fin d, a l • basisVec l := by
  ext k
  rw [Finsupp.finsetSum_apply]
  simp only [basisVec, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun l => if l = k then a l else 0), Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · exact valueEqZero_244.1 h k (by simpa using hk)

private theorem finrankIdentityMemLow (hg : stableGL.ActsBelow g d) (l : Fin d) : ResidueGeometry.column g l ∈ low p m d :=
  valueEqZero_244.2 fun k hk => Finsupp.notMem_support_iff.1 fun hm => by
    have := Finset.mem_range.1 (hg.2 l l.2 hm)
    omega

theorem finrankIdentityIdentity_11 (h : g.1.symm a ∈ low p m d) :
    isHomogeneousIdentity ι a = fun ω => ∑ l : Fin d, g.1.symm a l * isHomogeneousIdentity ι (ResidueGeometry.column g l) ω := by
  funext ω
  change polynomialMvPolynomial_30 ι ω a = _
  conv_lhs => rw [← g.1.apply_symm_apply a, aEqSum_3 h]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

theorem lowMembership_2 (hg : stableGL.ActsBelow g d) (h : a ∈ low p m d) : g.1 a ∈ low p m d := by
  rw [aEqSum_3 h, map_sum]
  exact Submodule.sum_mem _ fun l _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (finrankIdentityMemLow hg l)

variable [Fact p.Prime]

theorem lowEqAdd (hg : stableGL.ActsBelow g d) (hg' : stableGL.ActsBelow g⁻¹ d) :
    low p m d = wittVector_3 g fun _ : Fin d => m + 1 := by
  ext a
  rw [valueEqZero_195 fun _ => le_rfl]
  simp [← valueEqZero_244]
  exact ⟨lowMembership_2 hg', fun h => by simpa using lowMembership_2 hg h⟩

theorem submoduleSizeGtFinrankIdentity (hg : stableGL.ActsBelow g d) (hg' : stableGL.ActsBelow g⁻¹ d) :
    IsDeterminedBy (submoduleSize (coordIndices (p ^ (m + 1)) ι d)) (fun ω (l : Fin d) => isHomogeneousIdentity ι (ResidueGeometry.column g l) ω) ∧
    IsDeterminedBy (fun ω (l : Fin d) => isHomogeneousIdentity ι (ResidueGeometry.column g l) ω) (submoduleSize (coordIndices (p ^ (m + 1)) ι d)) := by
  refine ⟨fun ω ω' e => funext fun ⟨n, hn⟩ => ?_, fun ω ω' e => funext fun l => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    have sum :=
      congrFun (finrankIdentityIdentity_11 (ι := ι) (a := basisVec k) (finrankIdentityMemLow hg' ⟨k, Finset.mem_range.1 hk⟩))
    have : isHomogeneousIdentity ι (basisVec k : VectorModPow p m) ω = isHomogeneousIdentity ι (basisVec k : VectorModPow p m) ω' := by
      rw [sum, sum]
      exact Finset.sum_congr rfl fun l _ => congrArg (_ * ·) (congrFun e l)
    have lt : ∀ ω : MixedSampleSpace, (ω (coordIndex (p ^ (m + 1)) (ι k)) : ℕ) < p ^ (m + 1) := fun ω =>
      (ω _).2.trans_eq (Nat.sub_add_cancel ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow
        m.succ_ne_zero p)))
    rw [isHomogeneousIdentity, basisVec, finsuppEqCoord, coordVar, coordVar, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω),
      Nat.mod_eq_of_lt (lt ω')] at this
    exact Fin.ext this
  · exact dependsOnRangeImage ι (hg.2 l l.2) fun n hn => congrFun e ⟨n, hn⟩

theorem addEqWittVector_2 {N : subringInProof_5 p m} (h : N.FG) :
    ∃ (g : stableGLModPow p m) (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ N = wittVector_3 g j := by
  obtain ⟨d, hd⟩ := lowIff.1 h
  obtain ⟨g, j, -, -, hj, rfl⟩ := tendstoBound_2 hd
  exact ⟨g, d, j, hj, rfl⟩

end ArithmeticProofFramework.PrimePowerModules.InsertEraseMinSelfTheory
