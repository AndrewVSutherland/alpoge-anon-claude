import P.PureShimuraVarieties.ProjectiveEmbeddings.MvPolynomialSubgroupCondition
import P.PureShimuraVarieties.ProjectiveEmbeddings.SubgroupOfCone

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding.repEqZero
open Set PureShimura.mvPolynomialInProof_2

theorem totalDegreeEqAeval : MvPolynomialSubgroupCondition_22 := fun v cone normLeSum_2 mkHu ⟨S⟩ D Γ M M0 l le => by
  classical
  have m : ∀ N, N ∣ 3 * M → D.subMembership (3 * M) ≤ D.subMembership N := fun N d γ g => ((v.lv D N).1 γ).2 ⟨subgroupEquiv_2 v.lv g, fun i j =>
    (Int.natCast_dvd_natCast.2 d).trans ((((v.lv D _).1 γ).1 g).2 i j)⟩
  have p : 0 < 3 * M := Nat.mul_pos three_pos M0
  have f : ∀ H ≤ D.subMembership 1, ((D.subMembership (3 * M)).subgroupOf H).FiniteIndex := fun H h => ⟨fun z => ((v.ixImpl D).1 _ p).2.1
    (Subgroup.relIndex_eq_zero_of_le_right h z)⟩
  obtain ⟨w, u, G⟩ := algebIdentity v.lv v.ho v.nu cone normLeSum_2 ((S.C D).base 3 three_pos dvd_rfl).1 ((S.C D).base _ p (dvd_mul_right 3 M)).1
    ⟨m 3 (dvd_mul_right 3 M), f _ fun _ g => subMembershipMembership v.lv (subgroupEquiv_2 v.lv g)⟩ ((m M (dvd_mul_left M 3)).trans l)
    fun y h => ⟨addBoundLieClosure v.a2 v.lieClosure mkHu _ three_pos dvd_rfl h, addBoundLieClosure v.a2 v.lieClosure mkHu _ p (dvd_mul_right 3 M) h⟩
  have := f Γ le
  obtain ⟨N, t, T⟩ := G.norm v.lv v.ho v.nu le fun γ g y => subgroupEquivArithmeticAction v.lv v.addBound_3 v.mulVecLinArithmeticAction v.lieClosure (le g)
  obtain ⟨r, t, T⟩ := T.fin
  exact ⟨r, _, t, ⟨fun i => ⟨fMemMinpolyIdentity v.nu (T.isHomogeneousIdentity i).1 (T.isHomogeneousIdentity i).2.2, (T.isHomogeneousIdentity i).2.1⟩, T.ne, T.sep⟩, fun i => (T.isHomogeneousIdentity i).2.2,
    fun y h => (T.alg y h).evalLePow⟩
end PureShimura.ProjectiveEmbedding.repEqZero
