import P.SpecialClosureComplexity.AdicRootDecompositions.Submonoid

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.NormNatCastEqOneIffPadicTheory
open Matrix L
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2 isAlgebraicIff)
open W (aevalIff_2 IsStarProjectionCondition)
variable {D : Dt} {M N : ℕ}
def submoduleResidueField (D : Dt) : Subgroup (∀ l : PrImpl, SubsemiringDepSubringCondition D.n l) where
  carrier := {a | ∀ M, 0 < M → ∃ q ∈ Q D, ∀ l : PrImpl, (a l)⁻¹ * existsCastSubmatrix l q ∈ submonoidInProof_2 D M l}
  one_mem' _ _ := ⟨1, one_mem _, fun l => by simp⟩
  mul_mem' {a b} p q M m := by
    obtain ⟨y, y1Impl, y2⟩ := q M m
    obtain ⟨N, n⟩ := existsNumDen y
    obtain ⟨x, x1, x2Impl⟩ := p (M * N ^ 2) (mul_pos m (pow_pos n.1 2))
    refine ⟨x * y, mul_mem x1 y1Impl, fun l => ?_⟩
    convert mul_mem (y2 l) (mulMemSubmonoid_2 n.1 (subMembershipMvPolynomialMem y1Impl l) ((detIff n.1).2 n l) (x2Impl l)) using 1
    rw [map_mul, Pi.mul_apply]; group
  inv_mem' {a} p M m := by
    obtain ⟨y, y1Impl, y2⟩ := p 1 one_pos
    obtain ⟨N, n⟩ := existsNumDen y
    obtain ⟨x, x1, x2Impl⟩ := p (M * N ^ 2) (mul_pos m (pow_pos n.1 2))
    refine ⟨x⁻¹, inv_mem x1, fun l => ?_⟩
    convert mulMemSubmonoid_2 n.1 (mul_mem (kMembership_15 (y2 l)) (inv_mem (subMembershipMvPolynomialMem y1Impl l))) (one_mul (‖(N : ℚ_[l])‖⁻¹) ▸ cardInProof_3 (submonoidMemUnitsIff (y2 l))
      (castMatrixLinearCombination ((detIff n.1).2 n l)) one_pos.le (by positivity)) (inv_mem (x2Impl l)) using 1
    rw [map_inv, Pi.inv_apply]; group
theorem subgroupBound_9 (xIdentity_6 : MvPolynomialSubgroupCondition_2) (l : ℕ) [Fact l.Prime] : subgroupInProof_27 D.L ℚ_[l] ≤ G D.L ℚ_[l] := by
  obtain ⟨C, h⟩ := xIdentity_6 (D.n + 2)
  exact (h _ D.L _ (subIffIdeal l) _ ⟨le_rfl, (inv_mul_cancel₀ ((subIffIdeal l).ν.ne_zero (mul_ne_zero
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) (detNeZero D.mem)))).ge⟩).1
theorem subgroupLeComap (derivationCondition_2 : E.DerivationCondition) (xIdentity_6 : MvPolynomialSubgroupCondition_2) (s : IsStarProjectionCondition D) (l : PrImpl) : subgroupInProof_27 D.L ℚ_[l] ≤ (submoduleResidueField D).comap (MonoidHom.mulSingle _ l) := by
  refine (Subgroup.closure_le _).2 fun g ⟨y, y1Impl, y2⟩ M m => ?_
  obtain ⟨p, p3Impl, hp⟩ := Nat.exists_infinite_primes (l.1 + 3)
  haveI := Fact.mk hp
  have c : p.Coprime l := (Nat.coprime_primes hp l.2).2 (by omega)
  obtain ⟨e, M', d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m.ne' l l.2.ne_one
  obtain ⟨B, constantZeroImpl, hB⟩ := (Set.finite_range fun x : Fin D.n × Fin D.n => g⁻¹.1 x.1 x.2).isBounded.exists_pos_norm_le
  have o := valuePos_17 (p := l) (mul_pos m l.2.pos)
  obtain ⟨α, ⟨a1, ⟨j, a2⟩, a3⟩, a4Impl⟩ := derivationCondition_2 D l (p * M') y (notBallCountable s) (mul_pos hp.pos (Nat.pos_of_mul_pos_left m))
    (c.mul_left (l.2.coprime_iff_not_dvd.2 d).symm) y1Impl _ (div_pos o constantZeroImpl)
  obtain ⟨q, q1Impl, rfl⟩ := existsMatrixNormBound p (by omega) a1 c (dvd_mul_right _ _) a3
  refine ⟨q, q1Impl, fun l' => ?_⟩
  rw [MonoidHom.mulSingle_apply]
  obtain rfl | o' := eq_or_ne l' l
  · rw [Pi.mulSingle_eq_same]
    have t := matrixInProof_25.mul (v := subIffIdeal l') (A := g⁻¹.1) (B := (existsCastSubmatrix l' q).1 - g.1) (fun i j => hB _ ⟨(i, j), rfl⟩)
      (fun i j => (y2 ▸ a4Impl i j :).le) constantZeroImpl.le (div_pos o constantZeroImpl).le
    rw [mul_div_cancel₀ _ constantZeroImpl.ne', mul_sub, g.inv_mul] at t
    exact pullIffSubring (norm_nonneg _) (logBound_23 _) (mul_mem (inv_mem (subgroupBound_9 xIdentity_6 _ (Subgroup.subset_closure ⟨y, y1Impl, y2⟩))) (subMembershipMvPolynomialMem q1Impl _))
      (matrixInProof_185 t (normBoundInProof_16 (dvd_mul_right _ _))) (matrixInProof_558 t o.le ((normBoundInProof_16 (dvd_mul_left _ _)).trans_lt Padic.norm_p_lt_one)
        (g⁻¹ * existsCastSubmatrix l' q).mul_inv matrixMatrix_2)
  · have c' := (Nat.coprime_primes l'.2 l.2).2 fun e => o' (Subtype.ext e)
    have u := Padic.norm_natCast_eq_one_iff.2 c'
    rw [Pi.mulSingle_eq_of_ne o', inv_one, one_mul]
    exact pullIffSubring (norm_nonneg _) (logBound_23 _) (subMembershipMvPolynomialMem q1Impl _) (matrixInProof_185 (matrixCastHom a3 c') ((normBoundInProof_16 (dvd_mul_left _ _)).trans (by simp [u])))
      (matrixInProof_185 ((detIff a2.1).2 a2 l').2 (by simp [u]))
theorem degreeEqPow (derivationCondition_2 : E.DerivationCondition) (xIdentity_6 : MvPolynomialSubgroupCondition_2) : SubmoduleCardCondition_2 := fun D s T g M m a b => by
  refine (?_ : g ∈ submoduleResidueField D) M m
  induction T using Finset.induction_on generalizing g with
  | empty => exact (funext fun l => b l (by simp) : g = 1) ▸ one_mem _
  | insert l T n ih =>
    convert mul_mem (Subgroup.mem_comap.1 (subgroupLeComap derivationCondition_2 xIdentity_6 s l (a l (by simp)))) (ih (Function.update g l 1)
      (fun l' c => by rw [Function.update_of_ne (by rintro rfl; exact n c)]; exact a l' (by simp [c]))
      fun l' c => by by_cases e : l' = l <;> [(subst e; simp); (rw [Function.update_of_ne e]; exact b l' (by simp [c, e]))]) using 1
    funext l'
    rw [Pi.mul_apply, MonoidHom.mulSingle_apply]
    obtain rfl | e := eq_or_ne l' l <;> simp [*]
end PureShimura.AdicIndexBounds.NormNatCastEqOneIffPadicTheory
