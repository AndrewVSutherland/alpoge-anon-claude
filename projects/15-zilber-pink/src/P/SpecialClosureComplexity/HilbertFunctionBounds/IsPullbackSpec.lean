import P.SpecialClosureComplexity.HilbertFunctionBounds.SubmoduleConditionCondition
import P.SpecialClosureComplexity.HilbertFunctionBounds.MulMemCancelLeftSubsetRfl

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.RankOneToCountableTheory
open Matrix PureShimura.Z.subringInProof BallDifferentiableOnCondition
open PureShimura.AdelicGaloisAction (subMembershipLePow arithmeticActionIdentity_2)
open PureShimura.AutomorphicForms.P (arithmeticActionIdentity arithmeticActionEqEval)
open PureShimura.H (valuationStrictBound)
open W (aevalIff_2)
open SiegelModularVarieties.F (isHomogeneousIdentity)
variable {D D₁ : Dt} {ι : submoduleInProof_31 D D₁} {s M : ℕ} {τ : Fin s → FlipCondition D₁.n ℚ} {x y : MatrixMvPolynomialCondition D.n ℝ}
def isPullbackSpec (ι : submoduleInProof_31 D D₁) (τ : Fin s → FlipCondition D₁.n ℚ) : CoeffConstantZeroCondition D.n := (linearMapKer τ).comap ι.mulVecLin
theorem submoduleIffAevalIff_2 : y ∈ submoduleInProof_2 (isPullbackSpec ι τ) ↔ ∀ j, valuationStrictBound D₁ (τ j) (aevalIff_2 ι y) = aevalIff_2 ι y := by
  rw [← submoduleIff_37, L.toRMemSubmodule, L.toRMemSubmodule]
  refine forall_congr' fun φ => ?_
  rw [show φ ∘ aevalIff_2 ι y = ι *ᵥ (φ ∘ y) from funext fun i => by simp [aevalIff_2, mulVec, dotProduct, ← Rat.smul_def]]
  rfl
theorem natDegreeEqQ (b : ∀ a, ι * ad D.L ℚ a = ad D₁.L ℚ (ι *ᵥ a) * ι) (i : ∀ j, D₁.subsemiringDep D₁ (τ j)) (m : x ∈ D.X) (m₁ : aevalIff_2 ι x ∈ D₁.X)
    (h : ∀ j, valuationStrictBound D₁ (τ j) (aevalIff_2 ι x) = aevalIff_2 ι x) :
    D.IntegralIdentityLogCondition (isPullbackSpec ι τ) x ∧ D.submoduleSubmodule (isPullbackSpec ι τ) x = {y ∈ D.X | ∀ j, valuationStrictBound D₁ (τ j) (aevalIff_2 ι y) = aevalIff_2 ι y} :=
  ⟨⟨m, fun v a v' a' => show ι *ᵥ ad D.L ℚ v *ᵥ v' ∈ linearMapKer τ by
    rw [mulVec_mulVec, b, ← mulVec_mulVec]; exact (colIdentitySubmoduleIff i m₁ h).2.1 _ a _ a', submoduleIffAevalIff_2.2 h⟩,
    Set.ext fun _ => and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (submoduleIffAevalIff_2.2 h)).trans submoduleIffAevalIff_2⟩
theorem finsuppLapply_3 (cn : AutomorphicForms.BasisAevalIdentityCondition) (ch : MonodromyFramework.BasisDifferentiableCondition) (boundedDegreePolynomial : SubringBaseCondition) (al : CharZeroFamCondition) (k3 : SiegelModularVarieties.F.subgroupInProof_7) (p2 : SiegelModularVarieties.F.BinaryPolynomialImpl) (S : EvenAevalIdentityValuationData) : SubmoduleConditionCondition_43 S := by
  intro polynomialMvPolynomial ta re elimInProof_5 D cr
  have siImpl : W.IsStarProjectionCondition D := let ⟨_, _, _, _, _, _, _, _, d⟩ := cr; d.cut.existsMvPolynomialIdeal.1
  obtain ⟨n, c₁, ta⟩ := ta D siImpl
  obtain ⟨c₂, r, z, polynomialMvPolynomial⟩ := polynomialMvPolynomial D cr (n + D.n)
  obtain ⟨w₀, E₀, -⟩ := (polynomialMvPolynomial D 1 ((isKillingDistinct D.L ℤ).det.natAbs + 3) 3 siImpl (by omega) ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _), fun x => by simp, fun y m => Set.mem_of_eq_of_mem (nIdentity_2 y) m, by
    push_cast; omega, fun v _ => Submodule.subset_span ⟨1, v, fun _ => by simp, by simp⟩⟩ three_pos dvd_rfl (by omega)).1
  generalize ((isKillingDistinct D.L ℤ).det.natAbs + 3 + 2) ^ c₂ = Δ at E₀
  refine ⟨Δ + (3 + c₁ * 2) * D.n ^ 2 + (2 * n * w₀ + (c₁ + 3) * c₂) * W.existsFderivContDiff D ^ 2, fun y U B M₀ a d valuationBound m0 maxLeMaxRightMap => ?_⟩
  obtain ⟨D₁, ι, X, N, s, τ, s₁, n₁, toAffinePoint, sz, inlInr_2, ht, hU, ex⟩ := ta y U B a d valuationBound
  obtain rfl : U = isPullbackSpec ι τ := Submodule.ext fun v => (hU v).trans mulActionIff.symm
  obtain ⟨w, E, -⟩ := (polynomialMvPolynomial D₁ ι (X + 3) 3 s₁ (by omega) ⟨toAffinePoint.1.imp fun _ p => ⟨p.1, by omega, p.2.2⟩, toAffinePoint.2.1, toAffinePoint.2.2.1, toAffinePoint.2.2.2.1,
    toAffinePoint.2.2.2.2.1.trans (by push_cast; omega), toAffinePoint.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)).1
  obtain ⟨e, j, e0, en, j0Impl, re⟩ := re D D₁ ι X X siImpl s₁ toAffinePoint
  obtain ⟨c, -⟩ := ch D₁
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N ^ 2 * M₀ := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have M3Impl : 3 ∣ M := hM ▸ maxLeMaxRightMap.mul_left _
  obtain ⟨_, θ, 𝒯, b⟩ := boundedDegreePolynomial D M M0 M3Impl
  obtain ⟨K, G⟩ := existsSubMembership b
  have A := al D M _ θ 𝒯 M0 M3Impl b
  have I := fun j => subsemiringDep_7 (ht j).2.2.1.isUnit (ht j).1.1 (ht j).1.2
  have l : ∀ j, ∀ γ ∈ D₁.subMembership M, ∃ β ∈ D₁.subMembership 3, τ j * algebraMapIffMul γ = algebraMapIffMul β * τ j := fun j γ g => by
    obtain ⟨P, P', p, p'⟩ := (ht j).2.2.2
    obtain ⟨S, s1, s2⟩ := valuationIdentity_10 (I j) ⟨_, p.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩ ⟨_, p'.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
      ⟨_, hM⟩ (zModEqOne g)
    obtain ⟨β, b1Impl, b2Impl⟩ := ratLog (subsemiringDep_2 (subsemiringDep_2 (I j) (subsemiringDep_4 g)) (subsemiringDep_3 (I j))) s1 s2
    exact ⟨β, b1Impl, by rw [b2Impl, nonsing_inv_mul_cancel_right _ _ (isUnitDet_4 (I j))]⟩
  obtain ⟨T, u, v⟩ := existsSubMembership_3 I l cn c E M3Impl
  have im := toAffinePoint.2.2.2.1
  have up : ∀ β ∈ D.subMembership M, ∃ β₁ ∈ D₁.subMembership 3, (∀ x, aevalIff_2 ι (arithmeticAction β x) = arithmeticAction β₁ (aevalIff_2 ι x)) ∧ ∀ j, ∃ ε ∈ D₁.subMembership 3, ∀ x,
      valuationStrictBound D₁ (τ j) (arithmeticAction β₁ x) = arithmeticAction ε (valuationStrictBound D₁ (τ j) x) := fun β g => by
    obtain ⟨β₁, p, q⟩ := ex M M0 M3Impl β g
    refine ⟨β₁, subMembershipLePow M3Impl p, fun x => ?_, fun j => (l j β₁ p).imp fun ε t => ⟨t.1, fun x => ?_⟩⟩
    · rw [← arithmeticActionIdentity_13, ← arithmeticActionIdentity_13]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) ((L.mulIdentity_4 _ _).symm.trans ((congrArg matrixInProof_4 q).trans (L.mulIdentity_4 _ _)))).trans
        (mulVec_mulVec _ _ _).symm)
    · rw [← arithmeticActionIdentity_13, ← arithmeticActionIdentity_13, ← mulIdentity_18, t.2, mulIdentity_18]
  have h := submoduleIffAevalIff_2.1 a.2.2
  have ws := (natDegreeEqQ toAffinePoint.2.2.1 I a.1 (im y a.1) h).2
  have idealEqTop : ∀ x, x ∈ {x ∈ D.X | ∀ f ∈ (fun f x => j x ^ (w + w) * f (aevalIff_2 ι x)) '' T, f x = 0} ↔ x ∈ D.X ∧ aevalIff_2 ι x ∈ ZsImpl τ := fun x =>
    and_congr_right fun m => by
      rw [← v, Set.forall_mem_image]
      exact ⟨fun p => ⟨im x m, fun f q => (mul_eq_zero.1 (p q)).resolve_left (pow_ne_zero _ (j0Impl x m))⟩,
        fun p f q => mul_eq_zero_of_right _ (p.2 f q)⟩
  obtain ⟨t1, t2⟩ := A ⊤ D.y₀ ⟨AutomorphicForms.P.mvPolynomialEqSum, fun _ _ _ _ => trivial, fun _ _ => L.yMemSubmodule⟩
  rw [show fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact addSubgroupMembership g n.1)
    fun y n => xMembership ⟨n, L.yMemSubmodule⟩] at t1 t2
  replace t2 : SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) D.X = W.existsFderivContDiff D := by rw [t2, Dt.minpolyIdentity, inf_eq_right.2 fun _ _ => L.yMemSubmodule]; rfl
  obtain ⟨-, -, -, finsuppStrictBound, wd⟩ := E.pos
  refine fun k => sumDistinctLtSuccOfLe (elimInProof_5 _ _ _ θ 𝒯 _ K G _ _ (e * (w + w)) w₀ (Δ * M ^ D.n ^ 2) _ t1 (fun k f a => by_contra fun n => ?_)
    (Set.image_subset_iff.2 fun f q => re _ (subMembershipLePow M3Impl) _ (subMembershipLePow M3Impl) (ex M M0 M3Impl) _ f (u q)) (by positivity) E₀.pos.2.2.2.1
    (fun y n => ?_) k) (baseSubMembershipSubset (subMembershipLePow ⟨_, hM.trans (mul_comm _ _)⟩)) (fun x m => ⟨_, ⟨(A _ _ (L.submoduleSpanInduction a)).2,
      ⟨(A _ _ (L.submoduleSpanInduction a)).1, ?_⟩, fun W ⟨toSubringMembership, le⟩ ge => ?_⟩, xMembership m⟩) (Nat.mul_le_mul_right _ ?_)
  · refine (E₀.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
      (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
    rw [t2]; exact Nat.lt_succ_self _
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z D 3 y = 0 => (E₀.spanBoundLeK y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
    exact ⟨_, baseSubMembershipSubset (subMembershipLePow M3Impl) (E₀.isHomogeneousIdentity a), a0⟩
  · rintro _ ⟨β, g, x, n, rfl⟩
    obtain ⟨β₁, p, q, t⟩ := up β g
    refine (idealEqTop _).2 ⟨addSubgroupMembership g n.1, im _ (addSubgroupMembership g n.1), fun j => ?_⟩
    obtain ⟨ε, t1, t2⟩ := t j
    exact ⟨ε * β₁⁻¹, mul_mem t1 (inv_mem p), by rw [q, t2, (ws.subset n).2, arithmeticActionIdentity, arithmeticActionIdentity_2]⟩
  · haveI : Countable (FlipCondition D₁.n ℤ) := inferInstanceAs (Countable (Fin D₁.n → Fin D₁.n → ℤ))
    haveI : Countable (memPts D₁.n) := Units.val_injective.countable
    obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := logLeFinrank k3 p2 b.model toSubringMembership ((Set.to_countable {γ : Fin s → memPts D₁.n | (∀ j, γ j ∈ D₁.subMembership 3) ∧
        ∃ y ∈ D.X, ∀ j, valuationStrictBound D₁ (algebraMapIffMul (γ j) * τ j) (aevalIff_2 ι y) = aevalIff_2 ι y}).image fun γ => fixedFieldMemIcc (D.subMembership M)
          {y ∈ D.X | ∀ j, valuationStrictBound D₁ (algebraMapIffMul (γ j) * τ j) (aevalIff_2 ι y) = aevalIff_2 ι y}) (by
      rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
      obtain ⟨p, q⟩ := natDegreeEqQ toAffinePoint.2.2.1 (fun j => subsemiringDep_2 (subsemiringDep_4 (g j)) (I j)) n (im y n) e
      beta_reduce
      rw [← q]
      exact (A _ _ (L.submoduleSpanInduction p)).1.1) fun y n => by
      obtain ⟨p, -, q⟩ := (idealEqTop y).1 (le n)
      choose γ g e using q
      have : ∀ j, valuationStrictBound D₁ (algebraMapIffMul (γ j)⁻¹ * τ j) (aevalIff_2 ι y) = aevalIff_2 ι y := fun j => by rw [mulIdentity_18, e, arithmeticActionIdentity_13, arithmeticActionIdentity_2]
      exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, p, this⟩, rfl⟩, xMembership ⟨p, this⟩⟩
    obtain ⟨β, u, x', n, e'⟩ := sub (ge (xMembership (yMemSubmoduleSubmodule_2 a.1)))
    obtain ⟨β₁, p, q, t⟩ := up β u
    refine sub.trans ?_
    rintro _ ⟨β', u', y', n', rfl⟩
    refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, ws.superset ⟨addSubgroupMembership u n'.1, fun j => ?_⟩, by rw [arithmeticActionIdentity, arithmeticActionIdentity_2]⟩
    obtain ⟨ε, t1, t2⟩ := t j
    have k : ∀ y, valuationStrictBound D₁ (algebraMapIffMul (γ j) * τ j) y = y → arithmeticAction (β₁ * γ j) (valuationStrictBound D₁ (τ j) y) = arithmeticAction β₁ y := fun y a => by
      rw [arithmeticActionIdentity, ← arithmeticActionIdentity_13 (γ j), ← mulIdentity_18, a]
    rw [q, t2, invMulEqOneSubtypeEq t1 (mul_mem p (g j)) (subsemiringDepMemOfEqOfMemMem (I j) (im _ n.1)) (by rw [← t2, k _ (n.2 j), ← q, ← e', h j]), k _ (n'.2 j)]
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = B + M₀ + 2 := ⟨_, rfl⟩
    have p : ∀ k, k + 1 ≤ Y ^ k := fun k => Nat.lt_pow_self (by omega)
    have q : X + N ≤ Y ^ c₁ := sz.trans (Nat.pow_le_pow_left (by omega) _)
    have hRLeY : 6 ≤ Y ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 3)
    have q' : w ≤ Y ^ ((c₁ + 3) * c₂) := by
      rw [pow_mul, pow_add]; exact le_trans (by omega) (wd.trans (Nat.pow_le_pow_left (by nlinarith) _))
    rw [t2, ← hY, pow_add, pow_add, pow_mul, pow_mul Y (_ + _), pow_add, pow_add, pow_mul Y c₁, hM, mul_right_comm 3]
    refine Nat.mul_le_mul (Nat.mul_le_mul (by linarith [p Δ]) (Nat.pow_le_pow_left (Nat.mul_le_mul ?_
      (Nat.pow_le_pow_left (by omega) _)) _)) (Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul (p _) q')) _)
    · rw [pow_succ]; exact Nat.mul_le_mul (p 2) (by omega)
    · nlinarith [Nat.mul_le_mul_right ((w + w) * w₀) (en.trans n₁)]

end PureShimura.SpecialClosureComplexity.RankOneToCountableTheory
