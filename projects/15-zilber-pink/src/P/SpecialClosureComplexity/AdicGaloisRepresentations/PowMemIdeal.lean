import P.SpecialClosureComplexity.AdicGaloisRepresentations.Matrix

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.GaloisRepresentations.B1Impl
open Matrix PureShimura.L PureShimura.LT PureShimura.LT.A.K PureShimura.SpecialClosureComplexity.R PureShimura.AdicIndexBounds Polynomial
open Algebra (adjoin)
open InvariantKernel (matrixInProof_8)
open SpecialClosureComplexity.MaxStepsIsLeTheory (HFCondition)
variable {D : Dt} {x : MatrixMvPolynomialCondition D.n ℝ} {η : FlipCondition D.n ℚ} {V : CoeffConstantZeroCondition D.n}

theorem matrixIdentity_676 {n : ℕ} (N : ℕ) (A : FlipCondition n ℚ) : matrixInProof_8 ((N : ℚ) • A) = (N : ℂ) • matrixInProof_8 A := Matrix.ext fun _ _ => by simp [matrixInProof_8]
theorem normLeN (hx : x ∈ D.X) (h : MvPolynomialIsHomogeneousCondition D.L η) (c : Commute (matrixInProof_4 η) (ad D.L ℝ x)) (u : η.det ≠ 0) : matrixInProof_16 (matrixInProof_8 η) ∧ ∀ N : ℕ,
    IsIntegral ℤ ((N : ℚ) • η) → ∃ f : ℤ[X], f.Monic ∧ f.natDegree ≤ D.n ∧ aeval ((N : ℚ) • η) f = 0 ∧
      (f.map (algebraMap ℤ ℂ)).Separable ∧ ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ N := by
  obtain ⟨d, s⟩ : matrixInProof_16 (matrixInProof_8 η) ∧ ∀ μ ∈ spectrum ℂ (matrixInProof_8 η), ‖μ‖ = 1 := SpecialClosureComplexity.MaxStepsIsLeTheory.matrixIdentity_276 η ▸ topEqAlg (matrixPosDef (yMemPts hx)) (by
    have := congrArg matrixInProof_4 (h.isKillingDistinct (mul_nonsing_inv η u.isUnit))
    rw [mulIdentity_4, mulIdentity_4, show matrixInProof_4 (isKillingDistinct D.L ℚ) = isKillingDistinct D.L ℝ from Matrix.ext fun _ _ => Rat.cast_intCast _] at this
    rw [matrixInProof_17, mul_neg, neg_mul, mul_assoc, mul_assoc, matrixInProof_21, ← ((Commute.one_right _).add_right ((c.pow_right 2).smul_right (2 : ℝ))).eq,
      ← mul_assoc, ← mul_assoc]
    exact congrArg (fun M => -(M * _)) this)
  refine ⟨d, fun N i => ((zMemSpectrum (matrixIdentity_676 N η ▸ d.subringLinearMap (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ _) _))).2 i).imp
    fun f a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, fun z t => ?_⟩⟩
  obtain ⟨w, finsuppStrictBound, p, χ, q⟩ := vDistinct_2 ((Commute.refl (matrixInProof_8 η)).smul_left (N : ℂ)) (matrixIdentity_676 N η ▸ a.2.2.2.2 z t)
  rw [smul_mulVec, q, smul_smul] at p
  rw [← smul_left_injective ℂ finsuppStrictBound p, norm_mul, s χ (specIffRange.2 ⟨w, finsuppStrictBound, q⟩), mul_one, Complex.norm_natCast]

theorem powMemIdeal (algebraMapIdentity_3 : CenLieCondition) : MatrixIsIntegralCondition := by
  classical
  intro D
  obtain ⟨-, E, e1, e2, e3Impl, e4⟩ := algebraMapIdentity_3 D
  choose y y0Impl hy using fun p : E × Fin D.n × Fin D.n =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 ((e4 _ p.1.2).1 p.2.1 p.2.2)).exists_integral_multiple
  obtain ⟨c, hc⟩ := HFCondition.le (f := fun T => (∏ p, y p).natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n))
    (by repeat' first | exact .idImpl | exact .coeffEqSupport _ | apply HFCondition.add | apply HFCondition.mul | apply HFCondition.pow)
  replace hc : ∀ T, (∏ p, y p).natAbs * (T ^ D.n * ((2 * T + 1) ^ D.n) ^ D.n) ≤ (T + 2) ^ c := fun T => by
    exact_mod_cast hc T T (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)
  refine ⟨c, fun x hx η N N' q h k cm ⟨p, u, A, _, a, _⟩ p' i => ?_⟩
  obtain ⟨dg, z⟩ := normLeN hx h k u
  obtain ⟨f, f1, f2, f3Impl, f4, f5⟩ := z N' i
  obtain ⟨d, d0, d1, d2⟩ := valuationBound_5 f1 f2 f4 f5
  refine ⟨(zMemSpectrum dg).1, (∏ p, y p).natAbs * (N ^ D.n * d), mul_pos (Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => y0Impl p))
    (mul_pos (pow_pos (Nat.pos_of_mul_pos_right p) _) d0), le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left
      le_self_add _) (d1.trans (by have := Nat.le_add_left N' N; gcongr)))) (hc (N + N')), fun v o π m id a' b' => ?_⟩
  rw [← mul_one π, ← e2, Finset.mul_sum, Finset.smul_sum, Matrix.sum_apply]
  refine logBound_12 _ zero_le_one fun ε r => ?_
  obtain ⟨ψ, g⟩ : ∃ ψ : ℂ → ℂ, ∀ μ w, matrixInProof_8 η *ᵥ w = μ • w → π *ᵥ ε *ᵥ w = ψ μ • ε *ᵥ w := by
    clear id
    induction m using Algebra.adjoin_induction with
    | mem X m =>
      obtain rfl | m := m
      · exact ⟨fun μ => μ, fun μ w t => by
          rw [comapValuation (show Commute (matrixInProof_8 η) ε from (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulLeft ℂ (matrixInProof_8 η))
            (LinearMap.mulRight ℂ (matrixInProof_8 η)))).2 (Set.image_subset_iff.2 fun ω k => (Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans
              ((congrArg matrixInProof_8 (cm ω k)).trans (Matrix.map_mul (f := Rat.castHom ℂ)))) (e3Impl.le (Submodule.subset_span r))), t, mulVec_smul]⟩
      · obtain ⟨s, t : _ = X * ε⟩ := Submodule.mem_span_singleton.1 ((Submodule.span_le (p := (Submodule.span ℂ {ε}).comap
          (LinearMap.mulRight ℂ ε))).2 (fun ε' r' => show ε' * ε ∈ Submodule.span ℂ {ε} by
            obtain rfl | k := eq_or_ne ε' ε
            · exact ((e1 _).1 r).1.symm ▸ Submodule.mem_span_singleton_self _
            · exact ((e4 _ r').2 ε r k).symm ▸ zero_mem _) (e3Impl.ge (Submodule.subset_span m)))
        exact ⟨fun _ => s, fun μ w _ => by rw [mulVec_mulVec, ← t, smul_mulVec]⟩
    | algebraMap s => exact ⟨fun _ => s, fun μ w _ => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨ψ + χ, fun μ w t => by
        rw [add_mulVec, a μ w t, b μ w t, Pi.add_apply, add_smul]⟩
    | mul X Y _ _ a b => exact a.elim fun ψ a => b.elim fun χ b => ⟨χ * ψ, fun μ w t => by
        rw [← mulVec_mulVec, b μ w t, mulVec_smul, a μ w t, Pi.mul_apply, mul_smul]⟩
  obtain ⟨M, -, l⟩ := existsAdjoinCast ((N' : ℂ) • matrixInProof_8 η) fun μ => (if ψ (μ / N') = 1 then 1 else 0 : ℤ)
  rw [show π * ε = ε * M from dg.ext fun μ w t => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, l (N' * μ) w (by rw [smul_mulVec, t, smul_smul]), mulVec_smul]
    simp only [mul_div_cancel_left₀ μ (Nat.cast_ne_zero.2 p'.ne')]
    split_ifs with s
    · rw [g μ w t, s, Int.cast_one]
    · rw [Int.cast_zero, zero_smul]
      refine (smul_eq_zero.1 (?_ : (ψ μ - 1) • π *ᵥ ε *ᵥ w = 0)).resolve_left (sub_ne_zero.2 s)
      rw [sub_smul, one_smul, ← mulVec_smul, ← g μ w t, mulVec_mulVec _ π π, id, sub_self], Nat.cast_mul, ← smul_mul_smul_comm,
    Nat.cast_mul, Nat.cast_pow]
  refine valGt (fun i j => ?_) (matrixInProof_464 (dg.subringLinearMap (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ _) _)) f1 f2 f4 (by
    rw [← matrixIdentity_676]
    exact (aeval_algHom_apply (Rat.castHom ℂ).mapMatrix.toIntAlgHom ((N' : ℚ) • η) f).trans
      ((congrArg _ f3Impl).trans (map_zero _))) d2 (fun i j => ?_) l) a' b'
  · obtain ⟨t, s⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem y (Finset.mem_univ (⟨ε, r⟩, i, j)))
    rw [Matrix.smul_apply, ← Int.cast_natCast, s, Int.cast_smul_eq_zsmul, mul_comm, mul_smul]
    exact natAbsIsNonarchimedean ((hy (⟨ε, r⟩, i, j)).zsmul t)
  · have e : (q : ℂ) * ((N : ℂ) • (N' : ℂ) • matrixInProof_8 η) i j = ((N' * A i j : ℤ) : ℂ) := by
      have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ a i j)
      simp only [SubgroupZModCondition.isAlgebraicIff, map_apply, Matrix.smul_apply, smul_eq_mul, matrixInProof_8] at this ⊢
      push_cast at this ⊢
      linear_combination -(N' : ℂ) * this
    have := existsEqNegOfNatSmul (v := v) (N' * A i j)
    rwa [← e, map_mul, o, one_mul] at this

end PureShimura.GaloisRepresentations.B1Impl
