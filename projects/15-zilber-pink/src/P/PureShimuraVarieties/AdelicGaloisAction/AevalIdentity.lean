import P.PureShimuraVarieties.AdelicGaloisAction.CardMembershipENat
import P.PureShimuraVarieties.AdelicGaloisAction.RowOffDiag
import P.IntegralShimuraModels.MaximalSpecialFiniteness.Weight

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.OfNotNotOfModuleFiniteTheory
open PureShimura Matrix PureShimura.LT PureShimura.LT.A PureShimura.L Complex Submodule PureShimura.matrixInProof_3.TopAdjoinIUnionTheory PureShimura.HeckeFrobenius.ProdInductionNonemptyIsAlgebraicTheory
variable {F G : Sc} {R : ℕ} {D : Dt} {c : MatrixMvPolynomialCondition D.n ℝ} {𝔱 U : CoeffConstantZeroCondition D.n}

theorem existsBall (g : submoduleCompletion F) (r : SubmoduleCenCondition_2 F) (sc : SubmoduleCenCondition_3 F) (sl : submoduleInProof_25 R D.L) (st : SubringCoeffCondition R 𝔱) (o : IntegralExpansions.One D 𝔱) :
    ∃ ρ : IntegralExpansions.SubmoduleMatrixCondition D 𝔱, ∀ i, submoduleInProof_32 (F (F R)) (ρ.e i) := by
  obtain ⟨ρ⟩ := IntegralExpansions.finrankH3 D 𝔱 o
  have a := o.1.2.1
  have t1 : ∀ h ∈ integralBound 𝔱, ∀ j, ρ.e.repr h j ≠ 0 → j.2 = 1 := fun h m j d => by
    have := addIdentity_11 ρ.e (f := B D.L (ρ.e (j.1, 1))) (ρ.wt j.1) (l := 0) ((integralBoundEqZero_2 a (ρ.tor _) m).trans (zero_smul _ _).symm) d
    rw [if_pos rfl, sub_eq_zero] at this
    exact Fin.ext (by exact_mod_cast this.symm)
  have t2 : ∀ i, ∃ s : ℂ, s ≠ 0 ∧ submoduleInProof_32 (F (F R)) (s • ρ.e i) ∧ (i.2 = 1 → s = 1) := by
    rintro ⟨σ, k⟩
    obtain rfl | n := eq_or_ne k 1
    · have := sc D R 𝔱 sl st (cenIdentity_2 a).ge _ (smul_mem _ I (ρ.tor σ)) (by
        rw [matrixMapSmulEq, smul_pow, I_pow_three, neg_smul]
        refine congrArg (-(I • ·)) (mEqN_2 ρ.e fun i => ?_)
        rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
        simp only [ρ.wt, mulVec_smul, smul_smul]
        refine congrArg (· • _) ?_
        obtain ⟨τ, k⟩ := i
        split_ifs
        · fin_cases k <;> norm_num
        · simp)
      refine ⟨1, one_ne_zero, fun j => ?_, fun _ => rfl⟩
      have u := subringMonoSubringCard g (factorialBoundIdentity g sl.1) (K.P.polynomialMonomial (z := -I) (factorialBoundIdentity g sl.1) 1 (by omega)
        (by rw [Nat.cast_one, one_mul, Even.neg_pow (by decide), I_pow_four])) (this j)
      rwa [Pi.smul_apply, smul_eq_mul, ← mul_assoc, neg_mul, I_mul_I, neg_neg] at u
    · obtain ⟨s, s0, s1⟩ := aevalNeIdeal r sl o.1 st (x := ρ.e (σ, k)) (fun m => n (t1 _ m (σ, k) (by simp))) fun h m =>
        (mem_span_singleton.1 (coeffMemE ρ.e (W := (span ℂ {ρ.e (σ, k)}).comap ((B D.L).flip (ρ.e (σ, k)))) fun j d => by
          rw [show j = (j.1, 1) from Prod.ext rfl (t1 h m j d)]
          exact mem_span_singleton.2 ⟨_, (ρ.wt _ _).symm⟩)).imp fun _ => Eq.symm
      exact ⟨s, s0, s1.mono (le1Impl g _), fun z => (n z).elim⟩
  choose s s0 s1 s2 using t2
  obtain ⟨e, he⟩ : ∃ e : Module.Basis (Fin ρ.r × Fin 3) ℂ (MatrixMvPolynomialCondition D.n ℂ), ∀ i, e i = s i • ρ.e i :=
    ⟨ρ.e.unitsSMul fun i => Units.mk0 (s i) (s0 i), fun i => Module.Basis.unitsSMul_apply i⟩
  have e1 : ∀ σ, e (σ, 1) = ρ.e (σ, 1) := fun σ => by rw [he, s2 _ rfl, one_smul]
  simp only [← he] at s1
  exact ⟨⟨ρ.r, e, fun i j => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((s1 i j).imp fun P p => ⟨p.1, p.2.2.2⟩),
    fun σ => e1 σ ▸ ρ.tor σ, fun σ i => by rw [e1, he, mulVec_smul, ρ.wt, smul_comm], ρ.ω, ρ.a,
    ⟨ρ.cenImpl.1, ρ.cenImpl.2.1, fun i => by rw [he, mulVec_smul, ρ.cenImpl.2.2, smul_comm]⟩, ρ.J, by simp only [e1]; exact ρ.subgroupZMod_3⟩, s1⟩

theorem aevalIdentity_13 (g : WithTopCondition F G) (r : SubmoduleCenCondition_2 F) (sc : SubmoduleCenCondition_3 F) : PolynomialSubringCondition G := fun D 𝔱 R sd st o => by
  obtain ⟨ρ, s⟩ := existsBall g.1 r sc ⟨sd.1, sd.2.1⟩ st o
  obtain ⟨ω, a, w, c⟩ := subringIdentity g.1 (containsSpecialLinear_2 g.1 sd.1 2) (sd.2.1.1.trans (up g.1 R 0 2)) ρ s
  exact ⟨{ ρ with ω := ω, a := a, cenImpl := c }, fun i => (s i).mono (g.valuationBound_10 R 2), w.mono (g.valuationBound_10 R 5)⟩
end PureShimuraBounds.ComplexityBounds.OfNotNotOfModuleFiniteTheory
