import P.PadicFrobeniusMethod.FormalEtaleness.OneLtValuation
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring6
import P.PadicFrobeniusMethod.EffectiveInputBounds.SubalgebraCondition
import P.PadicFrobeniusMethod.FormalEtaleness.MatrixSubringElimBound
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
open IsLocalRing Polynomial
variable {Λ : LtImpl l} {p : ℕ}
variable {k : Type} [Field k] (γ : StdIsUnitSepData H k) (δ : StdIsUnitSepKaData H k) (μ : subalgebraInProof_8 H k) {g g' t t' u : FlipCondition n k}
include γ δ μ
omit γ δ μ
theorem matrixSubringReg (elimBound : PadicFrobenius.SubringCountableCondition) (reg : MvPolynomialTopCondition_24) : PowerSeriesExpansions.MvPolynomialTopCondition_131 := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.matrixSubring_12
  obtain ⟨c', -, hr⟩ := matrixSubring_21 reg s.hH.1
  refine ⟨c + s.s.N + 1, by omega, ?_⟩
  rintro p e rfl hp Λ _ j ϱ m m0 ⟨k, k1Impl, rfl⟩ ⟨t1, -, t3Impl⟩ ⟨-, b2Impl⟩ ⟨j1Impl, j2Impl⟩ hValuationSubringGtPowerSeries hPowerSeriesGt gcdCondition_10
  have w := elimBoundIdeal elimBound e
  obtain ⟨hLeRflIdentity_6, hCoprimeFactorialOfLt, -⟩ := hc e.W (w.mvPolynomialIdentity (w.hp.coprime_factorial_of_lt (by omega)))
  obtain ⟨γ, δ, μ, -⟩ := hc ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨realInProof_38, r1, r2, addBound⟩ := γ.mulEqOne t1
  obtain rfl := inv_eq_right_inv r2
  have cjImpl : ∀ g, ϱ * (ϱ⁻¹ * g * ϱ) = g * ϱ := fun g => by rw [← mul_assoc, ← mul_assoc, r2, one_mul]
  have hTopEqBy_5 : e.C j ∈ G e.H ⊤ ⊤ := by
    rw [← mul_one (e.C j), ← r2, ← mul_assoc, ← cjImpl]; exact mul_mem (mul_mem t1 (gMembership j2Impl)) r1
  have nu : ∀ {a : ℂ}, e.v.ν a < 1 → a ∈ e.w.V.nonunits := fun {a} h => e.w.V.mem_nonunits_iff_or.2 ((eq_or_ne a 0).imp_right fun z f =>
    ((e.valuationLePow_2 _).1 f).not_gt (by rw [map_inv₀]; exact (one_lt_inv₀ (e.v.ν.pos z)).2 h))
  obtain ⟨J', LamAlgebraicNumbersCondition, NumberFieldIsCMCondition, IdealCondition⟩ := γ.mulEqOne (pow_mem hTopEqBy_5 m)
  have p1 : J' ∈ intermediateFieldAlgebraicClosure e.H ℂ Λ := fun y a i f => by_contra fun z => f (gcdCondition_10 _ (by
    rw [mulVec_mulVec, NumberFieldIsCMCondition, one_mulVec]; exact fun i z => by_contra fun f => z (a i f)) i z)
  have p2 : e.C j ^ m ∈ intermediateFieldAlgebraicClosure e.H ℂ Λ := fun y a => by
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (J'.mulVecLin.restrict p1) from fun a b f =>
      Subtype.ext (mulVec_injective_of_isUnit (γ.lieInProof_4 LamAlgebraicNumbersCondition).1 (congrArg Subtype.val f))) ⟨y, a⟩
    rwa [← show J' *ᵥ v = y from congrArg Subtype.val v2, mulVec_mulVec, NumberFieldIsCMCondition, one_mulVec]
  obtain ⟨r, tendstoGtAtTop, hG⟩ := γ.topPos_2 δ μ (γ.submoduleBound_2 (pow_mem hTopEqBy_5 m)).1 NumberFieldIsCMCondition p1 (γ.matrixInProof_78 (γ.submoduleBound_2 LamAlgebraicNumbersCondition).1 IdealCondition (by simp) p2)
  rw [← pow_mul] at hG
  let Ω := algebraicClosure ↥(e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) ℂ
  have : IsAlgClosed Ω := (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed
  obtain ⟨hLeRflCastNeZero_2, hLeRflCastNeZero, coeffIffRange⟩ := hr c' le_rfl Ω (Nat.cast_ne_zero.2 c'.factorial_ne_zero).isUnit
  obtain ⟨f, f1⟩ : ∃ f : FlipCondition _ Ω, (algebraMap Ω ℂ).mapMatrix f = e.C j := ⟨of fun a b => ⟨_, Ω.algebraMap_mem ⟨(j a b).1, (j a b).2,
    (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ j1Impl a b))⟩⟩, rfl⟩
  obtain ⟨h, h1, t, h2, u, h3, h4, h5⟩ := hLeRflCastNeZero_2.mvPolynomialEqMul_2 hLeRflCastNeZero (coeffIffRange Λ) (TwoValMulTheory.subStrictBound ⟨hLeRflCastNeZero_2, hLeRflCastNeZero⟩ (algebraMap Ω ℂ) (g := f ^ (m * r))
    (show (algebraMap Ω ℂ).mapMatrix _ ∈ _ by rwa [map_pow, f1]))
  obtain ⟨h', h6Impl, h7, -⟩ := hLeRflCastNeZero_2.mulEqOne h1
  have a1 := mapMatrixMemTop (algebraMap Ω ℂ) hLeRflCastNeZero_2.two h1
  have a2 := mapMatrixMemTop (algebraMap Ω ℂ) hLeRflCastNeZero_2.two h6Impl
  have a3 := congrArg (algebraMap Ω ℂ).mapMatrix h7
  have a4Impl : ∀ a b, IsAlgebraic _ ((algebraMap Ω ℂ).mapMatrix h' a b) := fun a b => mem_algebraicClosure_iff.1 (h' a b).2
  have x1 := mul_mem (biSupMonoComapLe le_top a1) t1
  obtain ⟨ω, x2Impl⟩ := γ.existsMulIffSubmoduleMatrix δ μ (pow_mem j2Impl (m * r)) (fun i hi z => hValuationSubringGtPowerSeries i hi (by
      obtain ⟨d, hd⟩ := tEqDiagonal j2Impl
      obtain ⟨a, ha⟩ := Decompositions.valueNeZero_27 r2 i
      have v0 : ϱ *ᵥ Pi.single i 1 ≠ 0 := fun o => ha (by simpa using congrFun o a)
      have hvImpl : e.K.subtype.mapMatrix j *ᵥ ϱ *ᵥ Pi.single i 1 = d i • ϱ *ᵥ Pi.single i 1 := by
        rw [mulVec_mulVec, ← mulVec_smul, ← Decompositions.diagonalEqSingle, mulVec_mulVec, ← hd, cjImpl]; rfl
      rw [hd, diagonal_pow, diagonal_apply_eq] at z
      obtain ⟨q, hq⟩ := powEqOne_22 e.w.V w.hp (nu (e.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast w.hp.one_lt)))) (fun a b => by
        rw [← map_one e.K.subtype.mapMatrix, ← map_sub, ← map_pow]; exact nu (hPowerSeriesGt a b)) v0 hvImpl (Nat.mul_pos m0 tendstoGtAtTop).ne' z
      rw [hd, diagonal_apply_eq, zEqOne w e.K.subtype (by omega) v0 hvImpl q hq])) (mapMatrixMemTop_3 (algebraMap Ω ℂ) h2) (Decompositions.submonoidClosureLe (P := (· ∈ mvPolynomialInProof_6 e.H ⊤ ⊤ 1)) (one_mem _) (fun _ _ a _ _ => Decompositions.mvPolynomialMembership_7 trivial a.2 trivial)
      (fun _ _ => mul_mem) (mapMatrixMemTop_2 (algebraMap Ω ℂ) hLeRflCastNeZero_2.two h3))
    (by rw [← map_mul, h5, map_mul]) x1 (by
      rw [mul_assoc, (SemiconjBy.pow_right (cjImpl _) _).eq, ← f1, ← map_pow, ← mul_assoc, ← map_mul, h4, map_mul, map_mul, mul_assoc])
  rw [map_mul, map_one] at a3
  generalize (algebraMap Ω ℂ).mapMatrix h = h, (algebraMap Ω ℂ).mapMatrix h' = h' at a1 a2 a3 a4Impl x1 x2Impl
  have powBoundInProof_2 := Decompositions.mulEqOne_6 a3 r2
  have it : ∀ g, ϱ⁻¹ * g * ϱ ∈ T e.H ⊤ → h * g * h' ∈ T e.H ⊤ := fun g a => by
    have := mulMemTop (Λ := ⊥) (Λ' := ⊥) δ (γ.submoduleBound_2 x1).1 powBoundInProof_2 x2Impl (existsSubmoduleMatrixImp x2Impl powBoundInProof_2) (by simp) (gMembership a)
    rw [mul_assoc h, cjImpl, mul_assoc h, mul_assoc g, ← mul_assoc ϱ, r2, one_mul, ← mul_assoc] at this
    exact sup_le le_rfl (monotoneLe fun i p q => (p q).elim) this
  refine ⟨⟨k, Decompositions.StdIsUnitSepKaData.int (O := e.W) hCoprimeFactorialOfLt ?_ (aMembership_3 (A := e.W.toSubring) hCoprimeFactorialOfLt.two k1Impl), rfl⟩, h', ⟨a2, a4Impl, fun τ o => ?_⟩,
    fun g a => ⟨a.1, (inv_eq_left_inv a3).symm ▸ it _ a.2⟩⟩
  · rw [← mul_one k, ← Decompositions.powIdentity_13 (H := e.H) e.μ e.ϖ, ← mul_assoc]
    refine mul_mem (TwoValMulTheory.subStrictBound ⟨hLeRflIdentity_6.map e.W.subtype, hCoprimeFactorialOfLt.map e.W.subtype⟩ e.K.subtype ?_) (gMembership (Decompositions.subringMembership_5 _ _))
    have := mul_mem (mul_mem a2 (gMembership (it _ b2Impl))) a1
    rwa [mul_assoc, mul_assoc, mul_eq_one_comm.1 a3, mul_one, ← mul_assoc, mul_eq_one_comm.1 a3, one_mul] at this
  obtain ⟨-, v, v1, -⟩ := δ.gMemRangeFilter (t3Impl τ o)
  have y1Impl := mul_mem a1 (mapMatrixMemTop τ.toRingHom γ.two a2)
  have y2 := (x2Impl.mul v1).mul (mapMatrixInProof_4 τ.toRingHom (x2Impl.fderivIdentity powBoundInProof_2))
  rw [mul_assoc h, ← mul_assoc ϱ, r2, one_mul, mul_assoc, show ϱ.map τ = τ.toRingHom.mapMatrix ϱ from rfl, ← map_mul, ← mul_assoc ϱ, r2, one_mul] at y2
  rw [inv_eq_left_inv a3]
  exact ⟨y1Impl, fun a b => let ⟨i, q, _⟩ := y2.ex γ.toTwoFamGenSymData y1Impl a; ⟨i, y2.scalarColumnImage b q⟩⟩
end PureShimura.ChevalleyGroups
