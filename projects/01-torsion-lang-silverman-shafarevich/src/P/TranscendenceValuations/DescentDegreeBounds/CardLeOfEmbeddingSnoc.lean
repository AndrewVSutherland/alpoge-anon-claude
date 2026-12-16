import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.DescentDegreeBounds.UncurryTotalDegree
import P.TranscendenceValuations.DescentDegreeBounds.ComapEqValuation
import P.TranscendenceValuations.DescentDegreeBounds.IsTranscendenceBasisEqTrdeg
set_option autoImplicit false

namespace SmallPointsDescent.P
end SmallPointsDescent.P
namespace SmallPointsDescentNumberField.P
open SmallPointsDescent SmallPointsDescent.P
variable [matrixInProof_40]
open MvPolynomial ValuationHeightToolkit FunctionFieldHeights UniformBoundedness EffectiveElimination Arithmetic.V.EffectiveForm Sum
open Fintype (card)

theorem LeOfAddLeRightLeOfAddLeLeftTheory.exceptionalInProof_3 {σ τ K : Type} [CommRing K] {e e' : ℕ} {t : σ → K} {t' : τ → K} (g : τ → σ) (s : g.Surjective) (l : e ≤ e')
    (h : ∀ a, t' a = t (g a)) : Exceptional e t → Exceptional e' t' := fun ⟨H, a, b, c⟩ =>
  ⟨rename (Function.surjInv s) H, (map_ne_zero_iff _ (rename_injective _ (Function.injective_surjInv s))).2 a,
    (fromBlocksIdentity τ τ e e' _ 0).1 l ((fromBlocksIdentity σ τ e 0 H 0).2.2.2.2.2.2.2.2.2.1 b _), by
      rw [aeval_rename, ← c]
      exact congrArg (aeval · H) (_root_.funext fun i => (h _).trans (congrArg t (Function.surjInv_eq s i)))⟩
theorem LeOfAddLeRightLeOfAddLeLeftTheory.smImpl {M κ δ l : ℕ} {D : IsSymmSubCondition M κ δ} {z : SubmoduleSubringCarrier M} (h : z ∈ D.P l) {c : NumberFieldFinrankCarrier} (n : (c : AlgebraicClosureCarrier) ≠ 0) : (c : AlgebraicClosureCarrier) • z ∈ D.P l :=
  ⟨smul_ne_zero n h.1, UniformBoundedness.MatrixMvPolynomialCondition_3.iBound_2 D.hom h.2.1 _, fun j => (h.2.2.1 j).elim fun q e => ⟨c * q, by rw [Pi.smul_apply, e]; rfl⟩, D.submoduleInProof_173 n h.2.2.2⟩
attribute [local irreducible] T in
theorem exceptionalInl : ContainsSpecialLinearCardCondition_3 := fun M κ δ k j G U D R _ _ e le => by
  refine ⟨⟨Fin.elim0, Fin.elim0, (·.elim0), mt (LeOfAddLeRightLeOfAddLeLeftTheory.exceptionalInProof_3 inl (by rintro (a | p); exacts [⟨a, rfl⟩, p.1.elim0]) le fun _ => rfl) R.gen⟩,
    fun l x ⟨c, y, hy, ne⟩ => ?_⟩
  have q1Impl := Fintype.card_le_of_embedding R.S
  have q2Impl := Fintype.card_le_of_embedding R.e
  have q3Impl := R.le
  simp only [Fintype.card_fin, add_le_add_iff_right] at q1Impl q2Impl
  have q4Impl := Nat.mul_le_mul_left l q2Impl
  obtain ⟨Γ, d, g0Impl, g1, g2, continuousLinearMapInProof⟩ := not_not.1 (mt (B.LtRootMultiplicityIffIsRootIterateTheory.ackMembership (ν := κ) (Y := {x | ¬ _}) B.LtRootMultiplicityIffIsRootIterateTheory.isTranscendenceBasisEqTrdeg ne (k := e + k + (l + 1) * M) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, add_mul]; omega)) fun ⟨x, m, h⟩ => m h)
  obtain ⟨oneMemPow, d', powBoundInProof, oneBound⟩ := R.off
  refine ⟨R.Δ * rename R.e (map (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier) Γ), ⟨fun m => (D.prime.mem_or_mem m).elim oneMemPow fun m =>
    g0Impl ((map_eq_zero_iff _ (map_injective _ (RingHom.injective _))).1 (R.ind _ m)), d' + d,
      cMFieldProperties 1 12 ((Le.subInProof_2 (cardLeMinpoly 12)).add (.subInProof_2 g2)), oneBound.mul (g1.map _).rename_isHomogeneous⟩, fun z m n => ?_⟩
  choose r hr using m.2.2.1
  obtain rfl : z = algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier ∘ r := _root_.funext hr
  rw [map_mul, mul_ne_zero_iff, eval_rename, Function.comp_assoc, ← map_eval, map_ne_zero (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier)] at n
  obtain ⟨tendstoGtAtTop, ex⟩ := not_not.1 fun m => continuousLinearMapInProof (r ∘ R.e) m n.2
  replace tendstoGtAtTop : r (R.e 0) ≠ 0 := tendstoGtAtTop
  have i0 : (((r (R.e 0))⁻¹ : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier) ≠ 0 := (map_ne_zero (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier)).2 (inv_ne_zero tendstoGtAtTop)
  have e1 : (fun l => ((r l / r (R.e 0) : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)) = (((r (R.e 0))⁻¹ : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier) • (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier ∘ r) :=
    _root_.funext fun l => congrArg Subtype.val (div_eq_inv_mul _ _)
  refine ⟨Fin.snoc c (r (R.e 0)), Fin.snoc y fun l => r l / r (R.e 0), fun i => ?_, mt (LeOfAddLeRightLeOfAddLeLeftTheory.exceptionalInProof_3
    (Sum.elim (fun a => inr (.last l, a)) (Sum.map id fun p => (p.1.castSucc, p.2))) ?_ le_rfl ?_) ex⟩
  · induction i using Fin.lastCases with
    | cast i => simpa only [Fin.snoc_castSucc] using hy i
    | last =>
      simp only [Fin.snoc_last, e1]
      exact ⟨(map_ne_zero (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier)).2 tendstoGtAtTop, (smul_inv_smul₀ ((map_ne_zero (algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier)).2 tendstoGtAtTop) _).symm, LeOfAddLeRightLeOfAddLeLeftTheory.smImpl m i0,
        div_self tendstoGtAtTop, (B.LtRootMultiplicityIffIsRootIterateTheory.mvPolynomialIdentity_11 oneBound _ _).trans_ne (mul_ne_zero (pow_ne_zero _ i0) n.1)⟩
  · rintro (a | ⟨i, a⟩)
    · exact ⟨inr (inl a), rfl⟩
    exact i.lastCases ⟨inl a, rfl⟩ fun i => ⟨inr (inr (i, a)), rfl⟩
  rintro (a | a | ⟨i, a⟩) <;> simp [ixImpl]

end SmallPointsDescentNumberField.P
