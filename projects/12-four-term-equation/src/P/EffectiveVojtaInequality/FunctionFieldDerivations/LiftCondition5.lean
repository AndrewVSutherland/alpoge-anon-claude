module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized
import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open MvPolynomial

namespace LiftCondition_33

theorem boundedDegreeMembership_3 {ι τ : Type} (s : Finset τ) (b : τ → MvPolynomial ι ℤ) (e : ℕ)
    (hb : ∀ t ∈ s, Bounded e (b t)) : Bounded (s.card * e) (∏ t ∈ s, b t) := by
  refine ⟨(totalDegree_finsetProd s b).trans ?_, ?_⟩
  · have h := Finset.sum_le_card_nsmul s (fun t => (b t).totalDegree) e fun t ht => (hb t ht).1
    simpa using h
  · have h₁ := Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeffBound_5 s b
    have h₂ : ∏ t ∈ s, Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff (b t) ≤ ∏ _t ∈ s, 2 ^ e :=
      Finset.prod_le_prod fun t ht => (hb t ht).2
    rw [Finset.prod_const, ← pow_mul, mul_comm e] at h₂
    exact h₁.trans h₂

theorem boundedDegree {ι : Type} {e e' : ℕ} {P : MvPolynomial ι ℤ} (h : e ≤ e') (hP : Bounded e P) :
    Bounded e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem bLePow {G : ℕ → ℕ} (hG : ValuationCondition G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n generalizing b with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans ?_ (ih (G b))
    calc b ≤ b + 2 := Nat.le_add_right b 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G b := hG.2 b

theorem mulBoundInProof_207 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : g * G g ≤ G' g := by
  have hg : g ≤ G g := bLePow hL.1 1 g
  have h₂ : g * G g ≤ G^[2] g := by
    calc g * G g ≤ G g * G g := Nat.mul_le_mul_right _ hg
      _ ≤ (G g + 2) ^ (G g + 2) := by
        rw [← pow_two]
        exact (Nat.pow_le_pow_left (Nat.le_add_right _ 2) 2).trans
          (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _))
      _ ≤ G (G g) := hL.1.2 _
      _ = G^[2] g := rfl
  calc g * G g ≤ G^[2] g := h₂
    _ ≤ G^[97] (G^[2] g) := bLePow hL.1 97 _
    _ = G^[99] g := (Function.iterate_add_apply G 97 2 g).symm
    _ ≤ G' g := hL.2 g

theorem mvPolynomialIdentity_10 {K F ι : Type} [Field K] [Field F] (w : ι → K) (w' : ι → F) (hw : Specialises w w') :
    ∃ z : PointImpl K F, (∀ (x : K) (a b : MvPolynomial ι ℤ), aeval w' b ≠ 0 → aeval w b * x = aeval w a → x ∈ z.A) ∧
      ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l := by
  let M₀ : Submonoid (MvPolynomial ι ℤ) :=
    { carrier := {p | aeval w' p ≠ 0}
      mul_mem' := fun {p q} hp hq => by
        simp only [Set.mem_ofPred_eq, map_mul] at hp hq ⊢
        exact mul_ne_zero hp hq
      one_mem' := by simp }
  have hOneBound_23 : ∀ s : M₀, aeval w' (s : MvPolynomial ι ℤ) ≠ 0 := fun s => s.2
  let ψ : Localization M₀ →+* K := IsLocalization.lift (M := M₀) (S := Localization M₀)
    (g := (aeval w).toRingHom) fun s => Ne.isUnit fun h => hOneBound_23 s (hw _ h)
  let ψ' : Localization M₀ →+* F := IsLocalization.lift (M := M₀) (S := Localization M₀)
    (g := (aeval w').toRingHom) fun s => Ne.isUnit (hOneBound_23 s)
  have hψ : ∀ p, ψ (algebraMap (MvPolynomial ι ℤ) (Localization M₀) p) = aeval w p :=
    fun p => IsLocalization.lift_eq _ _
  have hψ' : ∀ p, ψ' (algebraMap (MvPolynomial ι ℤ) (Localization M₀) p) = aeval w' p :=
    fun p => IsLocalization.lift_eq _ _
  have hkerImpl : ∀ x ∈ RingHom.ker ψ, ψ' x = 0 := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨⟨p, s⟩, e⟩ := IsLocalization.surj M₀ x
    dsimp only at e
    have e₁ := congrArg ψ e
    have e₂ := congrArg ψ' e
    rw [map_mul, hψ, hψ, hx, zero_mul] at e₁
    rw [map_mul, hψ', hψ', hw p e₁.symm] at e₂
    exact (mul_eq_zero.mp e₂).resolve_right (hOneBound_23 s)
  let φ : ψ.range →+* F :=
    (Ideal.Quotient.lift (RingHom.ker ψ) ψ' hkerImpl).comp (RingHom.quotientKerEquivRange ψ).symm.toRingHom
  have hvalImpl : ∀ x, (PointImpl.mk ψ.range φ).val (ψ x) = ψ' x := by
    intro x
    unfold PointImpl.val
    split_ifs with hm
    · have e : (RingHom.quotientKerEquivRange ψ).symm ⟨ψ x, hm⟩ = Ideal.Quotient.mk (RingHom.ker ψ) x := by
        rw [RingEquiv.symm_apply_eq]
        exact Subtype.ext rfl
      simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e,
        Ideal.Quotient.lift_mk]
    · exact absurd (RingHom.mem_range_self ψ x) hm
  refine ⟨PointImpl.mk ψ.range φ, ?_, fun l => ⟨?_, ?_⟩⟩
  · intro x a b hb hab
    have hbw : aeval w b ≠ 0 := fun h => hb (hw b h)
    show x ∈ ψ.range
    have e := congrArg ψ (IsLocalization.mk'_spec (Localization M₀) a (⟨b, hb⟩ : M₀))
    rw [map_mul, hψ, hψ] at e
    refine RingHom.mem_range.mpr ⟨_, mul_right_cancel₀ hbw (e.trans ?_)⟩
    rw [← hab, mul_comm]
  · show w l ∈ ψ.range
    exact RingHom.mem_range.mpr ⟨algebraMap (MvPolynomial ι ℤ) (Localization M₀) (X l), by rw [hψ, aeval_X]⟩
  · have e := hvalImpl (algebraMap (MvPolynomial ι ℤ) (Localization M₀) (X l))
    rwa [hψ, hψ', aeval_X, aeval_X] at e

end LiftCondition_33

open LiftCondition_33 in
theorem liftCondition_2 : LiftCondition_33 := by
  intro G G' hL hS E g ι _ w 𝒢 hw hgen h𝒢
  have hq : ∀ f : 𝒢, ∃ a b : MvPolynomial ι ℤ, Bounded (G g) a ∧ Bounded (G g) b ∧ aeval w b ≠ 0 ∧
      aeval w b * (f : E.K) = aeval w a := fun f =>
    hS.2.2.2.2.1 E g ι w f hw (h𝒢.2 f f.2) (by rw [hgen]; exact IntermediateField.mem_top)
  choose a b hab using hq
  refine ⟨∏ f, b f, ?_, ?_, ?_⟩
  · refine boundedDegree ?_ (boundedDegreeMembership_3 Finset.univ b (G g) fun f _ => (hab f).2.1)
    rw [Finset.card_univ, Fintype.card_coe]
    exact (Nat.mul_le_mul_right _ h𝒢.1).trans (mulBoundInProof_207 hL g)
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun f _ => (hab f).2.2.1
  · intro F _ w' hspImpl hh
    rw [map_prod, Finset.prod_ne_zero_iff] at hh
    obtain ⟨z, hz, hl⟩ := mvPolynomialIdentity_10 w w' hspImpl
    exact ⟨z, fun f hf => hz f (a ⟨f, hf⟩) (b ⟨f, hf⟩) (hh _ (Finset.mem_univ _)) (hab ⟨f, hf⟩).2.2.2, hl⟩

end Arithmetic.V.EffectiveForm.Field
