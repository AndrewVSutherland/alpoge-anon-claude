import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.AckermannDegreeBounds.SMemEval
import P.TranscendenceValuations.AckermannDegreeBounds.IffInvSmulSmul
import P.TranscendenceValuations.AckermannDegreeBounds.IsHomogeneousXAevalX
set_option autoImplicit false

namespace SmallPointsDescent.OfNatLeCastLeOfAddLeAddRightTheory
end SmallPointsDescent.OfNatLeCastLeOfAddLeAddRightTheory
namespace SmallPointsDescentNumberField.OfNatLeCastLeOfAddLeAddRightTheory
open SmallPointsDescent SmallPointsDescent.OfNatLeCastLeOfAddLeAddRightTheory
variable [matrixInProof_40]
open MvPolynomial Matrix ValuationHeightToolkit FunctionFieldHeights UniformBoundedness UniformBoundedness.mvPolynomialMatrix EffectiveElimination Submodule
open Fintype (card)
attribute [local irreducible] EffectiveElimination.iteratedTower
theorem comapIdentity {ι κ Q L : Type} [Field Q] [Field L] [Algebra Q L] (w : ι → L) (y : κ → Q) :
    (aeval w : MvPolynomial ι Q →ₐ[Q] L) ∘ C ∘ y = algebraMap Q L ∘ y := _root_.funext fun _ => aeval_C _ _

theorem ringHomEqSupport {e δ t j : ℕ} (he : e ≤ j) (hd : δ ≤ j) (ht : t ≤ T 6 j) : e + 1 + (0 : Fin 2) + (e + 1 + (1 : Fin 2)) +
    δ * (e + 1 + (1 : Fin 2)) + (t + δ) * (e + 1 + (1 : Fin 2)) ≤ T 10 j := by
  have r : ∀ i a, a ≤ j + 2 → Le i (T 6 j) a := fun i a h => .subInProof_2 (h.trans ((Nat.add_le_add_left (by omega) j).trans (xBound 6 _)))
  rw [Fin.val_zero, Fin.val_one]
  have a := r 0 (e + 1 + 1) (by omega)
  have b := r 0 δ (by omega)
  exact cMFieldProperties 3 6 ((((r 0 (e + 1 + 0) (by omega)).add a).add (b.mul a)).add (((Le.subInProof_2 (j := 0) ht).add b).mul (a.mono (k := 1))))
theorem addBound_2 {ι : Type} [Fintype ι] [DecidableEq ι] {t j : ℕ} (n1 : card ι ≤ T 14 j) (ht : t ≤ T 14 j) :
    card (ι × (Fin t → ι)) + card (ι × ι × (Fin t → ι)) * T 20 (T 14 j) + 2 ≤ T 40 j := by
  have r : Le 3 (T 14 j) (card (ι × (Fin t → ι))) := .lamInProof_2 (Fintype.card_prod _ _).le ((Le.subInProof_2 n1).mul
    (.lamInProof_2 (padicIntDistinct n1 ht (lt_of_lt_of_le (by norm_num) (containsSpecialLinear 14 j))) ((Le.subInProof_2 (j := 0) le_rfl).pow (.subInProof_2 le_rfl))))
  exact cMFieldProperties 24 14 (Le.add (r.mono.add ((Le.lamInProof_2 (Fintype.card_prod _ _).le ((Le.subInProof_2 n1).mul r)).mono.mul ((Le.subInProof_2 (j := 0) le_rfl).T 20))) Le.ackBound)

set_option maxHeartbeats 800000 in
theorem padicIntIffValuation (submoduleFgSpanIffFgSpanFinset : TranscendentalSubmoduleCondition) : SubfieldAddSubmonoidCondition := fun M κ δ D k G ok j ε mulEqAdd hCastEqDiagonal valuationBound ⟨A, B, Y, le, ratFunc_6, dBImpl, totalDegreeIffEval, hY⟩ => by
  have e1 := matrixInProof_40.one.trans hCastEqDiagonal
  obtain ⟨t, ht, G', hG⟩ := submoduleFgSpanIffFgSpanFinset M κ δ D k G ok
  have two := D.two
  have prodEqZero := ok.le
  obtain ⟨L, _, _, x, φ, hx, top, hφ⟩ := aevalIdentity_36 D.prime (F := D.F) fun P =>
    ⟨mvPolynomialMatrix.mvPolynomialEqAdjoin D.prime D.hom D.isHomogeneousInProof (by omega) D.maps D.nd, D.maps P⟩
  obtain ⟨τ, t0, hτ⟩ : ∃ τ : (subringInProof_4 M AlgebraicClosureCarrier ⧸ D.I) →ₗ[AlgebraicClosureCarrier] L, LinearMap.ker τ = ⊥ ∧ ∀ P, τ (Ideal.Quotient.mk D.I P) = aeval x P :=
    ⟨(Ideal.Quotient.liftₐ D.I (aeval x) fun P => (hx P).2).toLinearMap, LinearMap.ker_eq_bot'.2 fun a z => by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hx P).1 z), fun _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ∀ a, Fin (A.r a) → subringInProof_4 M AlgebraicClosureCarrier, ∀ a i, Ψ a i = elimEqMonomial (B a i) (A.P a) := ⟨_, fun _ _ => rfl⟩
  have hom : ∀ a i, (Ψ a i).IsHomogeneous (A.e + 1 + a) := fun a i => hΨ a i ▸ isHomogeneousInProof_25 _ (A.hom a)
  have c : ∀ a, LinearIndependent AlgebraicClosureCarrier (aeval x ∘ Ψ a) ∧
      span AlgebraicClosureCarrier (Set.range (aeval x ∘ Ψ a)) = span AlgebraicClosureCarrier (Set.range fun i => aeval x (A.P a i)) := fun a => by
    have := (A.ind a).map' τ t0
    simp only [Function.comp_def, hτ, hΨ, aevalIdentity_217] at this ⊢
    exact differentiableAtEqToP (dBImpl a) this
  have hm : span AlgebraicClosureCarrier (Set.range (aeval x ∘ Ψ 1)) = degreeOfEqMinpoly AlgebraicClosureCarrier x (aeval x ∘ Ψ 0) := by
    have := congrArg (Submodule.map τ) A.mul
    simp only [map_span, ← Set.range_comp, Function.comp_def, hτ] at this
    simp only [map_mul, aeval_X] at this
    rw [inlIdentity_3, (c 0).2, (c 1).2, ← inlIdentity_3, this]
  have h0 := (c 0).1.ne_zero ⟨0, A.ne⟩
  have ixImpl : LinearIndependent AlgebraicClosureCarrier x := Fintype.linearIndependent_iff.2 fun v z i => by
    have := congrArg (eval (Pi.single i 1)) (valuationBound.1 (elimEqMonomial v X) ((hx _).1 (by simpa only [aevalIdentity_217, aeval_X] using z))
      (isHomogeneousInProof_25 _ (isHomogeneous_X AlgebraicClosureCarrier)))
    simpa [mvPolynomialIdentity_62] using this
  have pxImpl : ∀ i, φ (x i) = aeval x (D.F i) := fun i => by simpa using hφ (X i)
  choose f hf using fun i => algebraMapEqAeval_8 (D.isHomogeneousInProof i) x
  choose g' hg' using fun i l => algebraMapEqAeval_8 ((hG i).2 l) x
  simp only [← pxImpl] at hf
  have factorialBoundCut : ∀ (y : subfieldInProof_2 (Fin (M + 1)) (Fin (A.r 0)) (Fin (A.r 1)) δ t → AlgebraicClosureCarrier) k,
      E ⟨0, A.ne⟩ (algebraMap AlgebraicClosureCarrier L ∘ y) (aeval x ∘ Ψ 0) (aeval x ∘ Ψ 1) (φ ∘ aeval x ∘ Ψ 1) k = 0 ↔ ∀ z : Y,
        E ⟨0, A.ne⟩ y (aeval z.1 ∘ Ψ 0) (aeval z.1 ∘ Ψ 1) (aeval (eNNRealIdentity D.F z.1) ∘ Ψ 1) k = 0 := fun y k => by
    obtain ⟨e, l, h⟩ := existsIsHomogeneous ⟨0, A.ne⟩ y (hom 0) (hom 1) (q' := bind₁ D.F ∘ Ψ 1) (fun i => (hom 1 i).aeval _ D.isHomogeneousInProof) k
    have a : ∀ z : SubmoduleSubringCarrier M, E ⟨0, A.ne⟩ y (aeval z ∘ Ψ 0) (aeval z ∘ Ψ 1) (aeval (eNNRealIdentity D.F z) ∘ Ψ 1) k =
        aeval z (E ⟨0, A.ne⟩ (C ∘ y) (Ψ 0) (Ψ 1) (bind₁ D.F ∘ Ψ 1) k) := fun z => by
      rw [rangeIdentityGermFilterEq, comapIdentity]
      congr 1
      exact _root_.funext fun i => (aeval_bind₁ _ _ _).symm
    rw [show φ ∘ aeval x ∘ Ψ 1 = aeval x ∘ bind₁ D.F ∘ Ψ 1 from _root_.funext fun i => hφ _, ← comapIdentity x, ← rangeIdentityGermFilterEq, hx]
    refine ⟨fun m z => (a z).trans ((hY z z.2).1 m), fun m => by_contra fun n => ?_⟩
    obtain ⟨z, z1Impl, z2Impl⟩ := totalDegreeIffEval _ ⟨n, e, l.trans (ringHomEqSupport (by omega) (by omega) (boxInProof ht)), h⟩
    exact z2Impl ((a z).symm.trans (m ⟨z, z1Impl⟩))
  obtain ⟨y₀, a0, a1⟩ := ex φ h0 (c 1).1 ixImpl hm hf (G := g') fun i => by
    simpa only [map_sub, map_pow, map_sum, map_mul, aeval_X, sub_eq_zero, hg', pxImpl] using (hx _).2 (hG i).1
  have hh : ∀ (z : Y) a, ∀ w ∈ ({z.1, eNNRealIdentity D.F z.1} : Set (SubmoduleSubringCarrier M)), affineHeightImpl (aeval w ∘ Ψ a) ≤ ε := fun z a w m =>
    (congrArg affineHeightImpl (_root_.funext fun i => (congrArg (eval w) (hΨ a i)).trans (evalIdentity_168 _ _ _))).trans_le ((hY z z.2).2 a w m)
  have n0 : 0 < T 14 j := lt_of_lt_of_le (by norm_num) (containsSpecialLinear 14 j)
  have n1 : card (Fin (M + 1)) ≤ T 14 j := (Fintype.card_fin _).trans_le (cardLeMinpoly 14)
  obtain ⟨y, b0Impl, b1Impl, b2Impl⟩ := cardDistinct (σ := Y) ⟨0, A.ne⟩ n1 ((Fintype.card_fin _).trans_le (cardLeMinpoly 14)) ((Fintype.card_fin _).trans_le (cardLeMinpoly 14))
    (cardLeMinpoly 14) (boxInProof ht) ((Fintype.card_coe Y).trans_le ratFunc_6) n0 e1 (fun z => hh z 0 _ (.inl rfl)) (fun z => hh z 1 _ (.inl rfl))
    (fun z => hh z 1 _ (.inr rfl)) a0 fun z k => (factorialBoundCut y₀ k).1 (a1 k) z
  obtain ⟨g, s, u, g0Impl, s0, hu⟩ := sMemEval φ h0 (c 1).1 hm hf (fun V => valuationBound.2 L x φ V (Ideal.ext hx) top (_root_.funext pxImpl)) b0Impl
    fun k => (factorialBoundCut y k).2 fun z => b1Impl z k
  have U : aeval x ∘ (fun i => elimEqMonomial (g i) X) = u := _root_.funext fun i => by
    simpa only [Function.comp_apply, aevalIdentity_217, aeval_X] using (hu i).1
  have U' : ∀ z : SubmoduleSubringCarrier M, aeval z ∘ (fun i => elimEqMonomial (g i) X) = g *ᵥ z := fun z => _root_.funext fun i => mvPolynomialIdentity_62 _ _
  have key : ∀ z : SubmoduleSubringCarrier M, D.I ≤ colLeSpan AlgebraicClosureCarrier z → δ * affineHeightImpl (g *ᵥ z) + 2 * matrixInProof_40.ω ≤ (T 40 j : ℕ) * ε + affineHeightImpl (g *ᵥ eNNRealIdentity D.F z) := fun z hz => by
    have tr : ∀ P P' : subringInProof_4 M AlgebraicClosureCarrier, aeval x P = aeval x P' → aeval z P = aeval z P' := fun P P' h =>
      sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hz ((hx _).1 ((map_sub _ _ _).trans (sub_eq_zero.2 h)))))
    have k1Impl : g *ᵥ eNNRealIdentity D.F z = s • rangeIdentity_3 y (g *ᵥ z) := _root_.funext fun i => by
      have := tr (bind₁ D.F (elimEqMonomial (g i) X)) (C s * rangeIdentity_3 (C ∘ y) (fun i => elimEqMonomial (g i) X) i) (by
        rw [← hφ, map_mul, rangeIdentityIdentity_2, comapIdentity, U, aeval_C, ← (hu i).2.1, ← U]; rfl)
      rw [aeval_bind₁, map_mul, rangeIdentityIdentity_2, comapIdentity, U', aeval_C] at this
      exact (congrFun (U' _) i).symm.trans this
    have k2Impl := polynomialIdentity_2 b2Impl (u := g *ᵥ z) (v := rangeIdentity_3 y (g *ᵥ z)) fun i => by
      have := tr (elimEqMonomial (g i) X ^ (t + δ)) (∑ l, germFilter (C ∘ y) (fun i => elimEqMonomial (g i) X) i l * rangeIdentity_3 (C ∘ y) (fun i => elimEqMonomial (g i) X) l) (by
        simp only [map_pow, map_sum, map_mul, rangeIdentityIdentity_2, germFilterIdentity_2, comapIdentity, U]
        exact (congrArg (· ^ (t + δ)) (congrFun U i)).trans (hu i).2.2)
      simp only [map_pow, map_sum, map_mul, rangeIdentityIdentity_2, germFilterIdentity_2, comapIdentity, U'] at this
      exact (congrArg (· ^ (t + δ)) (congrFun (U' z) i)).symm.trans this
    have k3 := addBound_2 n1 (boxInProof ht)
    have k4 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 k3) (zero_le_one.trans e1)
    have k6 := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (card (Fin (M + 1) × (Fin t → Fin (M + 1))))) e1
    rw [k1Impl, affineHeightIdentity _ s0]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, add_mul, add_mul, mul_assoc, Nat.cast_ofNat] at k4
    linarith
  obtain ⟨C, hC⟩ := SmallPointsDescent.G.hupImpl (fun i => elimEqMonomial (g i) X) fun i => isHomogeneousInProof_25 _ (isHomogeneous_X AlgebraicClosureCarrier)
  refine ⟨g, g0Impl, fun z ⟨_, hz, _, sl⟩ => ?_⟩
  obtain ⟨n, h | h⟩ := sl.fixedFieldMemIcc two (fun v => affineHeightImpl (g *ᵥ v)) fun v => (congrArg affineHeightImpl (U' v)).ge.trans (hC v)
  · exact h.trans (mul_le_mul (Nat.ofNat_le_cast.2 (le_trans (by norm_num) (containsSpecialLinear 40 j))) hCastEqDiagonal (zero_le_one.trans matrixInProof_40.one) (Nat.cast_nonneg _))
  refine le_of_add_le_add_right (h.trans (key _ ?_))
  clear h
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun P h => (aeval_bind₁ _ _ _).symm.trans (ih (D.maps P h))

end SmallPointsDescentNumberField.OfNatLeCastLeOfAddLeAddRightTheory
