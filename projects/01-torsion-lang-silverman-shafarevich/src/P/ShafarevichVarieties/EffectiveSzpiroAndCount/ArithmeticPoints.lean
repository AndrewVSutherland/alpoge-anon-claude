import P.ShafarevichVarieties.EffectiveSzpiroAndCount.ArithmeticPointsLogHeightData
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.Inj
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module
namespace SmoothHypersurfaces.EffectiveFormImpl
open arithmeticPoints_4

theorem arithmeticPoints_2 : PrimrecFactorialCondition → MvPolynomialTotalDegreeCondition_9 → NumberFieldPolynomialCondition → NumberFieldCondition_38 → Arithmetic.PointsImpl.TowerCondition → PrimrecNumberFieldCondition := by
  intro cp wd comapInProof_2 fl finiteTypeEqSpec
  have ad : ∀ f g : ℕ → ℕ, Primrec f → Primrec g → Primrec fun σ => f σ ^ g σ := fun f g a b => ((cp f g).1 a b).2.2.1
  have mapDomainEqDegree : ∀ k : ℕ, (Primrec fun g : ℕ => AbcStatement.tower 3 (k * (g + 1) ^ 5)) ∧ Monotone fun g : ℕ => AbcStatement.tower 3 (k * (g + 1) ^ 5) := finiteDimensionalEqFinrank ad
  obtain ⟨T, ⟨idealMvPolynomial_4, addMembership⟩, submoduleInProof_37⟩ : ∃ T, (Primrec T ∧ Monotone T) ∧ Arithmetic.PointsImpl.MvPolynomialCardCondition_4 T := ⟨_, mapDomainEqDegree _, finiteTypeEqSpec⟩
  obtain ⟨pE, C, mvPolynomialBound, hC⟩ := coeffEqSupport ad idealMvPolynomial_4 addMembership
  refine ⟨_, pE, C, mvPolynomialBound, fun σ b p N ι K _ _ _ y τ inlInrSubmodule_2 pb inlInr_2 ⟨c, cbImpl, m, submoduleInProof_8, u, v, ξ, f, fr, pairIdentity, _, mvPowerSeriesConstantCoeff_5, hj, c1, c2⟩ int i => (arithmeticPoints_4.ackMembership τ i).trans ?_⟩
  choose R hR using fun k : Fin c × Fin p => ((hj k.1).2.2.2 k.2).2
  obtain ⟨t1, t2, t3Impl⟩ := aevalNeElim (u := fun k : Fin c × Fin p => u k.1 k.2) (v := fun a k => v k.1 a k.2) (fun k => (hR k).2) fun _ => rfl
  obtain ⟨a, a', h⟩ := fl b c m p N ι K y τ u (fun j => arithmeticEqMvPolynomial (u j) (v j)) ξ f cbImpl submoduleInProof_8 inlInr_2 pairIdentity (fun a => (mvPowerSeriesConstantCoeff_5 a).1) (fun j => ⟨(hj j).1, (hj j).2.1, fun l e => (hj j).2.1
    (Matrix.det_eq_zero_of_column_eq_zero l fun s => (congrArg (v j s l / ·) e).trans (div_zero _))⟩) c1 c2 int
  rcases submoduleInProof_37 (2 * (b + 1) ^ 5) (Fin p) (Fin c × Fin p) _ (le_trans (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      nlinarith [Nat.mul_le_mul cbImpl pb]) (small b))
    (fun k => logHeightBound (inj k) (by rw [Fintype.card_option, Fintype.card_fin]; omega) (small b) ((wd _ _ b).2.2 (hR k).1).2.1 ((wd _ _ b).2.2 (hR k).1).2.2) K _
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun k : Fin c × Fin p => v k.1 s k.2) ⟨t1, t2, fun _ _ => rfl, t3Impl⟩ with ⟨H, H0, CoeffWeightedHomogeneousComponent, e⟩ | k
  · exact absurd (fr H ((wd _ H _).1 (CoeffWeightedHomogeneousComponent.1.trans Nat.lt_two_pow_self.le) (rNeAlgebraMap CoeffWeightedHomogeneousComponent.2)) e) H0
  have h0 := (Height.zero_le_logHeight₁ _).trans (arithmeticPoints_4.ackMembership τ i)
  exact ackBound submoduleInProof_8 (Nat.one_le_cast.2 finrank_pos) h0 (Real.log_natCast_nonneg N) (valuationLtOne_5 K) (hC σ b inlInrSubmodule_2) h
    ((k (fun w t => .inr (a w, t)) (fun w t => .inr (a' w, t)) (fun w => (hj _).2.1) fun w => (hj _).2.1).trans (add_le_add le_rfl (finrankBound_3 _ K)))
    (arithmeticPoints_4.mprInProof cbImpl pb h0 (Nat.cast_nonneg _) (arithmeticPoints_4.ackMembership τ) fun l => comapInProof_2 b _ K τ _ _ ((hj l.1).2.2.2 l.2).2)

end SmoothHypersurfaces.EffectiveFormImpl
