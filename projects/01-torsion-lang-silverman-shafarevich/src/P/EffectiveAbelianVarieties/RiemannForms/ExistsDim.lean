import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.SpaceNeZero
import P.EffectiveAbelianVarieties.RiemannForms.AlgebraMapAlgebraicNumbers
import P.EffectiveAbelianVarieties.RiemannForms.MatrixZModCarrier

namespace ExplicitAbelianVarieties

open Matrix GaloisIsCommMonObjOfIsProperOfTheory ComplexTori ComplexTori.T ThetaConstants.repEqZero
open scoped ComplexOrder

theorem MatrixPosDefCondition_8.dualNumberEqAeval {κ G : Type} [Fintype κ] [DecidableEq κ] [Group G] {j : Matrix κ κ ℝ}
    {ρ : G →* Matrix κ κ ZModCarrier} {χ : G →* ZModCarrier} {E : Matrix κ κ ℤ} (h : MatrixPosDefCondition_8 j ρ χ E) :
    ∃ D k, k ≠ 0 ∧ MatrixAlternatingPosDefComplexData j D k ∧ ∀ s, ComplexCondition (ρ s) (χ s) D D := by
  classical
  choose c alt pos conj using h.1
  simp only [iffCancelMulAssoc] at conj ⊢
  have mul (s u) : (c (s * u)).map (↑) = matrixZModCarrier ρ χ s ((c u).map (↑)) := by rw [conj, conj, mulIdentity_205]
  let r := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := (r.mapMatrix.toMonoidHom.comp ρ).prod (r.toMonoidHom.comp χ)
  have fin : (Set.range c).Finite := ((Set.toFinite (Set.range φ)).image (c ∘ Function.invFun φ)).subset (by
    rintro _ ⟨s, rfl⟩
    refine ⟨_, ⟨s, rfl⟩, ZModCarrier.injectiveRingHom ?_⟩
    have e : φ (s⁻¹ * Function.invFun φ (φ s)) = 1 := by
      rw [map_mul, Function.invFun_eq (f := φ) ⟨s, rfl⟩, ← map_mul, inv_mul_cancel, map_one]
    rw [Function.comp_apply, ← mul_inv_cancel_left s (Function.invFun φ (φ s)), mul, conj, conj,
      ← iffCancelMulAssoc.1 (h.2 _ (congrArg Prod.fst e) (congrArg Prod.snd e))])
  have mem {D} : D ∈ fin.toFinset ↔ ∃ s, c s = D := fin.mem_toFinset
  have positive : (jᵀ * (∑ D ∈ fin.toFinset, D).map ((↑) : ℤ → ℝ)).PosDef := by
    rw [show (∑ D ∈ fin.toFinset, D).map ((↑) : ℤ → ℝ) = _ from map_sum (Int.castRingHom ℝ).mapMatrix _ _,
      Finset.mul_sum]
    exact Finset.sum_induction_nonempty _ _ (fun _ _ => PosDef.add) ⟨_, mem.2 ⟨1, rfl⟩⟩
      fun D hD => (mem.1 hD).elim fun s e => e ▸ pos s
  refine ⟨_, _, pow_ne_zero 2 (Int.natAbs_ne_zero.2 (detNeZero_7 positive)), ⟨?_, positive,
    (∑ D ∈ fin.toFinset, D).det • (∑ D ∈ fin.toFinset, D).adjugate, ?_⟩, fun s => ?_⟩
  · rw [transpose_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun D hD => (mem.1 hD).elim fun s e => e ▸ alt s
  · rw [← natCast_zsmul, Nat.cast_pow, Int.natAbs_sq, sq, mul_smul, Matrix.smul_mul, adjugate_mul]
  have step (s u) : c (s * Function.invFun c (c u)) = c (s * u) :=
    ZModCarrier.injectiveRingHom (by rw [mul, mul, Function.invFun_eq (f := c) ⟨u, rfl⟩])
  rw [show (∑ D ∈ fin.toFinset, D).map ((↑) : ℤ → ZModCarrier) = _ from map_sum (Int.castRingHom _).mapMatrix _ _, map_sum]
  refine Finset.sum_nbij' (fun D => c (s⁻¹ * Function.invFun c D)) (fun D => c (s * Function.invFun c D))
    (fun _ _ => mem.2 ⟨_, rfl⟩) (fun _ _ => mem.2 ⟨_, rfl⟩) (fun D hD => ?_) (fun D hD => ?_) fun D hD => ?_ <;>
    obtain ⟨u, rfl⟩ := mem.1 hD
  exacts [by rw [step s⁻¹ u, step, mul_inv_cancel_left], by rw [step s u, step, inv_mul_cancel_left],
    ((mul s _).symm.trans (by rw [mul_inv_cancel_left, Function.invFun_eq (f := c) ⟨u, rfl⟩]; rfl)).symm]

private theorem BijectiveCondition.existsIsUnitDet {g : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {P : Matrix (Fin g) κ ℂ}
    {j : Matrix κ κ ℝ} (h : BijectiveCondition P j) {H : Matrix (Fin g) (Fin g) ℂ} (pos : H.PosDef)
    (int : ∀ a b, ∃ z : ℤ, (relIndexIdentity H (P.col a) (P.col b)).im = z) : ∃ E, MatrixAlternatingPosDefComplexData j E 0 := by
  obtain ⟨p, hp⟩ : ∃ p : _ → _, ∀ x : κ → ℝ, p x = P *ᵥ fun i => (x i : ℂ) := ⟨_, fun _ => rfl⟩
  choose E hE using int
  have im (x y) : x ⬝ᵥ (of E).map (↑) *ᵥ y = (relIndexIdentity H (p x) (p y)).im := by
    have e (x) : p x = ∑ a, (x a : ℂ) • P.col a := funext fun i => by simp [hp, mulVec, dotProduct, mul_comm]
    simp only [relIndexIdentity] at hE
    simp only [e, relIndexIdentity, mulVec_sum, mulVec_smul, dotProduct_sum, sum_dotProduct, star_sum, star_smul, smul_dotProduct,
      dotProduct_smul, Complex.im_sum, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Complex.im_ofReal_mul, hE]
    simp only [dotProduct, mulVec, map_apply, of_apply, mul_comm]
  have re (x y) : x ⬝ᵥ (jᵀ * (of E).map (↑)) *ᵥ y = (relIndexIdentity H (p x) (p y)).re := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, im, show p (j *ᵥ x) = Complex.I • p x by
      rw [hp, hp, ← smul_mulVec, ← h.1, ← mulVec_mulVec]
      exact congrArg _ (funext fun i => by simp [mulVec, dotProduct])]
    simp [relIndexIdentity, mulVec_smul]
  have single (X : Matrix κ κ ℝ) (a b) : X a b = Pi.single a 1 ⬝ᵥ X *ᵥ Pi.single b 1 := by simp
  refine ⟨of E, ext fun a b => Int.cast_injective (α := ℝ) ?_, .of_dotProduct_mulVec_pos (ext fun a b => ?_)
    fun x hx => (Complex.pos_iff.1 (pos.dotProduct_mulVec_pos fun z => hx (h.2.1
      (((hp x).symm.trans z).trans (by simp [← Pi.zero_def]))))).1.trans_eq (re x x).symm, 0, by simp⟩
  · rw [transpose_apply, Matrix.neg_apply, Int.cast_neg, of_apply, of_apply, ← hE, ← hE, StarDotProductStarTwoStepInductionTheory.starRingEndIdentity pos.1,
      Complex.conj_im]
  · rw [conjTranspose_apply, star_trivial, single (_ * _) a b, single (_ * _) b a, re, re, StarDotProductStarTwoStepInductionTheory.starRingEndIdentity pos.1,
      Complex.conj_re]

variable {K : snocLast}

theorem existsDim_3 [NumberField K] (A : OverSpecGrpGaloisData K) (e : AlgebraicNumbers →+* ℂ) :
    ∃ (F : AlgebraicNumbersChartOpensComplex A e (dim A)) (k : ℕ) (X : UniformlyEncardCondition (dim A) k _ _), F.ChartMvPolynomialChartAtSourceData X := by
  obtain ⟨⟨χ, hχ⟩, h⟩ := algebraMapAlgebraicNumbers K
  obtain ⟨F⟩ := (h A e).1
  have x : AllData.OpensSurjSurjectiveData (X := comapIffValuation A) F.parameter F.exp := ⟨F.parameterExp.1, F.parameterExp.2, F.parameterExp.3, F.parameterExp.4⟩
  obtain ⟨H, pos, int⟩ := degreeLeGenus x (AllData.allData _ _ _ _ _ _ x)
  have mem (a) : F.exp (F.period.col a) = 0 := (F.kernel _).2 ⟨Pi.single a 1, (mulVec_single_one _ a).symm.trans
    (congrArg _ (funext fun i => by simp [Pi.single_apply]))⟩
  obtain ⟨E, hE⟩ := F.periodComplex.existsIsUnitDet pos fun a b => int _ (mem a) _ (mem b)
  obtain ⟨D, k, k₀, hD, inv⟩ := (mulIdentityPeriodComplex K A e _ F χ hχ E 0 hE).dualNumberEqAeval
  exact ⟨F, k, F.spaceNeZero hχ hD k₀ inv⟩

end ExplicitAbelianVarieties
