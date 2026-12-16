import P.FaltingsHeightBounds.HeightConjectureDefs.FoundationsLemmas4
import P.EffectiveAbelianVarieties.QExpansionSystems.ExistsVolumeIco
import P.EffectiveAbelianVarieties.ComputableUniformBounds.LeftNeZeroOfMulRightNeZeroOfMul
import P.EffectiveAbelianVarieties.ComputableUniformBounds.RootInfinitePlace
import P.EffectiveAbelianVarieties.ComputableUniformBounds.MatrixPeriodPeriodData

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights NumberField Module MvPolynomial

variable {g M k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

variable {L : Type} [Field L]

private theorem evalIff_38 {i : L →+* ℂ} {P : MvPolynomial (CharZeroDerivationRankGermData g M) L} :
    P ∈ idealMvPolynomial_3 L i Ω M ↔ ∀ z, eval (expInProof_2 M Ω z) (map i P) = 0 := by
  rw [idealMvPolynomial_3, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => Eq.congr_left ?_
  rw [eval_map]
  exact eval₂_comp_left (Pi.evalRingHom (fun _ => ℂ) z) _ _ P

theorem isPrimeInProof_8 (i : L →+* ℂ) (h : SiegelImpl Ω) : (idealMvPolynomial_3 L i Ω M).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun e => by simpa using evalIff_38.1 e 0, fun {P Q} e => ?_⟩
  have d (P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ) : Differentiable ℂ fun z => eval (expInProof_2 M Ω z) P :=
    fun z => (AnalyticOnNhd.eval_mvPolynomial P _ trivial).differentiableAt.comp z
      (differentiable_pi.2 (differentiableGt h) z)
  simp only [evalIff_38, map_mul, mul_eq_zero] at e ⊢
  by_contra o
  rw [not_or] at o
  have n := MeasureTheory.measure_union_null (volumeEqZero (d (map i P)) fun k => o.1 (congrFun k))
    (volumeEqZero (d (map i Q)) fun k => o.2 (congrFun k))
  exact isOpen_univ.measure_ne_zero _ Set.univ_nonempty (MeasureTheory.measure_mono_null (fun z _ => e z) n)

theorem evalIffNotMem (i : L →+* ℂ) (h : SiegelImpl Ω) (c : CharZeroDerivationRankGermData g M) : X c ∉ idealMvPolynomial_3 L i Ω M := by
  exact fun e => valueNeZero_85 h c (funext fun z => by simpa using evalIff_38.1 e z)

private theorem existsRootCastNeZero (z : MatrixRootIntermediateFieldData g (M * k) L) (hM : M ≠ 0) (hk : k ≠ 0) (b : toLexInProof (Fin g) M) :
    ∃ φ, z.i φ = phaseInProof_2 b := by
  obtain ⟨ζ, e⟩ := z.root
  refine ⟨ζ ^ (k ^ 2 * ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)), ?_⟩
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have k₀ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rw [map_pow, e, ← zpow_natCast, ← mulEqPow_3, phaseInProof_2]
  congr 1
  simp only [dotProduct, ofRealIdentity, mvPolynomialEqAeval]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private theorem evalGt_51 (h : subringMvPolynomial Ω) (h₂ : Even M) {Q : MvPolynomial (toLexInProof (Fin g) M) ℂ}
    (hQ : Q.IsHomogeneous k) : WittVectorMvPolynomialCondition M Ω k fun a => eval (fun b => phaseInProof_2 b * valuationIdentity_4 M Ω a b) Q :=
  WittVectorMvPolynomialCondition.eval (w := 1) (fun b => (WittVectorMvPolynomialCondition.const (phaseInProof_2 b)).mul (valuationIdentityGt h h₂ b)) hQ

private theorem sumDistinct_10 (i : L →+* ℂ) {α β : Type} [Fintype α] {v : α → β → L} {w : α → ℂ} {a : α}
    (w₀ : w a ≠ 0) (hw : ∀ l, ∑ a, w a * i (v a l) = 0) : ∃ c : α → L, c a ≠ 0 ∧ ∀ l, ∑ a, c a * v a l = 0 := by
  let := i.toAlgebra
  obtain ⟨f, hf⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff L (w a)).1 w₀)
  refine ⟨fun a => f (w a), hf, fun l => ?_⟩
  rw [← map_zero f, ← hw l, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, mul_comm (w a), ← smul_eq_mul, ← map_smul]
  rfl

theorem sumDistinct_4 [NumberField L] (z : MatrixRootIntermediateFieldData g (M * k) L) (hM : M ≠ 0) (h₂ : Even M) (hk : k ≠ 0)
    {α : Type} [Fintype α] {G : α → MvPolynomial (CharZeroDerivationRankGermData g M) L} (hG : ∀ a, (G a).IsHomogeneous k)
    (hc : (k * M ^ 2) ^ g < Fintype.card α) : ∃ c : α → L, c ≠ 0 ∧ ∑ a, c a • G a ∈ idealMvPolynomial_3 L z.i z.Ω M := by
  choose φ hφ using existsRootCastNeZero z hM hk
  choose x hx _ using rootInfinitePlace g M (M * k) L z (mul_ne_zero hM hk) (dvd_mul_right M k)
  choose κ infinitePlaceInProof hx using hx
  have value (l) {P : MvPolynomial (CharZeroDerivationRankGermData g M) L} (hP : P.IsHomogeneous k) :
      eval (fun b => phaseInProof_2 b * valuationIdentity_4 M z.Ω (nNeValuation (M * k) l) b) (map z.i P) =
        κ l ^ k * z.i (eval (φ * x l) P) := by
    rw [map_eval, ← mvPolynomialIdentity_5 (hP.map z.i), hx l]
    congr 2
    funext b
    simp only [Pi.smul_apply, Function.comp_apply, Pi.mul_apply, map_mul, hφ, smul_eq_mul]
    ring
  obtain ⟨w, hw, a, w₀⟩ := Fintype.not_linearIndependent_iff.1 fun li => hc.not_ge (by
    simpa using WittVectorMvPolynomialCondition.finrankLeNcard z.pNeEval h₂ hM hk (fun a => evalGt_51 z.pNeEval h₂ ((hG a).map z.i)) li)
  obtain ⟨c, c₀, e⟩ := sumDistinct_10 z.i (v := fun a l => eval (φ * x l) (G a)) w₀ fun l =>
    mul_left_cancel₀ (pow_ne_zero k (infinitePlaceInProof l)) (by
      simpa only [value l (hG _), Finset.mul_sum, mul_left_comm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, mul_zero] using congrFun hw (nNeValuation (M * k) l))
  have hP : (∑ a, c a • G a).IsHomogeneous k := (homogeneousSubmodule _ L k).sum_mem fun a _ =>
    (homogeneousSubmodule _ L k).smul_mem _ (hG a)
  refine ⟨c, fun o => c₀ (congrFun o a), evalIff_38.2 fun w => ?_⟩
  have zero : (fun a => eval (fun b => phaseInProof_2 b * valuationIdentity_4 M z.Ω a b) (map z.i (∑ a, c a • G a))) = 0 := by
    by_contra o
    obtain ⟨l, hl⟩ := (evalGt_51 z.pNeEval h₂ (hP.map z.i)).evalNeZero_3 z.pNeEval h₂
      (mul_ne_zero hM hk) dvd_rfl o
    refine hl ?_
    rw [value l hP, show eval (φ * x l) (∑ a, c a • G a) = 0 by simpa [smul_eval] using e l, map_zero,
      mul_zero]
  obtain ⟨P, hper⟩ := z.pNeEval.algebraMapEqAeval
  obtain ⟨t, rfl⟩ := P.surjective w
  obtain ⟨d, -, hd⟩ := dNeValuationIdentity (M := M) z.pNeEval t
  rw [hper, show expInProof_2 M z.Ω (mapsToIdentity z.Ω t) = d • fun b => phaseInProof_2 b * valuationIdentity_4 M z.Ω t b from
    funext fun b => (hd b).trans (mul_assoc ..), mvPolynomialIdentity_5 (hP.map z.i), congrFun zero t,
    Pi.zero_apply, mul_zero]

end ExplicitAbelianVarieties
