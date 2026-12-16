import P.SpecialClosureComplexity.AdicGaloisRepresentations.LeftCommSpectrum
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ToValNormIntCastLeOne

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations.B
open Matrix NumberField Module L AdicIndexBounds.NormNatCastEqOneIffPadicTheory
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (snocLast PushLamCondition canonicalHeights_3 EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (Val matrixInProof_25 valuationSubringInProof subIffIdeal)
open InvariantKernel (matrixInProof_8)
open Filter Topology
variable {n l : ℕ} [Fact l.Prime]
theorem tendstoAtTop {f : ℕ → ℚ_[l]} {x : ℚ_[l]} (h : ∀ j, ‖x - f j‖ ≤ ‖(l : ℚ_[l])‖ ^ j) : Tendsto f atTop (𝓝 x) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => (norm_sub_rev _ _).trans_le (h j))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one))
theorem linearIndependentIff {T : ℕ → FlipCondition n ℚ_[l]} {X} (h : ∀ j, MvPolynomialCardCondition_2 (‖(l : ℚ_[l])‖ ^ j) (X - T j)) : Tendsto T atTop (𝓝 X) :=
  tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => tendstoAtTop fun j => h j a b
theorem tendstoGtAtTop_39 {T : ℕ → FlipCondition n ℚ_[l]} (h : ∀ i j, i ≤ j → MvPolynomialCardCondition_2 (‖(l : ℚ_[l])‖ ^ i) (T i - T j)) : ∃ W, ∀ i, MvPolynomialCardCondition_2 (‖(l : ℚ_[l])‖ ^ i) (W - T i) := by
  choose W t using fun a b => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun i => T i a b) _ 1 Padic.norm_p_lt_one
    fun i => by rw [dist_eq_norm, one_mul]; exact h i _ i.le_succ a b)
  exact ⟨W, fun i a b => le_of_tendsto ((t a b).sub_const _).norm (eventually_atTop.2 ⟨i, fun j e => (norm_sub_rev _ _).trans_le (h i j e a b)⟩)⟩
theorem submoduleBound_3 : MatrixPrimeCondition := fun D C k y R σ p v r₀ γ c E e x w 𝔱 δ₀ δ p3Impl mk prodEqZero l _ o => by
  have co := (Nat.coprime_primes Fact.out v.hp.1).2 o
  have lv : ∀ j, subringInProof p (3 * l ^ j) := fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
    ((Nat.coprime_primes Nat.prime_three v.hp.1).2 p3Impl.ne).mul_left (co.pow_left j)⟩
  have nlImpl : ∀ j, ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ ≤ ‖(l : ℚ_[l])‖ ^ j := fun j => (normBoundInProof_16 (dvd_mul_left _ _)).trans_eq (by simp)
  let φ : FlipCondition D.n ℤ →+* FlipCondition D.n ℚ_[l] := (Rat.castHom _).mapMatrix.comp (Int.castRingHom ℚ).mapMatrix
  have bi : ∀ A, matrixInProof_25 (subIffIdeal l) 1 (φ A) := fun A i j => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
  have cg : ∀ M M', subringInProof p M → subringInProof p M' → M ∣ M' → matrixInProof_25 (subIffIdeal l) ‖(M : ℚ_[l])‖ (φ (w M).1 - φ (w M').1) := fun M M' a b d =>
    (subalgebraIffIdeal a.1).1 ((prodEqZero.zModIdentity M a).2 M' b d) l
  have c1 := fun i j (h : i ≤ j) => matrixInProof_185 (cg _ _ (lv i) (lv j) (mul_dvd_mul_left 3 (pow_dvd_pow l h))) (nlImpl i)
  obtain ⟨W, hW⟩ := tendstoGtAtTop_39 c1
  obtain ⟨W', hW'⟩ := tendstoGtAtTop_39 (T := fun j => φ (w (3 * l ^ j))⁻¹.1) fun i j h => by
    have := ((bi (w (3 * l ^ i))⁻¹.1).mul (matrixInProof_212 (c1 i j h)) one_pos.le (by positivity)).mul (bi (w (3 * l ^ j))⁻¹.1) (by positivity) one_pos.le
    rwa [one_mul, mul_one, neg_sub, mul_sub, sub_mul, mul_assoc, ← map_mul, ← map_mul φ _ (w _).1, Units.mul_inv, Units.inv_mul, map_one,
      mul_one, one_mul] at this
  have a := linearIndependentIff hW
  have g : Tendsto (fun j => φ (γ (3 * l ^ j))) atTop (𝓝 (R.ϱ l σ)) := linearIndependentIff fun j => matrixInProof_185 (v := subIffIdeal l) ((R.lim σ γ mk l).2 _ (lv j).1) (nlImpl j)
  have i : W * W' = 1 := tendsto_nhds_unique (a.mul (linearIndependentIff hW')) (tendsto_const_nhds.congr fun j => by rw [← map_mul, Units.mul_inv, map_one])
  have b : ∀ {W : FlipCondition D.n ℚ_[l]} {A}, MvPolynomialCardCondition_2 (‖(l : ℚ_[l])‖ ^ 0) (W - φ A) → MvPolynomialCardCondition_2 1 W := fun {W A} h =>
    sub_add_cancel W (φ A) ▸ matrixInProof_25.add (v := subIffIdeal l) h (bi A)
  have q := fun j => iffSubmoduleMemIInf.1 (subMembershipMvPolynomialMem ((subMembershipIff three_pos dvd_rfl).1 ⟨_, (prodEqZero.zModIdentity _ (lv j)).1, rfl⟩).1 l)
  have mv : ∀ {T : ℕ → FlipCondition D.n ℚ_[l]} {X} (z : MatrixMvPolynomialCondition D.n ℚ_[l]), Tendsto T atTop (𝓝 X) → Tendsto (fun j => T j *ᵥ z) atTop (𝓝 (X *ᵥ z)) :=
    fun z h => ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp h
  refine ⟨W, fun M m => ?_, ⟨⟨.of_mul_eq_one _ i, fun z => tendsto_nhds_unique (a.mul_const _) (((((matrixInProof_14 D.L ℚ_[l]).continuous_of_finiteDimensional.tendsto
    _).comp (mv z a)).mul a).congr fun j => ((q j).1 z).symm)⟩, b (hW 0), inv_eq_right_inv i ▸ b (hW' 0)⟩, fun ω h => tendsto_nhds_unique
      (a.mul_const _) ((a.const_mul _).congr fun j => (q j).2 _ (sumGt_5 (Rat.castHom ℚ_[l]) h)), sub_eq_zero.1 (tendsto_nhds_unique
        ((a.mul_const _).sub ((g.pow _).mul a)) (linearIndependentIff fun j => ?_)), fun z h => AdicIndexBounds.subfieldInProof_3.submoduleLeP_3 (K := ℚ_[l]) (P := ((R.ϱ l σ).mulVecLin ∘ₗ
          W.mulVecLin).eqLocus W.mulVecLin) (fun z h => ?_) (Submodule.subset_span ⟨z, h, rfl⟩)⟩
  · have u := lv (M.factorization l)
    have u' : subringInProof p (3 * l ^ M.factorization l * M) := ⟨mul_pos u.1 m.1, m.2.1.mul_left _, u.2.2.mul_left m.2.2⟩
    have s : ‖(l : ℚ_[l])‖ ^ M.factorization l = ‖(M : ℚ_[l])‖ := by rw [rangeIdentity_38 m.1, Padic.norm_p, inv_pow]
    have := (matrixInProof_25.add (v := subIffIdeal l) (s ▸ hW _) (matrixInProof_185 (cg _ _ u u' (dvd_mul_right _ _)) ((nlImpl _).trans_eq s))).add
      (matrixInProof_212 (cg _ _ m u' (dvd_mul_left _ _)))
    rwa [sub_add_sub_cancel, neg_sub, sub_add_sub_cancel] at this
  · obtain ⟨s, A, h⟩ := prodEqZero.frob.2.2.2.2.2.2.2 _ (lv j)
    have := matrixInProof_212 (matrixInProof_185 (matrixCastHom ⟨s, A, (congrArg _ (add_sub_cancel_right _ 1)).trans h⟩ co) (nlImpl j))
    rw [castHomIdentity_4, add_sub_cancel_right, ← RingHom.mapMatrix_apply, map_sub, map_mul, map_pow] at this
    rw [zero_sub, ← map_pow φ, ← map_mul φ]
    exact this
  · refine (mulVec_mulVec _ _ _).trans (sub_eq_zero.1 (tendsto_nhds_unique ((mv _ (g.mul a)).sub (mv _ a))
      (tendsto_pi_nhds.2 fun s => tendstoAtTop fun j => le_trans (le_of_eq ?_) ((AdicIndexBounds.subfieldInProof_3.mulEqZero (prodEqZero.fix _ (lv j) z h s)).trans (nlImpl j)))))
    rw [Pi.zero_apply, zero_sub, norm_neg, ← map_mul, mulVec_mulVec]
    simp [φ, mulVec, dotProduct, AdicIndexBounds.subfieldInProof_3.toSubmoduleInProof]
end PureShimura.GaloisRepresentations.B
