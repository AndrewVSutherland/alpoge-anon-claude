import P.PadicFrobeniusMethod.FrobeniusLiftConnections.StarIdentityImp
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.WeierstrassPIdentity

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.FrobeniusDivisibility
open Matrix Polynomial PureShimura.PadicFrobenius PureShimura.PadicFrobenius.K PureShimura.PadicFrobenius.H Complex
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank valuationSubringInProof)
variable {D : Dt} {c : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n} {δ : FlipCondition D.n ℚ}
theorem wEqCast {ℱ : ℕ → ℕ} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (auImpl : SpecialPointFrobenius.DetMatrixCondition_2) (sp : PureShimuraBounds.ComplexityBounds.SubmonoidCondition ℱ) (submoduleEqM : PureShimuraBounds.ComplexityBounds.GenNeBotCondition ℱ) (sep : PureShimuraBounds.ComplexityBounds.PolynomialNatDegreeCondition ℱ) : PureShimuraBounds.M.SubmoduleCondition_11 (PureShimuraBounds.casesZero ℱ) := fun D c 𝔱 R elimInProof_5 => by
  classical
  have b := elimInProof_5.2.1
  have := equivFinInProof.subMemSubmodule elimInProof_5.1.1
  have := elimInProof_5.1.2.1.1
  obtain ⟨δ₀, ⟨⟨h1, h2, h3⟩, -, s, -⟩, sq, t, P, hP⟩ := sep D 𝔱 c R ⟨elimInProof_5.1.1, elimInProof_5.1.2.1⟩ (elimInProof_5.submoduleIffSubalgebra sp).2.2.1 ⟨b.1, fun a =>
    (b.2.1 a).trans (forall₂_congr fun a' _ => by rw [L.mulVecDotProductEq, neg_eq_zero])⟩
  have f₀ := subEqMul b.1.2.2 h3
  have mvPolynomialBound_4 := b.1.1
  have i := mul_nonsing_inv _ h2.isUnit
  have h4 := (auImpl D c b.1.1 δ₀⁻¹ (L.MvPolynomialIsHomogeneousCondition.fderivIdentity h1.1 i) (isUnit_nonsing_inv_det _ h2.isUnit).ne_zero (subEqMul b.1.2.2 fun a m => by
    rw [← h3 a m, mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec, h3 a m])).1.2.2
  have al : ∀ b ∈ cardEqNatDegree δ₀, PureShimuraBounds.IsAlgebraicSubringCondition (ℱ (ℱ R)) b := fun b m => by
    have e : Polynomial.aeval b δ₀.charpoly = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero δ₀.minpoly_dvd_charpoly (aevalIff_27.1 m)
    rw [aeval_def, ← eval_map, ← Matrix.charpoly_map, eval_charpoly] at e
    obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 e
    refine (submoduleEqM _ (Fin D.n) (show 65536 ≤ ℱ R by omega) ((Fintype.card_fin _).trans_le (by omega))).2 (δ₀.map (algebraMap ℚ ℂ)) b x
      (fun i j => PureShimuraBounds.M.pNeNatDegree_3 (sq i j)) x0 ?_
    rw [sub_mulVec, sub_eq_zero] at e
    rw [← e]; ext; simp [mulVec_diagonal]
  have hN : ∀ p (v : valuationSubringInProof p), p.Prime → ¬ p ∣ Nat.factorial (ℱ (ℱ (ℱ R))) → ∀ t ∈ cardEqNatDegree δ₀ ∪ Finset.image₂ (fun x y => (x - y)⁻¹) (cardEqNatDegree δ₀) (cardEqNatDegree δ₀), t ∈ v.V :=
    fun p v hp n => have l := not_le.1 (mt hp.dvd_factorial.2 n)
      Finset.forall_mem_union.2 ⟨fun t m => PureShimuraBounds.M.primeWithReducible (PureShimuraBounds.M.isFractionRingIsAlgebraicIffMem_2 (al t m)) hp v, Finset.forall_mem_image₂.2 fun x m y m' =>
        PureShimuraBounds.M.primeWithReducible (PureShimuraBounds.M.isFractionRingIsAlgebraicIffMem_2 (PureShimuraBounds.AckLeAckLtAckRightTheory.subringFderivIdentity (equivFinInProof.leSuccSubring (al x m) (al y m')))) hp v⟩
  have := equivFinInProof.cardEqAlgebraMap (ℱ (ℱ (ℱ R))) le_rfl
  refine ⟨Nat.factorial (ℱ (ℱ (ℱ R))), δ₀, by omega, ⟨Nat.factorial_pos _, h1, δ₀⁻¹, h4, mul_eq_one_comm.1 i, i, fun k l => ⟨PureShimuraBounds.M.factorialEqOne_2 (sq k l).up,
    PureShimuraBounds.M.factorialEqOne_2 (equivFinInProof.instInvMatrix sq (mul_eq_one_comm.1 i) ((Fintype.card_fin _).trans_le (by omega)) (by omega) l k).up⟩⟩, f₀,
    fun p v m δ hp n ⟨⟨j, u⟩, primrecGtUnpair, _, wittVector⟩ => ⟨subEqMul b.1.2.2 primrecGtUnpair, fun σ E k f q => ?_⟩⟩
  obtain ⟨hS, hD⟩ := Finset.forall_mem_union.1 (hN p v hp n)
  obtain ⟨Q, rfl⟩ := t δ ⟨u.2.1, (isUnit_det_of_right_inverse (mulEqOne_3 u)).ne_zero, primrecGtUnpair⟩
  have cm : ∀ t ∈ v.V, C t ∈ (mapRingHom v.V.subtype).range := fun t m => ⟨C ⟨t, m⟩, map_C _⟩
  have : ∀ r : ℂ → ℂ, ∃ R : v.V[X], R.map v.V.subtype = Lagrange.interpolate (cardEqNatDegree δ₀) id fun b => if r b ∈ v.V then r b else 0 :=
    fun r => show _ ∈ (mapRingHom v.V.subtype).range from Lagrange.interpolate_apply (cardEqNatDegree δ₀) id _ ▸ sum_mem fun x m =>
      mul_mem (cm _ (by split_ifs <;> simp [*])) (prod_mem fun y m' => have := Finset.mem_of_mem_erase m'
        mul_mem (cm _ (Finset.forall_mem_image₂.1 hD x m y this)) (sub_mem ⟨X, map_X _⟩ (cm _ (hS y this))))
  choose R hR using fun w : Fin 3 => this fun b => p * aeval b Q / p ^ (2 - w : ℕ)
  have it : ∀ R : v.V[X], v.V.subtype.mapMatrix (aeval k R) * E = E * aeval (idealEqFinrank δ₀) (R.map v.V.subtype) := fun R => by
    induction R using Polynomial.induction_on with
    | C a => ext; simp [algebraMap_eq_diagonal, diagonal_map, mul_comm]
    | add _ _ a a' => simp only [map_add, Polynomial.map_add, Matrix.add_mul, Matrix.mul_add, a, a']
    | monomial j a h =>
      rw [pow_succ', mul_left_comm, map_mul, map_mul, Polynomial.map_mul, map_mul (aeval (idealEqFinrank δ₀)), Matrix.mul_assoc, h, map_X, aeval_X, aeval_X,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, q]
      rfl
  refine ⟨of fun a a' => aeval k (R (σ.w a)) a a', show (p : ℂ) • (E * idealEqFinrank _) = v.V.subtype.mapMatrix (_ * _) * E from mulVec_injective
    (funext ((aevalEqZeroOfDvdAevalEqZeroMinpoly s).ext (f := mulVecLin _) (f' := mulVecLin _) fun b m z e => funext fun a => ?_))⟩
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have e1 : idealEqFinrank (aeval δ₀ Q) *ᵥ z = _ := idealSpanEqAeval e Q
  have e2 := congrFun (congrArg (· *ᵥ z) (it (R (σ.w a)))) a
  simp only [← mulVec_mulVec, aevalIdentity_77 (A := idealEqFinrank δ₀) e, hR, coe_aeval_eq_eval, mulVec_smul, Pi.smul_apply, smul_eq_mul,
    show eval b _ = _ from Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) m] at e2
  rw [mulVecLin_apply, mulVecLin_apply, smul_mulVec, ← mulVec_mulVec, e1, mulVec_smul, map_mul,
    RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
  erw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
  refine Eq.trans ?_ (congrArg (_ * ·) e2).symm
  by_cases n : (E *ᵥ z) a = 0
  · simp [n]
  obtain ⟨κ, k1Impl, k2Impl⟩ := submoduleInProof_112 mvPolynomialBound_4 f (hP ▸ aevalIdentity_77 (A := idealEqFinrank δ₀) e P) n
  have := wittVector z κ _ (fun q => n (by rw [q, mulVec_zero]; rfl)) (by
    rw [L.matrixMapSmulEq, smul_mulVec, ← k1Impl, mul_smul, ← aevalIdentity_77 (A := idealEqFinrank δ₀) e P, ← hP]; rfl) e1
  have v0 := (Valuation.pos_iff v.V.valuation).2 p0
  have w := (σ.w a).2
  rw [if_pos ((v.V.valuation_le_one_iff _).1 (by
    rw [map_div₀, map_mul, map_pow, this, ← zpow_one_add₀ v0.ne', ← zpow_natCast, ← zpow_sub₀ v0.ne']
    exact zpow_le_one₀ v0 v.lt.le (by omega)))]
  simp only [Pi.smul_apply, smul_eq_mul, map_pow, map_natCast]
  field_simp
end PureShimura.FrobeniusDivisibility
