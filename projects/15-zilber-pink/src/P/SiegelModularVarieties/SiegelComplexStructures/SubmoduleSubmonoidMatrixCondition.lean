import Mathlib
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
variable {g : ℕ}

private lemma differentiableOnGtDet {n : Type} [Fintype n] [DecidableEq n] {S : Set ℂ}
    {A : ℂ → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) S) :
    DifferentiableOn ℂ (fun t => (A t).det) S := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine DifferentiableOn.fun_sum fun σ _ => ?_
  exact (differentiableOn_const _).mul (DifferentiableOn.fun_finsetProd fun i _ => h _ _)

private lemma differentiableOnGt_4 {n : Type} [Fintype n] [DecidableEq n] {S : Set ℂ}
    {A : ℂ → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) S)
    (hd : ∀ t ∈ S, (A t).det ≠ 0) (i j : n) :
    DifferentiableOn ℂ (fun t => (A t)⁻¹ i j) S := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  refine ((differentiableOnGtDet h).inv hd).mul (differentiableOnGtDet fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableOn_const _
  · exact h _ _

private lemma grpOverNeZero_3 (frameInProof_14 : GrpOverDetCondition) {τ₀ τ : Pt g} (h₀ : τ₀ ∈ pNeEval g) (h : τ ∈ pNeEval g) :
    (τ - grpOver τ₀).det ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := frameInProof_14 g τ₀ h₀
  have hd := (h2 _ (h1 τ h).1).2.2
  have heq : (τ₀ - grpOver τ₀)⁻¹ + co τ₀ τ = (τ - grpOver τ₀)⁻¹ := by
    unfold co; abel
  rw [heq, Matrix.det_nonsing_inv] at hd
  intro h0
  rw [h0, Ring.inverse_zero] at hd
  exact hd rfl

private def singleInProof_7 {m : ℕ} (b : Fin m → Pt g) (c : Fin m → ℂ) : Pt g := ∑ k, c k • b k

private def matrixInProof_836 (τ₀ : Pt g) (W : DerivationConstLinOrdCases g ℂ) (s : Pt g) : Pt g :=
  matrixInProof_36 τ₀ * (1 - xiImpl τ₀ s) * eNNRealIdentity W (evalGtIdentity τ₀ + (2 : ℂ) • xiImpl τ₀ s) * (1 + xiImpl τ₀ s) * matrixInProof_37 τ₀

private lemma mapSumMapMulEq_3 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (v : DerivationConstLinOrdCases g R) (Y : matrixSymplecticGroup g R) :
    (eNNRealIdentity v Y).map f = eNNRealIdentity (v.map f) (Y.map f) := by
  ext i j
  simp [eNNRealIdentity, map_sum, map_mul]

private lemma evalEqSingle {m : ℕ} (τ₀ : Pt g) (b : Fin m → Pt g) :
    ∃ E : Fin g × Fin g → MvPolynomial (((idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) × (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) ⊕ Fin m) ℂ,
      ∀ (W : DerivationConstLinOrdCases g ℂ) (c : Fin m → ℂ) (p : Fin g × Fin g),
        eval (Sum.elim (fun q => W q.1 q.2) c) (E p) = matrixInProof_836 τ₀ W (singleInProof_7 b c) p.1 p.2 := by
  classical
  let subgroupEquiv_3 : ℂ →+* MvPolynomial (((idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) × (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) ⊕ Fin m) ℂ := C
  let placeValuationIdentity := ∑ k, (X (Sum.inr k) : MvPolynomial (((idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) × (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) ⊕ Fin m) ℂ) • (b k).map subgroupEquiv_3
  let mvPolynomialInProof_141 := (matrixInProof_37 (grpOver τ₀)).map subgroupEquiv_3 * placeValuationIdentity * (matrixInProof_36 (grpOver τ₀)).map subgroupEquiv_3
  let WP : DerivationConstLinOrdCases g (MvPolynomial (((idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) × (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) ⊕ Fin m) ℂ) :=
    Matrix.of fun a b => X (Sum.inl (a, b))
  let mvPolynomialPowerSeries := (matrixInProof_36 τ₀).map subgroupEquiv_3 * (1 - mvPolynomialInProof_141) * eNNRealIdentity WP ((evalGtIdentity τ₀).map subgroupEquiv_3 + subgroupEquiv_3 2 • mvPolynomialInProof_141) * (1 + mvPolynomialInProof_141) * (matrixInProof_37 τ₀).map subgroupEquiv_3
  refine ⟨fun p => mvPolynomialPowerSeries p.1 p.2, fun W c p => ?_⟩
  have hC : ∀ {a b : Type} [Fintype a] [Fintype b] (A : Matrix a b ℂ),
      (A.map subgroupEquiv_3).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = A := by
    intro a b _ _ A; ext i j; simp [subgroupEquiv_3]
  have hs : placeValuationIdentity.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = singleInProof_7 b c := by
    ext i j
    simp [placeValuationIdentity, singleInProof_7, subgroupEquiv_3, Matrix.sum_apply]
  have hxi : mvPolynomialInProof_141.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = xiImpl τ₀ (singleInProof_7 b c) := by
    simp only [mvPolynomialInProof_141, Matrix.map_mul, hC, hs, xiImpl]
  have hW : WP.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = W := by ext a b; simp [WP]
  have key : mvPolynomialPowerSeries.map (eval (Sum.elim (fun q => W q.1 q.2) c)) = matrixInProof_836 τ₀ W (singleInProof_7 b c) := by
    have hx : ∀ i j, eval (Sum.elim (fun q => W q.1 q.2) c) (mvPolynomialInProof_141 i j) = xiImpl τ₀ (singleInProof_7 b c) i j :=
      fun i j => by rw [← hxi]; rfl
    have h1 : (1 - mvPolynomialInProof_141).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = 1 - xiImpl τ₀ (singleInProof_7 b c) := by
      rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply, hxi]
    have h2 : (1 + mvPolynomialInProof_141).map (eval (Sum.elim (fun q => W q.1 q.2) c)) = 1 + xiImpl τ₀ (singleInProof_7 b c) := by
      rw [← RingHom.mapMatrix_apply, map_add, map_one, RingHom.mapMatrix_apply, hxi]
    have h3 : ((evalGtIdentity τ₀).map subgroupEquiv_3 + subgroupEquiv_3 2 • mvPolynomialInProof_141).map (eval (Sum.elim (fun q => W q.1 q.2) c)) =
        evalGtIdentity τ₀ + (2 : ℂ) • xiImpl τ₀ (singleInProof_7 b c) := by
      ext i j; simp [subgroupEquiv_3, hx]
    simp only [mvPolynomialPowerSeries, matrixInProof_836, Matrix.map_mul, hC, mapSumMapMulEq_3, hW, h1, h2, h3]
  show eval _ (mvPolynomialPowerSeries p.1 p.2) = _
  rw [← key]; rfl

private lemma addIdentity_323 (W : DerivationConstLinOrdCases g ℂ) (Y Z : matrixSymplecticGroup g ℂ) : eNNRealIdentity W (Y + Z) = eNNRealIdentity W Y + eNNRealIdentity W Z := by
  ext i j
  simp [eNNRealIdentity, mul_add, Finset.sum_add_distrib]

private lemma mulSumMulLeftCommEq (W : DerivationConstLinOrdCases g ℂ) (e : ℂ) (Y : matrixSymplecticGroup g ℂ) : eNNRealIdentity W (e • Y) = e • eNNRealIdentity W Y := by
  ext i j
  simp [eNNRealIdentity, Finset.mul_sum, mul_left_comm]

private lemma matrixMulSmulEq_3 (τ₀ s : Pt g) (e : ℂ) : xiImpl τ₀ (e • s) = e • xiImpl τ₀ s := by
  simp [xiImpl, Matrix.mul_smul, Matrix.smul_mul]

private lemma powIdentity_467 (τ₀ : Pt g) (W : DerivationConstLinOrdCases g ℂ) (s : Pt g) (e : ℂ) :
    matrixInProof_836 τ₀ W (e • s) = matrixInProof_36 τ₀ * eNNRealIdentity W (evalGtIdentity τ₀) * matrixInProof_37 τ₀ +
      e • (matrixInProof_36 τ₀ * ((2 : ℂ) • eNNRealIdentity W (xiImpl τ₀ s) + eNNRealIdentity W (evalGtIdentity τ₀) * xiImpl τ₀ s - xiImpl τ₀ s * eNNRealIdentity W (evalGtIdentity τ₀)) *
        matrixInProof_37 τ₀) +
      e ^ 2 • (matrixInProof_36 τ₀ * ((2 : ℂ) • eNNRealIdentity W (xiImpl τ₀ s) * xiImpl τ₀ s - xiImpl τ₀ s * ((2 : ℂ) • eNNRealIdentity W (xiImpl τ₀ s)) -
        xiImpl τ₀ s * eNNRealIdentity W (evalGtIdentity τ₀) * xiImpl τ₀ s) * matrixInProof_37 τ₀) +
      e ^ 3 • (matrixInProof_36 τ₀ * (-(xiImpl τ₀ s * ((2 : ℂ) • eNNRealIdentity W (xiImpl τ₀ s)) * xiImpl τ₀ s)) * matrixInProof_37 τ₀) := by
  simp only [matrixInProof_836, matrixMulSmulEq_3, addIdentity_323, mulSumMulLeftCommEq]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
    smul_smul, smul_add, smul_sub, smul_neg]
  module

private lemma hasDerivAtGtAdd_4 (τ₀ : Pt g) (W : DerivationConstLinOrdCases g ℂ) (s : Pt g) (i j : Fin g) :
    HasDerivAt (fun e : ℂ => matrixInProof_836 τ₀ W (e • s) i j)
      ((matrixInProof_36 τ₀ * ((2 : ℂ) • eNNRealIdentity W (xiImpl τ₀ s) + eNNRealIdentity W (evalGtIdentity τ₀) * xiImpl τ₀ s - xiImpl τ₀ s * eNNRealIdentity W (evalGtIdentity τ₀)) *
        matrixInProof_37 τ₀) i j) 0 := by
  simp_rw [powIdentity_467]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  set b := (matrixInProof_36 τ₀ * ((2 : ℂ) • eNNRealIdentity W (xiImpl τ₀ s) + eNNRealIdentity W (evalGtIdentity τ₀) * xiImpl τ₀ s - xiImpl τ₀ s * eNNRealIdentity W (evalGtIdentity τ₀)) *
    matrixInProof_37 τ₀) i j
  have h := (((hasDerivAt_const (0 : ℂ) ((matrixInProof_36 τ₀ * eNNRealIdentity W (evalGtIdentity τ₀) * matrixInProof_37 τ₀) i j)).add
    ((hasDerivAt_id (0 : ℂ)).mul_const b)).add ((hasDerivAt_pow 2 (0 : ℂ)).mul_const
      ((matrixInProof_36 τ₀ * ((2 : ℂ) • eNNRealIdentity W (xiImpl τ₀ s) * xiImpl τ₀ s - xiImpl τ₀ s * ((2 : ℂ) • eNNRealIdentity W (xiImpl τ₀ s)) -
        xiImpl τ₀ s * eNNRealIdentity W (evalGtIdentity τ₀) * xiImpl τ₀ s) * matrixInProof_37 τ₀) i j))).add
    ((hasDerivAt_pow 3 (0 : ℂ)).mul_const
      ((matrixInProof_36 τ₀ * (-(xiImpl τ₀ s * ((2 : ℂ) • eNNRealIdentity W (xiImpl τ₀ s)) * xiImpl τ₀ s)) * matrixInProof_37 τ₀) i j))
  convert h using 1
  · funext e
    simp
  · simp

private lemma mvPolynomialEqSingle {m : ℕ} (A₀ : Pt g) (b : Fin m → Pt g) (c : Fin m → ℂ) :
    (A₀.map (MvPolynomial.C : ℂ → MvPolynomial (Fin m) ℂ) +
        ∑ k, (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) • (b k).map MvPolynomial.C).map (eval c) =
      A₀ + singleInProof_7 b c := by
  ext i j
  simp [singleInProof_7, Matrix.sum_apply, map_sum]

private lemma singleNeEval {m : ℕ} (A₀ B : Pt g) (b : Fin m → Pt g) (p : Fin g × Fin g) :
    ∃ P : Polynomial (MvPolynomial (Fin m) ℂ), ∀ c : Fin m → ℂ, (A₀ + singleInProof_7 b c).det ≠ 0 →
      P.map (eval c) ≠ 0 ∧ (P.map (eval c)).eval ((B + (A₀ + singleInProof_7 b c)⁻¹) p.1 p.2) = 0 := by
  set AP : Matrix (Fin g) (Fin g) (MvPolynomial (Fin m) ℂ) :=
    A₀.map MvPolynomial.C + ∑ k, (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) • (b k).map MvPolynomial.C
  refine ⟨Polynomial.C AP.det * Polynomial.X -
    Polynomial.C (AP.det * MvPolynomial.C (B p.1 p.2) + AP.adjugate p.1 p.2), fun c hc => ?_⟩
  have hmapImpl : AP.map (eval c) = A₀ + singleInProof_7 b c := mvPolynomialEqSingle A₀ b c
  have hdetImpl : eval c AP.det = (A₀ + singleInProof_7 b c).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmapImpl]
  have hadj : eval c (AP.adjugate p.1 p.2) = (A₀ + singleInProof_7 b c).adjugate p.1 p.2 := by
    rw [← hmapImpl, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
    rfl
  constructor
  · intro h0
    have h1 := congrArg (fun q => Polynomial.coeff q 1) h0
    simp [Polynomial.coeff_C, hdetImpl] at h1
    exact hc h1
  · rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_C]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [map_add, map_mul, hdetImpl, hadj, MvPolynomial.eval_C]
    simp only [Matrix.add_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    field_simp
    ring
end SiegelModularVarieties

open Matrix Complex MvPolynomial SiegelModularVarieties in
theorem SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.SubmoduleSubmonoidMatrixCondition_6 : SiegelModularVarieties.GrpOverDetCondition → SiegelModularVarieties.IsSymmMatrixCondition → SiegelModularVarieties.LieSubmoduleSubmoduleCondition_5 → SiegelModularVarieties.MvPolynomialSubmoduleCondition → SiegelModularVarieties.ElimPolynomialCondition → SiegelModularVarieties.comapIdentityEqU → SiegelModularVarieties.LieCastCondition := by
  intro frameInProof_14 frameInProof_24 frameInProof_29 hConj_5 hConjIdentity hPowEqOneLePow_21 g 𝔥 𝔩 N v τ w hτ hw hrk hw0 hvImpl hadm hNormalIdentity lmulCharpoly_4
  classical
  set τ₀ := τ 0 with isSymmInProof_32
  have h₀ : τ₀ ∈ pNeEval g := hadm.1
  obtain ⟨hcoImpl, hFrame_75, hFrame_79, -⟩ := frameInProof_14 g τ₀ h₀
  obtain ⟨hmuImpl, edgeInProof_6, hproj⟩ := hPowEqOneLePow_21 g τ₀ h₀
  have hsym : ∀ s ∈ slice 𝔩 τ₀, s.IsSymm := fun s hs => (((frameInProof_24 g τ₀ h₀).2.2.2 𝔩 hNormalIdentity).1 s).1 hs |>.1
  set m := Module.finrank ℂ (slice 𝔩 τ₀)
  let b := Module.finBasis ℂ (slice 𝔩 τ₀)
  let bv : Fin m → Pt g := fun k => (b k : Pt g)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend b.equivFun.toLinearMap
  let c : ℂ → Fin m → ℂ := fun t => φ (co τ₀ (τ t))
  have hsg : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ pNeEval g := fun t ht => (lmulCharpoly_4 t ht).1.1
  have hmem : ∀ t ∈ Metric.ball (0 : ℂ) 1, co τ₀ (τ t) ∈ slice 𝔩 τ₀ :=
    fun t ht => (frameInProof_29 g 𝔩 τ₀ hNormalIdentity (τ t) (hsg t ht)).1 (lmulCharpoly_4 t ht).1
  have hSingleIdentity_13 : ∀ x ∈ slice 𝔩 τ₀, singleInProof_7 bv (φ x) = x := by
    intro x hx
    have h1 : φ x = b.equivFun ⟨x, hx⟩ := LinearMap.congr_fun hφ ⟨x, hx⟩
    rw [h1]
    have h2 := congrArg Subtype.val (b.sum_equivFun ⟨x, hx⟩)
    rw [Submodule.coe_sum] at h2
    simp only [Submodule.coe_smul] at h2
    exact h2
  have hct : ∀ t ∈ Metric.ball (0 : ℂ) 1, singleInProof_7 bv (c t) = co τ₀ (τ t) :=
    fun t ht => hSingleIdentity_13 _ (hmem t ht)
  have hc0 : c 0 = 0 := by simp [c, ← isSymmInProof_32, hFrame_79]
  have hc : OpensDifferentiableAtToMulData c := by
    intro k
    have hrep : ∀ t, c t k = ∑ i, ∑ j, co τ₀ (τ t) i j * φ (Matrix.single i j 1) k := by
      intro t
      conv_lhs => rw [show c t = φ (co τ₀ (τ t)) from rfl, Matrix.matrix_eq_sum_single (co τ₀ (τ t))]
      simp only [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show Matrix.single i j (co τ₀ (τ t) i j) = co τ₀ (τ t) i j • Matrix.single i j (1 : ℂ) by
        rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [hrep]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ => ?_
    refine DifferentiableOn.mul ?_ (differentiableOn_const _)
    simp only [co, Matrix.sub_apply]
    refine DifferentiableOn.sub ?_ (differentiableOn_const _)
    refine differentiableOnGt_4 (A := fun t => τ t - grpOver τ₀) (fun a b' => ?_)
      (fun t ht => grpOverNeZero_3 frameInProof_14 h₀ (hsg t ht)) i j
    simp only [Matrix.sub_apply]
    exact (hτ (a, b')).sub (differentiableOn_const _)
  obtain ⟨E, hE⟩ := evalEqSingle τ₀ bv
  have hEt : ∀ p, ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (Sum.elim (existsNeZeroInjective w t) (c t)) (E p) = 0 := by
    intro p t ht
    have hd := hcoImpl (τ t) (hsg t ht)
    have hk : DifferentiableOnIccCondition (w t) (grpOverComplexOrder τ₀ (co τ₀ (τ t))) := by rw [hd.2]; exact (lmulCharpoly_4 t ht).2
    have h0 := edgeInProof_6 _ hd.1 (w t) hk
    rw [show existsNeZeroInjective w t = fun q => w t q.1 q.2 from rfl, hE, hct t ht]
    simp only [matrixInProof_836, h0, Matrix.zero_apply]
  let L : (Fin m → ℂ) →ₗ[ℂ] Pt g := (slice 𝔩 τ₀).subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hL : ∀ y, L y = singleInProof_7 bv y := by
    intro y
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_symm_apply,
      Submodule.coe_sum, Submodule.coe_smul, Submodule.subtype_apply]
    rfl
  let U : Submodule ℂ (Fin m → ℂ) := (slice 𝔥 τ₀).comap L
  have hderImpl : ∀ y, (∀ p, deriv (fun e : ℂ => eval (Sum.elim (existsNeZeroInjective w 0) (c 0 + e • y)) (E p)) 0 = 0) →
      y ∈ U := by
    intro y hy
    set s := singleInProof_7 bv y with hs
    have hslImpl : s ∈ slice 𝔩 τ₀ := by rw [hs, ← hL]; exact (b.equivFun.symm y).2
    set W : DerivationConstLinOrdCases g ℂ := v.map (Int.cast : ℤ → ℂ)
    have hfunImpl : ∀ p : Fin g × Fin g, (fun e : ℂ => eval (Sum.elim (existsNeZeroInjective w 0) (c 0 + e • y)) (E p)) =
        fun e => matrixInProof_836 τ₀ W (e • s) p.1 p.2 := by
      intro p; funext e
      rw [show existsNeZeroInjective w 0 = fun q => w 0 q.1 q.2 from rfl, hE, hc0, zero_add, hw0]
      congr 2
      simp [singleInProof_7, hs, Finset.smul_sum, smul_smul]
    have hD : matrixInProof_36 τ₀ * ((2 : ℂ) • eNNRealIdentity W (xiImpl τ₀ s) + eNNRealIdentity W (evalGtIdentity τ₀) * xiImpl τ₀ s - xiImpl τ₀ s * eNNRealIdentity W (evalGtIdentity τ₀)) *
        matrixInProof_37 τ₀ = 0 := by
      ext i j
      have := hy (i, j)
      rw [hfunImpl, (hasDerivAtGtAdd_4 τ₀ W s i j).deriv] at this
      simpa using this
    have happ := (hproj 𝔥 N v hadm hvImpl).1
    have hinner : (2 : ℂ) • eNNRealIdentity W (xiImpl τ₀ s) + eNNRealIdentity W (evalGtIdentity τ₀) * xiImpl τ₀ s - xiImpl τ₀ s * eNNRealIdentity W (evalGtIdentity τ₀) =
        (2 : ℂ) • (eNNRealIdentity W (xiImpl τ₀ s) - (N : ℂ) • xiImpl τ₀ s) := by
      rw [happ, Matrix.smul_mul, Matrix.mul_smul, (hmuImpl s).1, (hmuImpl s).2, smul_sub]
      module
    rw [hinner, Matrix.mul_smul, Matrix.smul_mul] at hD
    have hD' : matrixInProof_36 τ₀ * (eNNRealIdentity W (xiImpl τ₀ s) - (N : ℂ) • xiImpl τ₀ s) * matrixInProof_37 τ₀ = 0 :=
      (smul_eq_zero.mp hD).resolve_left two_ne_zero
    show L y ∈ slice 𝔥 τ₀
    rw [hL]
    exact (hproj 𝔥 N v hadm hvImpl).2 s (hsym s hslImpl) hD'
  have hU : Module.finrank ℂ U = Module.finrank ℂ ↥(slice 𝔩 τ₀ ⊓ slice 𝔥 τ₀) := by
    have h1 : U = ((slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype).comap b.equivFun.symm.toLinearMap := by
      simp only [U, L, Submodule.comap_comp]
    have h2 : (slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype =
        (slice 𝔩 τ₀ ⊓ slice 𝔥 τ₀).comap (slice 𝔩 τ₀).subtype := by
      ext x; simp
    rw [h1, Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm, LinearEquiv.finrank_map_eq, h2]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  have hFinrankIdentity_64 : MvPolynomialMetricCondition (1 + Module.finrank ℂ U) c := hConj_5 _ (Fin g × Fin g) m 1 (existsNeZeroInjective w) c E U hw hc hrk hEt hderImpl
  rw [← hU]
  refine (hConjIdentity (Fin m) (Fin g × Fin g) (1 + Module.finrank ℂ U) c (existsNeZeroInjective τ) hc hτ hFinrankIdentity_64).2 fun p => ?_
  obtain ⟨P, hP⟩ := singleNeEval ((τ₀ - grpOver τ₀)⁻¹) (grpOver τ₀) bv p
  have hgood : ∀ t ∈ Metric.ball (0 : ℂ) 1, ((τ₀ - grpOver τ₀)⁻¹ + singleInProof_7 bv (c t)).det ≠ 0 ∧
      existsNeZeroInjective τ t p = (grpOver τ₀ + ((τ₀ - grpOver τ₀)⁻¹ + singleInProof_7 bv (c t))⁻¹) p.1 p.2 := by
    intro t ht
    have hd := hcoImpl (τ t) (hsg t ht)
    rw [hct t ht]
    refine ⟨(hFrame_75 _ hd.1).2.2, ?_⟩
    conv_lhs => rw [show existsNeZeroInjective τ t p = τ t p.1 p.2 from rfl, ← hd.2]
    rfl
  refine ⟨P, ⟨0, Metric.mem_ball_self one_pos, (hP _ (hgood 0 (Metric.mem_ball_self one_pos)).1).1⟩,
    fun t ht => ?_⟩
  rw [(hgood t ht).2]
  exact (hP _ (hgood t ht).1).2
