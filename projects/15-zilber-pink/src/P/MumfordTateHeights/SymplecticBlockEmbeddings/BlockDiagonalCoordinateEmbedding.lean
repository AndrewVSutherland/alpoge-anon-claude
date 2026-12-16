import P.MumfordTateHeights.SymplecticBlockEmbeddings.ToBlocksLink
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.ThetaGaloisAction
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ carrierInProof : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}

theorem eEqSubringIdentity (D : BaseRedAlgebraMapOnFunData Ω χ J Θ) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) : ∃ e : ι → ℤ,
    ((∀ m, χ (γ *ᵥ m) = χ m) → e = 0) ∧ ∀ m, χ (γ *ᵥ m) * χ m = ex (subringIdentity Ω (zeroLocusGt m) ((2 : ℂ)⁻¹ • zeroLocusGt e)) := by
  classical
  have n0 : ∀ m, χ m ≠ 0 := fun m => left_ne_zero_of_mul_eq_one (D.mulEqSubmonoid m)
  let a : ι → ℤ := fun i => if χ (γ *ᵥ Pi.single i 1) * χ (Pi.single i 1) = 1 then 0 else 1
  refine ⟨(-Ω) *ᵥ a, fun h => ?_, fun m => ?_⟩
  · rw [show a = 0 from funext fun i => if_pos (by rw [h, D.mulEqSubmonoid]), mulVec_zero]
  rw [← matrixIdentity_73, ← mulVec_smul, D.form.evalIdentity_3]
  refine mulLeftCancelAddZeroEq (φ := fun m => χ (γ *ᵥ m) * χ m) (fun m => mul_ne_zero (n0 _) (n0 _)) (fun x z => ?_) (fun i => ?_) m
  · obtain ⟨n, hn⟩ := subringIdentityEqN Ω (addSubgroupMembership_2 x) (addSubgroupMembership_2 z)
    have h1 := D.mulEqSubringIdentity (γ *ᵥ x) (γ *ᵥ z)
    rw [← matrixIdentity_73, ← matrixIdentity_73, subringIdentityEqMatrix, ← matrixIdentity_75, ← map_mul, ← map_mul, hγ, ← subringIdentity, ← mulVec_add] at h1
    rw [mul_mul_mul_comm, h1, D.mulEqSubringIdentity x z, mul_mul_mul_comm, ← addEqMul, add_halves, hn, mulEqPow, one_mul]
  · simp only [a, Pi.smul_apply, matrixMatrixEq]
    split_ifs with h
    · simp [h, oneIdentity, -mulVec_single]
    · rw [(mul_self_eq_one_iff.1 (by rw [mul_mul_mul_comm, D.mulEqSubmonoid, D.mulEqSubmonoid, one_mul])).resolve_left h, ex, ← exp_pi_mul_I]
      congr 1; simp; ring
theorem cNeMatrix (D : BaseRedAlgebraMapOnFunData Ω χ J Θ) (D' : BaseRedAlgebraMapOnFunData Ω χ J' carrierInProof) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω)
    (hJImpl : matrixInProof_6 γ * J = J' * matrixInProof_6 γ) {x : ι → ℂ} (hx : ∀ m, χ (γ *ᵥ m) * χ m = ex (subringIdentity Ω (zeroLocusGt m) x)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, carrierInProof (matrixInProof_8 γ *ᵥ y) = c * L Ω x Θ y := by
  have F := D.form
  have ha : (matrixInProof_8 γ)ᵀ * matrixInProof_8 Ω * matrixInProof_8 γ = matrixInProof_8 Ω := by rw [← matrixIdentity_75, ← map_mul, ← map_mul, hγ]
  have hl : ∀ m, L Ω (zeroLocusGt m) (fun y => carrierInProof (matrixInProof_8 γ *ᵥ y)) = χ (γ *ᵥ m) • fun y => carrierInProof (matrixInProof_8 γ *ᵥ y) := fun m =>
    funext fun y => by rw [mulVecAddStarIdentityGt ha, matrixIdentity_73, D'.law]; rfl
  obtain ⟨c, hc⟩ := D.uniq _ (submoduleMembership_27 F (submoduleMembership_38 ha (by rw [← matrixIdentity_55, ← map_mul, ← map_mul, hJImpl]) D'.differentiableAtGtTop) (-x)) fun m => by
    refine smul_right_injective _ (left_ne_zero_of_mul_eq_one (D.mulEqSubmonoid (γ *ᵥ m))) ?_
    refine smul_right_injective _ (left_ne_zero_of_mul_eq_one (D.mulEqSubmonoid m)) ?_
    change _ • _ • _ = _ • _ • _
    rw [smul_comm (χ (γ *ᵥ m)) (χ m), ← map_smul (L Ω (-x)), ← hl, subringIdentityIdentity_8 F, subringIdentityIdentity_8 F, add_comm (-x)]
    simp only [smul_smul, ← mul_assoc, D.mulEqSubmonoid, one_mul]
    rw [mul_comm (χ m), hx, ← addEqMul, ← neg_one_smul ℂ x, subringIdentityIdentity, subringIdentityIdentity_2]
    congr 2; linear_combination (1 / 2) * F.specIdentity_2 x (zeroLocusGt m)
  have e := congrArg (L Ω x) hc
  rw [subringIdentityIdentity_8 F, add_neg_cancel, fIdentity_20, ← neg_one_smul ℂ x, subringIdentityIdentity_2, F.self, mul_zero, zero_div, oneIdentity, one_smul, map_smul] at e
  refine ⟨c, fun h => D'.ne (funext fun y => ?_), congrFun e⟩
  simpa [h, (fromBlocksEqNorm F ha).2, -mul_neg] using congrFun e ((-(matrixInProof_8 Ω * (matrixInProof_8 γ)ᵀ * matrixInProof_8 Ω)) *ᵥ y)
omit [DecidableEq ρ] in
theorem SubmoduleValuationConditionCondition.pull {ρ' : Type} [Fintype ρ'] (l : SubmoduleValuationConditionCondition Ω σ Θ carrierInProof u κ v v' s s' B C) (μ : Matrix ρ ρ' ℤ) :
    SubmoduleValuationConditionCondition Ω σ Θ carrierInProof u κ (v * idealMvPolynomial μ) (v' * idealMvPolynomial μ) ((idealMvPolynomial μ)ᵀ * s * idealMvPolynomial μ) ((idealMvPolynomial μ)ᵀ * s' * idealMvPolynomial μ) (fun K => B K * μ)
      fun K => μᵀ * C K * μ := fun N K a b m hm => by
  have d : ∀ X : Matrix ρ ρ ℂ, m ⬝ᵥ ((idealMvPolynomial μ)ᵀ * X * idealMvPolynomial μ) *ᵥ m = (idealMvPolynomial μ *ᵥ m) ⬝ᵥ X *ᵥ idealMvPolynomial μ *ᵥ m := fun X => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose]
  simp only [mulMemEvalCondition, subringEq, ← Matrix.sub_mul, ← Matrix.mul_sub, d]
  simpa only [← mulVec_mulVec] using l N K a b _ (addSubgroupMembership_10 μ hm)

def isAlgClosedIsLocalRing {ι ρ R : Type} (y : ι × ρ → R) (j : ρ) (i : ι) : R := y (i, j)
def auxData {ι R : Type} [Zero R] (j : ρ) (x : ι → R) (p : ι × ρ) : R := if p.2 = j then x p.1 else 0
def valuationLePow {ι R : Type} [Zero R] (ρ : Type) [DecidableEq ρ] (X : Matrix ι ι R) : Matrix (ι × ρ) (ι × ρ) R :=
  blockDiagonal fun _ => X
def finrankEqSubmodule {ι : Type} (ρ : Type) [Fintype ρ] (Θ : (ι → ℂ) → ℂ) (y : ι × ρ → ℂ) : ℂ := ∏ j, Θ (isAlgClosedIsLocalRing y j)
omit [DecidableEq ι] in
theorem mulVecDotProductEq_17 {R : Type} [CommRing R] (X : Matrix ι ι R) (y : ι × ρ → R) (j : ρ) : isAlgClosedIsLocalRing (valuationLePow ρ X *ᵥ y) j = X *ᵥ isAlgClosedIsLocalRing y j := by
  ext i; simp [isAlgClosedIsLocalRing, valuationLePow, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem coeffIdentityMapZero {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (X : Matrix ι ι R) :
    (valuationLePow ρ X).map f = valuationLePow ρ (X.map f) := blockDiagonal_map _ _ (map_zero f)
theorem matrixIdentity_449 (X : Matrix ι ι ℤ) : matrixInProof_8 (valuationLePow ρ X) = valuationLePow ρ (matrixInProof_8 X) := coeffIdentityMapZero (Int.castRingHom ℂ) X
theorem matrixIdentity_1148 (X : Matrix ι ι ℤ) : matrixInProof_6 (valuationLePow ρ X) = valuationLePow ρ (matrixInProof_6 X) := coeffIdentityMapZero (Int.castRingHom ℝ) X
theorem matrixIdentity_463 (X : Matrix ι ι ℝ) : matrixInProof_12 (valuationLePow ρ X) = valuationLePow ρ (matrixInProof_12 X) := coeffIdentityMapZero ofRealHom X
omit [DecidableEq ι] in
theorem cardInProof_3 {R : Type} [CommRing R] (X Y : Matrix ι ι R) : valuationLePow ρ X * valuationLePow ρ Y = valuationLePow ρ (X * Y) := (blockDiagonal_mul _ _).symm
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem containsSpecialLinearLeTrans {R : Type} [CommRing R] (X : Matrix ι ι R) : (valuationLePow ρ X)ᵀ = valuationLePow ρ Xᵀ := blockDiagonal_transpose _
omit [Fintype ι] [Fintype ρ] in
theorem matrixIdentity_613 {R : Type} [CommRing R] : valuationLePow ρ (-1 : Matrix ι ι R) = -1 :=
  (blockDiagonal_neg _).trans (congrArg _ blockDiagonal_one)
theorem subringIdentityIdentity_13 (x y : ι × ρ → ℂ) : subringIdentity (valuationLePow ρ Ω) x y = ∑ j, subringIdentity Ω (isAlgClosedIsLocalRing x j) (isAlgClosedIsLocalRing y j) := by
  simp only [subringIdentity, matrixIdentity_449, ← mulVecDotProductEq_17]
  simp [dotProduct, Fintype.sum_prod_type_right, isAlgClosedIsLocalRing]
theorem hasSumGtFactorial {α : Type} (t : Finset α) (f : α → ℂ) : ex (∑ j ∈ t, f j) = ∏ j ∈ t, ex (f j) := by
  simp [ex, Finset.mul_sum, exp_sum]
theorem prodIdentity_185 (f : (ι → ℂ) → ℂ) (x y : ι × ρ → ℂ) : L (valuationLePow ρ Ω) x (finrankEqSubmodule ρ f) y = ∏ j, L Ω (isAlgClosedIsLocalRing x j) f (isAlgClosedIsLocalRing y j) := by
  simp only [subringIdentityIdentity_4, Finset.prod_mul_distrib, ← hasSumGtFactorial, subringIdentityIdentity_13, ← Finset.sum_div, Finset.sum_neg_distrib]; rfl
omit [Fintype ρ] in
theorem subringIdentitySumEqSingleEq {ι R : Type} [Zero R] (j j' : ρ) (x : ι → R) : isAlgClosedIsLocalRing (auxData j x) j' = if j' = j then x else 0 := by
  ext i; simp only [isAlgClosedIsLocalRing, auxData]; split_ifs <;> rfl
theorem subringIdentityIdentity_20 (j : ρ) (x : ι → ℂ) (y : ι × ρ → ℂ) : subringIdentity (valuationLePow ρ Ω) (auxData j x) y = subringIdentity Ω x (isAlgClosedIsLocalRing y j) := by
  rw [subringIdentityIdentity_13, Finset.sum_eq_single j (fun b _ h => by rw [subringIdentitySumEqSingleEq, if_neg h, subringIdentityEqZero]) (by simp), subringIdentitySumEqSingleEq, if_pos rfl]
theorem addSubgroupIff_22 {ι ρ : Type} {c : ℂ} {y : ι × ρ → ℂ} : c • y ∈ addSubgroupInProof_5 (ι × ρ) ↔ ∀ j, c • isAlgClosedIsLocalRing y j ∈ addSubgroupInProof_5 ι := by
  refine ⟨fun ⟨m, h⟩ j => ⟨isAlgClosedIsLocalRing m j, funext fun i => congrFun h (i, j)⟩, fun h => ?_⟩
  choose m hm using h
  exact ⟨fun p => m p.2 p.1, funext fun p => congrFun (hm p.2) p.1⟩
theorem BaseRedAlgebraMapOnFunData.pow (D : BaseRedAlgebraMapOnFunData Ω χ J Θ) : BaseRedAlgebraMapOnFunData (valuationLePow ρ Ω) (fun m => ∏ j, χ (isAlgClosedIsLocalRing m j)) (valuationLePow ρ J) (finrankEqSubmodule ρ Θ) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun m => ?_, ⟨?_, fun v hvImpl y => ?_⟩, fun m => funext fun y => ?_,
    Function.ne_iff.2 ⟨fun p => y₀ p.1, Finset.prod_ne_zero_iff.2 fun _ _ => hy⟩, fun f hf hl => ?_⟩
  · rw [containsSpecialLinearLeTrans, D.form.equivPerm_3]; exact blockDiagonal_neg _
  · rw [cardInProof_3, D.form.sq, matrixIdentity_613]
  · rw [cardInProof_3, D.sq, matrixIdentity_613]
  · rw [matrixIdentity_1148, containsSpecialLinearLeTrans, cardInProof_3, cardInProof_3, eq_neg_of_add_eq_zero_left D.sp]
    exact add_eq_zero_iff_eq_neg.2 (blockDiagonal_neg _)
  · simp only [← Finset.prod_mul_distrib, D.mulEqSubmonoid, Finset.prod_const_one]
  · have : ∀ t : Finset ρ, ContinuousDifferentiableCondition fun y : ι × ρ → ℂ => ∏ j ∈ t, Θ (isAlgClosedIsLocalRing y j) := fun t => by
      induction t using Finset.induction_on with
      | empty => simpa using continuousConstDifferentiableConstGt 1
      | insert j t h ih =>
        have := (D.differentiableAtGtTop.1.comp (LinearMap.funLeft ℂ ℂ fun i => (i, j)) 0).mul ih
        simp only [add_zero, Finset.prod_insert h] at this ⊢; exact this
    exact this _
  · rw [subringIdentityIdentity_13, ← Finset.sum_neg_distrib, Finset.sum_div, hasSumGtFactorial, finrankEqSubmodule, finrankEqSubmodule, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => D.differentiableAtGtTop.2 (isAlgClosedIsLocalRing v j) (by rw [← mulVecDotProductEq_17, ← matrixIdentity_463, hvImpl]; rfl) _
  · rw [prodIdentity_185, Pi.smul_apply, finrankEqSubmodule, smul_eq_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => congrFun (D.law (isAlgClosedIsLocalRing m j)) _
  · have singleIdentity : ∀ (j : ρ) (x z : ι → ℂ), auxData j (x + z) = auxData j x + auxData j z := fun j x z => by
      ext p; simp only [auxData, Pi.add_apply]; split_ifs <;> simp
    have h1 : ∀ (j : ρ) (w : ι × ρ → ℂ), isAlgClosedIsLocalRing w j = 0 → ∃ c : ℂ, (fun z => f (auxData j z + w)) = c • Θ := fun j w hw => by
      have e : ∀ z, isAlgClosedIsLocalRing (auxData j z + w) j = z := fun z => by
        ext i; simpa [isAlgClosedIsLocalRing, auxData] using congrFun hw i
      refine D.uniq _ ⟨hf.1.comp ⟨⟨auxData j, singleIdentity j⟩, fun c x => by ext p; simp [auxData]⟩ w, fun v hvImpl z => ?_⟩
        fun m => subringIdentityIff.2 fun z => ?_
      · have := hf.2 (auxData j v) (by
          ext ⟨i, j'⟩
          refine congrFun (?_ : isAlgClosedIsLocalRing (matrixInProof_12 (valuationLePow ρ J) *ᵥ auxData j v) j' = I • isAlgClosedIsLocalRing (auxData j v) j') i
          rw [matrixIdentity_463, mulVecDotProductEq_17, subringIdentitySumEqSingleEq]; split_ifs <;> simp [hvImpl]) (auxData j z + w)
        rwa [subringIdentityIdentity_20, e, add_right_comm, ← singleIdentity] at this
      · have := subringIdentityIff.1 (hl (auxData j m)) (auxData j z + w)
        rwa [show zeroLocusGt (auxData j m) = auxData j (zeroLocusGt m) by ext p; simp [auxData, matrixMatrixEq], subringIdentityIdentity_20, e, add_right_comm, ← singleIdentity,
          Finset.prod_eq_single j (fun b _ h => by rw [subringIdentitySumEqSingleEq, if_neg h, D.oneIdentity_82]) (by simp), subringIdentitySumEqSingleEq, if_pos rfl] at this
    have h2 : ∀ (y : ι × ρ → ℂ) (t : Finset ρ), f y * Θ y₀ ^ t.card =
        (f fun p => if p.2 ∈ t then y₀ p.1 else y p) * ∏ j ∈ t, Θ (isAlgClosedIsLocalRing y j) := fun y t => by
      induction t using Finset.induction_on with
      | empty => simp
      | insert j t h ih =>
        obtain ⟨c, hc⟩ := h1 j (fun p => if p.2 = j then 0 else if p.2 ∈ t then y₀ p.1 else y p) (by ext; simp [isAlgClosedIsLocalRing])
        have a1 : (f fun p => if p.2 ∈ t then y₀ p.1 else y p) = c * Θ (isAlgClosedIsLocalRing y j) :=
          Eq.trans (congrArg f (by ext ⟨i, j'⟩; by_cases e : j' = j <;> simp [auxData, isAlgClosedIsLocalRing, e, h])) (congrFun hc _)
        have a2 : (f fun p => if p.2 ∈ insert j t then y₀ p.1 else y p) = c * Θ y₀ :=
          Eq.trans (congrArg f (by ext ⟨i, j'⟩; by_cases e : j' = j <;> simp [auxData, e])) (congrFun hc _)
        rw [Finset.card_insert_of_notMem h, Finset.prod_insert h, pow_succ, ← mul_assoc, ih, a1, a2]; ring
    refine ⟨(f fun p => y₀ p.1) / Θ y₀ ^ Fintype.card ρ, funext fun y => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hy)]
    simpa [finrankEqSubmodule] using h2 y Finset.univ
theorem expSym_34 {N : ℕ} {X Y : Matrix ι ι ℤ} (h : expSym N X Y) : expSym N (valuationLePow ρ X) (valuationLePow ρ Y) :=
  subalgebraIffIdeal.2 (by rw [matrixZModEqCastRingHom, matrixZModEqCastRingHom, coeffIdentityMapZero, coeffIdentityMapZero, idealIff_2.1 h])
theorem Val.pow (h : Val σ Θ carrierInProof u κ) : Val σ (finrankEqSubmodule ρ Θ) (finrankEqSubmodule ρ carrierInProof) (fun N => valuationLePow ρ (u N)) (κ ^ Fintype.card ρ) :=
  ⟨pow_ne_zero _ h.1, fun N K a b y hy => by
    simp only [finrankEqSubmodule, map_prod, h.2 N K a b _ (addSubgroupIff_22.1 hy _), Finset.prod_mul_distrib, matrixIdentity_449, mulVecDotProductEq_17, Finset.prod_const,
      Finset.card_univ]⟩
theorem MatrixExpSymHNData.pow (h : MatrixExpSymHNData Ω σ Θ carrierInProof u) : MatrixExpSymHNData (valuationLePow ρ Ω) σ (finrankEqSubmodule ρ Θ) (finrankEqSubmodule ρ carrierInProof) fun N => valuationLePow ρ (u N) := by
  obtain ⟨κ, V⟩ := h.val
  refine ⟨fun N N' a b => expSym_34 (h.zModIdentity N N' a b), fun N hN => (h.mul N hN).imp fun k a => ⟨a.1, ?_⟩, _, Val.pow V⟩
  rw [containsSpecialLinearLeTrans, cardInProof_3, cardInProof_3, show k • valuationLePow ρ Ω = valuationLePow ρ (k • Ω) from (blockDiagonal_smul k _).symm]; exact expSym_34 a.2
theorem lowEqPow {N : ℕ} {y y' : ι × ρ → ℂ} {c : ρ → ℂ} (h : ∀ j, submonoidInProof_3 Ω σ Θ carrierInProof u N (isAlgClosedIsLocalRing y j) (isAlgClosedIsLocalRing y' j) (c j)) :
    submonoidInProof_3 (valuationLePow ρ Ω) σ (finrankEqSubmodule ρ Θ) (finrankEqSubmodule ρ carrierInProof) (fun N => valuationLePow ρ (u N)) N y y' (∏ j, c j) := fun x hx => by
  simp only [prodIdentity_185, map_prod, h _ _ (addSubgroupIff_22.1 hx _), Finset.prod_mul_distrib, matrixIdentity_449, mulVecDotProductEq_17]
theorem MatrixValFromBlocksData.colSubmonoidGt (S : MatrixValFromBlocksData Ω σ Θ carrierInProof u κ) : QuotientSetoidCarrier (valuationLePow ρ Ω) σ (finrankEqSubmodule ρ Θ) (finrankEqSubmodule ρ carrierInProof) fun N => valuationLePow ρ (u N) := by
  intro N y p q a b hN hy hp hq h1 h2
  obtain ⟨χ', J', D'⟩ := S.D'
  choose x hx x0 using fun j => S.F.evalIffFilter N (y := isAlgClosedIsLocalRing y j) fun i => hy (i, j)
  have col : ∀ {p a}, submonoidInProof_3 (valuationLePow ρ Ω) σ (finrankEqSubmodule ρ Θ) (finrankEqSubmodule ρ carrierInProof) (fun N => valuationLePow ρ (u N)) (2 * N) y p a → ∀ j, ∃ c,
      submonoidInProof_3 Ω σ Θ carrierInProof u (2 * N) (isAlgClosedIsLocalRing y j) (isAlgClosedIsLocalRing p j) c := fun {p a} h j => by
    refine ⟨a * (∏ l ∈ Finset.univ.erase j, L Ω (matrixInProof_8 (u (2 * (2 * N) ^ 2)) *ᵥ x l) carrierInProof (isAlgClosedIsLocalRing p l)) /
      ∏ l ∈ Finset.univ.erase j, σ (L Ω (x l) Θ (isAlgClosedIsLocalRing y l)), fun z hz => ?_⟩
    have e : ∀ l, isAlgClosedIsLocalRing (fun r : ι × ρ => Function.update x j z r.2 r.1) l = Function.update x j z l := fun _ => rfl
    have := h (fun r => Function.update x j z r.2 r.1) (addSubgroupIff_22.2 fun l => by
      rw [e, Function.update_apply]; split_ifs; exacts [hz, hx l])
    simp only [prodIdentity_185, map_prod, matrixIdentity_449, mulVecDotProductEq_17, e, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self,
      map_mul] at this
    have valuationLtOne_3 : ∀ F : ρ → (ι → ℂ) → ℂ, ∏ l ∈ Finset.univ.erase j, F l (Function.update x j z l) =
        ∏ l ∈ Finset.univ.erase j, F l (x l) := fun F =>
      Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [valuationLtOne_3 fun l w => σ (L Ω w Θ (isAlgClosedIsLocalRing y l)), valuationLtOne_3 fun l w => L Ω (matrixInProof_8 (u (2 * (2 * N) ^ 2)) *ᵥ w) carrierInProof (isAlgClosedIsLocalRing p l)] at this
    rw [div_mul_eq_mul_div, eq_div_iff (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero σ).2 (x0 l)), this]; ring
  choose c1 g1 using col h1
  choose c2 g2 using col h2
  choose w hw e _ using fun j => S.toPIdentity hN (fun i => hy (i, j)) (fun i => hp (i, j)) (fun i => hq (i, j)) (g1 j) (g2 j)
  have hvImpl : (fun r : ι × ρ => w r.2 r.1) ∈ addSubgroupInProof_5 (ι × ρ) := by
    rw [← one_smul ℂ (fun r : ι × ρ => w r.2 r.1)]; exact addSubgroupIff_22.2 fun j => by rw [one_smul]; exact hw j
  obtain rfl : q = p + (2 * N : ℂ) • fun r : ι × ρ => w r.2 r.1 := funext fun r => congrFun (e r.2) r.1
  exact ⟨_, hvImpl, rfl, (h2.const (h1.shift D'.pow hvImpl) ⟨fun r => x r.2 r.1, addSubgroupIff_22.2 hx, by
    rw [prodIdentity_185]; exact Finset.prod_ne_zero_iff.2 fun j _ => x0 j⟩).2⟩
def comapIffValuation_3 {ι ρ R : Type} (X : Matrix ι ρ R) : Matrix (ι × ρ) Unit R := Matrix.of fun p _ => X p.1 p.2
def trdegEqAdd {R : Type} [CommRing R] (X : Matrix ρ ρ R) : Matrix Unit Unit R := Matrix.of fun _ _ => X.trace
theorem SubmoduleValuationConditionCondition.pow (l : SubmoduleValuationConditionCondition Ω σ Θ carrierInProof u κ v v' s s' B C) : SubmoduleValuationConditionCondition (valuationLePow ρ Ω) σ (finrankEqSubmodule ρ Θ) (finrankEqSubmodule ρ carrierInProof) (fun N => valuationLePow ρ (u N))
    (κ ^ Fintype.card ρ) (comapIffValuation_3 v) (comapIffValuation_3 v') (trdegEqAdd s) (trdegEqAdd s') (fun K => comapIffValuation_3 (B K)) fun K => trdegEqAdd (C K) := fun N K a b m hm => by
  have e1 : ∀ (X : Matrix ι ρ ℂ) j, isAlgClosedIsLocalRing (comapIffValuation_3 X *ᵥ m) j = X *ᵥ Pi.single j (m ()) := fun X j => by
    ext i; simp [isAlgClosedIsLocalRing, comapIffValuation_3, mulVec, dotProduct, Pi.single_apply]
  have e2 : ∀ X : Matrix ρ ρ ℂ, m ⬝ᵥ trdegEqAdd X *ᵥ m = ∑ j, Pi.single j (m ()) ⬝ᵥ X *ᵥ Pi.single j (m ()) := fun X => by
    simp [trdegEqAdd, mulVec, dotProduct, Pi.single_apply, trace, Finset.mul_sum, Finset.sum_mul]
  have e3Impl : trdegEqAdd s' - idealMvPolynomial (trdegEqAdd (C K)) = trdegEqAdd (s' - idealMvPolynomial (C K)) := by ext; simp [trdegEqAdd, idealMvPolynomial, trace]
  obtain ⟨n, hn⟩ := hm
  convert lowEqPow (y := comapIffValuation_3 v *ᵥ m) (y' := comapIffValuation_3 (v' - idealMvPolynomial (B K)) *ᵥ m) fun j => (e1 _ j).symm ▸ (e1 _ j).symm ▸
    l N K a b (Pi.single j (m ())) ⟨Pi.single j (n ()), by
      ext i; by_cases h : i = j <;> simp [matrixMatrixEq, h]; exact congrFun hn ()⟩ using 1
  · rfl
  beta_reduce
  rw [e3Impl, e2, e2, subringIdentityIdentity_13, show idealMvPolynomial (comapIffValuation_3 (B K)) = comapIffValuation_3 (idealMvPolynomial (B K)) from rfl]
  simp only [e1, Finset.prod_div_distrib, Finset.prod_mul_distrib, ← map_prod, ← hasSumGtFactorial, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.prod_const, Finset.card_univ]

end SiegelModularVarieties.ThetaGaloisAction
