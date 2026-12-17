import P.IntegralShimuraModels.FrobeniusCongruences.EqvNoncommRing
import P.IntegralShimuraModels.FrobeniusCongruences.ReprConsVal

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius.subringInProof_17
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.IntegralExpansions PureShimura.HeckeFrobenius.Q PureShimura.IntegralExpansions.valuationSubringArithmeticAction
open PureShimura.AdelicGaloisAction.ShimuraDatumOperations (mulIdentity_7 injectiveInProof_5)
open PureShimura.AdelicGaloisAction (isAlgebraicIff expSym_3 isSymmInProof expSym_2 expSym_5 expSymIffCastRingHom ExpSymMatrixCondition)
open PureShimura.matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv idealEqFinrank algebraicIndependentEqZero ContainsSpecialLinearImpl)
variable {D : Dt} {p d n i : ℕ} {v : valuationSubringInProof p} {V : ValuationSubring ℂ} {𝔱 : CoeffConstantZeroCondition D.n}

theorem bMemO (hp : p.Prime) (v : valuationSubringInProof p) {z : ℤ} (k : ℕ) : ∀ x : ℚ, p ^ k * x = z → (x : ℂ) ∈ v.V → ∃ y : ℤ, x = y := by
  induction k with
  | zero => exact fun x h _ => ⟨z, by simpa using h⟩
  | succ k j =>
    intro x h m
    obtain ⟨y, e⟩ := j (p * x) (by rw [← h]; ring) (by push_cast; exact mul_mem (natCast_mem _ p) m)
    by_cases c : (p : ℤ) ∣ y
    · obtain ⟨y, rfl⟩ := c
      exact ⟨y, mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (by exact_mod_cast e)⟩
    have a := valuationEqOne_51 (v := v) hp ((Nat.Prime.coprime_iff_not_dvd hp).2 (mt Int.natCast_dvd.2 c)).symm
    have b : (y.natAbs : ℂ) = p * (y.sign * x) := by
      rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_mul, ← Rat.cast_intCast y, ← e]; push_cast; ring
    rw [b, map_mul] at a
    exact (a.not_lt (mul_lt_one_of_lt_of_le v.lt ((v.V.valuation_le_one_iff _).2 (mul_mem (intCast_mem _ _) m)))).elim
def subringInProof_170 (V : ValuationSubring ℂ) (n : ℕ) : Subring (FlipCondition n ℚ) := (subringInProof_11 V n).comap (Rat.castHom ℂ).mapMatrix
theorem primrecGtEncode (A : FlipCondition n ℤ) : isAlgebraicIff A ∈ subringInProof_170 V n := subringMembership_33 A
theorem psImpl {c : ℚ} {X : FlipCondition n ℚ} (h : (c : ℂ) ∈ V) (k : X ∈ subringInProof_170 V n) : c • X ∈ subringInProof_170 V n := subringIff_9.2 fun a b =>
  (Rat.cast_mul c (X a b)).symm.subst (motive := (· ∈ V)) (mul_mem h (subringIff_9.1 k a b))
theorem adjoinEqZero (hp : p.Prime) (c : d.Coprime p) (k : ℕ) : ((k / d : ℚ) : ℂ) ∈ v.V := (v.V.valuation_le_one_iff _).1 (by
  push_cast; rw [map_div₀, valuationEqOne_51 hp c, div_one]; exact (v.V.valuation_le_one_iff _).2 (natCast_mem _ k))
theorem gam (hp : p.Prime) (v : valuationSubringInProof p) (p3Impl : Nat.Coprime 3 p) {u w : ℕ → FlipCondition n ℤ} {α α' θ θ' β : FlipCondition n ℚ} {A₁ A₂ T₁ T₂ B : FlipCondition n ℤ}
    (l : SrcSubMembershipConstSrcData u w α β) (isUnitComap : ExpSymMatrixCondition u) (padicIntDistinct : ExpSymMatrixCondition w) (submoduleExpSym : expSym 3 (w 3) 1) (u1 : ∀ M : ℕ, M.Coprime p → expSym M (u M) 1)
    (lieLeNorm : ∀ N, 0 < N → ∃ U, expSym N (u N * U) 1) (a₁ : isAlgebraicIff A₁ = ((p ^ i : ℕ) : ℚ) • α) (a₂ : isAlgebraicIff A₂ = ((p ^ i : ℕ) : ℚ) • α') (aaImpl : α * α' = 1)
    (t₁ : isAlgebraicIff T₁ = (d : ℚ) • θ) (t₂ : isAlgebraicIff T₂ = (d : ℚ) • θ') (c : d.Coprime p)
    (b : (d : ℚ) • (θ - isAlgebraicIff (u (p ^ (2 * i + 1)))) = (p ^ (2 * i + 1) : ℚ) • isAlgebraicIff B) (η : Eqv p 3 (α * (θ * α' * θ')) 1) :
    ∃ G, isAlgebraicIff G = β * (θ * α' * θ') ∧ expSym 3 G 1 := by
  obtain ⟨d₀, A₀, B₀, d0, a₀, b₀, l⟩ := l
  obtain ⟨e, d₁, c₁, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd d0.ne' p hp.ne_one
  replace c₁ := ((Nat.Prime.coprime_iff_not_dvd hp).2 c₁).symm
  have matrixMvPolynomial_5 : ∀ {k : ℕ}, k.Coprime p → 0 < k := fun h => Nat.pos_of_ne_zero (by rintro rfl; exact hp.ne_one (by simpa using h))
  have z₁ : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (matrixMvPolynomial_5 c₁).ne'
  have z : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (matrixMvPolynomial_5 c).ne'
  have zp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have k : ∀ N, 0 < N → ∃ W, isAlgebraicIff (w N) * α = β * isAlgebraicIff (u N) + ((N : ℚ) / (p ^ e * d₁)) • isAlgebraicIff W := fun N h => (expSymIffAdd (l N h)).imp fun W t => by
    rw [mulIdentity_7, mulIdentity_7, show isAlgebraicIff A₀ = _ from a₀, show isAlgebraicIff B₀ = _ from b₀, mul_smul_comm, smul_mul_assoc, ← smul_sub] at t
    rw [div_eq_inv_mul, mul_smul, ← t, Nat.cast_mul, Nat.cast_pow, inv_smul_smul₀ (by positivity), add_sub_cancel]
  have bbImpl : β = ((p : ℚ) ^ e * d₁)⁻¹ • isAlgebraicIff B₀ := by rw [show isAlgebraicIff B₀ = _ from b₀, Nat.cast_mul, Nat.cast_pow, inv_smul_smul₀ (by positivity)]
  have h1 : Eqv p 3 (β * (θ * α' * θ')) 1 := by
    have cN := (p3Impl.mul_left c₁).mul_left (c.pow_left 2)
    obtain ⟨W, t⟩ := k _ (matrixMvPolynomial_5 cN)
    obtain ⟨W', t'⟩ := expSymIffAdd (u1 _ cN)
    refine eqvE (eqvInProof ⟨e + i, (B₀ * W' + W) * (T₁ * A₂ * T₂), ?_⟩) (eqvE (eqvInProof_18 (submoduleInProof_389 (w (3 * d₁ * d ^ 2))) η)
      (by rw [mul_one, ← matrixEqOne_5]; exact eqvInProof_9 ((expSymIff_2 padicIntDistinct (matrixMvPolynomial_5 cN) ⟨d₁ * d ^ 2, by ring⟩).1 submoduleExpSym)))
    rw [← mul_assoc _ α, ← sub_mul, t, sub_eq_iff_eq_add.1 t', matrixEqOne_5, show matrixInProof_3.isAlgebraicIff _ = (isAlgebraicIff (B₀ * W') + isAlgebraicIff W) * isAlgebraicIff (T₁ * A₂ * T₂) from
      (mulIdentity_7 _ _).trans (congrArg (· * _) ((Int.castRingHom ℚ).mapMatrix.map_add _ _)), mulIdentity_7, mulIdentity_7, mulIdentity_7, t₁, t₂, a₂, mul_add β,
      mul_one, add_right_comm, add_sub_cancel_right, bbImpl]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, smul_add, smul_smul]
    congr 2 <;> (push_cast; field_simp; ring)
  have h2 : β * (θ * α' * θ') ∈ subringInProof_170 v.V n := by
    have inlInr_2 := pow_pos hp.pos (e + (2 * i + 1))
    obtain ⟨W, t⟩ := k _ inlInr_2
    obtain ⟨U, s⟩ := lieLeNorm _ inlInr_2
    obtain ⟨W₂, s⟩ := expSymIffAdd s
    obtain ⟨W₃, r⟩ := expSymIffAdd (isUnitComap _ _ inlInr_2 (pow_dvd_pow p (Nat.le_add_left (2 * i + 1) e)))
    set U₀ := isAlgebraicIff (u (p ^ (e + (2 * i + 1))))
    set w₀ := w (p ^ (e + (2 * i + 1)))
    replace t : β * U₀ = isAlgebraicIff w₀ * α - (((p ^ (2 * i + 1) : ℕ) : ℚ) / d₁) • isAlgebraicIff W := by
      rw [t, eq_sub_iff_add_eq]; congr 2; push_cast; field_simp; ring
    have q : ((p ^ i : ℕ) : ℚ) • β = (isAlgebraicIff w₀ * isAlgebraicIff A₁ - (((p ^ (3 * i + 1) : ℕ) : ℚ) / d₁) • isAlgebraicIff W) * isAlgebraicIff U -
        (((p ^ (3 * i + 1) : ℕ) : ℚ) / d₁) • (isAlgebraicIff B₀ * isAlgebraicIff W₂) := by
      rw [mulIdentity_7, matrixEqOne_5, sub_eq_iff_comm] at s
      rw [← mul_one β, ← s, mul_sub, ← mul_assoc, t, a₁, show isAlgebraicIff B₀ = _ from b₀]
      simp only [smul_mul_assoc, mul_smul_comm, sub_mul, smul_sub, smul_smul]
      congr 2; congr 1
      all_goals (push_cast; field_simp; ring)
    have y : θ = U₀ + (p ^ (2 * i + 1) : ℚ) • ((((1 : ℕ) : ℚ) / d) • isAlgebraicIff B + isAlgebraicIff W₃) := by
      rw [smul_add, smul_comm, ← b, ← Nat.cast_pow, ← r, smul_smul, Nat.cast_one, one_div_mul_cancel z, one_smul]; abel
    have : β * (θ * α' * θ') = (isAlgebraicIff w₀ - (((p ^ (i + 1) : ℕ) : ℚ) / d₁) • (isAlgebraicIff W * isAlgebraicIff A₂) + (((p : ℕ) : ℚ) / (1 : ℕ)) •
        (((p ^ i : ℕ) : ℚ) • β * ((((1 : ℕ) : ℚ) / d) • isAlgebraicIff B + isAlgebraicIff W₃) * isAlgebraicIff A₂)) * ((((1 : ℕ) : ℚ) / d) • isAlgebraicIff T₂) := by
      generalize (((1 : ℕ) : ℚ) / d) • isAlgebraicIff B + isAlgebraicIff W₃ = X at y
      rw [t₂, smul_smul _ (d : ℚ), Nat.cast_one, one_div_mul_cancel z, one_smul, ← mul_assoc, ← mul_assoc, y, mul_add, t, add_mul, sub_mul,
        mul_assoc _ α, aaImpl, mul_one, a₂]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 3; congr 1
      all_goals (push_cast; field_simp; ring)
    rw [this, q]
    exact mul_mem (add_mem (sub_mem (primrecGtEncode _) (psImpl (adjoinEqZero hp c₁ _) (mul_mem (primrecGtEncode _) (primrecGtEncode _)))) (psImpl (adjoinEqZero hp (Nat.coprime_one_left p) _)
      (mul_mem (mul_mem (sub_mem (mul_mem (sub_mem (mul_mem (primrecGtEncode _) (primrecGtEncode _)) (psImpl (adjoinEqZero hp c₁ _) (primrecGtEncode _))) (primrecGtEncode _)) (psImpl (adjoinEqZero hp c₁ _)
        (mul_mem (primrecGtEncode _) (primrecGtEncode _)))) (add_mem (psImpl (adjoinEqZero hp c _) (primrecGtEncode _)) (primrecGtEncode _))) (primrecGtEncode _)))) (psImpl (adjoinEqZero hp c _) (primrecGtEncode _))
  obtain ⟨j, Z, t⟩ := id h1
  choose G hG using fun a b => bMemO hp v (z := 3 * Z a b) j _ ((congrFun₂ t a b).trans (by simp)) (subringIff_9.1 ((subringInProof_170 v.V n).sub_mem h2 (one_mem _)) a b)
  have : isAlgebraicIff (of G + 1) = β * (θ * α' * θ') := ((Int.castRingHom ℚ).mapMatrix.map_add _ _).trans
    (eq_sub_iff_add_eq.1 (Matrix.ext fun a b => (hG a b).symm.trans (by rw [map_one])))
  exact ⟨_, this, expSym_13 p3Impl (by rwa [this, matrixEqOne_5])⟩
theorem subsemiringDep_9 {G : FlipCondition D.n ℤ} (h : D.Hom D (isAlgebraicIff G)) (c : expSym 3 G 1) : D.subsemiringDep D (isAlgebraicIff G) := ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2
  (Ne.isUnit fun z => by
    have := congrArg det (expSymIffCastRingHom.1 c)
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, map_one, det_one,
      Int.cast_eq_zero.1 ((Int.cast_det G).trans z), map_zero] at this
    exact absurd this (by decide)))).trans (Fintype.card_fin _), rfl, h⟩
theorem subEqZeroMatrix (fn : YUCondition) (hp : p.Prime) {C : D.BaseBaseIsAlgebraicYData} {σ c u δ} (n : C.SrcTgtCoreConditionToRData σ c c u) (h : D.Hom D δ) (f : algebraicIndependentEqZero δ c = c)
    (u1 : ∀ M : ℕ, M.Coprime p → expSym M (u M) 1) : SrcSubMembershipConstSrcData u u δ δ := by
  obtain ⟨β, -, ⟨d, A, B, d0, a, -, l⟩, -⟩ := fn D D C C σ δ c c c u u h n (f.symm ▸ n : C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero δ c) c u)
  obtain rfl : A = B := sub_eq_zero.1 (Matrix.ext fun i j => by
    have c := u1 (p * ((A - B) i j).natAbs + 1) (by simp)
    have := expSym_2 (expSym_5 (isSymmInProof c) expSym_3) (expSym_2 (l _ (Nat.succ_pos _)) (expSym_5 expSym_3 c))
    rw [Matrix.one_mul, Matrix.mul_one] at this
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (this i j) (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hp.pos)))
  exact ⟨d, A, A, d0, a, a, l⟩
theorem subgroupZMod_64 (t1 : CoreConditionSpanInsertCondition) {C : D.BaseBaseIsAlgebraicYData} {σ c u} (b : ContainsSpecialLinearImpl D c 𝔱) (n : C.SrcTgtCoreConditionToRData σ c c u) : ∀ a ∈ 𝔱, AdelicGaloisAction.SubmoduleParSubalgebraMatrixBindData u a a := fun a m => by
  have e : zeroLocusGt (fun i => (((∏ i, (a i).den : ℕ) : ℚ) * a i).num) = ((∏ i, (a i).den : ℕ) : ℚ) • a := funext fun i =>
    Rat.coe_int_num_of_den_eq_one (lamDvdS (by simp) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  refine ⟨_, _, _, Finset.prod_pos fun i _ => (a i).pos, e, e, fun N h i => t1 D C σ c u n _ ?_ N i h⟩
  rw [e]
  refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ isAdicCompleteIdeal _ = 0) ?_ (by simp [valueEqZero])
    (fun _ _ _ _ s t => by rw [addIdentity_2, add_mulVec, s, t, add_zero]) (fun _ _ _ s => by rw [matrixMapSmulEq, smul_mulVec, s, smul_zero]) b.1.2.2
  rintro _ ⟨x, r, rfl⟩
  have : ad D.L ℝ (isAdicCompleteIdeal x) = (ad D.L ℚ x).map (Rat.castHom ℝ) := by ext; simp [ad, isAdicCompleteIdeal, Matrix.sum_apply]
  exact funext fun j => (this ▸ ((Rat.castHom ℝ).map_mulVec _ _ j).symm :
    _ = Rat.castHom ℝ _).trans (by rw [(b.2.1 x).1 r _ (𝔱.smul_mem _ m)]; simp)
theorem xIdentity_73 {θ : FlipCondition D.n ℚ} (h : ∀ a ∈ 𝔱, θ *ᵥ a = a) {x} (m : x ∈ integralBound 𝔱) : idealEqFinrank θ *ᵥ x = x :=
  (Submodule.span_le (p := LinearMap.eqLocus (idealEqFinrank θ).mulVecLin .id)).2 (by
    rintro _ ⟨a, r, rfl⟩
    exact funext fun j => by simpa [comapIdentity, isAdicCompleteIdeal, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (h a r) j)) m
theorem isAlgebraicEqSum {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ (MatrixMvPolynomialCondition n ℂ)) (a : ∀ i j, IsAlgebraic ℚ (e i j)) : ∃ N : ι → Fin n → ℂ,
    (∀ i b, IsAlgebraic ℚ (N i b)) ∧ ∀ (Δ : FlipCondition n ℂ) a b, Δ a b = ∑ i, (Δ *ᵥ e i) a * N i b := by
  let ε := e.indexEquiv (Pi.basisFun ℂ (Fin n))
  let M : FlipCondition n AlgebraicNumbersImpl := of fun b j => ⟨e (ε.symm j) b, mem_algebraicClosure_iff.2 (a _ _)⟩
  have u := (isUnit_iff_isUnit_det ((algebraMap AlgebraicNumbersImpl ℂ).mapMatrix M)).1 (linearIndependent_cols_iff_isUnit.1
    (e.linearIndependent.comp _ ε.symm.injective))
  rw [← RingHom.map_det] at u
  refine ⟨fun i b => M⁻¹ (ε i) b, fun i b => mem_algebraicClosure_iff.1 (M⁻¹ (ε i) b).2, fun Δ a b => ?_⟩
  conv_lhs => rw [← mul_one Δ, ← map_one (algebraMap AlgebraicNumbersImpl ℂ).mapMatrix, ← mul_nonsing_inv M (Ne.isUnit fun z => u.ne_zero
    (by rw [z, map_zero])), map_mul, ← mul_assoc, mul_apply, ← ε.sum_comp]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun j => (Δ *ᵥ e j) a * _) (ε.symm_apply_apply i)
theorem valuationLtOne_49 {A : FlipCondition n ℂ} {x : MatrixMvPolynomialCondition n ℂ} (h : ∀ a b, V.valuation (A a b) < 1) (k : ∀ a, x a ∈ V) (a) : V.valuation ((A *ᵥ x) a) < 1 :=
  V.valuation.map_sum_lt (s := .univ) (f := fun b => A a b * x b) one_ne_zero fun b _ => (map_mul _ _ _).trans_lt
    (mul_lt_one_of_lt_of_le (h a b) ((V.valuation_le_one_iff _).2 (k b)))
theorem valuationLtOne_52 {A P : FlipCondition n ℂ} {l : Fin n → ℂ} {ω : ℂ} (u : P.det ≠ 0) (e : A * P = P * diagonal l)
    (h : ∀ b c, V.valuation (A b c - if b = c then ω else 0) < 1) (j) : V.valuation (l j - ω) < 1 := by
  obtain ⟨b, -, m⟩ := Finset.univ.exists_max_image (fun b => V.valuation (P b j)) ⟨j, Finset.mem_univ _⟩
  have z : P b j ≠ 0 := fun z => u (det_eq_zero_of_column_eq_zero j fun a => by simpa [z] using m a (Finset.mem_univ _))
  have := valuationLtOne_49 (A := of fun b c => A b c - if b = c then ω else 0) (x := fun a => P a j / P b j) h (fun a =>
    (V.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (m a (Finset.mem_univ _)) zero_le)) b
  have e := congrFun₂ e b j
  rw [mul_diagonal, mul_apply] at e
  convert this using 2
  simp [mulVec, dotProduct, sub_mul, ← mul_div_assoc, sub_div, ← Finset.sum_div, e, z]
variable (ρ : SubmoduleMatrixCondition D 𝔱)
theorem isWeightedHomogeneousIffFilter (k) : ad D.L ℂ (Complex.I • comapIdentity D.y₀) *ᵥ ρ.e k = (if k.1 ∈ Set.range ρ.J then 1 - (k.2.1 : ℂ) else 0) • ρ.e k := by
  rw [ρ.subgroupZMod_3, sumIdentity_2, sum_mulVec]
  simp only [ρ.wt, ← Finset.sum_smul]
  split_ifs with h
  · obtain ⟨j, h⟩ := h; simp [← h]
  · rw [Finset.sum_eq_zero fun j _ => if_neg fun z => h ⟨j, z⟩]
theorem analyticAtEqDet (k) : D.ofRealIdentity_2 D.y₀ *ᵥ ρ.e k = (-Complex.I * if k.1 ∈ Set.range ρ.J then 1 - (k.2.1 : ℂ) else 0) • ρ.e k := by
  rw [mul_smul, ← isWeightedHomogeneousIffFilter, matrixMapSmulEq, smul_mulVec, smul_smul]; simp [Dt.ofRealIdentity_2]
theorem algebraMapMemV {k : Fin ρ.r × Fin 3} (h : k.1 ∉ Set.range ρ.J) : intermediateFieldInProof_12 D (ρ.e k) := fun y m => by
  obtain ⟨Ω, c, s⟩ := mulIdentity_625 (e := ρ.e) ρ.wt fun σ => if σ = k.1 then 1 else 0
  have q : Ω * Ω = Ω := aEqB_2 ρ.e fun j => by rw [← mulVec_mulVec, s, mulVec_smul, s]; split_ifs <;> simp
  have isUnitComap : ∀ y ∈ D.X, D.ofRealIdentity_2 y ^ 3 = -D.ofRealIdentity_2 y := fun y m => comapIdentityIdentity (connectedComponentIn_subset _ _ m)
  have z : ∀ y ∈ D.X, (1 + Ω * D.ofRealIdentity_2 y ^ 2) * (Ω * D.ofRealIdentity_2 y) = 0 := fun y m => by
    rw [add_mul, one_mul, mul_assoc, ← mul_assoc _ Ω, ← ((show Commute Ω (D.ofRealIdentity_2 y) from c _).pow_right 2).eq, mul_assoc, ← pow_succ, isUnitComap y m,
      ← mul_assoc, q, mul_neg, add_neg_cancel]
  have subIdentity_4 : ∀ y ∈ D.X, (1 + Ω * D.ofRealIdentity_2 y ^ 2) * (1 + Ω * D.ofRealIdentity_2 y ^ 2) = 1 + Ω * D.ofRealIdentity_2 y ^ 2 := fun y m => by
    rw [mul_add, mul_one, add_eq_left]; nth_rw 2 [pow_two]; rw [← mul_assoc Ω, ← mul_assoc, z y m, zero_mul]
  let f : MatrixMvPolynomialCondition D.n ℝ → ℂ := fun y => (1 + Ω * D.ofRealIdentity_2 y ^ 2).det
  have : det _ = det _ := isPreconnected_connectedComponentIn.constant_of_mapsTo (f := f)
    (Set.toFinite ({0, 1} : Set ℂ)).isDiscrete (Continuous.continuousOn (by unfold f Dt.ofRealIdentity_2 ad comapIdentity; fun_prop)) (fun y m =>
      IsIdempotentElem.iff_eq_zero_or_one.1 ((det_mul _ _).symm.trans (congrArg det (subIdentity_4 y m)))) m
    (mem_connectedComponentIn D.mem)
  have z₀ : Ω * D.ofRealIdentity_2 D.y₀ = 0 := aEqB_2 ρ.e fun j => by
    rw [← mulVec_mulVec, analyticAtEqDet, mulVec_smul, s, zero_mulVec]
    by_cases t : j.1 = k.1
    · rw [t, if_neg h, mul_zero, zero_smul]
    · rw [if_neg t, zero_smul, smul_zero]
  rw [pow_two (D.ofRealIdentity_2 D.y₀), ← mul_assoc, z₀, zero_mul, add_zero, det_one] at this
  have := ((isUnit_iff_isUnit_det _).2 (this ▸ isUnit_one)).mul_right_eq_zero.1 (z y m)
  rw [← one_smul ℂ (ρ.e k), ← if_pos (t := (1 : ℂ)) (e := 0) (rfl : k.1 = k.1), ← s, mulVec_mulVec, Dt.ofRealIdentity_2, ← c]
  exact (congrArg (· *ᵥ _) this).trans (zero_mulVec _)
theorem instNoIndexOfNat {g g' : FlipCondition D.n ℂ} (a : MvPolynomialIsHomogeneousCondition D.L g) (e : g * g' = 1) {σ} {l l' : ℂ} (h : g *ᵥ ρ.e (σ, 0) = l • ρ.e (σ, 0))
    (h' : g *ᵥ ρ.e (σ, 2) = l' • ρ.e (σ, 2)) : l * l' = 1 := by
  have z : ρ.e (σ, 0) ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ ρ.e (σ, 2) ≠ 0 := fun z => ρ.e.ne_zero (σ, 0) ((nondegenerate_of_det_ne_zero
    (detNeZero (R := ℂ) D.mem)).eq_zero_of_ortho fun w => (toLinearMap₂'_apply' _ _ w).symm.trans (LinearMap.congr_fun (ρ.e.ext
      (f₂ := 0) fun ⟨τ, t⟩ => by
      have := vecMulTransposeDotProductMulVecEq (L := D.L) (ρ.e (σ, 1)) (ρ.e (σ, 0)) (ρ.e (τ, t))
      rw [ρ.wt, ρ.wt, smul_dotProduct, mulVec_smul, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero] at this
      rw [toLinearMap₂'_apply']
      refine this.elim (fun q => ?_) id
      obtain rfl | r := eq_or_ne σ τ
      · fin_cases t
        · norm_num at q
        · norm_num at q
        · exact z
      · simp [r] at q) w))
  have := congrArg (fun K => ρ.e (σ, 0) ⬝ᵥ K *ᵥ ρ.e (σ, 2)) (a.isKillingDistinct e)
  simp only [← mulVec_mulVec] at this
  rw [dotProduct_mulVec _ gᵀ, vecMul_transpose, h, h', smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul] at this
  exact (mul_eq_right₀ z).1 this
theorem fin {U g g' : FlipCondition D.n ℂ} {l : Fin ρ.r → ℂ} {ω : ℂ} (ev : ∀ k a, ρ.e k a ∈ V) (c : ∀ a b, V.valuation ((U - g) a b) < 1)
    (a : MvPolynomialIsHomogeneousCondition D.L g) (e : g * g' = 1) (f : ∀ σ, g *ᵥ ρ.e (σ, 1) = ρ.e (σ, 1)) (h : ∀ σ, g *ᵥ ρ.e (σ, 0) = l σ • ρ.e (σ, 0))
    (w : ∀ j, V.valuation (l (ρ.J j) - ω) < 1) (w1Impl : V.valuation ω = 1)
    (o : ∀ x, (∀ a, x a ∈ V) → intermediateFieldInProof_12 D x → ∀ a, V.valuation (((1 - U) *ᵥ x) a) < 1) (k b) :
    V.valuation (((U - (1 + (ω - 1) • D.pm D.y₀ + (ω⁻¹ - 1) • D.natDegreeNeEval_2 D.y₀)) *ᵥ ρ.e k) b) < 1 := by
  have q : ∀ t : ℂ, D.ofRealIdentity_2 D.y₀ *ᵥ ρ.e k = (-Complex.I * t) • ρ.e k → (1 + (ω - 1) • D.pm D.y₀ + (ω⁻¹ - 1) • D.natDegreeNeEval_2 D.y₀) *ᵥ ρ.e k =
      (1 + (ω - 1) * (t ^ 2 + t) / 2 + (ω⁻¹ - 1) * (t ^ 2 - t) / 2) • ρ.e k := fun t s => by
    simp only [Dt.pm, Dt.natDegreeNeEval_2, add_mulVec, sub_mulVec, smul_mulVec, neg_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, s, mulVec_smul]
    match_scalars
    linear_combination (-((ω - 1) * (t ^ 2 + t) + (ω⁻¹ - 1) * (t ^ 2 - t)) / 2) * Complex.I_mul_I
  rw [sub_mulVec, q _ (analyticAtEqDet ρ k)]
  split_ifs with r
  · obtain ⟨l', s⟩ := existsEqOrNeOneSmul (e := ρ.e) ρ.wt a f k
    rw [← sub_add_sub_cancel _ (g *ᵥ ρ.e k), ← sub_mulVec, s, ← sub_smul]
    refine V.valuation.map_add_lt (valuationLtOne_49 c (ev k) b) ((map_mul _ _ _).trans_lt
      (mul_lt_one_of_lt_of_le ?_ ((V.valuation_le_one_iff _).2 (ev k b))))
    obtain ⟨_, t⟩ := k
    obtain ⟨j, rfl⟩ := r
    have y := fun t => smul_left_injective ℂ (ρ.e.ne_zero (ρ.J j, t))
    fin_cases t
    · convert w j using 2
      rw [y _ (s.symm.trans (h _))]; simp; ring
    · rw [y _ (s.symm.trans ((f _).trans (one_smul ℂ _).symm))]; simp
    · have z := (V.valuation.map_eq_of_sub_lt (w1Impl ▸ w j)).trans w1Impl
      have z' := V.valuation.ne_zero_iff.1 (z ▸ one_ne_zero)
      have kInProof_2 := V.valuation.ne_zero_iff.1 (w1Impl ▸ one_ne_zero)
      convert (show V.valuation (-(l (ρ.J j) - ω) / (l (ρ.J j) * ω)) < 1 by
        rw [map_div₀, map_mul, z, w1Impl, Valuation.map_neg, mul_one, div_one]; exact w j) using 2
      rw [eq_inv_of_mul_eq_one_right (instNoIndexOfNat ρ a e (h _) s)]; norm_num; field_simp
  · have := o _ (ev k) (algebraMapMemV ρ r) b
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, Valuation.map_sub_swap] at this
    simpa using this

end PureShimura.HeckeFrobenius.subringInProof_17
