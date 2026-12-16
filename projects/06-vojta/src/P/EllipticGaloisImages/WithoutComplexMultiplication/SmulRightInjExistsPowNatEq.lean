module
public import P.EllipticGaloisImages.LatticeIsogenies.ExistsLift
public import P.EllipticGaloisImages.TorsionQExpansions.OutPrimeHabHprod2
public import P.EllipticGaloisImages.TorsionQExpansions.CardCondition
public import P.EllipticGaloisImages.TorsionQExpansions.UnivFilter
public import P.EllipticGaloisImages.QExpansionPrinciple.ModularForm
public import P.EllipticGaloisImages.TorsionQExpansions.ExistsOfFiniteSubring
public import P.EllipticGaloisImages.TorsionQExpansions.SubringIdentity

@[expose] public section

open Corollaries UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace LargeGaloisImage.C
variable {σ : ℂ ≃+* ℂ} {P Q P' Q' : frameInProof} {X : subringInProof_33} {τ : ℍ}

theorem valueNeZero_17 (P : frameInProof) : P.u ≠ 0 := fun h => periodPairNeZero P.τ (by rw [← P.metricStrictBound, h]; simp)

theorem algebraMapEqLam (P : frameInProof) : modularFormDiscriminant P.τ = P.c₄ ^ 3 := by
  rw [← cardCondition_14.2.2.2.1, periodPair_7, ← P.metricStrictBound, frameInProof.c₄, div_pow, ← pow_mul]

theorem powIdentity_941 (P : frameInProof) : P.c₄ ^ 3 - P.c₆ ^ 2 = 1728 := by
  have := valueNeZero_17 P
  have h := P.metricStrictBound
  rw [periodPair_5] at h
  rw [frameInProof.c₄, frameInProof.c₆]
  field_simp
  linear_combination -1728 * h

theorem finrankIdentityIdentity_4 {a b : ℂ} (r : a ^ 3 - b ^ 2 = 1728) (h : modularFormDiscriminant τ = a ^ 3) :
    ∃ P : frameInProof, P.τ = τ ∧ P.c₄ = a ∧ P.c₆ = b := by
  have D := periodPairNeZero τ
  rw [← cardCondition_14.2.2.2.1, periodPair_7, div_eq_iff D] at h
  have h' : periodPair_8 τ ^ 2 = b ^ 2 * periodPair_5 τ := by
    linear_combination h + periodPair_5 τ * r + 1728 * (show periodPair_5 τ = _ from rfl : periodPair_5 τ =
      (periodPair_6 τ ^ 3 - periodPair_8 τ ^ 2) / 1728)
  suffices ∃ u, periodPair_6 τ = a * u ^ 2 ∧ periodPair_8 τ = b * u ^ 3 by
    obtain ⟨u, e, e'⟩ := this
    have k : u ^ 6 = periodPair_5 τ := by rw [periodPair_5, e, e']; linear_combination -u ^ 6 / 1728 * r
    have := valueNeZero_17 ⟨τ, u, k⟩
    exact ⟨⟨τ, u, k⟩, rfl, (div_eq_iff (pow_ne_zero _ this)).2 e, (div_eq_iff (pow_ne_zero _ this)).2 e'⟩
  by_cases a0 : a = 0
  · have b0Impl : b ≠ 0 := fun b0Impl => by simp [a0, b0Impl] at r
    obtain ⟨u, e⟩ := IsAlgClosed.exists_pow_nat_eq (periodPair_8 τ / b) three_pos
    exact ⟨u, by simpa [a0] using h,           by rw [e]; field_simp⟩
  obtain ⟨u, e⟩ := IsAlgClosed.exists_pow_nat_eq (periodPair_6 τ / a) two_pos
  rw [eq_div_iff a0] at e
  have k : periodPair_8 τ ^ 2 = (b * u ^ 3) ^ 2 := mul_left_cancel₀ (pow_ne_zero 3 a0) (by
    rw [← e] at h; linear_combination a ^ 3 * h' - b ^ 2 * h)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 k with k | k
  · exact ⟨u, by linear_combination -e, k⟩
  · exact ⟨-u, by linear_combination -e, by linear_combination k⟩

theorem existsFrame_9 (h : σ (modularFormDiscriminant P.τ) = modularFormDiscriminant τ) : ∃ P' : frameInProof, P'.τ = τ ∧ σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆ := by
  obtain ⟨P', a, b, c⟩ := finrankIdentityIdentity_4 (a := σ P.c₄) (b := σ P.c₆) (τ := τ)
    (by rw [← map_pow, ← map_pow, ← map_sub, powIdentity_941, map_ofNat]) (by rw [← h, algebraMapEqLam, map_pow])
  exact ⟨P', a, b.symm, c.symm⟩

theorem kIdentity_21 (c : WithoutComplexMultiplicationImpl τ) {β : ℂ} (hValuePos_27 : β ≠ 0) (h₂ : β ^ 4 * (periodPair_3 τ).g₂ = (periodPair_3 τ).g₂)
    (h₃ : β ^ 6 * (periodPair_3 τ).g₃ = (periodPair_3 τ).g₃) : ∃ k : ℤ, β = k := by
  obtain ⟨L, m, a, b, -⟩ := latticeEqWeierstrassP (periodPair_3 τ) hValuePos_27
  obtain ⟨X, h, e⟩ := existsNullCondition_7 (τ := τ) hValuePos_27 fun ω k =>
    (m ω).1 (by rwa [latticeIdentity (a.trans h₂) (b.trans h₃)])
  obtain ⟨k, rfl⟩ := c X h
  exact ⟨k, by simpa [mvPolynomialEqAeval, smul_mulVec] using e ![1, 0]⟩

theorem algebraMapDistinct_2 (c : WithoutComplexMultiplicationImpl P.τ) : P.c₄ ≠ 0 ∧ P.c₆ ≠ 0 := by
  have := valueNeZero_17 P
  constructor <;> intro h
  · have g : (periodPair_3 P.τ).g₂ = 0 := by simpa [frameInProof.c₄, periodPair_6, this] using h
    obtain ⟨s, e⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) two_pos
    have w : ((1 + s) / 2) ^ 6 = 1 := by
      linear_combination (s ^ 4 + 6 * s ^ 3 + 12 * s ^ 2 + 2 * s - 21) / 64 * e
    obtain ⟨k, r⟩ := kIdentity_21 c (β := (1  + s) / 2) (fun z => by simp [z] at w) (by simp [g]) (by simp [w])
    have : ((2 * k - 1) ^ 2 : ℤ) = -3 := by
      have : ((2 * k - 1) ^ 2 : ℂ) = -3 := by rw [← r]; linear_combination e
      exact_mod_cast this
    nlinarith [sq_nonneg (2 * k - 1)]
  · have g : (periodPair_3 P.τ).g₃ = 0 := by simpa [frameInProof.c₆, periodPair_8, this] using h
    obtain ⟨k, r⟩ := kIdentity_21 c Complex.I_ne_zero (by simp) (by simp [g])
    simpa using congrArg Complex.im r

theorem pEqQ_9 (n₄ : P.c₄ ≠ 0) (hValueNeZero_33 : P.c₆ ≠ 0) (t : P.τ = Q.τ) (h₄ : P.c₄ = Q.c₄) (h₆ : P.c₆ = Q.c₆) : P = Q := by
  have a := valueNeZero_17 P
  have b := valueNeZero_17 Q
  obtain ⟨τ, u, d⟩ := P
  obtain ⟨τ', u', d'⟩ := Q
  subst t
  simp only [frameInProof.c₄, frameInProof.c₆, ne_eq, div_eq_zero_iff, not_or] at *
  obtain ⟨n₄, -⟩ := n₄
  obtain ⟨hValueNeZero_33, -⟩ := hValueNeZero_33
  field_simp at h₄ h₆
  obtain rfl : u = u' := mul_left_cancel₀ (pow_ne_zero 2 a) (by linear_combination u' * h₄ - h₆)
  rfl

theorem iccBound {R : Type} [CommRing R] {A B : Matrix (Fin 2) (Fin 2) R}
    (h : ∀ a, A *ᵥ a = B *ᵥ a ∨ A *ᵥ a = -(B *ᵥ a)) : A = B ∨ A = -B := by
  by_contra c
  simp only [not_or, Matrix.ext_iff_mulVec, not_forall, neg_mulVec] at c
  obtain ⟨⟨a, ha⟩, b, hb⟩ := c
  rcases h (a + b) with k | k <;> rw [mulVec_add, mulVec_add] at k
  · exact ha (by rwa [(h b).resolve_right hb, add_left_inj] at k)
  · exact hb (by rwa [(h a).resolve_left ha, neg_add, add_right_inj] at k)

theorem valueNeZero_134 {R : Type} [CommRing R] {M : Matrix (Fin 2) (Fin 2) R} (h : IsUnit M.det) {a : Fin 2 → R}
    (a0 : a ≠ 0) : M *ᵥ a ≠ 0 := fun z =>
  a0 (by rw [← one_mulVec a, ← nonsing_inv_mul M h, ← mulVec_mulVec, z, mulVec_zero])

theorem latticeIffPeriodPair (h₄ : σ P.c₄ = P'.c₄) (h₆ : σ P.c₆ = P'.c₆) : ∃ (c : ℂ) (M : PeriodPair), c ≠ 0 ∧
    (∀ z, z ∈ M.lattice ↔ c * z ∈ (periodPair_3 P'.τ).lattice) ∧ M.g₂ = σ (periodPair_3 P.τ).g₂ ∧
    M.g₃ = σ (periodPair_3 P.τ).g₃ ∧ ∀ x w, M.weierstrassP w = σ x ↔
      σ (x / P.u) = (periodPair_3 P'.τ).weierstrassP (c * w) / P'.u := by
  have a := (map_ne_zero σ).2 (valueNeZero_17 P)
  have b := valueNeZero_17 P'
  obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (σ P.u / P'.u) two_pos
  have c0 : c ≠ 0 := fun z => div_ne_zero a b (by rw [← e, z]; simp)
  obtain ⟨M, m, g₂, g₃, w⟩ := latticeEqWeierstrassP (periodPair_3 P'.τ) c0
  simp only [frameInProof.c₄, frameInProof.c₆, periodPair_6, periodPair_8, map_div₀, map_mul, map_pow, map_ofNat] at h₄ h₆
  refine ⟨c, M, c0, m, ?_, ?_, fun x z => ?_⟩
  · rw [g₂, pow_mul c 2 2, e]; field_simp at h₄ ⊢; linear_combination -h₄
  · rw [g₃, pow_mul c 2 3, e]; field_simp at h₆ ⊢; linear_combination -h₆
  · rw [(w z).1, e, map_div₀, div_eq_iff a, eq_comm]; ring_nf

theorem topEqAlg (h : NullCondition X P.τ Q.τ) (p₄ : σ P.c₄ = P'.c₄) (p₆ : σ P.c₆ = P'.c₆) (hEqInProof_50 : σ Q.c₄ = Q'.c₄)
    (hEqInProof_74 : σ Q.c₆ = Q'.c₆) : ∃ X', NullCondition X' P'.τ Q'.τ ∧ ∀ N M M', 1 < N → ValuationSubmonoidCondition σ P P' N M → ValuationSubmonoidCondition σ Q Q' N M' →
      polynomialIdentity N X' * M = M' * polynomialIdentity N X ∨ polynomialIdentity N X' * M = -(M' * polynomialIdentity N X) := by
  obtain ⟨c, M₁, c0, m₁, a₂, a₃, w₁⟩ := latticeIffPeriodPair p₄ p₆
  obtain ⟨d, M₂, d0, m₂, b₂, b₃, w₂⟩ := latticeIffPeriodPair hEqInProof_50 hEqInProof_74
  obtain ⟨β, hValuePos_27, hβ⟩ := existsWIdentityDetFinTwo h
  obtain ⟨k₁, k₂⟩ := weierstrassPIdentity (σ : ℂ →+* ℂ) a₂ a₃ b₂ b₃ hValuePos_27 hβ.zModIff
  simp only [RingHom.coe_coe] at k₁ k₂
  have e : ∀ z, d * (σ β * (z / c)) = d * σ β / c * z := fun z => by ring
  have e' : ∀ z, c * (z / c) = z := fun z => by field_simp
  obtain ⟨X', h', hβ'⟩ := existsNullCondition_7 (τ := P'.τ) (τ' := Q'.τ) (β := d * σ β / c) (by simp [c0, d0, hValuePos_27])
    fun ω k => by rw [← e, ← m₂]; exact k₁ _ (by rwa [m₁, e'])
  refine ⟨X', h', fun N M M' submoduleMatrix r r' => iccBound fun a => ?_⟩
  have : Fact (1 < N) := ⟨submoduleMatrix⟩
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have k := k₂ (elimCexp N a P.τ) (submoduleMembership_30.not.2 a0) (elimCexp N (M *ᵥ a) P'.τ / c)
    (by rw [m₁, e']; exact submoduleMembership_30.not.2 (valueNeZero_134 r.2.2.1 a0)) (by rw [w₁, e']; exact r.2.2.2 a a0)
  rw [m₂, w₂, e, (hβ.evalEqSuccAbove a).1, (hβ.evalEqSuccAbove a).2, (hβ'.evalEqSuccAbove _).1, (hβ'.evalEqSuccAbove _).2] at k
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  by_cases z : polynomialIdentity N X *ᵥ a = 0
  · rw [k.1.1 z, z]; simp
  by_contra n
  rw [not_or] at n
  exact GenElimCondition.negNegNe N _ _ (k.1.not.1 z) (valueNeZero_134 r'.2.2.1 z) n.1 n.2 Q'.τ
    ((div_left_inj' (valueNeZero_17 Q')).1 ((k.2 z).symm.trans (r'.2.2.2 _ z)))

theorem polynomialIdentityEqOne_4 (N : ℕ) (g : SL(2, ℤ)) : (polynomialIdentity N g.1).det = 1 :=
  ((Int.castRingHom (ZMod N)).map_det g.1).symm.trans (by rw [g.2, map_one])

theorem polynomialIdentityIdentity (N : ℕ) (X Y : subringInProof_33) : polynomialIdentity N (X * Y) = polynomialIdentity N X * polynomialIdentity N Y := Matrix.map_mul (f := Int.castRingHom _)

theorem periodPairEqMul (P : frameInProof) (N : ℕ) (a : Fin 2 → ZMod N) : periodPair_2 0 N a P.τ = P.c₄ * P.c₆ * P.x N a := by
  have := valueNeZero_17 P
  simp only [periodPair_2, frameInProof.c₄, frameInProof.c₆, frameInProof.x, ← P.metricStrictBound]
  field_simp

theorem monicEqAlgebraMap (N : ℕ) [NeZero N] : IsPrimitiveRoot (zModStdAddChar N) N := by
  have h := ZMod.stdAddChar_coe (N := N) 1
  simp only [Int.cast_one, mul_one] at h
  rw [zModStdAddChar, h]
  exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)

theorem rel (n₄ : P.c₄ ≠ 0) (hValueNeZero_33 : P.c₆ ≠ 0) (h₄ : σ P.c₄ = P'.c₄) (h₆ : σ P.c₆ = P'.c₆) (N : ℕ) [NeZero N]
    (submoduleMatrix : 1 < N) : ∃ M, ValuationSubmonoidCondition σ P P' N M ∧ σ (zModStdAddChar N) = zModStdAddChar N ^ M.det.val := by
  have : Fact (1 < N) := ⟨submoduleMatrix⟩
  obtain ⟨i, iN, co, condInr⟩ := ((monicEqAlgebraMap N).isPrimitiveRoot_iff).1 ((monicEqAlgebraMap N).map_of_injective σ.injective)
  obtain ⟨s, mvPolynomialSubring⟩ := (ZMod.isUnit_iff_coprime i N).2 co
  have hs : σ (zModStdAddChar N) = zModStdAddChar N ^ (s : ZMod N).val := by rw [mvPolynomialSubring, ZMod.val_cast_of_lt iN, condInr]
  let ι := {a : Fin 2 → ZMod N // a ≠ 0}
  let : MulAction SL(2, ℤ) ι :=
    { smul g a := ⟨polynomialIdentity N g.1 *ᵥ a.1, valueNeZero_134 (by simp [polynomialIdentityEqOne_4]) a.2⟩
      one_smul a := Subtype.ext (show polynomialIdentity N (1 : SL(2, ℤ)).1 *ᵥ a.1 = a.1 by simp)
      mul_smul g h a := Subtype.ext (show polynomialIdentity N (g.1 * h.1) *ᵥ a.1 = polynomialIdentity N g.1 *ᵥ polynomialIdentity N h.1 *ᵥ a.1 by
        rw [polynomialIdentityIdentity, mulVec_mulVec]) }
  let D : (ZMod N)ˣ → ι → ι := fun t a => ⟨!![t.1, 0; 0, 1] *ᵥ a.1, valueNeZero_134 (by simp) a.2⟩
  have DDImpl : ∀ t a, D t⁻¹ (D t a) = a := fun t a => Subtype.ext (by
    simp only [D, mulVec_mulVec, mul_fin_two]; simp [← one_fin_two])
  let l : ι ≃ ι := ⟨D s, D s⁻¹, DDImpl s, fun a => DDImpl s⁻¹ a⟩
  choose β m ex using fun a : ι => GenElimCondition.outPrime_2 0 N a.1 a.2
  let f : (⊤ : Subfield ℂ) →+* ℂ := (σ : ℂ →+* ℂ).comp (Subfield.subtype _)
  obtain ⟨σ', e'⟩ := GenElimCondition.subringIdentity_6 (p := N) ⊤ (fun _ _ => trivial) f
  obtain ⟨g, hg⟩ := GenElimCondition.existsOfFiniteSubring (univFilter_11 modularFormInProof_3)
    cardCondition_14.2.2.2.2.1
    (fun (a : ι) τ => corollariesInProof_2 0 N * periodPair_2 0 N a.1 τ) (fun a k => ⟨β a k, m a k⟩) N ex
    (fun g a τ => congrArg _ (GenElimCondition.powNeZeroFinCases 0 N g a.1 τ)) σ' l
    (fun a k => Subtype.ext ((e' _ _).symm.trans (GenElimCondition.outPrime_4 0 N a.1 s σ _ _ a.2 s.isUnit hs (ex a)
      (by convert ex (l a); ext j; fin_cases j <;> simp [l, D, dotProduct]) k)))
    ⊤ (fun _ _ => trivial) f e' P.τ P'.τ (fun _ => trivial) trivial
    (show modularFormDiscriminant P'.τ = σ (modularFormDiscriminant P.τ) by rw [algebraMapEqLam, algebraMapEqLam, map_pow, h₄])
  have d : (!![s.1, 0; 0, 1] * polynomialIdentity N (g⁻¹).1).det = s := by rw [det_mul, polynomialIdentityEqOne_4]; simp
  refine ⟨!![s.1, 0; 0, 1] * polynomialIdentity N (g⁻¹).1, ⟨h₄, h₆, by rw [d]; exact s.isUnit, fun a a0 => ?_⟩, by rwa [d]⟩
  have k := hg (g⁻¹ • (⟨a, a0⟩ : ι))
  simp only [smul_inv_smul] at k
  change σ (_ * periodPair_2 0 N a P.τ) = _ * periodPair_2 0 N (_ *ᵥ polynomialIdentity N (g⁻¹).1 *ᵥ a) P'.τ at k
  rw [periodPairEqMul, periodPairEqMul, mulVec_mulVec, ← h₄, ← h₆] at k
  simpa [corollariesInProof_2, n₄, hValueNeZero_33, NeZero.ne N, map_ofNat] using k

theorem natAbsIdentity_21 {a b : ℤ} (h : ∀ N : ℕ, 1 < N → (a : ZMod N) = b) : a = b := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h ((b - a).natAbs + 2) (by omega))
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by omega)
  omega

theorem conj : ClosedConditionDimCondition_2 := fun σ P => ⟨by
  obtain ⟨τ, h⟩ := cardCondition_14.1.1 (σ (modularFormDiscriminant P.τ))
  obtain ⟨P', -, k⟩ := existsFrame_9 h.symm
  exact ⟨P', k⟩, fun P' c h₄ h₆ => ⟨fun X h => by
  have i₄ : σ.symm P'.c₄ = P.c₄ := by simp [← h₄]
  have i₆ : σ.symm P'.c₆ = P.c₆ := by simp [← h₆]
  obtain ⟨X', h', k⟩ := topEqAlg h i₄ i₆ i₄ i₆
  obtain ⟨n, rfl⟩ := c X' h'
  have s : ∀ N : ℕ, 1 < N → ∃ t : ZMod N, polynomialIdentity N X = t • 1 := fun N submoduleMatrix => by
    have : NeZero N := ⟨by omega⟩
    obtain ⟨M, r, -⟩ := rel (by simp [← h₄, (algebraMapDistinct_2 c).1]) (by simp [← h₆, (algebraMapDistinct_2 c).2]) i₄ i₆ N submoduleMatrix
    have u := (isUnit_iff_isUnit_det M).2 r.2.2.1
    have e : polynomialIdentity N (n • 1) = (n : ZMod N) • 1 := by
      ext i j; simp only [map_apply, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
    rcases k N M M submoduleMatrix r r with k | k <;> rw [e] at k
    · exact ⟨n, u.mul_left_cancel (by simpa using k.symm)⟩
    · exact ⟨-n, u.mul_left_cancel (by simpa using (neg_eq_iff_eq_neg.2 k).symm)⟩
  refine ⟨X 0 0, Matrix.ext fun i j => natAbsIdentity_21 fun N submoduleMatrix => ?_⟩
  obtain ⟨t, e⟩ := s N submoduleMatrix
  have e := fun i j => congrFun (congrFun e i) j
  simp only [map_apply] at e
  fin_cases i <;> fin_cases j <;> simp [e], rel (algebraMapDistinct_2 c).1 (algebraMapDistinct_2 c).2 h₄ h₆⟩⟩

theorem nullCondition_3 {Y : subringInProof_33} {τ₁ τ₂ τ₃ : ℍ} (hX : NullCondition X τ₂ τ₃) (hY : NullCondition Y τ₁ τ₂) : NullCondition (X * Y) τ₁ τ₃ := by
  refine ⟨by rw [det_mul]; exact mul_pos hX.1 hY.1, ?_⟩
  simp only [mul_apply, Fin.sum_univ_two]
  push_cast
  linear_combination ((X 0 0 : ℂ) - X 1 0 * τ₃) * hY.2 + ((Y 1 0 : ℂ) * τ₁ + Y 1 1) * hX.2

theorem withoutComplexMultiplication_4 {τ' : ℍ} (c : WithoutComplexMultiplicationImpl τ) (h : NullCondition X τ τ') : WithoutComplexMultiplicationImpl τ' := fun Y y => by
  have a : NullCondition X.adjugate τ' τ :=
    ⟨by simpa [det_adjugate] using h.1, by simp [adjugate_fin_two]; linear_combination -h.2⟩
  obtain ⟨k, e⟩ := c _ (nullCondition_3 a (nullCondition_3 y h))
  have e2 : X.det • X.det • Y = X.det • k • (1 : subringInProof_33) := by
    have := congrArg (X * · * X.adjugate) e
    simpa only [← Matrix.mul_assoc, mul_adjugate, Matrix.mul_assoc _ X, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_comm k] using this
  rw [smul_right_inj h.1.ne'] at e2
  have e3Impl := fun i j => congrFun (congrFun e2 i) j
  refine ⟨Y 0 0, (smul_right_inj h.1.ne').1 ?_⟩
  rw [e2, smul_smul]
  simpa using congrArg (· • (1 : subringInProof_33)) (e3Impl 0 0).symm

theorem fromBlocksMvPolynomial : FrameSubringCondition := fun σ P Q P' Q' X c h fromBlocksInProof_2 mvPolynomialInProof_87 => by
  obtain ⟨P₁, evalIff_6, p₄, p₆⟩ := existsFrame_9 fromBlocksInProof_2
  obtain ⟨Q₁, spanInsert_2, hEqInProof_50, hEqInProof_74⟩ := existsFrame_9 mvPolynomialInProof_87
  obtain ⟨X', h', k⟩ := topEqAlg h p₄ p₆ hEqInProof_50 hEqInProof_74
  have instProperSpaceMatrix := algebraMapDistinct_2 c
  have hMulLeQ := algebraMapDistinct_2 (withoutComplexMultiplication_4 c h)
  have s : ∀ N : ℕ, 1 < N → ∃ M M' : matrixZMod_2 N, IsUnit M'.det ∧ M.det = M'.det ∧
      (polynomialIdentity N X' * M = M' * polynomialIdentity N X ∨ polynomialIdentity N X' * M = -(M' * polynomialIdentity N X)) := fun N submoduleMatrix => by
    have : NeZero N := ⟨by omega⟩
    obtain ⟨M, r, d⟩ := rel instProperSpaceMatrix.1 instProperSpaceMatrix.2 p₄ p₆ N submoduleMatrix
    obtain ⟨M', r', d'⟩ := rel hMulLeQ.1 hMulLeQ.2 hEqInProof_50 hEqInProof_74 N submoduleMatrix
    exact ⟨M, M', r'.2.2.1, ZMod.val_injective N ((monicEqAlgebraMap N).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (d.symm.trans d')), k N M M' submoduleMatrix r r'⟩
  refine ⟨X', evalIff_6 ▸ spanInsert_2 ▸ h', natAbsIdentity_21 fun N submoduleMatrix => ?_, fun pr n Y e => ?_, fun N M M' submoduleMatrix r r' => ?_⟩
  · obtain ⟨M, M', u, d, e⟩ := s N submoduleMatrix
    have fractionRingAlgebraMap : ∀ Z : subringInProof_33, (polynomialIdentity N Z).det = Z.det := fun Z => ((Int.castRingHom (ZMod N)).map_det Z).symm
    refine u.mul_left_cancel ?_
    rcases e with e | e <;> simpa [det_neg, fractionRingAlgebraMap, d, mul_comm] using congrArg det e
  · by_contra nu
    have n0 : n ≠ 0 := by rintro rfl; simpa [e] using h'.1
    obtain ⟨M, M', u, -, r⟩ := s n.natAbs (by rw [Int.isUnit_iff] at nu; omega)
    have z : polynomialIdentity n.natAbs X' = 0 := by
      ext i j; simp [e, -zsmul_eq_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd n n.natAbs).2 (by simp)]
    have z' : polynomialIdentity n.natAbs X = 0 := ((isUnit_iff_isUnit_det M').2 u).mul_left_cancel (by
      rcases r with r | r <;> simpa [z] using r.symm)
    choose Z hZImpl using fun i j => Int.natAbs_dvd.1
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (X i j) n.natAbs).1 (congrFun (congrFun z' i) j))
    exact nu (pr n (of Z) (Matrix.ext hZImpl))
  · obtain rfl := pEqQ_9 (by simp [← p₄, instProperSpaceMatrix.1]) (by simp [← p₆, instProperSpaceMatrix.2]) evalIff_6 (p₄.symm.trans r.1) (p₆.symm.trans r.2.1)
    obtain rfl := pEqQ_9 (by simp [← hEqInProof_50, hMulLeQ.1]) (by simp [← hEqInProof_74, hMulLeQ.2]) spanInsert_2 (hEqInProof_50.symm.trans r'.1) (hEqInProof_74.symm.trans r'.2.1)
    exact k N M M' submoduleMatrix r r'

end LargeGaloisImage.C
