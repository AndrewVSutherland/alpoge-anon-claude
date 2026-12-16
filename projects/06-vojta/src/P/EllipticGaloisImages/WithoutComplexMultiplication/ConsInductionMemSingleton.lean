module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.LogBound
public import P.EllipticGaloisImages.TorsionQExpansions.StatementEqProofType

@[expose] public section

open Corollaries AbcStatement UpperHalfPlane Matrix Real NumberField Module
open scoped Classical

namespace LargeGaloisImage.J
open H

theorem sqrtBoundOneLePow {B A p k d h ϖ l : ℝ} {E D : ℕ} (hB : 10 ^ 80 ≤ B) (A0Impl : 0 ≤ A) (AB : A ≤ B) (EB : E ≤ B)
    (hp : B ^ (10 ^ 10 * (E + 4)) ≤ p) (k1Impl : p ^ (1 / 4 : ℝ) ≤ k) (k2Impl : k ^ 2 ≤ p) (hd : B ^ 3 * d ≤ k) (D0Impl : 0 < D)
    (Dd : D ≤ 360 * d) (h0 : 0 ≤ h) (valuedInProof : 0 ≤ ϖ) (hϖ : p * ϖ ≤ 120 * d * h)
    (h1 : D ≤ p → l ≤ 10 ^ 50 * (D / k + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) * (h + log p ^ 3 + ϖ) +
      10 * log p ^ 2 * (1 + ϖ)) (h2 : h ≤ 12 / 11 * (log p + 7 / 8 * h + ϖ) + A * (l + (1 + log D) ^ E) + 10 ^ 4)
    (h3 : k ^ 2 ≤ 10 ^ 50 * (D + k * √D) * (h + log p ^ 3 + ϖ) + 100 * l) : False := by
  obtain ⟨L1, t1, t2⟩ := sqrtBound hB (by omega) (by push_cast; linarith) hp
  have B1Impl : 1 ≤ B := by linarith
  have p1 := (one_le_pow₀ B1Impl).trans hp
  have mvPolynomialInProof := (one_le_rpow p1 (by norm_num)).trans k1Impl
  have D1 : (1 : ℝ) ≤ D := Nat.one_le_cast.2 D0Impl
  have d0 : 0 < d := by linarith
  have IsNoetherianRingIsAlgebraicCondition : 1 ≤ (1 + log p) ^ (E + 4) := one_le_pow₀ (by linarith)
  have e : p ^ (1 / 80 : ℝ) = (p ^ (1 / 160 : ℝ)) ^ 2 := by rw [← rpow_mul_natCast (by linarith)]; norm_num
  have t3Impl := (rpow_le_rpow_of_exponent_le p1 (by norm_num : (1 / 80 : ℝ) ≤ 1 / 4)).trans k1Impl
  rw [e] at t3Impl h1
  generalize p ^ (1 / 160 : ℝ) = T at *
  have B2Impl : B ≤ B ^ 2 := le_self_pow₀ B1Impl two_ne_zero
  have a1 : B ^ 2 * D ≤ k := le_trans (by
    rw [pow_succ B 2, mul_assoc]; gcongr; exact Dd.trans (by gcongr; linarith)) hd
  have a2 : D ≤ k := (le_mul_of_one_le_left (by linarith) (by linarith)).trans a1
  have a3 : D ≤ p := a2.trans ((le_self_pow₀ mvPolynomialInProof two_ne_zero).trans k2Impl)
  have a4Impl : B ^ 2 ≤ T := le_trans (by rw [sq]; gcongr; exact le_mul_of_one_le_right (by linarith) IsNoetherianRingIsAlgebraicCondition) t1
  have T1 : 1 ≤ T := by linarith
  have s := sq_sqrt (zero_le_one.trans mvPolynomialInProof)
  refine instConjActToConjAct (r := √k) (D := D) hB A0Impl AB L1 ((pow_le_pow_left₀ (by linarith) (by linarith) 3).trans
    (pow_le_pow_right₀ (by linarith) (by omega))) ((pow_le_pow_left₀ (by positivity)
      (add_le_add_right (log_le_log (by linarith) a3) 1) E).trans (pow_le_pow_right₀ (by linarith) (by omega)))
    (t1.trans (le_sqrt_of_sq_le t3Impl)) h0 valuedInProof (by positivity) ?_ ?_ (s.symm ▸ a2) (h1 a3) h2
    (by rwa [show 4 = 2 * 2 from rfl, pow_mul, s])
  · have b1Impl : D / k ≤ 1 / B ^ 2 := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have b2Impl : exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / T ^ 2 ≤ 1 / B ^ 2 := by
      rw [div_le_div_iff₀ (by positivity)   (by linarith), one_mul, sq T]; gcongr
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add b1Impl b2Impl) (by norm_num))
      (by linarith)).trans ?_
    rw [show B * (10 ^ 50 * (1 / B ^ 2      + 1 / B ^ 2)) = 2 * 10 ^ 50 / B by field_simp; norm_num,
      div_le_iff₀ (by linarith)]
    linarith
  · have b1Impl : B * (1 + log p) ^ (E + 4) ≤ k := (le_mul_of_one_le_left (by positivity) B1Impl).trans
      (t1.trans ((le_self_pow₀ T1 two_ne_zero).trans t3Impl))
    have b2Impl : 10 ^ 80 * d ≤ k := le_trans (by gcongr; exact hB.trans (le_self_pow₀ B1Impl three_ne_zero)) hd
    have b3Impl := mul_le_mul_of_nonneg_right b2Impl h0
    have b4Impl := mul_le_mul_of_nonneg_right k2Impl valuedInProof
    refine (mul_le_mul_of_nonneg_right b1Impl valuedInProof).trans (le_of_mul_le_mul_left ?_ (one_pos.trans_le mvPolynomialInProof))
    linarith [mul_nonneg d0.le h0]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {τ : ℍ} {φ : matrixZMod_2 p}

theorem existsFix (hE : Ext) (S : AddBoundPderivGtSubmoduleAndData ι τ φ) : ∃ j, ι j = modularFormDiscriminant τ := (hE K ι).2 _ fun σ h => by
  obtain ⟨P, P', M, c, rfl, a, r, -⟩ := S.fix σ h
  rw [powIdentityMapPowEq r, a]

theorem sMemEval (hW : NumberFieldHeightOneSpectrum_7) (hE : Ext) (hS : SubmoduleLiftCondition) (hC : ClosedConditionDimCondition_2) (hA : PrimeNumberFieldCondition_2) (hI : mvPolynomialMatrix) {A E d : ℕ}
    (H : GaloisImages.ExplicitBoundsImpl A E) (hPBound_10 : 37 ≤ p) (hp : (A + E + 10 ^ 80 : ℝ) ^ (10 ^ 10 * (E + 4)) ≤ p)
    (hd : (A + E + 10 ^ 80) ^ 3 * d ≤ mulIdentity_5 φ) (hK : finrank ℚ K ≤ 60 * d) (S : AddBoundPderivGtSubmoduleAndData ι τ φ) (ce : CardFilterCondition p τ) {j : K}
    (hj : ι j = modularFormDiscriminant τ) (hϖ : p * mNePolynomial p j ≤ finrank ℚ K * (ht j + ht j)) : False := by
  obtain ⟨P, rfl⟩ := finrankIdentityIdentity_4 τ
  obtain ⟨K₁, _, _, ι₁, f₁, a, ha, e₁, d₁⟩ := finrankIdentity_57 ι (a := j) three_ne_zero ((algebraMapEqLam P).symm.trans hj.symm)
  obtain ⟨K₂, _, _, ι₂, f₂, b, hb, e₂, d₂⟩ := finrankIdentity_57 ι₁ (a := f₁ j - 1728) two_ne_zero
    ((subEqPow_2 P).symm.trans (by rw [map_sub, e₁, hj, map_ofNat]))
  obtain ⟨L, hL⟩ := isLocalRingIdentity ι₂ hE (fun σ => ArithmeticAbelianHeightsCondition_2 σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) (fun σ ρ u v => by
    obtain ⟨M, r, -⟩ := ((hC σ P).2 P S.cm u.2.1 u.2.2).2 p Fact.out
    obtain ⟨M', r', -⟩ := ((hC ρ P).2 P S.cm v.2.1 v.2.2).2 p Fact.out
    obtain ⟨c, k⟩ := matrixInProof_425 hS S.cm u.1 r
    obtain ⟨c', k'⟩ := matrixInProof_425 hS S.cm v.1 r'
    have t := detMulMulVecMulVec_2 r r'
    exact ⟨⟨P, P, _, c * c', rfl, rfl, t, by rw [Matrix.mul_assoc, k, Matrix.mul_smul, ← Matrix.mul_assoc, k',
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc]⟩, t.1, t.2.1⟩)
    fun σ h => ⟨S.fix σ fun x => by rw [← e₁, ← e₂, h], by rw [← ha, ← e₂, h], by rw [← hb, h]⟩
  have S' : AddBoundPderivGtSubmoduleAndData (ι₂.comp L.subtype) P.τ φ := ⟨S.cm, S.ne, S.tr, fun σ h => ((hL σ).1 h).1⟩
  obtain ⟨i, hi⟩ := existsFix hE S'
  obtain ⟨u, hu⟩ := (hE L (ι₂.comp L.subtype)).2 P.c₄ fun σ h => ((hL σ).1 h).2.1
  obtain ⟨v, hvImpl⟩ := (hE L (ι₂.comp L.subtype)).2 P.c₆ fun σ h => ((hL σ).1 h).2.2
  have inj := (ι₂.comp L.subtype).injective
  have valuationEqOne_8 : i = u ^ 3 := inj (by rw [map_pow, hi, hu, algebraMapEqLam])
  have lieLeNorm : i - 1728 = v ^ 2 := inj (by rw [map_pow, map_sub, hi, hvImpl, ← subEqPow_2, map_ofNat])
  have e : L.subtype i = f₂.comp f₁ j := ι₂.injective (hi.trans (by rw [RingHom.comp_apply, e₂, e₁, hj]))
  rw [← (hW K₂).2.2.1 K (f₂.comp f₁), ← toAlgebraFinrankEq (f₂.comp f₁), ← e, (hW K₂).2.2.1, toAlgebraFinrankEq] at hϖ
  have matrixIdentityToLieHom := LinearMap.finrank_le_finrank_of_injective (f := L.subtype.toRatAlgHom.toLinearMap) L.subtype.injective
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (by omega)
  have h0 := valueNonneg_2 i
  refine sqrtBoundOneLePow (d := d) (k := mulIdentity_5 φ) (le_add_of_nonneg_left (by positivity)) A.cast_nonneg
    (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity))
    (by rw [add_right_comm]; exact le_add_of_nonneg_left (by positivity)) hp
    (rpow_le_rpow_of_exponent_le p1 (by split_ifs <;> norm_num)) ?_ hd finrank_pos (by norm_cast; omega) h0
    (sqrtBound_6 hW p 1 i).1 (hϖ.trans ?_) (fun h => hA p L _ P φ i hPBound_10 hi S' ce (Nat.cast_le.1 h) hL)
    (logBound_358 hW H (by omega) valuationEqOne_8 lieLeNorm (valuationEqOne_8 ▸ pow_ne_zero _ fun z => (algebraMapDistinct_2 S.cm).1 (by rw [← hu, z, map_zero]))
      (sub_ne_zero.1 (lieLeNorm ▸ pow_ne_zero _ fun z => (algebraMapDistinct_2 S.cm).2 (by rw [← hvImpl, z, map_zero]))))
    (hI p L _ _ φ i hPBound_10 hi S' ce)
  · rw [mulIdentity_5, ← rpow_mul_natCast (by positivity)]
    exact rpow_le_self_of_one_le p1 (by split_ifs <;> norm_num)
  · have : (finrank ℚ K : ℝ) ≤ 60 * d := by exact_mod_cast hK
    nlinarith

theorem consInductionMemSingleton (hW : NumberFieldHeightOneSpectrum_7) (hE : Ext) (hS : SubmoduleLiftCondition) (hC : ClosedConditionDimCondition_2) (hT : GenusBoxCondition) (hM : AlgebraMapCondition_3) (hD : Dual) (hP : ArithmeticCardConditionCarrier)
    (hA : PrimeNumberFieldCondition_2) (hI : mvPolynomialMatrix) : GaloisImages.PrimeDepDepData := fun A E H F _ _ W _ cm p hp => by
  have := Fact.mk hp
  have d1 : 1 ≤ finrank ℚ F := finrank_pos
  have B1Impl : 1 ≤ A + E + 10 ^ 80 := by omega
  have key : ∀ n, 2 ≤ n → n ≤ 4 → (A + E + 10 ^ 80) ^ (10 ^ 10 * (E + 4)) * finrank ℚ F ^ n < p → 37 ≤ p ∧
      ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : matrixZMod_2 p), finrank ℚ K ≤ 60 * finrank ℚ F →
        AddBoundPderivGtSubmoduleAndData ι τ φ → φ.det = 0 ∧ n ≠ 4 := fun n n2Impl powBoundInProof_3 h => by
    have c := (Nat.le_mul_of_pos_right _ (by positivity)).trans h.le
    have hPBound_10 : 37 ≤ p := le_trans (by omega) ((Nat.le_self_pow (by omega) _).trans c)
    refine ⟨hPBound_10, fun K _ _ ι τ ψ hK S₀ => by_contra fun z => ?_⟩
    obtain ⟨τ, φ, S, e, ce⟩ := hM p K ι τ ψ hPBound_10 S₀
    have k : ∀ φ : matrixZMod_2 p, φ.det = ψ.det → (A + E + 10 ^ 80) ^ 3 * finrank ℚ F ≤ mulIdentity_5 φ := fun φ e => by
      have : ((A + E + 10 ^ 80) ^ 3 * finrank ℚ F) ^ n ≤ p := le_trans (by
        rw [mul_pow, ← pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right B1Impl (by omega))) h.le
      refine le_of_pow_le_pow_left₀ (n := n) (by omega) (by unfold mulIdentity_5; positivity) 
        (le_trans (b := (p : ℝ)) (by exact_mod_cast this) ?_)
      rw [mulIdentity_5, ← rpow_mul_natCast (by positivity), e]
      refine self_le_rpow_of_one_le (Nat.one_le_cast.2 hp.pos) ?_
      have : (2 : ℝ) ≤ n := by exact_mod_cast n2Impl
      split_ifs with y
      · rw [not_not.1 fun w => z ⟨y, w⟩]; norm_num
      · linarith
    have q := fun τ φ e => @sMemEval p _ K _ _ ι τ φ hW hE hS hC hA hI A E _ H hPBound_10 (by exact_mod_cast c) (k φ e) hK
    obtain ⟨j, hj⟩ := existsFix hE S
    by_cases y : φ.det = 0
    · obtain ⟨τ', φ', X, S', e', hMulIdentity_70, x, d⟩ := hD p K ι τ φ hPBound_10 S y ce
      obtain ⟨j', hj'⟩ := existsFix hE S'
      rcases le_total (ht j') (ht j) with l | l
      · exact q τ φ e S ce hj (((hP p K ι τ j hPBound_10 hj).2 τ' j' X hj' x d).trans (by gcongr))
      · exact q τ' φ' (e'.trans (y.symm.trans e)) S' hMulIdentity_70 hj' (((hP p K ι τ' j' hPBound_10 hj').2 τ j _ hj (nullConditionAdjugate x)
          (by simpa [det_adjugate] using d)).trans (by gcongr))
    · exact q τ φ e S ce hj (((hP p K ι τ j hPBound_10 hj).1 φ S y).trans (by gcongr; linarith [valueNonneg_2 j]))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hPBound_10, k⟩ := key 4 (by norm_num) le_rfl h
    obtain ⟨a, b⟩ := hT F W p hPBound_10 cm
    have : GaloisImages.ContainsSpecialLinear W p := by_contra fun z =>
      let ⟨K, _, _, ι, τ, φ, u, v, _⟩ := b (.inl z); (k K ι τ φ u v).2 rfl
    exact ⟨this, a this⟩
  · obtain ⟨hPBound_10, k⟩ := key 2 le_rfl (by norm_num) h
    have := fun z => let ⟨K, _, _, ι, τ, φ, u, v, w⟩ := (hT F W p hPBound_10 cm).2 z
      show GaloisImages.PointsAddOrderOfCondition W p ∧ ¬GaloisImages.ZModPointsCondition W p from w (k K ι τ φ u v).1
    tauto

end LargeGaloisImage.J
