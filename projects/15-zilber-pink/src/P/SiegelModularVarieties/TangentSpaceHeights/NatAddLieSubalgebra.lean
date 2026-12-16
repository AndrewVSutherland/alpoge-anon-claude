import P.SiegelModularVarieties.TangentSpaceHeights.ValuationBoundEvalIff
import P.SiegelModularVarieties.ProductLieSubalgebras.NormalizerCondition
import P.SiegelModularVarieties.TangentSpaceHeights.LtOneIffLtOneFinitePlace

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.hPowIdentity_8
open Matrix SiegelModularVarieties SiegelModularVarieties.hPowIdentity_8 OptimalSubvarieties.ThetaGaloisOrbits
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 matrixInProof_49 Dv)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma cardIdentityEqSingle {ι ι' : Type} [Finite ι] [Finite ι'] (f : Matrix ι ι' ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ z : Matrix ι ι' ℤ, ∀ i j, (z i j : ℚ) = d * f i j := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : ι × ι' => f p.1 p.2
  choose z hz using hb
  exact ⟨b, nonZeroDivisors.coe_ne_zero b, fun i j => z (i, j), fun i j => by simpa using hz (i, j)⟩
lemma aMemV_2 {G l : ℕ} (l1 : 1 < l) (U : Submodule ℚ (matrixSymplecticGroup G ℚ)) (A : matrixSymplecticGroup G ℤ)
    (h : ∀ n, ∃ B, derivationInProof B ∈ U ∧ CoreCondition (l ^ n) A B) : derivationInProof A ∈ U := by
  by_contra c
  obtain ⟨φ, h1, h2⟩ := U.exists_dual_map_eq_bot_of_notMem c inferInstance
  obtain ⟨d, d0, z, hz⟩ := cardIdentityEqSingle fun i j => φ (single i j 1)
  have k : ∀ C : matrixSymplecticGroup G ℤ, ((∑ i, ∑ j, C i j * z i j : ℤ) : ℚ) = d * φ (derivationInProof C) := fun C => by
    rw [matrix_eq_sum_single (derivationInProof C)]
    simp only [map_sum, Finset.mul_sum, Int.cast_sum, Int.cast_mul, hz]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show single i j (derivationInProof C i j) = (C i j : ℚ) • single i j (1 : ℚ) by simp [derivationInProof], map_smul, smul_eq_mul]; ring
  have powEqMul := k A
  generalize ∑ i, ∑ j, A i j * z i j = t at powEqMul
  obtain ⟨B, hB, e⟩ := h t.natAbs
  obtain ⟨C, rfl⟩ := matrixIff.1 e
  have b : φ (derivationInProof B) = 0 := (Submodule.mem_bot ℚ).1 (h2 ▸ Submodule.mem_map_of_mem hB)
  have t0 : t ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (Int.cast_ne_zero.2 d0) h1 (powEqMul.symm.trans Int.cast_zero)
  rw [derivationIdentity_9, mapApplyMatrixEq, map_add, b, zero_add, map_smul, smul_eq_mul, mul_left_comm, ← k, ← Int.cast_mul,
    Int.cast_inj] at powEqMul
  have := Nat.le_of_dvd (Int.natAbs_pos.2 t0) (Int.natCast_dvd.1 ⟨_, powEqMul⟩ : l ^ t.natAbs ∣ t.natAbs)
  exact (Nat.lt_pow_self l1).not_ge this

def kkImpl (g : ℕ) (S : subalgebraInProof_3 r ℤ) : matrixSymplecticGroup (g + r) ℤ := reindex (e3Impl g r) (e3Impl g r) (fromBlocks 0 0 0 (fromBlocks 0 S 0 0))
lemma lowIdentity_18 (S : subalgebraInProof_3 r ℤ) (x : LtImpl (g + r)) : kkImpl g S *ᵥ x = ∑ i, (S *ᵥ wt x) i • low ℤ g i := by
  have e : ∀ p, (kkImpl g S *ᵥ x) (e3Impl g r p) = ∑ q, fromBlocks 0 0 0 (fromBlocks 0 S 0 0) p q * x (e3Impl g r q) := fun p => by
    change ∑ q, kkImpl g S (e3Impl g r p) q * x q = _
    rw [← (e3Impl g r).sum_comp]; simp [kkImpl]
  refine aEqB_11 ?_ ?_ ?_
  · simp only [map_sum, map_smul, lowEqZero_2, smul_zero, Finset.sum_const_zero]
    ext i; exact (e (.inl i)).trans (by simp [Fintype.sum_sum_type])
  · simp only [map_sum, map_smul, prodIdentityEqSingle]
    rw [← pi_eq_sum_univ']
    ext i; exact (e (.inr (.inl i))).trans (by simp [Fintype.sum_sum_type, mulVec, dotProduct, wt])
  · simp only [map_sum, map_smul, lowEqZero_3, smul_zero, Finset.sum_const_zero]
    ext i; exact (e (.inr (.inr i))).trans (by simp [Fintype.sum_sum_type])
lemma aevalIdentityIdentity_138 (S : subalgebraInProof_3 r ℤ) (x y : LtImpl (g + r)) : aevalIdentity_2 (kkImpl g S *ᵥ x) y = -(wt y ⬝ᵥ S *ᵥ wt x) := by
  rw [uniformBounds_28, lowIdentity_18]
  simp only [map_sum, map_smul, lowEqZero_2, lowEqZero_3, prodIdentityEqSingle, smul_zero, Finset.sum_const_zero]
  rw [← pi_eq_sum_univ', aevalIdentityEqZero_7, zero_dotProduct, zero_add, zero_sub, dotProduct_comm]
lemma derivationIdentity_89 {S : subalgebraInProof_3 r ℤ} {κ : subalgebraInProof_3 r ℚ} {d : ℤ} (h : ∀ i j, (S i j : ℚ) = d * κ i j) :
    derivationInProof (kkImpl g S) = (d : ℚ) • analyticAtIdentity 0 0 0 κ := by
  ext p q
  obtain ⟨p | p | p, rfl⟩ := (e3Impl g r).surjective p <;> obtain ⟨q | q | q, rfl⟩ := (e3Impl g r).surjective q <;>
    simp [derivationInProof, kkImpl, analyticAtIdentity, detEqFromCols, h]
lemma equivPerm_3 {G : ℕ} (N : matrixSymplecticGroup G ℤ) (x y : LtImpl G) :
    aevalIdentity_2 (N *ᵥ x) y + aevalIdentity_2 x (N *ᵥ y) = x ⬝ᵥ (Nᵀ * J (Fin G) ℤ + J (Fin G) ℤ * N) *ᵥ y := by
  rw [aevalIdentity_2, aevalIdentity_2, ← vecMul_transpose N x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, add_mulVec, dotProduct_add]
lemma singleEqInr_3 (p : idealMvPowerSeries_2 (g + r)) : wt (Pi.single p 1) = 0 ∨ ∃ j, p = e3Impl g r (.inr (.inr j)) ∧
    wt (Pi.single p 1) = Pi.single j 1 := by
  obtain ⟨p | p | p, rfl⟩ := (e3Impl g r).surjective p
  · exact .inl (by ext j; simp [wt])
  · exact .inl (by ext j; simp [wt])
  · exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
lemma existsIsRelPrimePderiv {L : ℤ} (c2 : IsCoprime L 2) {N : matrixSymplecticGroup (g + r) ℤ} (h1 : ∀ x y, L ∣ aevalIdentity_2 (N *ᵥ x) y - aevalIdentity_2 (N *ᵥ y) x)
    (h2 : ∀ x o, wt x = evalIff_4 o → L ∣ aevalIdentity_2 (N *ᵥ x) x) (i p : idealMvPowerSeries_2 (g + r)) : L ∣ N i p := by
  have one : ∀ p : idealMvPowerSeries_2 (g + r), ∃ o, wt (Pi.single p 1 : LtImpl (g + r)) = evalIff_4 o := fun p => by
    rcases singleEqInr_3 p with h | ⟨j, -, h⟩
    · exact ⟨none, h⟩
    · obtain ⟨o, e⟩ := evalIffEqSingle_2 j; exact ⟨o, h.trans e.symm⟩
  have k : ∀ q, L ∣ aevalIdentity_2 (N *ᵥ Pi.single p 1) (Pi.single q 1) := fun q => by
    obtain ⟨o, ho⟩ := one p
    obtain ⟨o', ho'⟩ := one q
    by_cases c : p = q
    · subst c; exact h2 _ o ho
    obtain ⟨finiteIndexInProof_20, h⟩ : ∃ o, wt (Pi.single p 1 + Pi.single q 1 : LtImpl (g + r)) = evalIff_4 o := by
      rw [map_add]
      rcases singleEqInr_3 p with a | ⟨j, a, a'⟩
      · exact ⟨o', by rw [a, zero_add, ho']⟩
      rcases singleEqInr_3 q with b | ⟨j', b, b'⟩
      · exact ⟨o, by rw [b, add_zero, ho]⟩
      obtain ⟨o, e⟩ := evalIffEqSingle (i := j) (i' := j') (by rintro rfl; exact c (a.trans b.symm))
      exact ⟨o, by rw [a', b', e]⟩
    have := dvd_add (dvd_sub (dvd_sub (h2 _ _ h) (h2 _ _ ho)) (h2 _ _ ho')) (h1 (Pi.single p 1) (Pi.single q 1))
    rw [mulVec_add, aevalIdentityIdentity_12, aevalIdentityIdentity_10, aevalIdentityIdentity_10] at this
    exact c2.dvd_of_dvd_mul_left (by convert this using 1; ring)
  have := lDivisibility (l := L) (d := N *ᵥ Pi.single p 1) (fun n => by
    rw [aevalIdentity_2]
    refine Finset.dvd_sum fun q _ => dvd_mul_of_dvd_right ?_ _
    have := (k q).neg_right
    rwa [← aevalIdentityIdentity_26, aevalIdentity_2, single_one_dotProduct] at this) i
  simpa using this
lemma logHeightLeU {T : Pt (g + r)} (h : (vEqZero T).det ≠ 0) (j : Fin r) : grImpl T *ᵥ low ℂ g j ≠ 0 := by
  have e : vEqZero T *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = low ℂ g j := by ext a; simp [vEqZero]
  have e' : (fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) : matrixSymplecticGroup (g + r) ℂ) *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 =
      -Complex.I • Pi.single (.inr (Fin.natAdd g j)) 1 := by
    ext (a | a) <;> simp [one_apply, Pi.single_apply]
    split_ifs <;> simp
  intro c
  rw [← e, mulVec_mulVec, grImpl, nonsing_inv_mul_cancel_right _ _ (Ne.isUnit h), ← mulVec_mulVec, e', mulVec_smul, e] at c
  simpa [low] using congrFun c (.inl (Fin.natAdd g j))

theorem zilberPinkHeightsIdentity (sys : MatrixCoreConditionCondition) (mvPolynomialMvPolynomial_2 : NumberFieldValuationSubringCondition_5) (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) : NumberFieldValuationSubringCondition_2 := by
  intro g M lw r T k _ y O π c κ a pts valuationInProof_88 genIdentity hValuationLtOne_5 hAlgebraMapNeZero_2 sym valuationBound hvImpl
  obtain ⟨d, d0, S, hS⟩ := cardIdentityEqSingle κ
  have matrixLog_2 : (d : ℚ) ≠ 0 := by exact_mod_cast d0
  rw [← inv_smul_smul₀ matrixLog_2 (analyticAtIdentity 0 0 0 κ), ← derivationIdentity_89 hS]
  refine (OptimalSubvarieties.subDep T).smul_mem _ ?_
  rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨j₀⟩⟩
  · rw [derivationIdentity_89 (κ := κ) (d := 0) fun i => hr.elim i, Int.cast_zero, zero_smul]; exact zero_mem _
  have hT := pts.1
  have mvPolynomialLocalization : (π : ℂ) ≠ 0 := by exact_mod_cast hAlgebraMapNeZero_2
  have hValuationIdentity_111 := (Valuation.ne_zero_iff O.valuation).2 mvPolynomialLocalization
  have n0 : OptimalSubvarieties.co M T (none, c none) ≠ 0 := fun e => by
    have := (hvImpl ⟨(j₀, j₀), le_rfl⟩).2
    rw [e, div_zero, map_zero] at this
    exact zpow_ne_zero _ hValuationIdentity_111 this.symm
  have valuationLeOne := zero_lt_iff.2 ((Valuation.ne_zero_iff O.valuation).2 n0)
  obtain ⟨κ', padicAlgCl_21, hκ, v2, -, -⟩ := subMembership (L := 1) (O := O) lw.1 (by simpa using valuationInProof_88)
  have hMem_32 : ∀ o c', O.valuation (subringMatrix_9 (c none) T (o, c')) ≤ O.valuation (subringMatrix_9 (c none) T (o, c o)) := fun o c' => by
    simp only [subringMatrix_9, F.totalDegreeEqAeval, map_div₀]; exact (div_le_div_iff_of_pos_right valuationLeOne).2 (valuationBound o c')
  have one : O.valuation (subringMatrix_9 (c none) T (none, c none)) = 1 := by rw [subringMatrix_9, F.totalDegreeEqAeval, div_self n0, map_one]
  have G := subgroupInProof_68 O.valuation sys hT n0 hκ padicAlgCl_21 (fun c' => (hMem_32 none c').trans one.le) fun b => by
    obtain ⟨c', h1, h2⟩ := genIdentity b
    refine ⟨c', h1, le_antisymm ((hMem_32 none c').trans one.le) ?_⟩
    rw [subringMatrix_9, F.totalDegreeEqAeval, map_div₀, one_le_div₀ valuationLeOne]; exact h2 _
  have hv' : ∀ o : Ox r, ∃ j : ℤ, O.valuation (subringMatrix_9 (c none) T (o, c o)) = O.valuation (π : ℂ) ^ j ∧
      evalIff_4 o ⬝ᵥ S *ᵥ evalIff_4 o = d * j := by
    rintro (_ | o)
    · exact ⟨0, by rw [one, zpow_zero], by rw [mul_zero]; exact zero_dotProduct _⟩
    · refine ⟨a o, (hvImpl o).2, Int.cast_injective (α := ℚ) ?_⟩
      rw [Int.cast_mul, ← (hvImpl o).1]
      simp only [idealSpan_2, dotProduct, mulVec, Int.cast_sum, Int.cast_mul, hS, evalIffEqInlIdentity, Finset.mul_sum, inlIdentity,
        Option.elim_some]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have modularFormEta : Sᵀ = S := by
    ext i j
    exact Int.cast_injective (α := ℚ) (by rw [transpose_apply, hS, hS, sym.apply])
  obtain ⟨p, p0, vp⟩ := pNeValuation O (isAlgebraicInProof k π.2) mvPolynomialLocalization hValuationLtOne_5
  obtain ⟨u, E⟩ := existsHeightOneSpectrumValuation (O.comap (algebraMap k ℂ)) p0 (by rw [comapIffValuation_6]; simpa using vp)
  obtain ⟨ϖ, hϖ⟩ := u.valuation_exists_uniformizer k
  have lt : ∀ x : k, O.valuation (x : ℂ) < 1 ↔ u.valuation k x < 1 := fun x =>
    (comapIffValuation_6 O (algebraMap k ℂ) x).symm.trans E.lt_one_iff_lt_one
  obtain ⟨a₁, a0, ha⟩ : ∃ a₁ : ℕ, 0 < a₁ ∧ u.valuation k π = u.valuation k (ϖ ^ a₁) := by
    have z := (Valuation.ne_zero_iff (u.valuation k)).2 hAlgebraMapNeZero_2
    have := (lt π).1 hValuationLtOne_5
    rw [← WithZero.exp_log z, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this
    refine ⟨(-WithZero.log (u.valuation k π)).toNat, by omega, ?_⟩
    rw [map_pow, hϖ, ← WithZero.exp_nsmul, nsmul_eq_mul, Int.toNat_of_nonneg (by omega), mul_neg_one, neg_neg,
      WithZero.exp_log z]
  obtain ⟨l, hl, lp⟩ := Nat.exists_infinite_primes (a₁ + p + M + 2 * (g + r) + 1)
  have polynomialMvPolynomial_3 : O.valuation (l : ℂ) = 1 := le_antisymm (valuationEqOne_19 _ l) (not_lt.1 fun c => by
    have := Nat.le_of_dvd (by omega) (pDvdN _ lp c vp); omega)
  have inlEqMvPolynomial : ∀ A : matrixSymplecticGroup (g + r) ℤ, derivationInProof A ∈ closedBallMembership ⊥ T → derivationInProof (kkImpl g S * A - A * kkImpl g S) ∈ closedBallMembership ⊥ T := fun A hA =>
    aMemV_2 lp.one_lt (closedBallMembership ⊥ T).toSubmodule _ fun n => by
      obtain ⟨N, s, cs, ⟨nlImpl, -⟩, finrankEqProd, hq⟩ := mvPolynomialMvPolynomial_2 g r M lw (c none) T k y ⊥ l n a₁ O π ϖ pts n0
        (fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero) lp (by omega)
        (by rw [map_mul, valuationInProof_88, polynomialMvPolynomial_3, one_mul]) ϖ.2
        (fun e => WithZero.exp_ne_zero (hϖ.symm.trans (by rw [show ϖ = 0 from Subtype.ext e, map_zero])))
        ((lt ϖ).2 (by rw [hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num))
        (fun x hx h => (finrankLeDegree O (algebraMap k ℂ) ⟨x, hx⟩ ϖ).1 ((E _ _).2 (by
          simpa [hϖ] using powLeExp_17 ((lt ⟨x, hx⟩).1 h) 1)))
        (by simpa using (comapIffValuation_7 O (algebraMap k ℂ) _ _).1 (E.eq_iff.2 ha))
        (fun e => by have := Nat.le_of_dvd a0 e; omega)
      have lo : Odd (l ^ n) := (lp.odd_of_ne_two (by omega)).pow
      generalize l ^ n = L at cs nlImpl finrankEqProd hq lo ⊢
      have hLNonneg := lo.pos.ne'
      obtain ⟨hSubringMatrixSys_2, hSubringMatrixSys⟩ := subringMatrix_6 sys hLNonneg hT n0
      obtain ⟨ψ, t⟩ := hSubringMatrixSys_2.matrixGtEval O.valuation hSubringMatrixSys (by omega) v2
      obtain ⟨C, hC⟩ := (matrixIff (N := L) (A := Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N) (B := 0)).1
        fun i j => by rw [sub_zero]; exact nlImpl i j
      have z := existsIsRelPrimePderiv (L := L) (N := d • N + s • kkImpl g S)
        (by obtain ⟨k, hk⟩ := lo; exact ⟨1, -k, by rw [hk]; push_cast; ring⟩) (fun x y => by
          have := equivPerm_3 N x y
          rw [hC, zero_add, smul_mulVec, dotProduct_smul, smul_eq_mul, aevalIdentityIdentity_26 (N *ᵥ y) x] at this
          have s2 : wt y ⬝ᵥ S *ᵥ wt x = wt x ⬝ᵥ S *ᵥ wt y := by
            rw [dotProduct_mulVec, ← mulVec_transpose, modularFormEta, dotProduct_comm]
          simp only [add_mulVec, smul_mulVec, aevalIdentityIdentity_12, aevalIdentityIdentity_9, aevalIdentityIdentity_138]
          exact ⟨d * (x ⬝ᵥ C *ᵥ y), by linear_combination d * this - s * s2⟩) fun x o hx => by
          obtain ⟨j, j1Impl, j2Impl⟩ := hv' o
          obtain ⟨η, hη⟩ := t.ex ((4 : ℤ) • x)
          obtain ⟨b, t', addBound_2, e⟩ := hq x η (L ^ 2) j ⟨by positivity, by
            rw [hη, t.finsuppEqSum (by omega) (oneIdentity_116 _ sys hT n0 v2 G hLNonneg t) (b := (4 : ℤ) • vAddRingChar g (evalIff_4 o))
              (by rw [map_smul, map_smul, wIdentity_11, hx]), evalIffEqSubringMatrix _ sys hT n0 hκ padicAlgCl_21 v2 G hLNonneg t o _ (hMem_32 o), j1Impl]⟩
          obtain ⟨w, hw⟩ := addBound_2.symm.dvd_of_dvd_mul_left (z := s * j - aevalIdentity_2 (N *ᵥ x) x) ⟨b, mul_left_cancel₀
            (pow_ne_zero 2 (by omega : (L : ℤ) ≠ 0)) (by push_cast at e; linear_combination e)⟩
          simp only [add_mulVec, smul_mulVec, aevalIdentityIdentity_12, aevalIdentityIdentity_9, aevalIdentityIdentity_138, hx]
          exact ⟨-(d * w), by linear_combination (-d) * hw - s * j2Impl⟩
      obtain ⟨Z, hZImpl⟩ := (matrixIff (N := L) (A := d • N + s • kkImpl g S) (B := 0)).1 fun i j => by rw [sub_zero]; exact z i j
      obtain ⟨B, hB, e⟩ := finrankEqProd A hA
      obtain ⟨Y, hY⟩ := matrixIff.1 e
      obtain ⟨α, β, differentiableOnIdentity⟩ := cs
      refine ⟨(-(α * d)) • B, mapApplyMatrixEq _ B ▸ (closedBallMembership ⊥ T).smul_mem _ hB,
        matrixIff.2 ⟨α • (Z * A - A * Z - d • Y) + β • (kkImpl g S * A - A * kkImpl g S), ?_⟩⟩
      have h1 := congrArg (· * A) hZImpl
      have h2 := congrArg (A * ·) hZImpl
      simp only [add_mul, mul_add, zero_add, smul_mul_assoc, mul_smul_comm] at h1 h2
      have h3 := congrArg (· • (kkImpl g S * A - A * kkImpl g S)) differentiableOnIdentity
      linear_combination (norm := module) α • h1 - α • h2 - (α * d) • hY - h3
  have adm := ((sizeInProof g r).2.2 T hT).1
  obtain ⟨A', hA', ne⟩ : ∃ A ∈ OptimalSubvarieties.subDep T, A *ᵥ low ℚ g j₀ ≠ 0 := by
    by_contra! c
    refine logHeightLeU (modelInProof g r T hT).1 j₀ (Submodule.span_induction (p := fun X _ => X *ᵥ low ℂ g j₀ = 0) ?_ (zero_mulVec _)
      (fun X Y _ _ a b => by rw [add_mulVec, a, b, add_zero]) (fun t X _ a => by rw [smul_mulVec, a, smul_zero]) adm.2.2)
    rintro _ ⟨A, hA, rfl⟩
    ext i
    have := congrFun (c A hA) i
    simpa [low, OptimalSubvarieties.toC] using this
  obtain ⟨e, e0, A, hA⟩ := cardIdentityEqSingle A'
  have eA : derivationInProof A = (e : ℚ) • A' := by ext i j; exact hA i j
  have iterateAttributeLe : derivationInProof A ∈ OptimalSubvarieties.subDep T := eA ▸ (OptimalSubvarieties.subDep T).smul_mem _ hA'
  obtain ⟨uniformBounds_9, t, ht⟩ := adm.2.1 _ iterateAttributeLe
  have t0 : t ≠ 0 := fun c => ne (by
    have := ht j₀
    rw [c, zero_smul, eA, smul_mulVec, smul_eq_zero] at this
    exact this.resolve_left (by exact_mod_cast e0))
  obtain ⟨t, rfl⟩ : ∃ t' : ℤ, (t' : ℚ) = t :=
    ⟨A (.inl (Fin.natAdd g j₀)) (.inl (Fin.natAdd g j₀)), by simpa [low, derivationInProof] using congrFun (ht j₀) (.inl (Fin.natAdd g j₀))⟩
  have a1 : ∀ j, A *ᵥ low ℤ g j = t • low ℤ g j := fun j => funext fun i => Int.cast_injective (α := ℚ) (by
    simpa [low, derivationInProof, Pi.single_apply] using congrFun (ht j) i)
  have logBound_4 : ∀ X : matrixSymplecticGroup (g + r) ℤ, derivationInProof X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have a2 : Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A = 0 :=
    Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change derivationInProof _ = derivationInProof _
      have jjImpl : derivationInProof (J (Fin (g + r)) ℤ) = J (Fin (g + r)) ℚ := by
        ext (i | i) (j | j) <;> simp [derivationInProof, J, one_apply]
      rw [logBound_4, logBound_4, map_add, map_mul, map_mul, map_zero, ← logBound_4 (J _ _), jjImpl]; exact uniformBounds_9)
  have a3 : ∀ x, wt (A *ᵥ x) = (-t) • wt x := fun x => funext fun j => by
    have := equivPerm_3 A x (low ℤ g j)
    rw [a2, zero_mulVec, dotProduct_zero, a1, aevalIdentityIdentity_13] at this
    simp only [uniformBounds_28, lowEqZero_2, lowEqZero_3, prodIdentityEqSingle, aevalIdentityEqZero_4, dotProduct_zero, dotProduct_single_one] at this
    rw [Pi.smul_apply, smul_eq_mul]; linear_combination this
  have colIdentity : kkImpl g S * A - A * kkImpl g S = (-(2 * t)) • kkImpl g S := ext_iff_mulVec.2 fun x => by
    have b1Impl : A *ᵥ (kkImpl g S *ᵥ x) = t • kkImpl g S *ᵥ x := by
      simp only [lowIdentity_18, mulVec_sum, mulVec_smul, a1, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    have b2Impl : kkImpl g S *ᵥ (A *ᵥ x) = (-t) • kkImpl g S *ᵥ x := by
      simp only [lowIdentity_18, a3, mulVec_smul, Finset.smul_sum, Pi.smul_apply, smul_assoc]
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, b1Impl, b2Impl, smul_mulVec]; module
  have back : ∀ 𝔥 : Lie (g + r), derivationInProof (kkImpl g S * A - A * kkImpl g S) ∈ 𝔥 → derivationInProof (kkImpl g S) ∈ 𝔥 := fun 𝔥 h => by
    have := 𝔥.smul_mem ((-(2 * t) : ℤ) : ℚ)⁻¹ h
    rwa [colIdentity, mapApplyMatrixEq, inv_smul_smul₀ (by push_cast; exact neg_ne_zero.2 (mul_ne_zero two_ne_zero t0))] at this
  have mu : lieInProof_2 ⊥ T = OptimalSubvarieties.subDep T := sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp))
  have k1Impl := ((LieSubalgebra.mem_inf _ _ _).1 (back _ (inlEqMvPolynomial A ((LieSubalgebra.mem_inf _ _ _).2
    ⟨(lieInProof_2 ⊥ T).le_normalizer (mu.ge iterateAttributeLe), LieSubalgebra.subset_lieSpan (adm.2.1 _ iterateAttributeLe)⟩)))).1
  rw [mu] at k1Impl
  refine back _ ?_
  rw [logBound_4, map_sub, map_mul, map_mul]
  exact (LieSubalgebra.mem_normalizer_iff _ _).1 k1Impl _ iterateAttributeLe

end OptimalSubvarieties.hPowIdentity_8
