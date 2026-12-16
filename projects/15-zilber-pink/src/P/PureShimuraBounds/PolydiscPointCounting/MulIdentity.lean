import P.PureShimuraBounds.PolydiscPointCounting.ResidualByPow
import P.PureShimuraBounds.PolydiscPointCounting.ContainsSpecialLinear
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.adjoinFiniteDimensional
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.K PureShimura.PowerSeriesExpansions.Q Filter Topology IntermediateField
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction dNotMemAdjoin)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open W (PowLePowRightOneLeTwoCondition KeepKeepData PrimeMatrixCondition SubmoduleMvPolynomialCondition)
open IsAlgebraicSubringCondition_2.Q (valueNonposIsIntegral leCiSupOfLeLeRflLe tLeFinrank)
open PureShimuraBounds (IsAlgebraicSubringCondition)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {k R c : ℕ}

theorem subalgebraLeFinrank {z : ℂ} (h : IsAlgebraicSubringCondition R z) : FiniteDimensional ℚ ℚ⟮z⟯ ∧ Module.finrank ℚ ℚ⟮z⟯ ≤ R := by
  obtain ⟨P, p0, d, -, e⟩ := h
  have n : P.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 p0
  have r : Polynomial.aeval z (P.map (algebraMap ℤ ℚ)) = 0 := (Polynomial.aeval_map_algebraMap ℚ z P).trans e
  have i : IsIntegral ℚ z := IsAlgebraic.isIntegral ⟨_, n, r⟩
  exact ⟨adjoin.finiteDimensional i, (adjoin.finrank i).trans_le
    ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z r) n).trans (Polynomial.natDegree_map_le.trans d))⟩
variable (C k) in
def mulIdentity (ζ : ℂ) : Prop := IsAlgebraic ℚ ζ ∧
  ∀ σ x x' x'' u u'' α β, σ ζ = ζ → D.subsemiringDep D α → D.subsemiringDep D β → C.SrcTgtCoreConditionToRData σ x x' u → C.SrcTgtCoreConditionToRData σ (H.valuationStrictBound D α x) x'' u'' → SrcSubMembershipConstSrcData u u'' α β →
    ∀ i j, σ (C.θ 3 (H.valuationStrictBound D α x) i / (D.castGt (α.map Rat.cast) x ^ k * C.θ 3 x j)) =
      C.θ 3 (H.valuationStrictBound D β x') i / (D.castGt (β.map Rat.cast) x' ^ k * C.θ 3 x' j)
theorem existsAddIffMulPos (cn : AutomorphicForms.BasisAevalIdentityCondition) (fn : YUCondition) (w : ∀ i, D.subringInProof_4 3 k fun y => C.θ 3 y i) {ζ : ℂ} (z : mulIdentity C k ζ) (τ : ℂ ≃+* ℂ) (d β) (t : τ ζ = ζ)
    (t' : τ (C.ζ 3) = C.ζ 3) (h : DenEqvCondition D D d β) : ∃ α, DenEqvCondition D D d α ∧ ∀ y ∈ D.X, ∃ x ∈ D.X, ∀ i j,
      τ (Q.sNeMass k β (C.θ 3 · i) y / C.θ 3 y j) = Q.sNeMass k α (C.θ 3 · i) x / C.θ 3 x j := by
  obtain ⟨B, b⟩ := (addIff_2.1 h).2.2.2.2.1
  have M0 : 0 < 3 * d ^ 2 := mul_pos three_pos (pow_pos h.1 2)
  obtain ⟨x₀, u, m, -⟩ := (C.ex 3 τ three_pos dvd_rfl t').1 _ AutomorphicForms.P.mvPolynomialEqSum
  obtain ⟨A₀, -, l⟩ := C.lin _ _ _ _ _ M0 (dvd_mul_right _ _) m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  have k : ∀ y ∈ D.X, ∃ α A, DenEqvCondition D D d α ∧ SubgroupZModCondition.isAlgebraicIff A = (d : ℚ) • α ∧ expSym (3 * d ^ 2) A (u (3 * d ^ 2) * B * u' (3 * d ^ 2)) ∧ ∃ x ∈ D.X, ∀ i j,
      τ (Q.sNeMass k β (C.θ 3 · i) y / C.θ 3 y j) = Q.sNeMass k α (C.θ 3 · i) x / C.θ 3 x j := fun y q => by
    obtain ⟨x, s, s1, s2⟩ := (l y q).1
    obtain ⟨x', r, r1, r2⟩ := (l (algebraicIndependentEqZero β y) (h.2.1.2 y q)).1
    obtain ⟨α, A, a1, a2, a3, a4Impl⟩ := prodEqZero fn h b s1 r1
    refine ⟨α, A, a1, a3, ?_, x, (C.wf _ _ _ _ s1).2.1, fun i j => by
      simp only [Q.sNeMass, div_div]; exact z.2 τ y x x' s r β α t (subsemiringDep_5 h) (subsemiringDep_5 a1) s1 r1 a2 i j⟩
    have e1 := AdelicGaloisAction.expSymIffCastRingHom.1 (a4Impl _ M0)
    have e2 := AdelicGaloisAction.expSymIffCastRingHom.1 (i _ M0)
    simp only [Matrix.map_mul, AdelicGaloisAction.expSymIffCastRingHom.1 s2, AdelicGaloisAction.expSymIffCastRingHom.1 r2, AdelicGaloisAction.expSymIffCastRingHom, Matrix.map_one _ (map_zero _) (map_one _)] at e1 e2 ⊢
    rw [e1, mul_assoc, mul_eq_one_comm.1 e2, mul_one]
  obtain ⟨α, A, a1, a2, a3, -⟩ := k _ AutomorphicForms.P.mvPolynomialEqSum
  refine ⟨α, a1, fun y q => ?_⟩
  obtain ⟨α', A', c1, c2, c3Impl, x, ofNatCond, ofNatCond_2⟩ := k y q
  obtain ⟨γ, g, rfl⟩ := isOpenMemTarget c1 a1 c2 a2 (AdelicGaloisAction.expSym_2 c3Impl (AdelicGaloisAction.isSymmInProof a3))
  exact ⟨x, ofNatCond, fun i j => by rw [ofNatCond_2, mulIdentity_199 cn (w i) g a1 ofNatCond]⟩

theorem baseThreePos_6 (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (sl : AdelicGaloisAction.SL) (factorialBoundIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (fn : YUCondition) (finrankEqProd : MvPolynomialTotalDegreeCondition_11)
    (polynomialMvPolynomial : ∃ e w w' : ℕ, 0 < e ∧ 0 < w ∧ 0 < w' ∧ e + w + w' ≤ c ∧ ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧
      PowLePowRightOneLeTwoCondition ((_root_.Real.log N + 2) ^ c) d ∧ ∀ α, PrimeMatrixCondition D D α N ((isKillingDistinct D.L ℤ).det.natAbs + 3) → (∀ i k, (α i k).den ∣ N) → ∃ j, D.OpensDifferentiableAtToMulData j ∧
        KeepKeepData D.X ((_root_.Real.log N + 2) ^ c) d w w' (fun y i => j y * C.θ 3 (W.aevalIff_2 α y) i ^ e) (C.θ 3))
    (powMemAddSubmonoid : IsAlgebraicSubringCondition R (C.ζ 3)) (nm' : ∀ k, (∀ i, D.subringInProof_4 3 k fun y => C.θ 3 y i) → ∃ ζ, IsAlgebraicSubringCondition R ζ ∧ mulIdentity C k ζ)
    (p : ℕ) [Fact p.Prime] (v : MatrixSubmoduleArithmeticAction p) (j : ℕ) (l : 2 < p) : CoeffWeightedHomogeneousComponent C v j ((j * p + 2) ^ (2 * (R * R) + 2 + c)) := by
  obtain ⟨e₀, w, w', e0, finsuppStrictBound, w1Impl, -, t⟩ := polynomialMvPolynomial
  obtain ⟨k, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨ζ, z1Impl, z2Impl⟩ := nm' k (subringGt_2 wt)
  obtain ⟨f1, n1⟩ := subalgebraLeFinrank z1Impl
  obtain ⟨f2, n2Impl⟩ := subalgebraLeFinrank powMemAddSubmonoid
  have hn : (Module.finrank ℚ ↥(ℚ⟮ζ⟯ ⊔ ℚ⟮C.ζ 3⟯) : ℝ) ≤ R * R := by
    exact_mod_cast (finrank_sup_le _ _).trans (Nat.mul_le_mul n1 n2Impl)
  refine ⟨k, subringGt_2 wt, fun β h y m y' m' => ?_⟩
  obtain ⟨d, d1, d2, t⟩ := t _ h.1
  have p3Impl : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have num := finrankEqSubmodule (t := j * p + 2) (le_add_of_nonneg_left (by positivity)) 0 (2 * (R * R) + 2) c
  rw [Nat.cast_zero, add_zero, zero_add, one_mul] at num
  have hB : (_root_.Real.log (p ^ j : ℕ) + 2) ^ c ≤ (j * p + 2 : ℝ) ^ c :=
    pow_le_pow_left₀ (add_nonneg (_root_.Real.log_natCast_nonneg _) zero_le_two) (by
      rw [Nat.cast_pow, _root_.Real.log_pow]
      linarith [mul_le_mul_of_nonneg_left (_root_.Real.log_le_self p.cast_nonneg) (j.cast_nonneg (α := ℝ))]) c
  have B1Impl : 1 ≤ (j * p + 2 : ℝ) ^ c := one_le_pow₀ (le_add_of_nonneg_of_le (by positivity) one_le_two)
  replace d2 := W.ConsInjectiveIffLinearIndependentTheory.mono d2 hB
  generalize (j * p + 2 : ℝ) ^ c = B at num d2 B1Impl
  obtain ⟨σ, s1, s2⟩ : ∃ σ : ℂ ≃+* ℂ, (∀ x ∈ ℚ⟮ζ⟯ ⊔ ℚ⟮C.ζ 3⟯, σ x = x) ∧ _root_.Real.exp (-(R * R * B + 1)) < v.ν (σ d) := by
    by_contra q
    have := tLeFinrank aut _ v d1 d2 fun σ a => not_lt.1 fun b => q ⟨σ, a, b⟩
    linarith [mul_le_mul_of_nonneg_right hn (zero_le_one.trans B1Impl)]
  obtain ⟨v', hvImpl⟩ := residualByPow v σ
  obtain ⟨α, a, evalEqSuccAbove⟩ := existsAddIffMulPos cn fn (subringGt_2 wt) z2Impl σ.symm _ β
    (σ.symm_apply_eq.2 (s1 _ (le_sup_left (a := ℚ⟮ζ⟯) (mem_adjoin_simple_self _ _))).symm)
    (σ.symm_apply_eq.2 (s1 _ (le_sup_right (a := ℚ⟮ζ⟯) (mem_adjoin_simple_self _ _))).symm) h
  obtain ⟨x, q, e⟩ := evalEqSuccAbove y m
  obtain ⟨x', q', e'⟩ := evalEqSuccAbove y' m'
  obtain ⟨J, hJImpl, t1, t2⟩ := t α (toAffinePoint a).1 (toAffinePoint a).2
  obtain ⟨A, hA⟩ := valuationLePow (v := v') cn sl finrankEqProd wt a
  have injectiveIdentity : ∀ (s : ℂ), ∀ y ∈ D.X, ⨆ i, v'.ν (s * C.θ 3 y i ^ e₀) = v'.ν s * dNotMemAdjoin C v' y ^ e₀ := fun s y m => by
    obtain ⟨-, i, r⟩ := valuePos_17 (C := C) v' m
    have : Nonempty (Fin (C.r 3)) := ⟨i⟩
    simp only [map_mul, map_pow]
    exact le_antisymm (ciSup_le fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v'.ν.nonneg _) (leCiSupBddAboveRangeLe_2 v' y i) _) (v'.ν.nonneg _))
      (r ▸ le_ciSup (f := fun i => v'.ν s * v'.ν (C.θ 3 y i) ^ e₀) (Set.finite_range _).bddAbove i)
  have o : v'.ν d ^ 2 * submoduleInProof_30 C k α x v' ^ (e₀ * w) ≤ submoduleInProof_30 C k α x' v' ^ (e₀ * w) := normStrictBound (C := C) (v := v') factorialBoundIdentity
    (f := fun y => J y ^ w * D.castGt (idealEqFinrank α) y ^ (k * (e₀ * w))) ((AlgebraicCoordinates.K.submoduleInProof_44 D).mul_mem
      ((AlgebraicCoordinates.K.submoduleInProof_44 D).pow_mem hJImpl _) ((AlgebraicCoordinates.K.submoduleInProof_44 D).pow_mem (AutomorphicForms.P.castGtMembership cn _).1 _)) (R := fun y => submoduleInProof_30 C k α y v' ^ (e₀ * w)) (A := A ^ (e₀ * w))
    (e := e₀ * w) (e' := w') (v'.ν.pos d1) (fun y m => by
      have r := submodulePos (C := C) (k := k) (v := v') cn a m
      have i1Impl := powBoundInProof_897 v' t1 finsuppStrictBound w1Impl m
      have i2Impl := powBoundInProof_897 v' t2 w1Impl finsuppStrictBound m
      rw [injectiveIdentity _ (W.aevalIff_2 α y) (a.2.1.2 y m)] at i1Impl i2Impl
      have powBoundInProof_3 := v'.ν.pos (castGtDistinct_2 cn a m).1
      have addLePow := (valuePos_17 (C := C) v' m).1
      have e1 : v'.ν (J y ^ w * D.castGt (idealEqFinrank α) y ^ (k * (e₀ * w))) * submoduleInProof_30 C k α y v' ^ (e₀ * w) * dNotMemAdjoin C v' y ^ (e₀ * w) =
          (v'.ν (J y) * dNotMemAdjoin C v' (algebraicIndependentEqZero α y) ^ e₀) ^ w := by
        rw [submoduleInProof_30, div_pow]
        simp only [map_mul, map_pow, mul_pow, ← pow_mul]
        field_simp
      rw [e1]
      exact ⟨pow_pos r _, pow_le_pow_left₀ r.le (hA y m).1 _, by rw [← mul_pow]; exact one_le_pow₀ (hA y m).2, i1Impl, i2Impl⟩) q q'
  have r1 := rtImpl (k := k) (v := v) (v' := v') cn h a m q fun i j => by rw [hvImpl, ← e, σ.apply_symm_apply]
  have r2 := rtImpl (k := k) (v := v') (v' := v) cn a h q' m' fun i j => by rw [hvImpl, ← e', σ.apply_symm_apply]
  have addBound := submodulePos (C := C) (k := k) (v := v') cn a q'
  have factorialBound : 1 ≤ (p : ℝ) ^ (j * p + 2) ^ (2 * (R * R) + 2 + c) * v'.ν d ^ 2 := by
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (_root_.Real.exp_pos 1).le ((_root_.Real.exp_one_lt_d9.le.trans (by norm_num)).trans p3Impl) _)
      (pow_le_pow_left₀ (_root_.Real.exp_pos _).le (s2.le.trans_eq (hvImpl d).symm) 2) (by positivity) (by positivity))
    rw [← _root_.Real.exp_nat_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_add]
    refine _root_.Real.one_le_exp ?_
    push_cast at num ⊢
    linarith
  have colIdentityMemValuationSubring := one_le_pow₀ (n := (j * p + 2) ^ (2 * (R * R) + 2 + c)) (show (1 : ℝ) ≤ p by linarith)
  generalize (p : ℝ) ^ (_ : ℕ) = P at factorialBound colIdentityMemValuationSubring ⊢
  have fin : submoduleInProof_30 C k α x v' ≤ P * submoduleInProof_30 C k α x' v' := le_of_pow_le_pow_left₀ (mul_pos e0 finsuppStrictBound).ne' (by positivity) (by
    rw [mul_pow]
    refine (le_mul_of_one_le_left (pow_pos (submodulePos cn a q) _).le factorialBound).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_self_pow₀ colIdentityMemValuationSubring (mul_pos e0 finsuppStrictBound).ne') o (mul_pos (pow_pos (v'.ν.pos d1) _) (pow_pos (submodulePos cn a q) _)).le
      (by positivity))
  have := (r1.trans fin).trans (mul_le_mul_of_nonneg_left r2 (zero_le_one.trans colIdentityMemValuationSubring))
  rwa [submoduleInProof_30, submoduleInProof_30, ← mul_div_assoc, div_le_div_iff₀ (cardStrictBound_2 cn h m) (cardStrictBound_2 cn h m'), mul_assoc P] at this

end PureShimura.PowerSeriesExpansions.adjoinFiniteDimensional
