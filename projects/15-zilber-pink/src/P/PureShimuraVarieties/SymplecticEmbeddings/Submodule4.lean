import P.PureShimuraVarieties.SymplecticEmbeddings.SemiconjByUnitsInvSymmLeft

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix BinaryPolynomialImpl Polynomial
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 ofRealIdentity matrixInProof_17 pNeEval)
variable {D : Dt} {g : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {τ : Pt g} {i : matrixSymplecticGroup g ℚ}
  {c c₁ c₂ c₃ : numberFieldHeight y U ρ i}

theorem submoduleInProof_218 (l1 : SiegelModularVarieties.coefficientNormImpl) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (red : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (s1 : SiegelModularVarieties.matrixInProof_59) (s3Impl : SiegelModularVarieties.NumberFieldIndepConditionCondition) (s4Impl : SiegelModularVarieties.mvPolynomialInProof_18) (cardGt : SiegelModularVarieties.NumberFieldFinrankCondition_7) (base : SiegelModularVarieties.SubringBaseCondition)
    (a1 : SiegelModularVarieties.FromBlocksUCondition) (dbImpl : SiegelModularVarieties.MumfordTateBounds.StdIntermediateFieldCondition) (c2 : ThetaFunctions.MatrixIntermediateFieldCondition) (f1 : ThetaFunctions.hcoordEach) (elimMono : CoreConditionSubmoduleCondition) (r1 : SubfieldSubringCondition_2) (primrecGtUnpair : SubfieldCardCondition) (existsCastSubmatrix : SubfieldCardCondition_2) (gp : IsHomogeneousAevalCondition) (is : ContainsSpecialLinearCardCondition_2)
    (bp : MvPolynomialBallCondition) (S : EvenAevalIdentityValuationData) (cjImpl : idealInProof_17 S) : SubalgebraSubfieldCondition S := fun D g => by
  classical
  obtain ⟨m, existsCastSubmatrix⟩ := existsCastSubmatrix D g
  dsimp only at existsCastSubmatrix
  generalize 4 * Fintype.card (idealMvPowerSeries_2 g) = G at existsCastSubmatrix
  obtain ⟨a, gp⟩ := gp D G
  obtain ⟨b, is⟩ := is D G
  obtain ⟨c, bp⟩ := bp D G
  obtain ⟨d, cjImpl⟩ := cjImpl D G
  obtain ⟨e, addBound_2⟩ := countImpl l1 l2Impl red s1 s3Impl s4Impl cardGt G
  obtain ⟨f, fl⟩ := existsFiniteDimensionalArithmetic l1 l2Impl base a1 dbImpl c2 f1 G
  obtain ⟨C, hC⟩ : ∃ C, C = f * d * b * (c + 1) ^ (a.factorial * m).primeFactors.card * (2 * c.factorial) ^ e := ⟨_, rfl⟩
  refine ⟨G + m + (c + 1) + (e + C), fun y k U N ρ τ i r hk un cr totalDegreeIffEval => ?_⟩
  have m0 : 0 < m := let ⟨_, _, _, h, _⟩ := existsCastSubmatrix y U ρ τ i un 1 one_pos; h.pos
  have M0 := mul_pos (mul_pos a.factorial_pos m0) totalDegreeIffEval.1
  obtain ⟨ρ, τ, i, h, hMulIdentity_75⟩ := existsCastSubmatrix y U ρ τ i un _ M0
  have z := (r1 D G).choose_spec y U ρ τ i h.un
  obtain ⟨k₁, k1Impl, k2Impl, k3, cjImpl⟩ := cjImpl y U ρ τ i h.un k hk
  obtain ⟨F, hF⟩ := is y U ρ τ i h.un
  choose F' hF' using fun l : (a.factorial * m * N).primeFactors =>
    (@bp y U ρ τ i m _ h l ⟨Nat.prime_of_mem_primeFactors l.2⟩ (Nat.dvd_of_mem_primeFactors l.2)).1
  obtain ⟨q, q1Impl, q2Impl⟩ := Nat.exists_infinite_primes (a.factorial * m * N + 1)
  have := Fact.mk q2Impl
  obtain ⟨T, t1, t2⟩ := logLeFinrank (fun _ => True) (fun x v => (F x, fun l => F' l x) = v) (fun x t => ∃ γ : SiegelModularVarieties.submoduleAddSubmonoid G, SiegelModularVarieties.arithmeticActionImpl γ.1 x.τ = t)
    (P := fun _ => True) ⟨.univ, le_rfl, fun v _ => Finset.mem_univ v⟩ (fun x _ => ⟨_, trivial, rfl⟩) fun c₁ _ _ p =>
      (addBound_2 _ (mul_pos c.factorial_pos (mul_pos two_pos cr.1)) _ c₁.re.2.1).imp fun T t => ⟨t.1, fun c₂ s => by
        obtain ⟨s, s'⟩ := Prod.ext_iff.1 (p.trans s.2.symm)
        obtain ⟨⟨u, u1⟩, hDivisors⟩ := hF _ _ s
        obtain ⟨γ, w⟩ := t.2 _ c₂.re.2.1 ⟨submoduleInProof_59 c₁ c₂ ℚ, ⟨u, u1, u.isUnit⟩, hDivisors, fun T sqrtInProof_5 => by
          obtain ⟨φ, p, -⟩ := gp y U ρ τ i m _ N h totalDegreeIffEval c₁ c₂ q (Nat.not_dvd_of_pos_of_lt M0 q1Impl) T sqrtInProof_5
          refine ⟨φ, p.1, numCoeIntNumOfDenEqOne fun l hl => (em (l ∣ a.factorial * m * N)).elim (fun v => (bp y U ρ τ i m _ h l v).2 _
            ((primrecGtUnpair D G).choose_spec y U ρ τ i h.un r (hMulIdentity_75 r cr)) c₁ c₂ T φ (hF' ⟨l, Nat.mem_primeFactors.2 ⟨hl.1, v, M0.ne'⟩⟩ _ _
              (congrFun s' _) ⟨u, u1⟩) sqrtInProof_5 p) fun v => ?_, fun ψ v => p.2 _ (subalgebraInProof_22.ringHomEqSupport z v)⟩
          obtain ⟨φ', p', w⟩ := gp y U ρ τ i m _ N h totalDegreeIffEval c₁ c₂ l v T sqrtInProof_5
          have o : subalgebraInProof_22 c₁ c₂ (φ - φ') := (submoduleInProof_59 c₁ c₂ ℚ).sub_mem p.1 p'.1
          rw [sub_eq_zero.1 (matrixIdentity_52 ((valueEqZero_397 ((l1 G).1 _ c₁.re.2.1).2.2.1 ((l1 G).1 _ c₂.re.2.1).2.2.1
            (matrixIdentity_244 l1 c₁.re.2.1 c₂.re.2.1 (hDivisors _ o)) (by
              rw [← matrixIdentity_181, ← map_mul, matrixEqTrace_3, mul_sub, trace_sub, p.2 _ (o.ringHomEqSupport z), p'.2 _ (o.ringHomEqSupport z), sub_self,
                Rat.cast_zero])).trans (map_zero _).symm)), matrixIdentity_83, Rat.cast_natCast]
          exact powIdentity_38 (natCast_mem _ _) w⟩
        exact ⟨_, w, γ, rfl⟩⟩
  obtain ⟨k', j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := fl k₁ τ T k2Impl fun σ s => by
    obtain ⟨x, v, w⟩ := cjImpl σ s
    obtain ⟨_, p, γ, rfl⟩ := t2 x trivial
    exact ⟨_, v, γ, w, p⟩
  refine ⟨G, by omega, ρ, τ, i, k', h.un, k1Impl.trans j1Impl, j2Impl, hValuationSubringGtPowerSeries.trans ?_, fun x p => ?_,
    fun σ u s w => (hPowerSeriesGt σ s).imp fun v p => ⟨p.1, p.2, elimMono S D G U ρ σ y u τ v h.un.1 w p.1 p.2⟩⟩
  swap
  · obtain ⟨n, hn⟩ := Nat.dvd_factorial m0 (show m ≤ G + m + (c + 1) + (e + C) by omega)
    refine (numCoeIntNumOfDenEqOne fun l _ => ?_).ex
    rw [matrixIdentity_83, Rat.cast_natCast, hn, mul_comm m, Nat.cast_mul, mul_smul]
    exact powIdentity_38 (natCast_mem _ n) (h.int l _ (.inr ⟨_, ⟨Submodule.subset_span ⟨_, p, rfl⟩, fun j => by
      simp only [zeroLocusGt, Rat.cast_intCast]; exact intCast_mem _ _⟩, congrArg _ (matrixEqCast ρ _ _)⟩))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Fintype.card_coe,
    Nat.primeFactors_mul (mul_pos a.factorial_pos m0).ne' totalDegreeIffEval.1.ne'] at t1
  have : C ≤ (r + 2) ^ C := (Nat.lt_pow_self (by omega)).le
  calc _ ≤ f * (d * Module.finrank ℚ k) * (b * (c + 1) ^ ((a.factorial * m).primeFactors.card + N.primeFactors.card) *
        (2 * c.factorial * (r + 2)) ^ e) := by
        gcongr
        refine t1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left c.le_succ _).trans
          (Nat.pow_le_pow_right c.succ_pos (Finset.card_union_le _ _)))) (Nat.pow_le_pow_left ?_ _))
        nlinarith [c.factorial_pos]
    _ = Module.finrank ℚ k * (c + 1) ^ N.primeFactors.card * ((r + 2) ^ e * C) := by rw [hC, mul_pow _ (r + 2)]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ((Nat.mul_le_mul_left _ this).trans
        ((pow_add (r + 2) e C).ge.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))))

end PureShimura.SymplecticEmbeddings
