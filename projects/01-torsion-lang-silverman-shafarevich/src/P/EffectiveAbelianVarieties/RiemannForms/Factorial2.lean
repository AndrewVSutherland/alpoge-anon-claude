import P.EffectiveAbelianVarieties.RiemannForms.ComputableMatrixCondition
import P.EffectiveAbelianVarieties.RiemannForms.AltPos
import P.EffectiveAbelianVarieties.ComputableUniformBounds.FlatMapComputableGt
import P.EffectiveAbelianVarieties.RiemannForms.MatrixFromCols
import P.EffectiveAbelianVarieties.RiemannForms.Factorial
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FourNeZeroDenNz

namespace ExplicitAbelianVarieties

open BotLtDvdMulTheory AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module ThetaConstants ThetaConstants.repEqZero NumberField

theorem existsSubfieldMatrix {K M : snocLast} [NumberField K] [NumberField M] {A : OverSpecGrpGaloisData K} {e ε g l h}
    {X : Ab M e ε (Fin g)} {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} {W : Matrix (Fin h) (Fin h) ℂ} {φ : Fin 8 → _}
    (z : subfieldInProof_2 X π W φ l) : ∃ ψ : Fin 4 × Fin 8 → _, subfieldInProof_2 X π (matrixInProof_220 W) ψ l ∧ ∀ γ, KInProof ε π φ γ → KInProof ε π ψ γ := by
  let q := finProdFinEquivEquiv h
  have rr : ∀ a, aevalIff_2 q.symm (aevalIff_2 q a) = a := aevalIffEqA q.symm
  have l₁ : MatrixCondition_7 (matrixInProof_220 W) (blockDiagonal' fun _ : Fin 4 => W) (aevalIff_2 q.symm) := by
    simpa [matrixInProof_220, q] using submatrixAevalIff q.symm (matrixInProof_220 W)
  have mem : ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 _, ∀ k, continuousLinearMapProj k (aevalIff_2 q.symm a) ∈ ChartsAndUniformization.submoduleInProof_19 _ := fun a o => submoduleIff_18.1 (aevalIffMembership q.symm o)
  refine ⟨fun x => φ x.2 ∘ₗ continuousLinearMapProj x.1 ∘ₗ aevalIff_2 q.symm, ⟨z.factorialBoundIdentity, submatrixInProof_2 q (blockDiagonalInProof fun _ => z.sg), ⟨fun x => linearMapCompApply
    (linearMapCompApply l₁ (blockDiagonalInProof_2 x.1)) (z.iso.lin x.2), fun a b => ?_, z.iso.3, fun x a o => z.iso.4 _ _ (mem a o _)⟩,
    fun x => ?_, fun a o => ?_, fun a o x => z.up _ (mem a o _) _⟩, fun γ ⟨f, c, c0, k⟩ => ⟨f, c, c0, fun N U d u => ?_⟩⟩
  · rw [Fintype.sum_prod_type, ← aevalIffIdentity_5 q.symm a b, sumIdentity_40]
    exact Finset.sum_congr rfl fun k _ => z.iso.2 _ _
  · choose a ha using fun k => z.gEqInl fun i => x (k, i)
    exact ⟨aevalIff_2 q (linearIndependentIdentity a), fun y => (congrArg (fun b => φ y.2 (continuousLinearMapProj y.1 b)) (rr _)).trans (ha y.1 y.2)⟩
  · simpa only [aevalIffEqA] using aevalIffMembership q (submoduleIff_18.2 fun k => z.low (continuousLinearMapProj k (aevalIff_2 q.symm a)) fun i => o (k, i))
  obtain ⟨U', u₁, lamSubmodule⟩ := k N U d u
  refine ⟨aevalIff_2 q ∘ₗ toFunMapAdd_2 (fun _ => U') ∘ₗ aevalIff_2 q.symm, fun x a => ?_, fun a o => ?_⟩
  · simp only [LinearMap.comp_apply, rr, blockDiagonalEq, u₁]
  · have := aevalIffMembership q ((submoduleIff_18 (a := toFunMapAdd_2 (fun _ => U') (aevalIff_2 q.symm a) - aevalIff_2 q.symm a)).2 fun k => by
      rw [map_sub, blockDiagonalEq]
      exact lamSubmodule _ (by simpa only [map_nsmul] using mem _ o k))
    rwa [map_sub, aevalIffEqA] at this

theorem natAbsLeFactorial {a b : ℤ} {d n τ : ℕ} {s : ℝ} (h : d ≤ n ∧ a.natAbs ≤ n) (hs : s ≤ d * n.factorial)
    (k : Real.log |(b : ℝ)| ≤ τ * (s + Real.log |(a : ℝ)| + 1)) : b.natAbs ≤ 3 ^ (τ * (n * n.factorial + n + 1)) := by
  have d₁ : Real.log |(a : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h.2)
  have d₂ : (d : ℝ) ≤ n := Nat.cast_le.2 h.1
  have := Real.le_exp_of_log_le (k.trans (show _ ≤ ((τ * (n * n.factorial + n + 1) : ℕ) : ℝ) by
    push_cast
    gcongr
    exact hs.trans (by gcongr)))
  rw [← Real.exp_one_pow, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this.trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _)

theorem existsDim {K L : snocLast} [NumberField K] [NumberField L] {e ε g n} (Y : Ab K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : DualCondition L, quotientAddGroupMkSurjective Y.Φ (AlgebraicNumberSetting.finrankBound le γ) 32) (hL : finrank ℚ L ≤ n ∧ (discr L).natAbs ≤ n) (hg : g ≤ n)
    (existsMvPolynomialTotalDegree : ∀ (w : MatrixSubmoduleArithmeticAction L) (E : RankMatrixCondition w) (γ : DualCondition L), n < E.p → SubalgebraMatrixCondition E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      quotientAddGroupMkSurjective Y.Φ (AlgebraicNumberSetting.finrankBound le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop} (hP : IntermediateFieldAlgebraicClosure_2 n P) :
    ∃ Λ, P Λ ∧ AddSubgroupCondition_2 Λ (addSubgroupInProof_3 Y.Ω) := by
  obtain ⟨B, c, v, ρ, b₁, -, inj, b₂, b₃⟩ := lab_2.rangeIdentity_10 (Φ := Y.Φ.comp (AlgebraicNumberSetting.finrankBound le)) Y.minpolyIdentity fun γ a _ o => by
    obtain ⟨c, q⟩ := repEqZero.mulIdentity_133 Y (fix γ) o
    obtain ⟨s, -, hs⟩ := lab_2.mulAssocDotProductAddEq Y.minpolyIdentity a
    refine ⟨c, fun c0 => (lab_2.tor Y.minpolyIdentity).ne _ (hs.trans (smul_eq_zero_of_right _ (funext fun b => ?_))), funext q⟩
    have := q b
    rw [c0, zero_mul, map_eq_zero] at this
    exact (congrArg e this).trans e.map_zero
  obtain rfl : AllData.dim B = g := (b₁.dim (lab_2.tor Y.minpolyIdentity)).trans (by simp)
  obtain ⟨a⟩ := dimImp L B
  obtain ⟨r, hr⟩ := a.exp (e.comp (algebraMap L AlgebraicNumbers))
  obtain ⟨T, hT⟩ := b₁.exp (lab_2.tor Y.minpolyIdentity) hr
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hL hg (fun w E lt γ ⟨F, h⟩ m R o y => ?_)
    ⟨hr.1, hr.2, hr.3, hr.4⟩, T.toLinearEquiv, fun y => ?_⟩
  · let F' : RankMatrixCondition w := ⟨F.p, F.e, F.above⟩
    have nd : ¬ F.p ∣ m := fun c => o ((F'.valuationIff_4 _).2 (Int.natCast_dvd_natCast.2 c))
    have eq : F.p = E.p := (Nat.prime_dvd_prime_iff_eq F.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
      ((F'.valuationIff_4 _).1 ((RankMatrixCondition.valuationIff_4 ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
    obtain ⟨s, hs⟩ := b₂ R (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero fun c => nd (c ▸ dvd_zero _), y⟩)
    subst hs
    refine (b₃ γ s).symm.trans (congrArg ρ (existsMvPolynomialTotalDegree w F' γ (lt.trans_eq eq.symm) h _ nd s (inj ?_)))
    rw [map_nsmul, map_zero]
    exact y
  rw [AddMonoidHom.mem_ker, hT, ← AddMonoidHom.mem_ker, b₁.ker]
  exact ⟨fun ⟨m, o⟩ => ⟨(m ∘ .inl, m ∘ .inr), .trans (by simp [fromCols_mulVec, ThetaCharacteristics.K.mapsToIdentity]; rfl) o⟩,
    fun ⟨m, o⟩ => ⟨Sum.elim m.1 m.2, .trans (by simp [fromCols_mulVec, ThetaCharacteristics.K.mapsToIdentity]; rfl) o⟩⟩

def factorialInProof_21 (n : ℕ) : ℕ := (32 ^ (2 * (32 * n))).factorial * ((8 ^ (2 * n)).factorial * (n * 16)) + (32 * n + 2)

theorem computableFactorial_26 : ComputableMatrixCondition_8 := by
  have hc : Computable factorialInProof_21 := by
    unfold factorialInProof_21
    fun_prop
  have ht := computableTowerConst
  refine ⟨fun n => factorialInProof_21 n + 3 ^ (towerConstImpl (factorialInProof_21 n) * (n * n.factorial + n + 1)), by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  beta_reduce
  obtain ⟨e, rfl⟩ : ∃ e : AlgebraicNumbers →+* ℂ, e.comp (algebraMap K AlgebraicNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgebraicNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  obtain ⟨_, _, X, π, k⟩ := existsNumberField (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (comapIffValuation A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, hLtTwoPowSelf, hPowIdentity_23, hPowIdentity_26⟩ := aevalAevalEqEvalEval (n := Fin (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, Q, p₁, p₂, p₃⟩ := matrixFromCols_3 k z.sg z₂ z₃ hPowIdentity_23 hLtTwoPowSelf hPowIdentity_26 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  have : DiscreteTopology u.ker := (allData K (comapIffValuation A) U t _ u ⟨x.1, x.2, x.3, x.4⟩).1
  have logLeFinrank : Countable u.ker := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have algebraMapEqA : Q * N = 1 := mulEqOne_41 (Λ := u.ker) logLeFinrank fun v =>
    (u.map_sub _ _).trans (sub_eq_zero.2 (p₁ v))
  refine ⟨W, ⟨z.sg, N, Q, algebraMapEqA, fun _ ⟨m, o⟩ => o ▸ p₂ m,
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun P hP => ?_⟩
  obtain ⟨φ', z', natDegreeEqQ⟩ := existsSubfieldMatrix z
  have honeImpl : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, logInProof_16, hSpecMapEqCover_2⟩ := zIdentity_5 (K := K) (by norm_num) honeImpl
  have h8Impl : (8 : ℕ) ≠ 0 := by norm_num
  have h32 : (32 : ℕ) ≠ 0 := by norm_num
  have fin := E3.nsmulAddMonoidHomInProof ChartsAndUniformization.finInf (comapIffValuation A) h8Impl
  obtain ⟨K₂, _, le₂, logSubmatrixDet, hSpecMapEqCover⟩ := yIdentity_2
    ((DistribMulAction.toAddMonoidEnd (DualCondition K) (AllData.MatrixMvPolynomialMatrixZeroLocus (comapIffValuation A))).comp (AlgebraicNumberSetting.finrankBound le₁)) fin
    ((ChartsAndUniformization.finInf _ (comapIffValuation A) _ h8Impl).2.le.trans (Nat.pow_le_pow_right h8Impl.bot_lt (Nat.mul_le_mul_left 2 hA)))
    ((E3.pIdentity_2 fin).imp fun S k γ => k (AlgebraicNumberSetting.finrankBound le₁ γ))
  obtain ⟨Y, mvPowerSeriesPderiv, hY⟩ := flatLeCard z' (le₁.trans le₂) fun γ =>
    natDegreeEqQ _ (z₁ _ ⟨(hSpecMapEqCover (AlgebraicNumberSetting.finrankBound le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩)
  obtain ⟨L, _, hToNNRealIdentity, hYIdentityPowLePowRight, hFixingSubgroupEqIntermediateField_2⟩ := yIdentity_2 Y.Φ (submoduleLePow_4 h32).1 ((submoduleLePow_4 h32).2.trans
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * n) by omega))) (Y.avImpl.cont _ h32)
  have deg : finrank ℚ L ≤ factorialInProof_21 n := (hYIdentityPowLePowRight.trans (Nat.mul_le_mul_left _ (logSubmatrixDet.trans
    (Nat.mul_le_mul_left _ (logInProof_16.trans (Nat.mul_le_mul_right _ hK.1)))))).trans le_self_add
  have factorialBound : 32 * n + 2 ≤ factorialInProof_21 n := le_add_self
  have mulEqIsOfFinOrder {w : MatrixSubmoduleArithmeticAction K} (E : RankMatrixCondition w) (lt : n < E.p) {γ : DualCondition K} (h : SubalgebraMatrixCondition E.e 1 γ.1) (a : ℕ) (R : AllData.MatrixMvPolynomialMatrixZeroLocus (comapIffValuation A))
      (c : ¬ E.p ∣ a) : a • R = 0 → γ • R = R := good w ⟨E.p, E.e, E.above⟩ lt γ ⟨⟨E.p, E.e, E.above⟩, h⟩ a R
    fun d => c (Int.natCast_dvd_natCast.1 ((E.valuationIff_4 _).1 d))
  obtain ⟨S, s₁, s₂⟩ := unionEqNumberField K n
  have metricStrictBound := logLeTowerConst deg S fun w hw hf γ ⟨F, h⟩ => by
    let E : RankMatrixCondition w := ⟨F.p, F.e, F.above⟩
    have odd (j : ℕ) : ¬ E.p ∣ 2 ^ j := fun c => hf ((E.valuationIff_4 _).2 (Int.natCast_dvd_natCast.2
      ((E.prime.out.dvd_of_dvd_pow c).trans (Nat.dvd_factorial two_pos (by omega)))))
    have h₁ := hSpecMapEqCover_2 γ (AlgebraicNumbersCondition.zIdentity_15 E (fun d => odd 4 (Int.natCast_dvd_natCast.1 ((E.valuationIff_4 _).1 d))) h honeImpl)
    have h₂ := (hSpecMapEqCover ⟨γ.1, h₁⟩).2 fun R => mulEqIsOfFinOrder E (s₁ w hw F) h _ R (odd 3)
    exact (hFixingSubgroupEqIntermediateField_2 ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ E.prime.out (mulEqIsOfFinOrder E (s₁ w hw F) h) _ (odd 5))
  exact mvPowerSeriesPderiv ▸ existsDim Y hToNNRealIdentity (fun γ => (hFixingSubgroupEqIntermediateField_2 (AlgebraicNumberSetting.finrankBound hToNNRealIdentity γ)).1 γ.2) ⟨deg.trans le_self_add,
    le_add_left (natAbsLeFactorial hK s₂ metricStrictBound)⟩ (le_add_right (le_trans (by omega) factorialBound)) (fun w E γ lt h =>
      hY (AlgebraicNumberSetting.finrankBound hToNNRealIdentity γ) _ E.prime.out (mulEqIsOfFinOrder (w := PadicAlgClNormedFieldTheory.isPrimeIffEval (E.e.comp (algebraMap K AlgebraicNumbers))) ⟨E.p, E.e, fun _ => Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right (le_trans (by omega) factorialBound)) lt) h)) hP

end ExplicitAbelianVarieties
