import P.EffectiveAbelianVarieties.SectionEvaluation.MvPolynomialCardCondition
import P.EffectiveAbelianVarieties.AnalyticCones.MatrixIdentity
import P.EffectiveAbelianVarieties.SectionEvaluation.ArithmeticAction2
import P.EffectiveAbelianVarieties.SectionEvaluation.FactorialBound
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.ToAddMonoidEndFxTheory
open AlgebraicNumberSetting AllData ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Module Matrix
variable {K M : snocLast} {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g l h : ℕ}

theorem finrankEqSubmodule (hε : ∀ t, e (ε t) = ex t) (t : ℚ) (n : ℕ) : ε (n * t) = ε t ^ n := e.injective (by
  rw [map_pow, hε, hε, ex, ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring)

theorem detIdentity_2 [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : AllData.dim A = g) {n : ℕ} (n0 : n ≠ 0) : ∃ (k : snocLast) (_ : NumberField k) (le : K ≤ k),
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * (finrank ℚ K * (16 * n)) ∧ (∀ γ : DualCondition k, ThetaConstants.repEqZero.subgroupRingAut A ε (AlgebraicNumberSetting.finrankBound le γ)) ∧ ε (1 / n) ∈ k ∧
      ∀ γ : DualCondition K, (∀ P : AllData.MatrixMvPolynomialMatrixZeroLocus A, 8 • P = 0 → γ • P = P) → (∀ ζ : AlgebraicNumbers, ζ ^ (16 * n) = 1 → γ.1 ζ = ζ) → ∀ y ∈ k, γ.1 y = y := by
  have n1 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n0
  have one : ε (1 / (8 * n)) ^ (16 * n) = 1 := by
    rw [← finrankEqSubmodule hε, show ((16 * n : ℕ) : ℚ) * (1 / (8 * n)) = 2 by push_cast; field_simp; norm_num]
    refine e.injective ?_
    rw [hε, map_one, ex, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring
  obtain ⟨K₁, _, le₁, hζ, logInProof_16, hSpecMapEqCover_2⟩ := BotLtDvdMulTheory.zIdentity_5 (K := K) (mul_ne_zero (by norm_num) n0) one
  have h8Impl : 8 ≠ 0 := by norm_num
  have fin := E3.nsmulAddMonoidHomInProof ChartsAndUniformization.finInf A h8Impl
  obtain ⟨K₂, i, le₂, logSubmatrixDet, hSpecMapEqCover⟩ := BotLtDvdMulTheory.yIdentity_2
    ((DistribMulAction.toAddMonoidEnd (DualCondition K) (AllData.MatrixMvPolynomialMatrixZeroLocus A)).comp (AlgebraicNumberSetting.finrankBound le₁)) fin (d ▸ (ChartsAndUniformization.finInf _ A _ h8Impl).2.le)
    ((E3.pIdentity_2 fin).imp fun S k γ => k (AlgebraicNumberSetting.finrankBound le₁ γ))
  have modelInProof_4 : ε (1 / 8) ∈ K₂ := by
    rw [show (1 / 8 : ℚ) = n * (1 / (8 * n)) by field_simp, finrankEqSubmodule hε]
    exact pow_mem (le₂ hζ) n
  have aevalEqZero : ε (1 / n) ∈ K₂ := by
    rw [show (1 / n : ℚ) = (8 : ℕ) * (1 / (8 * n)) by push_cast; field_simp, finrankEqSubmodule hε]
    exact pow_mem (le₂ hζ) 8
  exact ⟨K₂, i, le₁.trans le₂, logSubmatrixDet.trans (Nat.mul_le_mul_left _ logInProof_16), fun γ => ⟨(hSpecMapEqCover (AlgebraicNumberSetting.finrankBound le₂ γ)).1 γ.2, γ.2 _ modelInProof_4⟩, aevalEqZero,
    fun γ a b => (hSpecMapEqCover ⟨γ.1, hSpecMapEqCover_2 γ (b _ one)⟩).2 a⟩

theorem subMembership {X : _root_.ThetaConstants.Ab M e ε (Fin g)} {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} {W : Matrix (Fin h) (Fin h) ℂ}
    {φ : Fin 8 → ZmultiplesCarrier (Fin h) →ₗ[ℚ] ZmultiplesCarrier (Fin g)} (z : subfieldInProof_2 X π W φ l) {k : snocLast} [NumberField k] (le : K ≤ k)
    (H : ∀ (γ : DualCondition k) a, ∃ a', (∀ i, AlgebraicNumberSetting.finrankBound le γ • π (φ i a) = π (φ i a')) ∧ (a ∈ ChartsAndUniformization.submoduleInProof_19 _ → a' ∈ ChartsAndUniformization.submoduleInProof_19 _)) {N : ℕ} (inlInr_2 : N ≠ 0) :
    ∃ (k' : snocLast) (_ : NumberField k') (le' : k ≤ k'), finrank ℚ k' ≤ (N ^ (2 * h)).factorial * finrank ℚ k ∧
      (∀ (γ : DualCondition k') a a', N • a ∈ ChartsAndUniformization.submoduleInProof_19 _ → (∀ i, AlgebraicNumberSetting.finrankBound (le.trans le') γ • π (φ i a) = π (φ i a')) → a' - a ∈ ChartsAndUniformization.submoduleInProof_19 _) ∧
      ∀ (γ : DualCondition k) (p : ℕ), p.Prime → ¬ p ∣ N → (∀ (n : ℕ) (P : AllData.MatrixMvPolynomialMatrixZeroLocus A), ¬ p ∣ n → n • P = 0 → AlgebraicNumberSetting.finrankBound le γ • P = P) → ∀ y ∈ k', γ.1 y = y := by
  obtain ⟨w, hw⟩ := FactorialMulFactorialDvdFactorialTheory.arithmeticActionImpl ((DistribMulAction.toAddMonoidEnd (DualCondition K) (Fin 8 → AllData.MatrixMvPolynomialMatrixZeroLocus A)).comp (AlgebraicNumberSetting.finrankBound le))
    (AddMonoidHom.mk' (fun a i => π (φ i a)) fun a b => funext fun i => by rw [map_add, map_add]; rfl) (ChartsAndUniformization.submoduleInProof_19 _)
    (fun a o => z.low a fun i => congrFun o i) fun γ a => (H γ a).imp fun a' q => ⟨funext q.1, q.2⟩
  have fin := E3.nsmulAddMonoidHomInProof ChartsAndUniformization.finInf A (mul_ne_zero z.iso.ne inlInr_2)
  have kill : ∀ a, N • a ∈ ChartsAndUniformization.submoduleInProof_19 _ → ∀ i, (l * N) • π (φ i a) = 0 := fun a m i => by
    have := z.up _ m i
    rwa [map_nsmul, map_nsmul, map_nsmul, ← mul_smul] at this
  obtain ⟨S, hS⟩ := E3.pIdentity_2 (X := A) (s := {P | (l * N) • P = 0}) fin
  obtain ⟨k', i, le', deg, fx⟩ := BotLtDvdMulTheory.yIdentity_2 w (submoduleLePow_4 inlInr_2).1 (submoduleLePow_4 inlInr_2).2 ⟨S, fun γ f y o => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact hw γ a a (funext fun i => hS (AlgebraicNumberSetting.finrankBound le γ) f (π (φ i a)) (kill a ((QuotientAddGroup.eq_zero_iff (N • a)).1 o) i))⟩
  refine ⟨k', i, le', deg, fun γ a a' m q => QuotientAddGroup.eq_iff_sub_mem.1 ?_, fun γ p hp n f => (fx γ).2 fun y o => ?_⟩
  · exact (hw (AlgebraicNumberSetting.finrankBound le' γ) a a' (funext q)).symm.trans ((fx (AlgebraicNumberSetting.finrankBound le' γ)).1 γ.2 a ((QuotientAddGroup.eq_zero_iff (N • a)).2 m))
  · obtain ⟨r, l', d, q⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p hp.ne_one
    obtain ⟨t, ht⟩ := FactorialMulFactorialDvdFactorialTheory_2.isRelPrimeBind hp n r o
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    have u : w γ (p ^ r • (a : ZmultiplesCarrier (Fin h) ⧸ ChartsAndUniformization.submoduleInProof_19 (Fin h))) = p ^ r • (a : ZmultiplesCarrier (Fin h) ⧸ ChartsAndUniformization.submoduleInProof_19 (Fin h)) := hw γ (p ^ r • a) (p ^ r • a) (funext fun i =>
      f (l' * N) (π (φ i (p ^ r • a))) (fun v => ((Nat.Prime.dvd_mul hp).1 v).elim d n) (by
        rw [map_nsmul, map_nsmul, ← mul_smul, show l' * N * p ^ r = l * N by rw [q]; ring]
        exact kill a ((QuotientAddGroup.eq_zero_iff (N • a)).1 o) i))
    exact (congrArg (w γ) ht).symm.trans ((map_zsmul (w γ) t _).trans ((congrArg (t • ·) u).trans ht))

theorem spanBound {n k : Type} [Fintype n] [DecidableEq n] [Field k] {r m : ℕ} {E : ℚ → k} {θ : ZmultiplesCarrier n → k} (T : EvenSubmoduleCardZmultiplesData r E θ) (m0 : m ≠ 0) {U : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n}
    (f : ∀ a, (32 * m ^ 2) • a ∈ ChartsAndUniformization.submoduleInProof_19 n → U a - a ∈ ChartsAndUniformization.submoduleInProof_19 n) (b : toLexInProof n m) : θ (U (natDegreeEqEval b)) = θ (natDegreeEqEval b) := by
  have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
  obtain ⟨a, ha⟩ : ∃ a : ZmultiplesCarrier n, 2 • m • a = natDegreeEqEval b := ⟨(2 * m : ℚ)⁻¹ • natDegreeEqEval b, by
    rw [← mul_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_mul, Nat.cast_two, mul_inv_cancel₀ (mul_ne_zero two_ne_zero m1), one_smul]⟩
  have pm := NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem m0 b
  have lm := f a (by
    rw [show 32 * m ^ 2 = 16 * (m * (2 * m)) by ring, mul_smul, mul_smul, mul_smul, ha]
    exact nsmul_mem pm 16)
  obtain ⟨z, hz⟩ := NatCastPosMemZmultiplesIffTheory.zIdentity_25 (NatCastPosMemZmultiplesIffTheory.zModIff.1 (nsmul_mem lm m)).1 (NatCastPosMemZmultiplesIffTheory.zModIff.1 (nsmul_mem lm m)).2
  obtain ⟨y, hy⟩ := NatCastPosMemZmultiplesIffTheory.zIdentity_10 pm lm
  have q : U (natDegreeEqEval b) = natDegreeEqEval b + 2 • m • (U a - a) := by rw [smul_sub, smul_sub, ha, ← map_nsmul, ← map_nsmul, ha, add_sub_cancel]
  have s : subIsSymm (natDegreeEqEval b) (m • (U a - a)) = y := by
    rw [← hy]
    simp only [AddSubAssocZsmulOneTheory.smulSndEq, map_nsmul, LinearMap.smul_apply]
  rw [q, T.mapsToIdentity _ _ (nsmul_mem (nsmul_mem lm m) 2), EqZeroOfMulEqSelfLeftMapModNatTheory.ev T (t := 0) (2 * z + y) ?_, AddSubAssocZsmulOneTheory.aevalIffSumAlgEquiv T, one_mul]
  generalize m • (U a - a) = v at hz s
  simp only [AddSubAssocZsmulOneTheory.smulSndEq, map_nsmul, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul] at s ⊢
  push_cast
  linear_combination 4 * hz + 2 * s
end CanonicalHeights.P.ToAddMonoidEndFxTheory

open AlgebraicNumberSetting Module ChartsAndUniformization in
theorem CanonicalHeights.P.canonicalHeights_40 (t : CanonicalHeights.FactorialAckCondition) (canonicalHeights_15 : CanonicalHeights.ElimInrEmbeddingCondition) (factorialBoundIdentity : CanonicalHeights.NumberFieldSubringCondition_4) (sh : Arithmetic.AbelianHeights.Dual.AlgebraicNumbersSubfieldCondition) : CanonicalHeights.ElimInrDimCondition := by
  intro K _ A m c
  have e : CanonicalHeights.Q →+* ℂ := (IsAlgClosed.lift : CanonicalHeights.Q →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  obtain ⟨y, Ω, j, Λ, u, em⟩ := canonicalHeights_15 K A m c e
  obtain ⟨M, i, X, π, rfl, b, analyticAtGtPolynomial⟩ := factorialBoundIdentity K (CanonicalHeights.avImpl A) e ε _ Ω j hε em.tr
  obtain ⟨W, φ, l, z, natDegreeEqQ, s⟩ := sh K M _ e ε _ X π b
  obtain ⟨κ, θ, minpolyIdentity, lw⟩ := z.castGtNeSec
  have q := (FactorialMulFactorialDvdFactorialTheory_2.factorialBound A.dim _ _ (t.2.1 0 A.dim) rfl).trans (t.2.2.1 0 A.dim _ le_rfl)
  have v0 : CanonicalHeights.mvPolynomialInProof_3 (8 * A.dim) ≠ 0 := mul_ne_zero (by norm_num) (Nat.factorial_ne_zero _)
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ CanonicalHeights.mvPolynomialInProof_3 (8 * A.dim) → ∀ a b, ¬ p ∣ 2 ^ a * CanonicalHeights.mvPolynomialInProof_3 (8 * A.dim) ^ b := fun p hp h => FactorialMulFactorialDvdFactorialTheory_2.denDivisibility_2 hp h
  replace q : ((32 * CanonicalHeights.mvPolynomialInProof_3 (8 * A.dim) ^ 2) ^ (2 * (8 * A.dim))).factorial * ((8 ^ (2 * A.dim)).factorial * (16 * CanonicalHeights.mvPolynomialInProof_3 (8 * A.dim) ^ 2)) ≤ CanonicalHeights.mapDomainEqDegree 1 A.dim := q
  generalize CanonicalHeights.mvPolynomialInProof_3 (8 * A.dim) = v at q v0 nd ⊢
  have inlInr_2 : 32 * v ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 v0)
  obtain ⟨k, _, le, deg, fx, rtImpl, bkImpl⟩ := ToAddMonoidEndFxTheory.detIdentity_2 hε em.tr.dim (pow_ne_zero 2 v0)
  obtain ⟨k', _, le', totalDegreeLeMul, fx', hEqvLam⟩ := ToAddMonoidEndFxTheory.subMembership z le (fun γ a => by
    obtain ⟨N, inlInr_2, hN⟩ := ChartsAndUniformization.PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    obtain ⟨U, ac, hU⟩ := lw _ (natDegreeEqQ _ (fx γ)) N inlInr_2
    exact ⟨U a, hU a hN, ac.1 a⟩) inlInr_2
  have c0 : κ ≠ 0 := fun z => minpolyIdentity.sg.valueNeZero_10 (m := 4) (by decide) (by norm_num) (existsEncArr 0) (funext fun b => by rw [ThetaConstants.lab_2.inlIdentityEqMul minpolyIdentity, z, zero_mul]; rfl)
  have T : EvenSubmoduleCardZmultiplesData 2 ε θ := EvenSubmoduleCardZmultiplesData.keyMvPolynomial e.injective (RingHom.id _) c0 (by simpa only [minpolyIdentity.ex, ← minpolyIdentity.polynomialMvPolynomial] using intermediateFieldGt_2 minpolyIdentity.sg two_ne_zero)
  have mem : ∀ b : ThetaCharacteristics.K.toLexInProof (Fin (8 * A.dim)) v, ∃ x : k', algebraMap k' CanonicalHeights.Q x = θ (natDegreeEqEval b) := fun b =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k') (θ (natDegreeEqEval b))).2 fun σ => by
      obtain ⟨U, ac, hU⟩ := lw _ (natDegreeEqQ _ (fx (CanonicalHeights.overSpec le' σ))) _ inlInr_2
      exact (ac.2 _ (NatCastPosMemZmultiplesIffTheory.up ((dvd_pow_self v two_ne_zero).mul_left 32) (NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem v0 b))).1.trans
        (ToAddMonoidEndFxTheory.spanBound T v0 (fun a o => fx' (CanonicalHeights.overSpec le_rfl σ) a _ o (hU a o)) b)
  choose x hx using mem
  refine ⟨{ e := e, ε := ε, M := M, k := k', X := X, y := y, j := j, Λ := Λ, u := u, π := π, W := W, φ := φ, l := l, κ := κ,
            θ := θ, existsNumberFieldFinrank := i, emb := em, analyticAtGtPolynomial := analyticAtGtPolynomial, un := z, mvPolynomialDvdAeval := s, minpolyIdentity := minpolyIdentity, le := le.trans le',
            fd := ⟨inferInstance, ?_⟩, fix := fun σ P o => (fx (CanonicalHeights.overSpec le' σ)).1 P o, law := fun σ N inlInr_2 => ?_ },
    ⟨W, e.comp (algebraMap k' CanonicalHeights.Q), x, minpolyIdentity.sg, ⟨⟨_, le' rtImpl⟩, (hε _).trans (by push_cast; rfl)⟩, κ, c0, funext fun b => ?_⟩, rfl, rfl,
    fun γ p hp n f g => hEqvLam ⟨γ.1, bkImpl γ (fun P => f 8 P (by simpa using nd p hp n 3 0)) fun ζ => g _ ζ (nd p hp n 4 2)⟩ p hp (nd p hp n 5 2) f⟩
  · refine totalDegreeLeMul.trans ((Nat.mul_le_mul_left _ deg).trans (le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ q)))
    rw [mul_comm _ (16 * v ^ 2), ← mul_assoc _ (16 * v ^ 2), ← mul_assoc]
  · obtain ⟨U, ac, hU⟩ := lw _ (natDegreeEqQ _ (fx (CanonicalHeights.overSpec le' σ))) (32 * N) (mul_ne_zero (by norm_num) inlInr_2)
    exact ⟨U, ac, fun a o => fx' (CanonicalHeights.overSpec le_rfl σ) a _ (NatCastPosMemZmultiplesIffTheory.up (dvd_mul_right 32 _) o) (hU a (NatCastPosMemZmultiplesIffTheory.up (dvd_mul_right 32 N) o)),
      fun a o => hU a (NatCastPosMemZmultiplesIffTheory.up (dvd_mul_left N 32) o)⟩
  · have r : ThetaCharacteristics.K.mvPolynomialEqAeval b = existsEncArr (natDegreeEqEval b) := by ext <;> simp [ThetaCharacteristics.K.mvPolynomialEqAeval, existsEncArr, natDegreeEqEval]
    show ThetaCharacteristics.K.intermediateFieldInProof W (ThetaCharacteristics.K.mvPolynomialEqAeval b) = κ * e (algebraMap k' CanonicalHeights.Q (x b))
    rw [r, minpolyIdentity.polynomialMvPolynomial, hx]
