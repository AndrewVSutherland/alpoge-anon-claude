import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.ArithmeticAction2
import P.EffectiveAbelianVarieties.RiemannForms.FlatLeCard
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubmoduleLePow
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbersIdentity
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.PIdentity
import P.EffectiveAbelianVarieties.AnalyticCones.FinInf
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ExistsDotProduct
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.SubmoduleSubgroupCondition_2
open AlgebraicNumberSetting AllData ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Module
variable {K M : snocLast} {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g l h : ℕ}

theorem detIdentity_2 [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : AllData.dim A = g) : ∃ (k : snocLast) (_ : NumberField k) (le : K ≤ k),
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * (finrank ℚ K * 16) ∧ ∀ γ : DualCondition k, ThetaConstants.repEqZero.subgroupRingAut A ε (AlgebraicNumberSetting.finrankBound le γ) := by
  have one : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, logInProof_16, -⟩ := BotLtDvdMulTheory.zIdentity_5 (K := K) (by norm_num) one
  have h8Impl : 8 ≠ 0 := by norm_num
  have fin := E3.nsmulAddMonoidHomInProof ChartsAndUniformization.finInf A h8Impl
  obtain ⟨K₂, i, le₂, logSubmatrixDet, hSpecMapEqCover⟩ := BotLtDvdMulTheory.yIdentity_2
    ((DistribMulAction.toAddMonoidEnd (DualCondition K) (AllData.MatrixMvPolynomialMatrixZeroLocus A)).comp (AlgebraicNumberSetting.finrankBound le₁)) fin (d ▸ (ChartsAndUniformization.finInf _ A _ h8Impl).2.le)
    ((E3.pIdentity_2 fin).imp fun S k γ => k (AlgebraicNumberSetting.finrankBound le₁ γ))
  exact ⟨K₂, i, le₁.trans le₂, logSubmatrixDet.trans (Nat.mul_le_mul_left _ logInProof_16), fun γ =>
    ⟨(hSpecMapEqCover (AlgebraicNumberSetting.finrankBound le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩⟩

theorem subMembership {X : Ab M e ε (Fin g)} {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} {W : Matrix (Fin h) (Fin h) ℂ}
    {φ : Fin 8 → ZmultiplesCarrier (Fin h) →ₗ[ℚ] ZmultiplesCarrier (Fin g)} (z : subfieldInProof_2 X π W φ l) {k : snocLast} [NumberField k] (le : K ≤ k)
    (H : ∀ (γ : DualCondition k) a, ∃ a', (∀ i, AlgebraicNumberSetting.finrankBound le γ • π (φ i a) = π (φ i a')) ∧ (a ∈ ChartsAndUniformization.submoduleInProof_19 _ → a' ∈ ChartsAndUniformization.submoduleInProof_19 _)) :
    ∃ (k' : snocLast) (_ : NumberField k') (le' : k ≤ k'), finrank ℚ k' ≤ (32 ^ (2 * h)).factorial * finrank ℚ k ∧
      ∀ (γ : DualCondition k') a a', 32 • a ∈ ChartsAndUniformization.submoduleInProof_19 _ → (∀ i, AlgebraicNumberSetting.finrankBound (le.trans le') γ • π (φ i a) = π (φ i a')) → a' - a ∈ ChartsAndUniformization.submoduleInProof_19 _ := by
  obtain ⟨w, hw⟩ := FactorialMulFactorialDvdFactorialTheory.arithmeticActionImpl ((DistribMulAction.toAddMonoidEnd (DualCondition K) (Fin 8 → AllData.MatrixMvPolynomialMatrixZeroLocus A)).comp (AlgebraicNumberSetting.finrankBound le))
    (AddMonoidHom.mk' (fun a i => π (φ i a)) fun a b => funext fun i => by rw [map_add, map_add]; rfl) (ChartsAndUniformization.submoduleInProof_19 _)
    (fun a o => z.low a fun i => congrFun o i) fun γ a => (H γ a).imp fun a' q => ⟨funext q.1, q.2⟩
  have h32 : 32 ≠ 0 := by norm_num
  have fin := E3.nsmulAddMonoidHomInProof ChartsAndUniformization.finInf A (mul_ne_zero z.iso.ne h32)
  obtain ⟨S, hS⟩ := E3.pIdentity_2 (X := A) (s := {P | (l * 32) • P = 0}) fin
  obtain ⟨k', i, le', deg, fx⟩ := BotLtDvdMulTheory.yIdentity_2 w (submoduleLePow_4 h32).1 (submoduleLePow_4 h32).2 ⟨S, fun γ f y o => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    have m : 32 • a ∈ ChartsAndUniformization.submoduleInProof_19 _ := (QuotientAddGroup.eq_zero_iff _).1 o
    refine hw γ a a (funext fun i => hS (AlgebraicNumberSetting.finrankBound le γ) f (π (φ i a)) ?_)
    have := z.up _ m i
    rw [map_nsmul, map_nsmul, map_nsmul, ← mul_smul] at this
    exact this⟩
  refine ⟨k', i, le', deg, fun γ a a' m q => QuotientAddGroup.eq_iff_sub_mem.1 ?_⟩
  exact (hw (AlgebraicNumberSetting.finrankBound le' γ) a a' (funext q)).symm.trans
    ((fx (AlgebraicNumberSetting.finrankBound le' γ)).1 γ.2 a ((QuotientAddGroup.eq_zero_iff (32 • a)).2 m))
end CanonicalHeights.P.SubmoduleSubgroupCondition_2

open AlgebraicNumberSetting Module in
theorem CanonicalHeights.P.matrixIdentity_63 (t : CanonicalHeights.FactorialAckCondition) (canonicalHeights_15 : CanonicalHeights.ElimInrEmbeddingCondition) (factorialBoundIdentity : CanonicalHeights.NumberFieldSubringCondition_4) (sh : Arithmetic.AbelianHeights.Dual.AlgebraicNumbersSubfieldCondition) : CanonicalHeights.ElimInrGroundCondition := by
  intro K _ A m c
  have e : CanonicalHeights.Q →+* ℂ := (IsAlgClosed.lift : CanonicalHeights.Q →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  obtain ⟨y, Ω, j, Λ, u, em⟩ := canonicalHeights_15 K A m c e
  obtain ⟨M, i, X, π, rfl, b, analyticAtGtPolynomial⟩ := factorialBoundIdentity K (CanonicalHeights.avImpl A) e ε _ Ω j hε em.tr
  obtain ⟨W, φ, l, z, natDegreeEqQ, s⟩ := sh K M _ e ε _ X π b
  obtain ⟨κ, θ, minpolyIdentity, lw⟩ := z.castGtNeSec
  obtain ⟨k, _, le, deg, fx⟩ := SubmoduleSubgroupCondition_2.detIdentity_2 hε em.tr.dim
  obtain ⟨k', _, le', totalDegreeLeMul, fx'⟩ := SubmoduleSubgroupCondition_2.subMembership z le fun γ a => by
    obtain ⟨N, inlInr_2, hN⟩ := ChartsAndUniformization.PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    obtain ⟨U, ac, hU⟩ := lw _ (natDegreeEqQ _ (fx γ)) N inlInr_2
    exact ⟨U a, hU a hN, ac.1 a⟩
  refine ⟨{ e := e, ε := ε, M := M, k := k', X := X, y := y, j := j, Λ := Λ, u := u, π := π, W := W, φ := φ, l := l, κ := κ,
            θ := θ, existsNumberFieldFinrank := i, emb := em, analyticAtGtPolynomial := analyticAtGtPolynomial, un := z, mvPolynomialDvdAeval := s, minpolyIdentity := minpolyIdentity, le := le.trans le',
            fd := ⟨inferInstance, ?_⟩, fix := fun σ P o => (fx (CanonicalHeights.overSpec le' σ)).1 P o, law := fun σ N inlInr_2 => ?_ }⟩
  · have q := (FactorialMulFactorialDvdFactorialTheory.size A.dim _ (t.2.1 0 A.dim)).trans (t.2.2.1 0 A.dim _ le_rfl)
    refine totalDegreeLeMul.trans ((Nat.mul_le_mul_left _ deg).trans (le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ q)))
    rw [mul_comm _ 16, ← mul_assoc _ 16, ← mul_assoc]
  · obtain ⟨U, ac, hU⟩ := lw _ (natDegreeEqQ _ (fx (CanonicalHeights.overSpec le' σ))) (32 * N) (mul_ne_zero (by norm_num) inlInr_2)
    refine ⟨U, ac, fun a o => fx' (CanonicalHeights.overSpec le_rfl σ) a _ o (hU a ?_), fun a o => hU a ?_⟩
    · rw [mul_comm 32 N, mul_smul]
      exact nsmul_mem o N
    · rw [mul_smul]
      exact nsmul_mem o 32
