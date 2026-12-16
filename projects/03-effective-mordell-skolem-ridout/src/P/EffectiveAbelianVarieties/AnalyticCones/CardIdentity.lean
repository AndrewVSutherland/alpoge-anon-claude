import P.EffectiveAbelianVarieties.AnalyticCones.QuotientAddGroupMkSurjective
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AevalIff
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.ExistsMvPolynomialTotalDegree
import P.EffectiveAbelianVarieties.EtaleCoordinates.PIdentity
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.CastGtNeSec

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module
noncomputable section
namespace ThetaConstants.repEqZero

variable {K M L : snocLast} [NumberField K] [NumberField M] [NumberField L] {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ}
  {ε : ℚ → AlgebraicNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier (Fin g)}

theorem subfieldInProof_2.cardIdentity (z : subfieldInProof_2 X π W φ l) (le : K ≤ L) (f : ∀ γ : DualCondition L, KInProof ε π φ (AlgebraicNumberSetting.finrankBound le γ)) :
    ∃ Y : Ab L e ε n, Y.Ω = W ∧ (∀ γ (a a' : ZmultiplesCarrier n),
      (∀ i, AlgebraicNumberSetting.finrankBound le γ • π (φ i a) = π (φ i a')) → Y.Φ γ a = a') ∧
      ∀ m, PrimeAlgebraicNumbersCondition (fun (γ : DualCondition K) (P : AllData.MatrixMvPolynomialMatrixZeroLocus A) => γ • P) m → PrimeAlgebraicNumbersCondition (fun γ => Y.Φ γ) m := by
  classical
  obtain ⟨c, θ, minpolyIdentity, law⟩ := z.castGtNeSec
  let w : DualCondition L →* AddMonoid.End (AllData.MatrixMvPolynomialMatrixZeroLocus A) :=
    (DistribMulAction.toAddMonoidEnd (DualCondition K) (AllData.MatrixMvPolynomialMatrixZeroLocus A)).comp (AlgebraicNumberSetting.finrankBound le)
  let ρ : ι → ZmultiplesCarrier n →+ AllData.MatrixMvPolynomialMatrixZeroLocus A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, inlInr_2, hN⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    obtain ⟨U, -, u⟩ := law _ (f γ) N inlInr_2
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ ChartsAndUniformization.submoduleInProof_19 n := z.low
  have up : ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 n, ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := existsAddMonoidEnd w ρ (ChartsAndUniformization.submoduleInProof_19 n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, natDegreeBound⟩ := ComplexTori.T.GcdPosOfPosLeftGcdDvdLeftTheory.zMemRange (r := 2) l z.iso.ne
  have fx : ∀ γ : DualCondition L, (∀ (j : ℕ) (P : AllData.MatrixMvPolynomialMatrixZeroLocus A), 2 ^ j • P = 0 → AlgebraicNumberSetting.finrankBound le γ • P = P) →
      ∀ j, quotientAddGroupMkSurjective Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (xEqZero_14 (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := natDegreeBound
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have avImpl : AlgebraicNumbersAddMonoidEndData ε θ Φ := by
    refine leftNeZeroOfMulInjective minpolyIdentity ⟨fun γ N inlInr_2 => ?_, fun N inlInr_2 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N inlInr_2
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : toLexInProof n N × ι => ThetaConstants.subgroupRingAut.pIdentity_18 (ρ x.2 (natDegreeEqEval x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := ChartsAndUniformization.NatCastPosMemZmultiplesIffTheory.subMembership_4 inlInr_2 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (AlgebraicNumberSetting.finrankBound le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.factorialBoundIdentity.existsMvPolynomialTotalDegree.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, avImpl, minpolyIdentity⟩, rfl, hΦ, fun m u p _ i γ lt fr N y nd hy => ?_⟩
  have pp : p.Prime := Fact.out
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : ZmultiplesCarrier n ⧸ ChartsAndUniformization.submoduleInProof_19 n) = x • (p ^ s • a : ZmultiplesCarrier n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u p i (AlgebraicNumberSetting.finrankBound le γ) lt fr (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end ThetaConstants.repEqZero

end
