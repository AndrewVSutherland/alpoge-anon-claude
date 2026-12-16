import P.InvariantKernelsAndNorms.FixedLocusForms.FactorialBound
import P.PureShimuraVarieties.AdelicGaloisAction.DenMapMulVec
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.ModCastBetaReduceTheory
open Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.AutomorphicForms.P PureShimura.FixedLocusForms.Bc SiegelModularVarieties.IntegralClosureBounds MvPolynomial
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 SecNilIsNilpotentSecData submoduleAddSubmonoid subgroupRingAut idealEqLog subgroupInProof_4 existsFderivContDiff Int AlgebraicIndependentIntermediate CardCondition PowLePowRightOneLeTwoCondition)
open AutomorphicForms (adjoinEqA cardEqT BasisAevalIdentityCondition)
variable {D : Dt} {κ κ' : Type} {β β' : ℝ}

theorem cardCondition_6 {x : κ → ℂ} {x' : κ' → ℂ} (h : CardCondition β x) (l : β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j) : CardCondition β' x' :=
  ⟨n, h.2.imp fun _ a => ⟨a.1, fun i => (e i).elim fun j q => q ▸ PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mono (a.2 j) l⟩⟩
theorem maxIdentity {M : ℕ} (p : 0 < M) (d : 3 ∣ M) : MatrixZModCondition D (D.subMembership M) (M ^ D.n ^ 2) := by
  haveI : NeZero M := ⟨p.ne'⟩
  have l : D.subMembership M ≤ D.subMembership 3 := Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  have e : D.subMembership M ⊓ D.subMembership 3 = (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker ⊓ D.subMembership 3 := Subgroup.ext fun γ =>
    and_congr_left fun i => ((canonicalHeights D M).1 γ).trans ((and_iff_right (subgroupEquiv_2 i)).trans (AdelicGaloisAction.expSymIffCastRingHom.trans (by
      rw [Matrix.map_one _ (map_zero _) (map_one _)]; exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩)))
  rw [MatrixZModCondition, ← Subgroup.inf_relIndex_right, e, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
  refine ⟨l, Nat.card_pos, (Nat.card_le_card_of_injective (β := Fin D.n → Fin D.n → ZMod M) (fun g => g.1.1)
    fun _ _ h => Subtype.ext (Units.ext h)).trans_eq ?_⟩
  simp [← pow_mul, pow_two]
theorem evalNeZero_5 : AevalIffDetCondition := fun evalIdentityGen factorialBound_4 D₀ y₀ t₀ C n => by
  obtain ⟨c₁, ⟨w₀, η⟩, ⟨finsuppStrictBound, hValuePos_3⟩, h1⟩ := evalIdentityGen D₀ y₀ t₀ C n
  obtain ⟨_, _, _, _, _, _, C'⟩ := C
  obtain ⟨c₂, _, -, h2⟩ := factorialBound_4 η hValuePos_3 D₀ y₀ t₀ C'.cut n
  obtain ⟨a₁, p1⟩ : PbImpl fun W => W + (W + W ^ n ^ 2) ^ c₂ := by pb
  obtain ⟨a₂, p2⟩ : PbImpl fun W => (W ^ a₁ + (W + W ^ a₁ + (W ^ a₁) ^ c₂) ^ c₁ + 2) ^ c₂ := by pb
  beta_reduce at p1 p2
  refine ⟨a₁ + a₂, w₀, finsuppStrictBound, fun D ι X t s hn b E M w B m0 maxLeMaxRightMap ⟨k, hk⟩ => ?_⟩
  have k1Impl : k ≤ w := hk ▸ Nat.le_mul_of_pos_left k finsuppStrictBound
  have q : ∀ W, X + M + w + 2 ≤ W → W + (X + M ^ D.n ^ 2 + w + 2) ^ c₂ ≤ W ^ a₁ := fun W l => le_trans (by
    have : M ^ D.n ^ 2 ≤ W ^ n ^ 2 := by gcongr <;> omega
    exact Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) _) _) (p1 W (by omega))
  obtain ⟨W, hW⟩ : ∃ W, W = X + M + w + B + 2 := ⟨_, rfl⟩
  have q1Impl := q W (by omega)
  obtain ⟨F, hF⟩ := h1 D ι X t s hn b E M k (W ^ a₁) ((W ^ a₁) ^ c₂) m0 maxLeMaxRightMap
  obtain ⟨r, z, w', v, z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts, connInProof⟩ := h2 D ι X t s hn b E _ _ _ w _ F (maxIdentity m0 maxLeMaxRightMap) (by omega) (by positivity) (hk ▸ hF)
  refine ⟨r, z, w', v, z1Impl, ⟨fun i => arithmeticActionIff.1 (z2Impl.1 i), fun f h => z2Impl.2 f (arithmeticActionIff.2 h)⟩, powMemAddSubmonoid.trans ((Nat.le_add_left _ _).trans
    ((q _ le_rfl).trans (Nat.pow_le_pow_right (by omega) (by omega)))), finCasesExacts, fun l y u e x v0 z0 =>
      cardCondition_6 (connInProof l y (infLeInfFilterIdentityLe u (by omega)) e (impGcongrSubset x (by omega)) v0) ?_ z0 fun i => ⟨some i, rfl⟩⟩
  have : (W ^ a₁ + (X + M + k + W ^ a₁ + (W ^ a₁) ^ c₂ + 2) ^ c₁ + 2) ^ c₂ ≤ (X + M + w + B + 2) ^ (a₁ + a₂) :=
    hW ▸ le_trans (by gcongr (_ + ?_ ^ _ + _) ^ _; omega) ((p2 W (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  exact mod_cast this

end PureShimura.FixedLocusForms.ModCastBetaReduceTheory
