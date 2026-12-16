import P.PureShimuraBounds.SpreadingOutSubrings.Small2
import P.PureShimuraBounds.SpreadingOutSubrings.VecMulAddTransposeMap

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.C.J
open Matrix PureShimura PureShimura.IntegralLieConnections
open K (monoMvPolynomial)
open GradedRingModels (subgroupInProof SubgroupMatRangeMatData Is)
open M (inlEqPow submoduleAddSubmonoid)
theorem subMembershipInj (lv : PureShimura.F.CanonicalHeightsImpl) {T : subgroupInProof} {D : Dt} {o : SubgroupMatRangeMatData T D} {C : D.BaseBaseIsAlgebraicYData} {m : T.AlgebraicNumbersMatrixIntermediate} (is : Is o 1 C 3 m) {K : GaloisActionOnPoints.HasDerivAtCondition D} {μ : IdealMembershipIsOpenIsCompactData K}
    {ψ : T.F →+* μ.M} (prodEqZero : FrameCastCondition μ o m ψ) {x : T.X} (f : T.F) (z : ℂ) (h : Val m.Γ x f z) : SubMembershipSubmoduleCondition_2 (ψ f) := fun γ hγ π p => by
  have k : ∀ γ ∈ D.subMembership 3, D.Hom D (algebraMapIffMul γ) := fun γ h => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  obtain ⟨g, e⟩ := (o.inj.2 (algebraMapIffMul γ)).2 ⟨1, one_pos, k γ hγ, algebraMapIffMul γ⁻¹, k _ (inv_mem hγ), (L.idealIdentityIdentity γ).2, (L.idealIdentityIdentity γ).1,
    fun i j => ⟨by simp [algebraMapIffMul], by simp [algebraMapIffMul]⟩⟩
  exact P.pullSubringEq prodEqZero fullCondition_2 ((is.subMembership g).2 ⟨γ, hγ, by rw [Matrix.one_mul, Matrix.mul_one, e]; rfl⟩) (e ▸ p) h
theorem evalEqDerivation {F : ℕ → ℕ} (H : filterInProof_5 F) (lv : PureShimura.F.CanonicalHeightsImpl) (mvPolynomialMemP : M.CardAlgebraicIndependentCondition F) (en : M.GeneralPositionMatrixCondition F) (detLeVecCons : OneCoreCondition F) (zilberPinkHeightsIdentity : NumberFieldValuationSubringCondition_2 F) (zModIdentity_9 : GenNeBotCondition) (gb : SubtypeRowCondition)
    (kl : TraceCondition) : SubmonoidAlgebraicNumbersCondition (casesZero F) := by
  rintro T D o C m is R s E₀ K μ ψ a c smImpl coeffEqSign prodEqZero ⟨x₁, hx₁⟩ hc coeffIffRange v e v' e' l₁ l₂
  obtain ⟨totalDegreeIffEval, ms, x, g, finrankEqProd, xs, valuationLtIsAlgebraic⟩ := id smImpl
  obtain ⟨f, hf, pMemIdeal⟩ := detLeVecCons.1 T D o C m is R s E₀ K μ ψ a c smImpl coeffEqSign prodEqZero ⟨x₁, hx₁⟩ hc coeffIffRange v e v' e' l₁ l₂
  obtain ⟨a₀, hx⟩ := ((fullCondition_2 T).2.2 m s.m).1 a.hn x
  obtain ⟨c₀, hc₀, hMat_4⟩ := prodEqZero.co _ a₀
  obtain ⟨Q, w, b, ok, hasImpl, re, -, hw⟩ := gb T D o m K μ ψ _ a₀ c₀ x (subringInProof_95 T m.Γ x) prodEqZero hc₀ hMat_4 hx (fun _ => subringIffVal) s E₀ coeffEqSign
  obtain ⟨ξ, hξ⟩ := (mvPolynomialMemP T m R ms.1).2.1
  obtain ⟨ε, gp⟩ := existsSubgroup_5 hξ
  obtain ⟨π, pb, idealSpan⟩ := valIff T g
  obtain ⟨π', pl, matInProof_15⟩ := prodEqZero.pull g π pb
  have hSubalgebraEqOneSmul : a₀.subalgebraInProof ξ := one_smul T.G ξ ▸ subalgebraInProof_70 a₀ hξ hx 1
  obtain ⟨κ, complexInProof_30, valInProof_35, hκ⟩ := zilberPinkHeightsIdentity T m R ms.1 ξ ε gp D o K μ ψ _ a₀ a₀ c₀ c₀ g π' prodEqZero
    (fun b => ⟨(hc₀ b).1, (hc₀ b).1, fun f => ⟨(hc₀ b).2 f, (hc₀ b).2 f⟩⟩) pl valuationLtIsAlgebraic hSubalgebraEqOneSmul hSubalgebraEqOneSmul
  choose j hj using fun (u : submoduleInProof_6 s.m) k => detLeVecCons.1 T D o C m is R s E₀ K μ ψ a₀ c₀ smImpl coeffEqSign prodEqZero ⟨x, hx⟩ hc₀ hMat_4 (derivMemW u) u.2 (w k) (b k)
    ((List.length_filterMap_le _ _).trans_eq List.length_ofFn) (Nat.le_succ_of_le (hw k).1)
  obtain ⟨p, hp, isPrimeInProof_24⟩ := addSubmonoidIdentity_2 (ms.2 a₀.I)
  have l : R ≤ F R := (AckLeAckLtAckRightTheory.rBound_3 9 R).trans (H.g.le R)
  have lamIdentity : s.N ≤ R := (coeffEqSign.2.1.1.ge.trans (rank_le_width E₀)).trans totalDegreeIffEval
  have mvPolynomialInProof_10 : a₀.subalgebraInProof (g • x) := by
    obtain ⟨t, e⟩ := (o.im.2 x (g • x)).1 ((o.eqv g x).trans finrankEqProd.1).symm
    rw [subalgebraInProof_5.subalgebraInProof, e, matrixIffPow.1 (matrixInProof_593 a₀)]
    exact mul_ne_zero (pow_ne_zero _ t.ne_zero) hx
  have iso : D.subsemiringDep D (o.mat g) := by
    obtain ⟨d, -, hom, β, -, -, e1, -⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    exact ⟨P.rankEqN e1, rfl, hom⟩
  have hw' := fun i => And.intro (hw i).1 (hw i).2.1
  have r := small H prodEqZero hc₀ pl matInProof_15 (j := of j) zModIdentity_9 (modelInProof_7 ms.1 l) (lamIdentity.trans l) gp iso finrankEqProd (hMat_4 x hx) hx (subMembershipInj lv is prodEqZero) pb idealSpan
    (fun j => (hp j).imp fun _ h => ⟨AckLeAckLtAckRightTheory.matrixInProof_46 h.1 l, h.2⟩) isPrimeInProof_24 (fun j => AckLeAckLtAckRightTheory.subringMono (xs j) l)
    (recInProof_5.2 fun i => ((en T m R ms.1 _).2 (polynomialMonicXSubC (PureShimuraBounds.K.P.starIdentity ms.1.1) i)).1 ξ)
    (recInProof_5.2 fun i => (congrArg _ ((smulInvSmulEq g⁻¹ (m.z i) ξ).trans (by rw [inv_inv]; rfl))).mp (((en T m R ms.1 _).2 (valuationLtIsAlgebraic i)).1 ξ))
    ok re hw' (Y := of fun i j => (Q.c i * Q.c j).trace) (kl D K μ _ c₀ _ _ Q _ _ re).1 hj complexInProof_30 (valInProof_35 x hx mvPolynomialInProof_10) hκ
  have u := (monoMvPolynomial H.g (modelInProof_7 ms.1 l).1).up (Nat.zero_le 28)
  have t := SupMonoMaxSizeTheory.computableGtTail H.g H.r1 en H.fractionRingAlgebraMap zilberPinkHeightsIdentity kl ⟨modelInProof_7 ms.1 (l.trans u), fun I => (ms.2 I).imp fun _ h =>
    ⟨AckLeAckLtAckRightTheory.matrixInProof_46 h.1 (l.trans u), h.2⟩⟩ prodEqZero gp hc₀ hc hSubalgebraEqOneSmul (one_smul T.G ξ ▸ subalgebraInProof_70 a hξ hx₁ 1) ((lamIdentity.trans l).trans u) ok hasImpl re hw' r l₁ l₂ hf
    (pMemIdeal.imp fun _ h => ⟨h.1.trans u, h.2⟩)
  have z : F^[50] ((monoMvPolynomial H.g (modelInProof_7 ms.1 l).1).mvPolynomialInProof_3 28) ≤ casesZero F R :=
    (Function.iterate_add_apply F 50 29 R).ge.trans ((monoMvPolynomial H.g ms.1.1).up (i := 50 + 29) (j := 99))
  obtain ⟨d, le, Φ, fx, ⟨P', p1, p2⟩, q⟩ := t
  exact ⟨f, hf, d, le.trans z, Φ, fx, ⟨P', AckLeAckLtAckRightTheory.matrixInProof_46 p1 z, p2⟩, q⟩
end PureShimuraBounds.C.J
