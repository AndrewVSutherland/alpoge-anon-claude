import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.Tower
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.MaxLeFinitePlace
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe3
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ForallImpCoe2
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe5
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpSynthInstance
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.MatrixSubring
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.hMap_24
open Matrix TraceFormEmbeddings ModCastBetaReduceTheory
open W (aevalIff_2 matrixInProof_6 subgroupInProof_4 subgroupRingAut DenMatrixCondition IsStarProjectionCondition PrimeMatrixCondition)
open InvariantKernel (TrdegOverCondition submonoidInProof_4 KInProof isAlgebraicIff SubmoduleMvPolynomialCondition_2 MatrixSubringCondition_14)
variable {m X Y B : ℕ} {D D₀ : Dt} {ρ : Fin D.n → FlipCondition m ℚ} {ψ a : FlipCondition m ℚ} {z : FlipCondition m ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {e : Fin 2 → FlipCondition m ℚ}
  {y : MatrixMvPolynomialCondition D.n ℝ} {q : ℚ} {α : FlipCondition D.n ℚ} {γ : memPts D.n} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ}
theorem powBoundInProof_1403 (C : ℕ) : ∃ (u : ℕ → ℕ), PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 C) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 3) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => C ≤ c ∧ Monotone u ∧ (∀ Y, C ≤ u Y ∧ Y + Y ≤ u Y ∧ Y * (Y * Y) * Y ≤ u Y ∧
    u (u (u (u Y))) ≤ (Y + 2) ^ c) ∧ ∀ {A Y c'}, A ≤ Y + Y → c' ≤ C → (A + 2) ^ c' ≤ u Y := by
  have p : ∀ {Y Y' a : ℕ}, Y' ≤ (Y + 2) ^ a → (Y' + Y' + 2) ^ (C + 4) ≤ (Y + 2) ^ ((a + 2) * (C + 4)) := fun {Y Y' a} h => by
    have : 0 < (Y + 2) ^ a := by positivity
    rw [pow_mul, pow_add (Y + 2) a]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (Y * Y), Nat.zero_le ((Y + 2) ^ a * (Y * Y + 4 * Y))]) _
  refine ⟨fun Y => (Y + Y + 2) ^ (C + 4), ((((1 + 2) * (C + 4) + 2) * (C + 4) + 2) * (C + 4) + 2) * (C + 4), ?_, fun a b h => Nat.pow_le_pow_left (by omega) _, fun Y => ⟨le_trans (by omega) (Bc.bLePow_2 _ _),
    le_trans (by omega) (Nat.le_self_pow (by omega) _), le_trans ?_ (Nat.pow_le_pow_right (i := 4) (by omega) (by omega)),
    p (p (p (p (a := 1) (by rw [pow_one]; omega))))⟩, fun h k => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  · exact le_trans (le_of_eq (by ring)) (Nat.pow_le_pow_left (show Y ≤ _ by omega) 4)
theorem replaceInProof (withLpEqStar : SubsemiringDepCoprimeCondition) (subIsSymm : MatrixSubringCondition_14) (evalIdentity_4 : MatrixPosDefCondition_3) (normLeC : MatrixDepGtCondition_3) (mvPolynomialEqT : MvPolynomialTopCondition_145) (pairPos : MatrixMvPolynomialCondition_17) (mulEqPow_2 : SubalgebraEndCondition_2) (uniformPoints_10 : MatrixSubringCondition_23) (mapMapEvalEq : MvPolynomialTopCondition_25) (mvPolynomialBound_2 : MulLeftRightNsmulMemTheory.CutOutInWeightMatrixCondition_2) :
    AddSubgroupMatrixCondition_7 := by
  intro D₀ y₀ t₀ cr
  obtain ⟨m₀, ρ₀, matrixInProof_953, a₀, z₀, e₀, existsMvPolynomialIdeal, hValuePos_27, sub⟩ := PureShimuraBounds.SizeBounds.existsRelativeInequalityAt_6 cr
  choose H φ₀ c₀ y' s₀ h1 h2 hAevalEqDFunLike H₁ φ₁ c₁ e₁ h4 h5 h6Impl h7 hCardEqPolynomialIdentity using sub
  replace hValuePos_27 := hValuePos_27.le
  replace hAevalEqDFunLike := fun i => (hAevalEqDFunLike i).le
  replace hCardEqPolynomialIdentity := fun i j => (hCardEqPolynomialIdentity i j).le
  refine .intro ⟨H, φ₀, c₀, y', s₀, fun i => ⟨h1 i, h2 i, fun j => ⟨_, _, _, h4 i j⟩⟩⟩ (b := PureShimuraBounds.SizeBounds.IteratedSizeBoundAt.mono (j := 0) ⟨fun R s i =>
    ⟨hAevalEqDFunLike i R s.2, fun j => ⟨R, le_rfl, _, _, _, h4 i j, (hCardEqPolynomialIdentity i j R s.2).1⟩⟩⟩ (Nat.zero_le _)) fun n => ?_
  have hValuePos_30 : PureShimuraBounds.SizeBounds.Bd ((PureShimuraBounds.SizeBounds.AevalMatrixCondition D₀ y₀ t₀).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)) (PureShimuraBounds.SizeBounds.Zd ρ₀ matrixInProof_953 a₀ y₀ z₀ t₀ e₀) 0 := ⟨fun R s => hValuePos_27 R s.1.2⟩
  have gcdInProof_2 : PureShimuraBounds.SizeBounds.Bd ((PureShimuraBounds.SizeBounds.AevalMatrixCondition D₀ y₀ t₀).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)) (PureShimuraBounds.SizeBounds.subringInProof_5 m₀) 0 := ⟨fun R s => (hValuePos_27 R s.1.2).2.1⟩
  obtain ⟨c1, q, normLeC⟩ := normLeC _ _ _ _ _ _ _ _ _ existsMvPolynomialIdeal (evalIdentity_4 _ _ _ _ _ _ _ _ _ existsMvPolynomialIdeal) n
  obtain ⟨η, hValuePos_3, pairPos⟩ := pairPos _ _ _ _ _ _ _ _ _ existsMvPolynomialIdeal
  obtain ⟨c2, _, -, mapMapEvalEq⟩ := mapMapEvalEq _ _ _ existsMvPolynomialIdeal.cut n
  choose c3Impl hzInProof_3 mvPolynomialEqT using fun m => (mvPolynomialEqT n m).ex
  choose ofNatCond hImpIdentity uniformPoints_10 using fun m => (uniformPoints_10 m).ex
  choose ofNatCond_2 matrixSubring_41 subIsSymm using fun m => (matrixSubring_18 subIsSymm m).ex
  choose dvdRflAlg hRelativeInequalityAtIdentity mvPolynomialBound_2 using fun i j => (mvPolynomialBound_2 _ _ _ _ _ _ _ _ _ i _ _ _ _ _ j _ _ _ _ existsMvPolynomialIdeal (h1 i) (h2 i) (h4 i j) (h5 i j) (h6Impl i j) (h7 i j) n).ex
  replace hRelativeInequalityAtIdentity : ∀ i j, PureShimuraBounds.SizeBounds.Bd ((PureShimuraBounds.SizeBounds.AevalMatrixCondition D₀ y₀ t₀).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)) (PureShimuraBounds.SizeBounds.subringInProof_5 (dvdRflAlg i j)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 72) := fun i j => ⟨fun R s => (hRelativeInequalityAtIdentity i j).le R
    ⟨hValuePos_27 R s.1.2, (hAevalEqDFunLike i R s.1.2).1, (hAevalEqDFunLike i R s.1.2).2.2.1, (hCardEqPolynomialIdentity i j R s.1.2).1.1, (hCardEqPolynomialIdentity i j R s.1.2).1.2.1, (hCardEqPolynomialIdentity i j R s.1.2).2, s.2⟩⟩
  obtain ⟨C, hC⟩ := PureShimuraBounds.SizeBounds.NcardLeNcardElimNoneTheory.maxLeFinitePlace ((PureShimuraBounds.SizeBounds.AevalMatrixCondition D₀ y₀ t₀).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 73) (fun x : Fin (m₀ * n + 1) × Fin 2 × Fin 2 =>
    c1 + c2 + c3Impl x.1 + ofNatCond x.1 + ofNatCond_2 x.1 + dvdRflAlg x.2.1 x.2.2 + (2 * (x.1 * (1 + x.1) + x.1) + 6) + 8 * x.1) fun _ => inferInstance
  obtain ⟨u, c, Cc, finsuppAntidiagIffDegree, u1, primrecGtUnpair⟩ := powBoundInProof_1403 C
  refine ⟨c, q, η, hValuePos_3, fun D ι X t B s l toAffinePoint ex => ?_⟩
  clear hValuePos_27 hAevalEqDFunLike hCardEqPolynomialIdentity hValuePos_30 gcdInProof_2 hzInProof_3 hImpIdentity matrixSubring_41 hRelativeInequalityAtIdentity
  obtain ⟨m, ρ, ψ, a, z, e, R, prodEqZero⟩ := normLeC D ι X t s l toAffinePoint ex
  replace hC := fun i j => hC (⟨m, Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero fun z => existsMvPolynomialIdeal.cut.existsMvPolynomialIdeal.1.1
    (funext fun i => (i.cast z).elim0))).trans (prodEqZero.elim fun _ k => k.2.le.trans (Nat.mul_le_mul_left _ l)))⟩, i, j)
  have hc := hC 0 0
  simp only at hC hc
  obtain ⟨-, -, fderivEqAdd, mapMapEvalEq⟩ := mapMapEvalEq D ι X t s l toAffinePoint ex
  have y1Impl := (u1 (X + B)).2.1
  have y2 := (u1 (u (X + B))).2.1
  have hRLeY := (u1 (u (u (X + B)))).2.1
  have maxInProof := (u1 (u (X + B))).1
  have fin : ∀ T {k}, k ≤ C → (u (u (u (X + B))) + 2) ^ k ≤ (X + B + T + 2) ^ c := fun T k h => (primrecGtUnpair (Nat.le_add_right _ _) h).trans
    ((finsuppAntidiagIffDegree (finsuppAntidiagIffDegree (finsuppAntidiagIffDegree (finsuppAntidiagIffDegree (Nat.le_add_right _ T))))).trans (u1 _).2.2.2)
  replace R := impMatrix_3 R (primrecGtUnpair (Y := X + B) (by omega) (by omega))
  replace prodEqZero := impInProof_13 prodEqZero (primrecGtUnpair (Y := X + B) (by omega) (by omega))
  replace toAffinePoint := impOfNatLe_3 toAffinePoint (show X ≤ u (X + B) by omega)
  have p := R.pair.1
  obtain ⟨-, -, hCut_2, hCut⟩ := mvPolynomialEqT m D _ _ _ _ _ _ _ _ _ l R
  obtain ⟨w, w1Impl, mulEqPow_2⟩ := (mulEqPow_2 n m).choose_spec D _ _ _ _ _ _ _ _ _ l R fderivEqAdd
  obtain ⟨g', idealIdentity, σ, Z, z1Impl, uniformPoints_10⟩ := uniformPoints_10 m ψ a _ w p.cm.1 p.cm.2.1 p.cm.2.2.1 p.cm.2.2.2.1 R.den.2.1 R.den.2.2.1 R.den.2.2.2.1
    R.den.2.2.2.2.1 w1Impl ⟨_, psImpl R R.cut.2.1, (aMembership R R.cut.2.1).trans (mul_neg _ _)⟩
  obtain ⟨g, hg⟩ := evenRank (p.inv 0).2.2.2.1 p.cm.1 p.cm.2.1 (p.inv 0).2.2.2.2.1
  have rk : ∀ i, (e i).rank = 2 * g := Fin.forall_fin_two.2 ⟨by omega, by rw [← p.cross.1]; omega⟩
  have linearMapProd := rank_le_width (e 0)
  choose α hα using fun i => existsSubmoduleAnalyticAt withLpEqStar s B (t i)
  have key : ∀ i l, KInProof D B (t i) l → ∃ e' S S', subringInProof_7 ρ ψ a (matrixInProof_6 (α i l)) (e i) e' ∧ DenMatrixCondition (u (u (X + B))) e' ∧ (∀ γ ∈ D.subMembership 3,
      isAlgebraicIff γ * α i l * t i * (α i l)⁻¹ = α i l * t i * (α i l)⁻¹ * isAlgebraicIff γ → subringInProof_7 ρ ψ a (matrixInProof_6 (isAlgebraicIff γ * α i l)) (e i) e') ∧
      subringInProof ρ ψ a e' z e (aevalIff_2 ι y₀) q i l ∧ repEqZero (g := g + g') (g' := g') ψ e' S S' ∧ TrdegOverCondition (u (u (u (X + B)))) S ∧ TrdegOverCondition (u (u (u (X + B)))) S' :=
    fun i l h => by
    obtain ⟨e', b1Impl, b2Impl, b3Impl⟩ := hCut_2 B _ i (hα i l h).1
    have o := ((mapMapEvalEq i).2.2.2.2 B l h).1
    have V := mvPolynomialInProof_3 R (hα i l h).1 (hα i l h).2.1 ⟨⟨isUnit_det_of_right_inverse (Bc.secEqProd o).e, (Bc.secEqProd o).h⟩, o.2.2.2⟩ b1Impl
    replace b2Impl := submoduleMatrixNoethLe b2Impl (primrecGtUnpair (Y := u (X + B)) (by omega) (by omega))
    obtain ⟨S, S', F, d, d'⟩ := subIsSymm m ψ e' g g' _ p.cm.1 p.cm.2.1 (submoduleMatrixNoethLe R.den.2.1 (by omega)) (submoduleMatrixNoethLe R.den.2.2.1 (by omega)) b2Impl V.id.1
      V.id.2.1 (V.id.2.2.2.trans (rk i))
    exact ⟨e', S, S', b1Impl, b2Impl, b3Impl, V, F, submoduleMatrixNoethLe d (primrecGtUnpair (by omega) (by omega)), submoduleMatrixNoethLe d' (primrecGtUnpair (by omega) (by omega))⟩
  choose! e' S S' k1Impl k2Impl k3 V F k4 k5 using key
  refine ⟨g + g', by omega, α, fun i l k => polynomialMvPolynomial (S i l) (S' i l) (ρ k, 0), fun i l => aevalIdentity_46 ρ z (S i l) (S' i l) (σ i), fun l T x h k => ?_,
    fun i l h => ⟨(hα i l h).1, (hα i l h).2.1, ?_, fun γ existsCastSubmatrix T y f k => ?_, fun H' φ ι' s' B' j l' b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow phiInProof => ?_⟩⟩
  · have hx : ∀ i, x ∈ subgroupRingAut D (matrixInProof_6 (l i)) := fun i => ⟨k.1.1.1, k.2.1 i⟩
    have r := pairPos D ι _ t m ρ ψ a z e q toAffinePoint ex R prodEqZero B T (fun i => α i (l i)) l (fun i => e' i (l i)) x
      (fun i => ⟨(hα i _ (h i)).1, (hα i _ (h i)).2.1, k1Impl i _ (h i)⟩) k
    choose f f1 using fun i => ((V i _ (h i)).mv x (hx i)).1
    obtain ⟨φ, φ', a1, a2, a3, a4Impl, ackBound_2⟩ := uniformPoints_10 _ _ (fun i => e' i (l i)) _ (psImpl R k.1.1.1) (commuteInProof_7 p (.refl _) (commuteElimCard p x).symm).symm
      (addIff_9.1 (matrixInProof_424 p x)) (fun i => let ⟨_, b, c, d, _⟩ := (V i _ (h i)).mv x (hx i); let ⟨b', c', d', _⟩ := (V i _ (h i)).id
        ⟨b', c', d', k2Impl i _ (h i), c.symm, b, d⟩) (by rw [(V _ _ (h 0)).id.2.2.2, (V _ _ (h 1)).id.2.2.2, rk, rk]) r (mulEqPow_2 f _ x f1 r)
    have eeImpl : ∀ i, fromBlocks (e' i (l i)) 0 0 (1 : SiegelModularVarieties.matrixSymplecticGroup g' ℚ) * fromBlocks (e' i (l i)) 0 0 1 = fromBlocks (e' i (l i)) 0 0 1 :=
      fun i => by simp [fromBlocks_multiply, (V i _ (h i)).id.1]
    have b := primrecGtUnpair (A := u (X + B) + u (u (X + B))) (Y := u (u (X + B))) (c' := ofNatCond m) (by omega) (by omega)
    refine ⟨_, matrixIdentity_177 R (V _ _ (h 0)) (F _ _ (h 0)) (z1Impl 0).1 (V _ _ (h 1)) (F _ _ (h 1)) (z1Impl 1).1 (hx 0) (hx 1) (k4 _ _ (h 1)) (k5 _ _ (h 0))
      (submoduleMatrixNoethLe a1 b) a2 (by rw [a3, ← mul_assoc, ← mul_assoc, eeImpl]) (by rw [a3, mul_assoc, eeImpl]) a4Impl ?_
      (ackBound_2.trans (by exact_mod_cast b)) (fin T (by omega))⟩
    rw [castAddInProof_2, mul_assoc, mul_nonsing_inv_cancel_left _ _ (by
      rw [det_fromBlocks_zero₂₁, ← J_transpose, det_transpose]; exact p.cm.2.1.isUnit.mul (isUnit_det_J _ _))]
  · obtain ⟨oneMemPow, powBoundInProof, oneBound⟩ := (mapMapEvalEq i).2.2.2.2 B l h
    have := primrecGtUnpair (A := X + B) (Y := X + B) (c' := c2) (by omega) (by omega)
    have b := primrecGtUnpair (A := u (X + B)) (Y := u (u (X + B))) (c' := ofNatCond m) (by omega) (by omega)
    exact comapIffValuation R (V i l h) (F i l h) (z1Impl i).1 ⟨oneMemPow, powBoundInProof, submoduleMatrixNoethLe oneBound (by omega)⟩ (k4 i l h) (k5 i l h) (by omega) (z1Impl i).2.1
      (fun A v => ⟨((z1Impl i).2.2 A v).1.trans (by exact_mod_cast b), ((z1Impl i).2.2 A v).2⟩) (fin 0 (by omega))
  · have h' := matrixMulIdentity InvariantKernel.A.mvPolynomialIdentity_8 withLpEqStar s existsCastSubmatrix h
    obtain ⟨γ', m', v⟩ := (hα i l h).2.2 γ existsCastSubmatrix
    obtain ⟨A, a1, a2, a3, a4Impl⟩ := hCut γ existsCastSubmatrix
    have o := Bc.projectiveVarieties (hα i _ h').1.1
    have b := primrecGtUnpair (A := u (X + B)) (Y := u (X + B)) (c' := c3Impl m) (by omega) (by omega)
    have := k3 i _ h' γ' m' (by
      rw [← (hα i _ h').2.1, mul_assoc _ (α i _) _⁻¹, o, mul_one, ← v, mul_assoc (isAlgebraicIff γ) (α i l), ← (hα i l h).2.1, ← mul_one (isAlgebraicIff γ'), ← o,
        ← mul_assoc (isAlgebraicIff γ'), ← v]
      simp only [mul_assoc, ← mul_assoc (isAlgebraicIff γ⁻¹), (invEqRightInvSubMembershipEq γ).2, one_mul])
    rw [← v, matrixIdentity_125] at this
    have hy := arithmeticActionMemMatrix existsCastSubmatrix (show y ∈ subgroupRingAut D (matrixInProof_6 l) from ⟨k.1, f⟩)
    rw [← aevalIffEqArithmeticAction] at hy ⊢
    exact gam R (V i l h) (F i l h) (z1Impl i).1 (V i _ h') (F i _ h') ⟨k.1, f⟩ hy (k4 i _ h') (k5 i l h) (submoduleMatrixNoethLe (k2Impl i l h) (by omega)) a1
      ((add_le_add_left a2 _).trans (by exact_mod_cast (by omega : (u (X + B) + 2) ^ c3Impl m + (g' + g') ≤ u (u (u (X + B)))))) a3
      (fun x => (a4Impl x).trans (by rw [← aevalIffEqArithmeticAction]; rfl)) (k1Impl i l h) this (fin T (by omega))
  obtain ⟨d₀, d0, d1, mvPolynomialBound_2⟩ := mvPolynomialBound_2 i j D ι (u (u (X + B)) + B') t m ρ ψ a z e q _ l _ H' φ ι' s' l' ‹_› (impOfNatLe_3 toAffinePoint (by omega)) ex
    (impMatrix_3 R (by omega)) (impInProof_13 prodEqZero (by omega)) ⟨(hα i l h).1.1, (hα i l h).1.2.1, submoduleMatrixNoethLe (hα i l h).1.2.2 (by omega)⟩ (hα i l h).2.1
    (k1Impl i l h) (submoduleMatrixNoethLe (k2Impl i l h) (by omega)) b1Impl b2Impl b3Impl (impOfNatLe_3 b4Impl (by omega)) pointSubmoduleLePow (infLeInfFilterIdentityLe phiInProof (by omega))
  obtain ⟨d, d2, d3⟩ := totalDegreeEqAeval_2 R (V i l h) (F i l h) (z1Impl i).1 (k4 i l h) (k5 i l h) ((Set.image_mono fun _ v => And.left v).trans b1Impl.evalDistinct.le) d0
    fun N G n0 => mvPolynomialBound_2 N G _ n0 rfl
  have v1 := finsuppAntidiagIffDegree (finsuppAntidiagIffDegree (Nat.le_add_right (X + B) B'))
  have v2 := (u1 (X + B + B')).2.1
  have v3 := (u1 (u (X + B + B'))).2.1
  have gLePow := (u1 (u (u (X + B + B')))).1
  have := hC i j
  exact ⟨d, d2.trans ((Nat.mul_le_mul (Nat.mul_le_mul (d1.trans (primrecGtUnpair (by omega) (by omega))) (Nat.mul_le_mul (finsuppAntidiagIffDegree v1) (finsuppAntidiagIffDegree v1)))
    (by omega)).trans ((u1 _).2.2.1.trans (u1 _).2.2.2)), d3⟩
end PureShimura.FixedLocusForms.hMap_24
