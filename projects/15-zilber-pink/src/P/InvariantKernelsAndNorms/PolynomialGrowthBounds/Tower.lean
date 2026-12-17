import P.InvariantKernelsAndNorms.FixedLocusForms.FromBlocksFromBlocksMultiply2
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CutOutInWeightMatrixCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.hMap_24
open Matrix TraceFormEmbeddings ModCastBetaReduceTheory
open W (aevalIff_2 matrixInProof_6 subgroupInProof_4 subgroupRingAut DenMatrixCondition IsStarProjectionCondition PrimeMatrixCondition)
open InvariantKernel (TrdegOverCondition submonoidInProof_4 KInProof isAlgebraicIff SubmoduleMvPolynomialCondition_2)
variable {m X Y B : ℕ} {D D₀ : Dt} {ρ : Fin D.n → FlipCondition m ℚ} {ψ a : FlipCondition m ℚ} {z : FlipCondition m ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {e : Fin 2 → FlipCondition m ℚ}
  {y : MatrixMvPolynomialCondition D.n ℝ} {q : ℚ} {α : FlipCondition D.n ℚ} {γ : memPts D.n} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ}
theorem impMatrix_3 (R : subsemiringMvPolynomial ρ ψ a z y t e X q) (l : X ≤ Y) : subsemiringMvPolynomial ρ ψ a z y t e Y q :=
  let ⟨b, c, d, f, g, h⟩ := R.den
  { R with
    cut := ⟨R.cut.1, R.cut.2.1, R.cut.2.2.1.trans (Nat.cast_le.2 l), R.cut.2.2.2⟩
    den := ⟨fun k => submoduleMatrixNoethLe (b k) l, submoduleMatrixNoethLe c l, submoduleMatrixNoethLe d l, f, g.trans (Nat.cast_le.2 l), fun i => ⟨submoduleMatrixNoethLe (h i).1 l, submoduleMatrixNoethLe (h i).2 l⟩⟩
    totalDegreeEqTrace := ⟨R.totalDegreeEqTrace.1, R.totalDegreeEqTrace.2.1, fun v => (R.totalDegreeEqTrace.2.2 v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (Bc.valueNonneg_24 R.cut.2.1 v))⟩ }
theorem impInProof_13 {m₀ ρ₀ matrixInProof_953 a₀ z₀ e₀} (h : SubmoduleParSubalgebraMatrixBindData (m₀ := m₀) ρ ψ a z ι ρ₀ matrixInProof_953 a₀ z₀ e₀ e X) (l : X ≤ Y) : SubmoduleParSubalgebraMatrixBindData ρ ψ a z ι ρ₀ matrixInProof_953 a₀ z₀ e₀ e Y :=
  h.imp fun _ k => ⟨fun b => ⟨(k.1 b).1, fun d => submoduleMatrixNoethLe ((k.1 b).2.1 d) l, (k.1 b).2.2⟩, k.2⟩
theorem impOfNatLe_3 (h : PrimeMatrixCondition D₀ D ι X X) (l : X ≤ Y) : PrimeMatrixCondition D₀ D ι Y Y :=
  ⟨submoduleMatrixNoethLe h.1 l, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Nat.cast_le.2 l), h.2.2.2.2.2⟩
theorem submonoidInProof_12 (withLpEqStar : SubsemiringDepCoprimeCondition) (s : IsStarProjectionCondition D) (h : γ ∈ D.subMembership 3) (n : submonoidInProof_4 D B α) : submonoidInProof_4 D B (isAlgebraicIff γ * α) := by
  choose A hA using (((L.canonicalHeights D 3).1 γ).1 h).2
  refine ⟨Bc.subsemiringDep_2 (existsEqNegOfNatSmul h) n.1, matrixIdentity_125 _ α ▸ InvariantKernel.A.mulMemSubgroup (withLpEqStar D _ 1 s (existsEqNegOfNatSmul h) (Nat.coprime_one_left 3) ?_) n.2.1,
    one_mul B ▸ mulEqAdd_9 (Bc.mvPolynomialMemCastRingHom _) n.2.2⟩
  convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
  ext i j
  have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
  simp only [Matrix.sub_apply, Matrix.one_apply] at this
  push_cast at this
  simp [isAlgebraicIff, Matrix.one_apply, this]
theorem existsSubmoduleAnalyticAt (withLpEqStar : SubsemiringDepCoprimeCondition) (s : IsStarProjectionCondition D) (B : ℕ) (t : FlipCondition D.n ℚ) : ∃ α : FlipCondition D.n ℚ → FlipCondition D.n ℚ, ∀ l, KInProof D B t l → submonoidInProof_4 D B (α l) ∧
    l * α l = α l * t ∧ ∀ γ ∈ D.subMembership 3, ∃ γ' ∈ D.subMembership 3, isAlgebraicIff γ * α l = isAlgebraicIff γ' * α (isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹) := by
  let P := fun l α => submonoidInProof_4 D B α ∧ ∃ γ ∈ D.subMembership 3, l * (isAlgebraicIff γ * α) = isAlgebraicIff γ * α * t
  have c : ∀ γ (M : FlipCondition D.n ℚ), isAlgebraicIff γ⁻¹ * (isAlgebraicIff γ * M) = M := fun γ M => by rw [← mul_assoc, (invEqRightInvSubMembershipEq γ).2, one_mul]
  have p : ∀ l, ∀ γ ∈ D.subMembership 3, P (isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹) = P l := fun l γ h => funext fun α => propext (and_congr_right fun _ =>
    ⟨fun ⟨δ, u, v⟩ => ⟨γ⁻¹ * δ, mul_mem (inv_mem h) u, by simpa only [mulIdentity_7, mul_assoc, c] using congrArg (isAlgebraicIff γ⁻¹ * ·) v⟩,
      fun ⟨δ, u, v⟩ => ⟨γ * δ, mul_mem h u, by simpa only [mulIdentity_7, mul_assoc, c] using congrArg (isAlgebraicIff γ * ·) v⟩⟩)
  have k : ∀ l, KInProof D B t l → P l (Classical.epsilon (P l)) := fun l ⟨α, u, v⟩ => Classical.epsilon_spec (p := P l)
    ⟨α, u, 1⁻¹ * 1, mul_mem (inv_mem (one_mem _)) (one_mem _), by rwa [mulIdentity_7, mul_assoc, c]⟩
  choose! δ u v using fun l h => (k l h).2
  exact ⟨fun l => isAlgebraicIff (δ l) * Classical.epsilon (P l), fun l h => ⟨submonoidInProof_12 withLpEqStar s (u l h) (k l h).1, v l h, fun γ m =>
    ⟨γ * δ l * (δ _)⁻¹, mul_mem (mul_mem m (u l h)) (inv_mem (u _ (matrixMulIdentity InvariantKernel.A.mvPolynomialIdentity_8 withLpEqStar s m h))), by
      simp only [p l γ m]; simp only [mulIdentity_7, mul_assoc, c]⟩⟩⟩
theorem towerImpl (C : ℕ) : ∃ (u : ℕ → ℕ) (c : ℕ), C ≤ c ∧ Monotone u ∧ (∀ Y, C ≤ u Y ∧ Y + Y ≤ u Y ∧ Y * (Y * Y) * Y ≤ u Y ∧
    u (u (u (u Y))) ≤ (Y + 2) ^ c) ∧ ∀ {A Y c'}, A ≤ Y + Y → c' ≤ C → (A + 2) ^ c' ≤ u Y := by
  have p : ∀ {Y Y' a : ℕ}, Y' ≤ (Y + 2) ^ a → (Y' + Y' + 2) ^ (C + 4) ≤ (Y + 2) ^ ((a + 2) * (C + 4)) := fun {Y Y' a} h => by
    have : 0 < (Y + 2) ^ a := by positivity
    rw [pow_mul, pow_add (Y + 2) a]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (Y * Y), Nat.zero_le ((Y + 2) ^ a * (Y * Y + 4 * Y))]) _
  refine ⟨fun Y => (Y + Y + 2) ^ (C + 4), _, ?_, fun a b h => Nat.pow_le_pow_left (by omega) _, fun Y => ⟨le_trans (by omega) (Bc.bLePow_2 _ _),
    le_trans (by omega) (Nat.le_self_pow (by omega) _), le_trans ?_ (Nat.pow_le_pow_right (i := 4) (by omega) (by omega)),
    p (p (p (p (a := 1) (by rw [pow_one]; omega))))⟩, fun h k => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  · exact le_trans (le_of_eq (by ring)) (Nat.pow_le_pow_left (show Y ≤ _ by omega) 4)
theorem evalIdentity_61 (withLpEqStar : SubsemiringDepCoprimeCondition) (subIsSymm : SubmoduleMvPolynomialCondition_2) (evalIdentity_4 : MatrixPosDefCondition_3) (normLeC : BaseVarArithmeticActionCondition) (mvPolynomialEqT : CardAlgOfSizeCondition) (pairPos : MatrixAevalIffCondition_2) (mulEqPow_2 : SubalgebraEndCondition_2) (uniformPoints_10 : UniformUniformBoundsCondition) (mapMapEvalEq : ContainsSpecialLinearAevalIff) (mvPolynomialBound_2 : MulLeftRightNsmulMemTheory.CutOutInWeightMatrixCondition) :
    AddSubgroupSubgroupCondition := by
  rintro D₀ y₀ t₀ ⟨m₀, ρ₀, matrixInProof_953, a₀, z₀, e₀, existsMvPolynomialIdeal⟩
  choose H φ₀ c₀ y' s₀ h1 h2 H₁ φ₁ c₁ e₁ h4 h5 h6Impl h7 using existsMvPolynomialIdeal.sub
  refine ⟨⟨H, φ₀, c₀, y', s₀, fun i => ⟨h1 i, h2 i, fun j => ⟨_, _, _, h4 i j⟩⟩⟩, fun n => ?_⟩
  obtain ⟨c1, q, normLeC⟩ := normLeC _ _ _ _ _ _ _ _ _ existsMvPolynomialIdeal (evalIdentity_4 _ _ _ _ _ _ _ _ _ existsMvPolynomialIdeal) n
  obtain ⟨η, hValuePos_3, pairPos⟩ := pairPos _ _ _ _ _ _ _ _ _ existsMvPolynomialIdeal
  obtain ⟨c2, _, -, mapMapEvalEq⟩ := mapMapEvalEq _ _ _ existsMvPolynomialIdeal.cut n
  choose c3Impl mvPolynomialEqT using mvPolynomialEqT n
  choose ofNatCond uniformPoints_10 using uniformPoints_10
  choose ofNatCond_2 subIsSymm using sym subIsSymm
  choose dvdRflAlg mvPolynomialBound_2 using fun i j => mvPolynomialBound_2 _ _ _ _ _ _ _ _ _ i _ _ _ _ _ j _ _ _ _ existsMvPolynomialIdeal (h1 i) (h2 i) (h4 i j) (h5 i j) (h6Impl i j) (h7 i j) n
  obtain ⟨C, hC⟩ := Finite.exists_le fun x : Fin (m₀ * n + 1) × Fin 2 × Fin 2 =>
    c1 + c2 + c3Impl x.1 + ofNatCond x.1 + ofNatCond_2 x.1 + dvdRflAlg x.2.1 x.2.2 + (2 * (x.1 * (1 + x.1) + x.1) + 6) + 8 * x.1
  obtain ⟨u, c, Cc, finsuppAntidiagIffDegree, u1, primrecGtUnpair⟩ := towerImpl C
  refine ⟨c, q, η, hValuePos_3, fun D ι X t B s l toAffinePoint ex => ?_⟩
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
