module
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ} (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)

include hA in
theorem filterUpwardsIsRat (a : ℕ) : SubIffFamCondition_3 d n C₀ 0 a 0 := by
  filter_upwards [lamBound_2, antitoneStrictBound] with s ht pos 𝒮 V _ _
  refine ⟨0, (IsRat.aevalIff hA).mono (by linarith [ht.1]) (by simp),
    EvalGtNcardCondition.filterCondition (pos.1 a).le fun p E hE => le_of_eq_of_le ?_ (pos.1 a).le⟩
  change dist _ ((𝒮 p).evalEqZero_2 ((𝒮 p).T.G 0 E)) = 0
  rw [(𝒮 p).T.valueEqZero_21 E hE.1, LamDenseIsDenseLamData.valueEqZero_31, ← radius, (resIdentity_2 p.1 0).2]
  simp [radius]

include h₀
theorem famZMod_3 {j a c : ℕ} (h : SubIffFamCondition_3 d n C₀ j a c) : ∀ᶠ s : Sc in subIff_2, ∀ 𝒮 : FamImpl A n C₀ s,
    ∃ (B : boxInitCondition s n C₀ j) (G : A.M.F), InitCondition d 𝒮 B G (s.erImpl a) (s.lam ^ c) := by
  filter_upwards [h, coordBound n h₀] with s hL elimSym_2 𝒮
  set q := s.logHeightLeFinrank_2 n C₀ (ex n j + 1)
  set q' := s.logHeightLeFinrank_2 n C₀ (ex n j)
  have : NeZero q' := ⟨by have := s.leAddLeftLamIdentityLe n C₀ (ex n j); omega⟩
  have hV : ∀ ω, |(lieLeNorm (coordVar q' 0) ω : ℝ)| ≤ q' := fun ω => by
    rw [lieLeNorm, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt _).le
  obtain ⟨G, hG, lift⟩ := hL 𝒮 _ (elimSym_2 _ 0 (oneBound_19 n j)) hV
  obtain ⟨I, hI⟩ := existsImpSubsetRfl hG.fin
  obtain ⟨naturalInProof_3, hX⟩ := iNotMem q (insert (coordIndex q' 0) I)
  obtain ⟨B, rfl, hY⟩ := jStrictBound (s.leAddLeftLamIdentityLe n C₀ _) (s.leAddLeftLamIdentityLe n C₀ _)
    (fun e => hX (Finset.mem_insert.2 (Or.inl e)))
  refine ⟨B, G, hG, ?_, I, hI, fun e => hX (Finset.mem_insert_of_mem e)⟩
  rw [Box.Y, hY]
  exact lift

theorem subIffFam : ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ)
    (G : A.M.F), 1 ≤ k → ε < 1 →
    RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lieLeNorm (coordVar (s.logHeightLeFinrank_2 n C₀ k) l)) → radius G ≤ 2 := by
  filter_upwards [valuePos_13 h₀, arithmeticSubIff_4 n h₀, oneBound_15 n]
    with s hP hat hG 𝒮 j hj k l ε G hk hε hL
  obtain ⟨p, hp⟩ := EvalGtNcardCondition.jLeFinrank hL hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  rw [← (resIdentity_2 p.1 G).2]
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1, ((𝒮 p).coneIdentityMatrixIdentityEq ((𝒮 p).T.G j E)).2,
    distBound_15 (A.reduceFiltration p.1 G) ((𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E))]

include hA
theorem submoduleMatrixLeLam_2 (k c : ℕ) (hk : 2 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s)
    {q q' : ℕ} (B : Box q q') (z : A.M.F) (R : ℝ) (valueNonpos : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' →
    MatrixDerivationCondition s q → MatrixDerivationCondition s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, IsFixedByStabilizer (pairVariables B.X B.Y) (valueNonpos p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (projFixedByStabilizer B.X w) ≤ s.tiImpl 2 ∧
      radius w ≤ 3 * radius z + s.lam * s.t / 5 + 20 ∧ EvalGtNcardCondition (s.tiImpl 1) fun p =>
        let e := 3 * dist (A.reduceFiltration p.1 z) ((𝒮 p).evalEqZero_2 (valueNonpos p)) + 20
        let u := countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B (valueNonpos p)
        dist (B.g 6 • A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2 (projFixedByStabilizer B.submoduleZMod_5 u)) ≤ e ∧ radius (polynomialIff u) ≤ e ∧
          radius (polynomialIff (projFixedByStabilizer B.submoduleZMod_5 u)) ≤ e := by
  obtain ⟨C₁, hQ⟩ := submoduleMatrixLeLam (n := n) hA h₀ k
  refine ⟨c + C₁ + 1, ?_⟩
  filter_upwards [subIff_6, hQ, lamBound 1 c] with s hs hQ hJImpl 𝒮 q q' B z R valueNonpos hq hq' sq sq' hz hR fix
  unfold MatrixDerivationCondition at sq sq'
  have ht := hs.valuePos_5
  have root : √(Real.log q + Real.log q') ≤ s.t / 10 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  obtain ⟨w, hw, hX, hn, hred⟩ := hQ 𝒮 B z R _ valueNonpos hq hq' (by nlinarith) hz
    (by linarith [hs.oneLeLam k]) (by linarith) fix
  refine ⟨w, hw.mono (by linarith [hs.lamBound_10, hs.derivIdealSheafIterate_pow_le hk, hs.oneLeLam k]) ?_,
    hX.trans (hs.powLePowOfLeOneInvPosLe_2 hk), by nlinarith [hs.lamStrictBound], hred.mono (hs.powLePowOfLeOneInvPosLe_2 (by omega)) fun _ h => h⟩
  linarith [hs.lamBound_7 (show c < c + C₁ + 1 by omega), hs.lamBound_7 (show C₁ < c + C₁ + 1 by omega),
    hs.oneLeLam (c + C₁ + 1)]

omit hA h₀ in
theorem resLam {p : Nat.Primes} {lam η : ℝ} (S : LamDenseIsDenseLamData (p := p) (A.res p) n lam η) {q q' : ℕ}
    [NeZero q] (hq : 2 ≤ q) (B : Box q q') {u : S.W.M.F} {w : A.M.F} {j : ℕ} {δ e : ℝ} {R : ℝ≥0}
    (hw : StepCondition w R) (hsh : submoduleInProof_7 S.T j δ (locInProof_3 B.submoduleZMod_5 (projFixedByStabilizer B.submoduleZMod_5 u)))
    (isOpenMemTarget : dist (B.g 6 • A.reduceFiltration p w) (S.evalEqZero_2 (projFixedByStabilizer B.submoduleZMod_5 u)) ≤ e) :
    ∃ yo, submoduleInProof_7 S.T j (δ + 4 * e) yo ∧ StepCondition (yo B.X) R ∧
      dist (A.reduceFiltration p w) (S.evalEqZero_2 (yo B.X)) ≤ e := by
  set v := projFixedByStabilizer B.submoduleZMod_5 u
  have toSubringMembership_9 : IsFixedByStabilizer B.submoduleZMod_5 v := submoduleMatrix_11 B.submoduleZMod_5 u
  have back : locInProof_3 B.submoduleZMod_5 v B.X = (B.g 6)⁻¹ • v := by
    have := locIdentity_6 toSubringMembership_9 (B.g 6)⁻¹
    rwa [show moveVar (B.g 6)⁻¹ B.submoduleZMod_5 = B.X by rw [Box.submoduleZMod_5, eIdentity]] at this
  set r := A.reduceFiltration p w
  have hr : r.truncate R = r := StepCondition.lamIdentity_2 ((stepConditionRes p (δ := 0)).1 hw)
  have hx : dist r (S.evalEqZero_2 (locInProof_3 B.submoduleZMod_5 v B.X)) ≤ e := by
    rwa [back, LamDenseIsDenseLamData.appMapTopEq, ← dist_smul (B.g 6), smul_inv_smul]
  have evalBoundInProof : ∀ x y : (A.res p).M.F, dist (x.truncate R) (y.truncate R) ≤ dist x y := fun x y => by
    simpa using (L2Filtration.lipschitzWithGtLam R).dist_le_mul x y
  have hc : dist r (S.evalEqZero_2 ((locInProof_3 B.submoduleZMod_5 v B.X).truncate R)) ≤ e := by
    rw [LamDenseIsDenseLamData.submoduleLocEq_3, ← hr]
    exact (evalBoundInProof _ _).trans (hr.symm ▸ hx)
  have move : dist (locInProof_3 B.submoduleZMod_5 v B.X) ((locInProof_3 B.submoduleZMod_5 v B.X).truncate R) ≤ 2 * e := by
    rw [← LamDenseIsDenseLamData.distIdentity_8 S, LamDenseIsDenseLamData.submoduleLocEq_3]
    linarith [dist_triangle_left (S.evalEqZero_2 (locInProof_3 B.submoduleZMod_5 v B.X)) ((S.evalEqZero_2 (locInProof_3 B.submoduleZMod_5 v B.X)).truncate R) r,
      (LamDenseIsDenseLamData.submoduleLocEq_3 S R _) ▸ hc]
  have eqv : Eqv fun X : MixedSampleSpace → ZMod q => (locInProof_3 B.submoduleZMod_5 v X).truncate R := fun g X hX => by
    rw [actStepConditionEq, hsh.eqv g X hX]
  refine ⟨fun X => (locInProof_3 B.submoduleZMod_5 v X).truncate R, ?_, stepCondition_2 R _, hc⟩
  exact (submoduleInProof_7.isOpenMemTarget hsh eqv (coordInProof_3 hq _) move).mono (by linarith)

theorem ackMembership (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ),
    j < n →
    ∀ (B : boxInitCondition s n C₀ j) (G : A.M.F), InitCondition d 𝒮 B G (s.erImpl a) (s.lam ^ c) →
    ∃ y, MvPolynomialSmallAevalIsLeftData d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') (s.erImpl a') ∧ radius y ≤ s.t * s.lam := by
  obtain ⟨a₁, loc⟩ := distLePolynomialIff n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, box⟩ := dLeIsRat hA h₀ 2
  obtain ⟨C₂, word⟩ := submoduleMatrixLeLam_2 (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl
  refine ⟨C₂, ?_⟩
  filter_upwards [subIff_6, loc, box, word, arithmeticBound_2 n h₀, arithmeticSubIff_4 n h₀,
    subIffFam (A := A) (n := n) h₀, lamBound 1 (c + 1), oneLeLam_2 (a₁ + a' + 2), mulBoundInProof_7 1 (a' + 1)]
    with s hs loc box word small hat hMBound_4 hJImpl one tiImpl 𝒮 j hj B G hG
  set ε := s.erImpl (a₁ + a' + 2)
  have hl := hs.lamStrictBound
  have hq := s.leAddLeftLamIdentityLe n C₀ (ex n j + 1)
  have hmarkedImpl : 100 ≤ s.t := by nlinarith [hs.mulLePow_10, hs.valuePos_5]
  have e₂ := hs.mulBoundInProof_8 (show a' + 1 < a₁ + a' + 2 by omega)
  have e₃ := hs.addBound_26 a'
  have hRatIdentity_2 := hG.rat.smul hA s.lamIdentity
  rw [hs.lamIdentity, ← pow_succ'] at hRatIdentity_2
  obtain ⟨z, hz, nz, algebraMapEqSingle⟩ := box B.X _ _ _ (coordInProof_3 hq _) (small _ (sumLeCard n j)) hRatIdentity_2
    (by nlinarith [hs.lamBound_10, hs.valuePos_5]) (by linarith)
  rw [valuationIdentity_3, hs.lamIdentity] at nz
  have realInProof_41 := hMBound_4 𝒮 j hj.le _ B.naturalInProof_2 ε G (oneBound_19 n j)
    (by linarith [hs.mulLeOne_2 (show 0 < a₁ + a' + 2 by omega)]) hG.lift
  choose valueNonpos fix valueNonposFix_2 valueNonposFix using fun p => loc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, hDistBound_3, ny, ry⟩ := word 𝒮 B z _ valueNonpos hq (s.leAddLeftLamIdentityLe n C₀ _) (small _ (sumLeCard n j))
    (small _ ((Nat.le_succ _).trans (sumLeCard n j)))
    (hz.mono le_rfl (hs.lamBound_8 (by omega) (by omega)))
    (by nlinarith [hs.lamBound_10, hs.factorialBound, hs.valuePos_5]) fix
  refine ⟨y, ⟨hy, hDistBound_3, ((algebraMapEqSingle.depGt hG.lift).depGt ry).mono (by linarith [hs.valuePos_4 (a' + 1)])
    fun p hp => ?_⟩, by nlinarith [hs.factorialBound]⟩
  obtain ⟨⟨hLift_4, lift⟩, hLift_5, hLift_15, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.naturalInProof_2 (oneBound_19 n j) p
  have totalDegreeEqElim : dist (A.reduceFiltration p.1 z) ((𝒮 p).evalEqZero_2 (valueNonpos p)) ≤ 4 * (ε * s.lam) := by
    have a := valueNonposFix_2 p E hE
    rw [← (𝒮 p).distIdentity_8, boxMidIdentityEq, LamDenseIsDenseLamData.coneIdentityMatrixEq, LamDenseIsDenseLamData.isometryDistEqEq, LamDenseIsDenseLamData.isometryDistEqEq,
      LamDenseIsDenseLamData.rangeStepEq _ (coordInProof_3 hq _).1, dist_comm] at a
    have b := distBound (A.reduceFiltration p.1 (s.lamIdentity • G)) (s.lamIdentity • entropyFiltration (A.res p.1) B.X)
      (s.lamIdentity • (𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E)) (s.lamIdentity • entropyFiltration (A.res p.1) B.X)
    rw [dist_self, ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, hs.lamIdentity, ← ArithmeticGaussianGeometry.resIdentity] at b
    have c := mul_le_mul_of_nonneg_left (lift E hE) hl.le
    linarith [dist_triangle4 (A.reduceFiltration p.1 z) (A.reduceFiltration p.1 (s.lamIdentity • G) ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) B.X)
      (s.lamIdentity • (𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E) ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) B.X) ((𝒮 p).evalEqZero_2 (valueNonpos p))]
  have m₁ := mul_le_mul_of_nonneg_right (hs.mulBoundInProof_8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have m₂ := mul_le_mul_of_nonneg_right e₂ hl.le
  have m₃ := mul_le_mul_of_nonneg_right e₃ hl.le
  have R2Impl : StepCondition y (s.lam ^ 2).toNNReal := by
    rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, sh, hAlgOfSize, valueEqZero_14⟩ := resLam (𝒮 p) hq B R2Impl (valueNonposFix p (by linarith))
    (hLift_5.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hAlgOfSize
  exact ⟨yo, sh.mono (by linarith), hAlgOfSize, by linarith⟩

end ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
