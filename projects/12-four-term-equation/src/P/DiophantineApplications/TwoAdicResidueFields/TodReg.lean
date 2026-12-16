import P.DiophantineApplications.TwoAdicResidueFields.StatementEqProofType

noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {u θ η : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : ValuationEvalCondition D B T} {m : Fin 4} {t : Γ}
local notation "ι" => algebraMap K F
variable (C E u θ η t) in
structure SubalgebraAddBoundMatrixIdentityData : Prop extends SubfieldExplicitInequalities u C where
  dt : Dt E u θ η
  sc : ∃ c : K, c ≠ 0 ∧ E = c • D
  updateBound : PlacePrimrecSuccCondition K u fun _ e => e = 0 ∨ 7 ≤ e
  bs : ∀ m, u m ∈ B ∧ subalgebraInProof_6 E (algebraMapMemV m u) ∈ B
  addBound_2 : ∀ i, (∃ c, θ i = ι c) ∧ ∃ c, η i = ι c
  tm : ∀ e m, ∀ x ∈ tendstoGtCoeff E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) (matrixIdentity_10 C e), ∀ y ∈ tendstoGtCoeff E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) (matrixIdentity_10 C e), x / y ∈ matrixInProof_24 C e
  two : ∀ x, (C.S x).finsuppStrictBound 2 = t
  subfieldIdentity_3 : ∀ x i j, i ≠ j → (C.S x).finsuppStrictBound (θ i - θ j) = 1
  pp : ∀ x i j, (C.S x).finsuppStrictBound (u i) = maxCoordinateValuation (C.S x).finsuppStrictBound u → (C.S x).finsuppStrictBound (u j) = maxCoordinateValuation (C.S x).finsuppStrictBound u →
    (C.S x).finsuppStrictBound (psImpl E u θ i j) ≤ (C.S x).finsuppStrictBound 2
  hs : ∀ x i j, ∃ (s : F) (k : K), ∀ d, s * s = θ i - θ j ∧ 2 * s * (C.S x).δ d s = η i - η j + 2 * ι k ∧
    ι k ∈ (C.S x).finsuppStrictBound.valuationSubring
  hH : ∀ x, subfieldInProof_2 u (C.S x).finsuppStrictBound → ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
    (C.S x).finsuppStrictBound (natDegreeIdentity E ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < 1
variable (C E u θ η m) in
structure IsHomogeneousCondition (e : KillKillData C) (v : Valuation F Γ) (z : F) (n : ℕ) : Prop where
  pl : PlaceImpl K v
  ht : primrecSucc (v z) = 1
  reg : CoeffEvalCondition E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) (matrixIdentity_10 C e) v.valuationSubring
  hd : ∀ g, v (matrixIdentity_10 C e g) ≤ v g
  hm : primrecSucc (v (germFilter (algebraMapMemV m u) 0)) = n
  or : n = 0 ∨ 7 ≤ n
  tm : ∀ g ∈ matrixInProof_24 C e, primrecSucc (W C e g) = primrecSucc (v g) ∧ (W C e g ≤ 1 → v g ≤ 1)
  ok : SubringLamCondition u m v
  ord : valuationIdentity v u m = n
namespace SubalgebraAddBoundMatrixIdentityData
variable (h : SubalgebraAddBoundMatrixIdentityData E u θ η C t)
include h
theorem xMemMatrix (e : KillKillData C) (m : Fin 4) {x : F} (hx : x ∈ tendstoGtCoeff E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) (matrixIdentity_10 C e)) : x ∈ matrixInProof_24 C e := by
  simpa using h.tm e m x hx 1 (by simp [tendstoGtCoeff])
theorem comapIdentity {σ : Type} [SetLike σ F] {O : σ} (a : ∀ c, ι c ∈ O) (m i : Fin 4) : algebraMapMemV m θ i ∈ O ∧ algebraMapMemV m η i ∈ O := by
  obtain ⟨⟨c, e⟩, c', e'⟩ := h.addBound_2 (algebraMapMemV m id i)
  rw [finCasesEq θ, finCasesEq η, e, e']
  exact ⟨a c, a c'⟩
theorem mvPolynomialInProof_20 {e : KillKillData C} (a : SubringLamCondition u m (W C e)) {v : Valuation F Γ} (b : PlacePrimrecSuccCondition_2 (C.S e.1) (C.q e.1 e.2) (matrixInProof_24 C e) e.2 v) :
    ∃ z n, IsHomogeneousCondition E u θ η C m e v z n := by
  obtain ⟨b1Impl, ⟨z, b2Impl⟩, b3Impl, b4Impl, pointSubmoduleLePow⟩ := b
  have ok : SubringLamCondition u m v := fun i hi => mapDivDivLeOneEq h.ne (fun i j => (pointSubmoduleLePow _ (h.rtImpl e i j)).2) (a i hi)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((primrecSuccIff_2 b1Impl).1 (ok.g0Impl h.ne).1)
  have o : valuationIdentity v u m = n := by
    rw [← hn, LevelSeven.valuationIdentity, ← ok _ (mDistinct_3 (i := 3) (by decide)), ← primrecSuccIdentity_5 (h.ne _) (h.ne _), ok.germFilter, mIdentity_7, map_div₀,
      ok _ (mDistinct_3 (i := 3) (by decide))]
  obtain ⟨c, -, hc⟩ := h.sc
  refine ⟨z, n, b1Impl, b2Impl, ⟨h.dt.algebraMapMemV m, fun g hg => ?_, fun g hg => (b4Impl g).1.trans hg,
    fun i hi => ⟨(ok.cartanMatrixIdentity h.ne hi).le, subsemiringDepEqMul (ok.cartanMatrixIdentity h.ne hi)⟩, h.comapIdentity (algebraMapMemValuationSubring b1Impl) m, by simpa using valuationSubringMembership_3 b1Impl 7⟩,
    fun g => (b4Impl g).1, hn, ?_, pointSubmoduleLePow, ok, o⟩
  · rw [hc]; exact valuationSubringMembership_4 b1Impl b3Impl c g hg
  · have := h.updateBound v b1Impl ⟨z, b2Impl⟩ m
    rw [o] at this
    omega
theorem fin {e : KillKillData C} (a : SubringLamCondition u m (W C e)) {f : F} (hf : f ∈ matrixInProof_24 C e)
    (hR : ∀ R : Subalgebra K F, CoeffEvalCondition E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) (matrixIdentity_10 C e) R → germFilter (algebraMapMemV m u) 0 ∈ R ∧ (germFilter (algebraMapMemV m u) 0)⁻¹ ∈ R → (subalgebraInProof_6 E (algebraMapMemV m u))⁻¹ ∈ R → f ∈ R)
    (hvImpl : ∀ v z n, IsHomogeneousCondition E u θ η C m e v z n → v f ≤ 1) : (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (W C e f) := by
  refine (C.kinds e.1 e.2).imp_right fun b => ?_
  rcases b with ⟨R, r1, r2⟩ | ⟨v, b⟩
  · have g : ∀ i, germFilter (algebraMapMemV m u) i ∈ R ∧ (germFilter (algebraMapMemV m u) i)⁻¹ ∈ R := fun i => by
      rw [germFilter, inv_div, div_neg, div_eq_mul_inv, div_eq_mul_inv, finCasesEq u m i, finCasesEq u m 3]
      exact ⟨mul_mem (neg_mem (r1 _ (h.bs _).1).1) (r1 _ (h.bs _).1).2,
        neg_mem (mul_mem (r1 _ (h.bs _).1).1 (r1 _ (h.bs _).1).2)⟩
    obtain ⟨c, -, hc⟩ := h.sc
    refine (r2 f (hR R ⟨h.dt.algebraMapMemV m, fun g hg => ?_, fun g hg => (r2 g hg).2.1, fun i _ => g i,
      h.comapIdentity R.algebraMap_mem m, ?_⟩ (g 0) (r1 _ (h.bs m).2).2)).2.2.2
    · rw [hc, Derivation.smul_apply]; exact R.smul_mem (r2 g hg).1 c
    · have := R.algebraMap_mem (7 : K)⁻¹
      rwa [map_inv₀, map_ofNat] at this
  · obtain ⟨z, n, c⟩ := h.mvPolynomialInProof_20 a b
    rw [(c.tm f hf).1]; exact (primrecSuccIff_2 c.pl).1 (hvImpl v z n c)
theorem evalEqSuccAbove (x : C.V) (n : ℕ) : (C.S x).finsuppStrictBound (2 ^ n) = t ^ n := by rw [map_pow, h.two]
theorem tod (n : ℕ) : primrecSucc (t ^ n) = 0 := by rw [← h.evalEqSuccAbove C.root, (C.S _).hPrimrecSuccEqZero]
theorem linearIndependentIff : t < 1 := (h.two C.root).symm.trans_lt TwoAdicEighthPowers.normBoundInProof_5
theorem mapDomainEqDegree (e : KillKillData C) : W C e 2 = t := by
  have := algebraMapIdentity_66 _ e.2 2
  rwa [map_ofNat, h.two] at this
theorem mulIdentity_5 {x : C.V} (a : SubringLamCondition u m (C.S x).finsuppStrictBound) {i : Fin 4} (hi : i ≠ 0) : (C.S x).finsuppStrictBound (psImpl E (algebraMapMemV m u) (algebraMapMemV m θ) i 3) ≤ (C.S x).finsuppStrictBound 2 := by
  rw [dualNumberDirEq_2]; exact h.pp x _ _ (a _ (mDistinct_3 hi)) (a _ (mDistinct_3 (by decide)))
theorem normBoundPowLeOneIffOfNonneg {x : C.V} (a : SubringLamCondition u m (C.S x).finsuppStrictBound) {y : F} (e : (C.S x).finsuppStrictBound (germFilter (algebraMapMemV m u) 0) = (C.S x).finsuppStrictBound (y ^ 28))
    (b : (C.S x).finsuppStrictBound (y ^ 4 * adjugateEqDet E (algebraMapMemV m u)) ≤ (C.S x).finsuppStrictBound 2) : Pt E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) (C.S x).finsuppStrictBound y :=
  ⟨h.dt.algebraMapMemV m, TwoAdicEighthPowers.normBoundInProof_5, (pow_le_one_iff_of_nonneg (a := (C.S x).finsuppStrictBound y) zero_le' (by norm_num : 28 ≠ 0)).1
    (((map_pow _ _ _).symm.trans e.symm).trans_le (a.g0Impl h.ne).1), e, a.cartanMatrixIdentity h.ne (by decide), a.cartanMatrixIdentity h.ne (by decide),
    fun i j c => by rw [finCasesEq θ m i, finCasesEq θ m j]; exact h.subfieldIdentity_3 x _ _ (finCasesFinCasNe m i j c), h.mulIdentity_5 a (by decide),
    h.mulIdentity_5 a (by decide), b⟩
theorem vMembership_4 {x : C.V} (a : subfieldInProof_2 u (C.S x).finsuppStrictBound) (m : Fin 4) : Pt E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) (C.S x).finsuppStrictBound 1 :=
  h.normBoundPowLeOneIffOfNonneg (a.subalgebraSubring m) (by rw [a.g0Impl h.ne, one_pow, map_one]) (by
    have b : (C.S x).finsuppStrictBound (psImpl E (algebraMapMemV m u) (algebraMapMemV m θ) 0 3) ≤ (C.S x).finsuppStrictBound 2 := by rw [dualNumberDirEq_2]; exact h.pp x _ _ (a _) (a _)
    exact (congrArg (C.S x).finsuppStrictBound (by linear_combination -(h.dt.algebraMapMemV m).addIdentity_62)).trans_le ((C.S x).finsuppStrictBound.map_add_le
      ((C.S x).finsuppStrictBound.map_sub_le b (h.mulIdentity_5 (a.subalgebraSubring m) (i := 1) (by decide))) (h.mulIdentity_5 (a.subalgebraSubring m) (i := 2) (by decide))))
theorem oneIdentity_25 (e : KillKillData C) {i j : Fin 4} (c : i ≠ j) (a : (C.S e.1).finsuppStrictBound (psImpl E (algebraMapMemV m u) (algebraMapMemV m θ) i j) ≤ (C.S e.1).finsuppStrictBound 2) :
    W C e (subringIdentityColIdentity E (algebraMapMemV m u) i j) = 1 := by
  have b := h.subfieldIdentity_3 e.1 _ _ (finCasesFinCasNe m i j c)
  obtain ⟨⟨c1, e1⟩, -⟩ := h.addBound_2 (algebraMapMemV m id i)
  obtain ⟨⟨c2, e2⟩, -⟩ := h.addBound_2 (algebraMapMemV m id j)
  rw [psImpl, finCasesEq θ m i, finCasesEq θ m j] at a
  rw [e1, e2, ← map_sub] at a b
  exact (isOpenMemTarget _ e.2 ((a.trans_lt TwoAdicEighthPowers.normBoundInProof_5).trans_eq b.symm)).trans ((algebraMapIdentity_66 _ _ _).trans b)
variable [CharZero F]
theorem tendstoAtTop : 0 < t := (valuationPos (C.S C.root).finsuppStrictBound two_ne_zero).trans_eq (h.two _)
theorem mvPolynomialEqAeval [IsAlgClosed K] {x : C.V} (a : SubringLamCondition u m (C.S x).finsuppStrictBound) : ∃ y, Pt E (algebraMapMemV m u) (algebraMapMemV m θ) (algebraMapMemV m η) (C.S x).finsuppStrictBound y := by
  rcases SubfieldExplicitInequalities.subfieldSubring_2 a with b | b
  · exact ⟨1, h.vMembership_4 b m⟩
  obtain ⟨d⟩ := h.toSubfieldExplicitInequalities.differentiableOnGtFderiv x
  have k := aMemIntermediateField_2 _ d (h.tod 7) ((h.toSubfieldExplicitInequalities.subringGt_10 m).le (fun _ => germFilter (algebraMapMemV m u) 0 * adjugateEqDet E (algebraMapMemV m u) ^ 7) (pow_pos h.tendstoAtTop 7).ne' (h.tod 7)
    (fun e => h.xMemMatrix e m (by simp [tendstoGtCoeff])) (fun _ _ _ _ _ => statement_eq_proof_type) (fun e c _ => by
      have c' := h.toSubfieldExplicitInequalities.detNeAlgebraMap c
      rw [map_mul, c'.g0Impl h.ne, one_mul, map_pow, ← h.two e.1]
      exact pow_le_pow_left' (by simpa using (h.vMembership_4 c' m).subringInProof_22) 7)
    (fun e c => h.fin (h.notBallCountable e m c) (h.xMemMatrix e m (by simp [tendstoGtCoeff])) (fun R r g _ => (r.vEqAlgebraicIndependent g).1) fun v z n c => by
      have := subringIdentityLeOne c.pl c.ht c.reg.contDiffAtInProof (c.reg.toDt.g0Impl 0) c.hm (one_mem _)
        (sub_mem (c.reg.all 2 (by decide)).1 (c.reg.all 1 (by decide)).1) c.or
      rw [c.reg.toDt.existsIsIntegralStar] at this
      exact (congrArg v (by rw [adjugateEqDet]; ring)).trans_le this) ⟨x, d⟩ (b.totalDegreeIffEval d))
  obtain ⟨c, hc⟩ := (C.S x).scale (germFilter (algebraMapMemV m u) 0)
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 28)
  rw [map_pow] at hc
  refine ⟨_, h.normBoundPowLeOneIffOfNonneg a hc (le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) zero_le' ?_)⟩
  rw [map_mul, hc, ← map_mul] at k
  rw [h.two, ← map_pow]
  exact (congrArg (C.S x).finsuppStrictBound (by ring)).trans_le k
omit h in
theorem nIdentity_41 {e : KillKillData C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : IsHomogeneousCondition E u θ η C m e v z n) (hu : ∀ i, u i ≠ 0) :
    v (inrEqPow (algebraMapMemV m u) * ZcImpl E (algebraMapMemV m u) (algebraMapMemV m θ) ^ 4) ≤ 1 ∧ (n ≠ 0 → v (inrEqPow (algebraMapMemV m u) * ZcImpl E (algebraMapMemV m u) (algebraMapMemV m θ) ^ 4) = 1 → n = 8) := by
  obtain ⟨b, b1Impl, b', b2Impl, e1⟩ := c.reg.adjoinEqA
  have := lead (X := ZcImpl E (algebraMapMemV m u) (algebraMapMemV m θ)) c.pl c.ht c.reg.contDiffAtInProof (c.reg.toDt.g0Impl 0) c.hm (c.reg.all 1 (by decide)).1 b1Impl b2Impl
    (by rwa [c.reg.toDt.existsIsIntegralStar]) c.or
  rw [map_mul, inrEqPow, map_div₀, map_mul, map_pow, c.ok.cartanMatrixIdentity hu (i := 1) (by decide), c.ok.cartanMatrixIdentity hu (i := 2) (by decide), mul_one,
    one_pow, div_one, ← map_mul]
  exact ⟨this.1, this.2.1⟩
theorem germFilterMemValuationSubring {e : KillKillData C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : IsHomogeneousCondition E u θ η C m e v z n) (a : subfieldInProof_2 u (W C e)) :
    germFilter (algebraMapMemV m u) 0 ∈ v.valuationSubring ∧ (germFilter (algebraMapMemV m u) 0)⁻¹ ∈ v.valuationSubring :=
  have b := subfieldInProof_2.g0Impl (w := v) (fun i => mapDivDivLeOneEq h.ne (fun i j => (c.tm _ (h.rtImpl e i j)).2) (a i)) h.ne m
  ⟨b.le, subsemiringDepEqMul b⟩
theorem withBotRecBotCoe : ((∀ e m, subringInProof_5 u m (W C e) → W C e (inrEqPow (algebraMapMemV m u) * ZcImpl E (algebraMapMemV m u) (algebraMapMemV m θ) ^ 4) ≤ t ^ 12) ∧
    ∀ x m, SubringLamCondition u m (C.S x).finsuppStrictBound → (C.S x).finsuppStrictBound (inrEqPow (algebraMapMemV m u) * ZcImpl E (algebraMapMemV m u) (algebraMapMemV m θ) ^ 4) ≤ t ^ 12) ∨
    ∀ e m, subringInProof_5 u m (W C e) → ∀ v z n, IsHomogeneousCondition E u θ η C m e v z n → n = 0 ∨ n = 8 := by
  refine (h.toSubfieldExplicitInequalities.iteratedPreimage (fun m => inrEqPow (algebraMapMemV m u) * ZcImpl E (algebraMapMemV m u) (algebraMapMemV m θ) ^ 4) (inrEqPow (algebraMapMemV 0 u) * colIdentity_3 E (algebraMapMemV 0 u) ^ 4) (pow_pos h.tendstoAtTop 12).ne' (h.tod 12)
    (fun e m => ⟨h.xMemMatrix e m (by simp [tendstoGtCoeff]), h.xMemMatrix e 0 (by simp [tendstoGtCoeff])⟩) (fun x m a b => ?_)
    (fun e m c => h.fin (h.notBallCountable e m c) (h.xMemMatrix e m (by simp [tendstoGtCoeff])) (fun R r g _ => (r.vEqAlgebraicIndependent g).2.2.1)
      fun v z n c => (nIdentity_41 c h.ne).1)
    fun e c => h.fin (c.subalgebraSubring 0) (h.xMemMatrix e 0 (by simp [tendstoGtCoeff])) (fun R r g _ => (r.vEqAlgebraicIndependent g).2.1)
      fun v z n k => (k.reg.vEqAlgebraicIndependent (h.germFilterMemValuationSubring k c)).2.1).imp_right fun a e m b v z n c => ?_
  · have p := h.vMembership_4 a m
    obtain ⟨s, hs, mvPolynomialSubring⟩ := polynomialDvdP p.valuationBound_7
    have := p.valuationSubringMembership; have := subsemiringDepEqMul p.g2
    have : subringIdentityColIdentity E (algebraMapMemV m u) 1 3 ∈ (C.S x).finsuppStrictBound.valuationSubring := p.hasDerivAtGtAeval.le
    have : germFilter (algebraMapMemV m u) 0 ∈ (C.S x).finsuppStrictBound.valuationSubring := (a.g0Impl h.ne m).le
    have : germFilter (algebraMapMemV m u) 1 ∈ (C.S x).finsuppStrictBound.valuationSubring := p.g1.le
    rw [one_pow, one_mul] at mvPolynomialSubring
    have k : (C.S x).finsuppStrictBound (inrEqPow (algebraMapMemV m u) * (ZcImpl E (algebraMapMemV m u) (algebraMapMemV m θ) - colIdentity_3 E (algebraMapMemV m u)) ^ 4) ≤ t ^ 12 := (xLeY
      (r := germFilter (algebraMapMemV m u) 0 * germFilter (algebraMapMemV m u) 1 * (germFilter (algebraMapMemV m u) 2)⁻¹ ^ 3 * (3 * 7⁻¹ * subringIdentityColIdentity E (algebraMapMemV m u) 1 3 * s ^ 2) ^ 4) (by vr)
      (by rw [ZcImpl, mvPolynomialSubring, inrEqPow]; ring)).trans_eq (h.evalEqSuccAbove x 12)
    rw [h.dt.colIdentityIdentity_5 0, ← h.dt.colIdentityIdentity_5 m] at b ⊢
    refine powStrictBound_9 _ (k.trans_lt (b.elim (fun c => c.trans_eq ((C.S x).finsuppStrictBound.map_eq_of_sub_lt (powStrictBound_9 _ ?_)).symm) id))
    exact ((congrArg (C.S x).finsuppStrictBound (by ring)).trans_le k).trans_lt c
  · exact (Classical.em _).imp_right fun n0 => (nIdentity_41 c h.ne).2 n0
      (oneIdentity_34 c.pl (a e m b).1 ((c.tm _ (h.xMemMatrix e m (by simp [tendstoGtCoeff]))).1.symm.trans (a e m b).2))
end SubalgebraAddBoundMatrixIdentityData

end Arithmetic.FourTermFunctionFields
