import P.SiegelModularVarieties.AnalyticZeroLoci.InvElimNone
import P.SiegelModularVarieties.AnalyticZeroLoci.BallContinuousAt
import P.SiegelModularVarieties.AnalyticZeroLoci.FreeAlgebraLePow
import P.SiegelModularVarieties.AnalyticZeroLoci.CardEqNatDegree
import P.SiegelModularVarieties.AnalyticZeroLoci.AwayZeroLocus

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.Z.MulDivRightCommIsAlgClosedTheory
open PureShimura PureShimura.Z PureShimura.H Matrix MvPolynomial
open SiegelModularVarieties.F (AlgebraicNumbersImpl idealMvPolynomial_5)
open SiegelModularVarieties.IntegralClosureBounds (submoduleInProof_10 Indep)
open IsPrimeMvPolynomialCondition (mvPolynomialInProof_2 Ls rangeNatDegree_2)
attribute [local irreducible] A

theorem valuationBoundImage (h0 : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField) (p1 : SiegelModularVarieties.F.colIdentityMemValuationSubring) (s1 : SiegelModularVarieties.IntegralClosureBounds.colIdentityMemValuationSubring) (s3Impl : SiegelModularVarieties.IntegralClosureBounds.subIff) (sec : ValuationConditionSubCondition) (aevalMemSubmodule : IdealMvPolynomialCondition_28) (ib : IdealMvPolynomialCondition_7) (existsCastSubmatrix : LogHeightCondition_2) :
    SubMembershipSubalgebraCondition := by
  intro matrixInProof_17 hn eq sp finrankIdentity_2 morSubalgebraEndGt differentiableOnIdentity leCiSupBddAboveRangeLe s κ _ η I R b n pre ι _ J k _ y n' hI ⟨c₀, hc₀⟩ ⟨h, Ξ, m, i, e, C, le, g0Impl, H, H0⟩ hy ind hk
  classical
  obtain ⟨δ, S⟩ := IsPrimeMvPolynomialCondition.existsDerivationMvPolynomial η I pre.1
  have matrixInProof_54 := (sLeCard pre.1).trans n
  obtain ⟨E, hE⟩ : ∃ E, E = 3 ^ i * e := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * E * s + s + 1 := ⟨_, rfl⟩
  have nm := ackBound b le matrixInProof_54 hE ht
  have B : ∀ j, ContainsSpecialLinearImpl (A j R) := fun j => logLePow_3 b (rBound_3 j R)
  have aaImpl : ∀ i j k, i + j ≤ k → A i (A j R) ≤ A k R := fun i j k h => (addIdentity_20 i j R).trans_le (monotoneIterateOfIdLeLtAckRightLe_2 h R)
  obtain ⟨algebraMapInProof, fr⟩ := leCiSupBddAboveRangeLe ℂ κ s (A 1 R) δ η I (B 1) (n.trans (rBound_3 1 R)) S (pre.mono (rBound_3 1 R)).2 (t * i + 1) (by omega)
  obtain ⟨L, hL⟩ : ∃ L, L = Ls δ (Set.range η ∪ Set.range η⁻¹) (t * i + 1) := ⟨_, rfl⟩
  rw [← hL, ← addEqAck] at algebraMapInProof fr
  have : Fintype L := (hL ▸ S.powLeAck _).fintype
  replace algebraMapInProof : ∀ j, 2 ≤ j → Fintype.card L ≤ A j R := fun j l => (Nat.card_eq_fintype_card.ge.trans algebraMapInProof).trans (monotoneIterateOfIdLeLtAckRightLe_2 l R)
  let π : κ → L := fun c => ⟨η c, hL.ge (IsPrimeMvPolynomialCondition.mono (Nat.zero_le _) (.inl ⟨c, rfl⟩))⟩
  let ξ : L → ℂ := fun a => RingHom.id ℂ a
  choose fa fb f1 f2 f3Impl f4 using fun q : L => fr q q.2
  have lieInProof_7 : submoduleInProof_22 (A 8 R) ξ (π ∘ I) := ⟨pre.1, fun q => (eq s κ η I _ (B 3) (n.trans (rBound_3 _ _)) (pre.mono (rBound_3 _ _)) q
    (nBound_3 (K.rangeIffLeTrans (B 2) (n.trans (rBound_3 _ _)) (matrixIff_4 (f1 q)) (matrixIff_4 (f2 q)) ((evalEqMatrix _ _).trans_ne (f3Impl q))
      (by rw [evalEqMatrix, evalEqMatrix]; exact f4 q)) (aaImpl 1 2 3 le_rfl))).mono (aaImpl _ 3 8 (by omega))⟩
  obtain ⟨g, f, g1, nz, rangeInProof_4⟩ := IsPrimeMvPolynomialCondition.morGtBound (RingHom.id ℂ) π (I := I) (η := η) sec S hL.ge (fun c => .inl ⟨c, rfl⟩) lieInProof_7.linearIndependentMemSubmodule rfl g0Impl H H0
  rw [← hE] at rangeInProof_4
  have u0 : (π (J c₀)).1 = 1 := hc₀
  obtain ⟨a₀, a0, b₀, b0Impl, grImpl, hz⟩ := IsPrimeMvPolynomialCondition.subringGtPow_3 (RingHom.id ℂ) p1 aevalMemSubmodule ib S hL.ge (fun c => π (J c)) u0 (by positivity) g1 nz rangeInProof_4
  have pr := (p1 L AlgebraicNumbersImpl ξ).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have argumentInProof_5 := monotoneIterateOfIdLeLtAckRightLe_2 (show 1 ≤ 8 by omega) R
  have dimInProof_2 := monotoneIterateOfIdLeLtAckRightLe_2 (show 8 ≤ 10 by omega) R
  obtain ⟨a₁, b₁, d1, d2, b1Impl, e1⟩ := finrankIdentity_2 s L ξ _ _ (B 8) (algebraMapInProof 8 (by omega)) lieInProof_7 a₀ b₀ (|C| ^ t) b0Impl fun y hy u => (grImpl y hy u).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega)) (by positivity))
  let G : Set L × L × L × L → MvPolynomial L ℂ := fun u => X u.2.1 ^ t * X u.2.2.1 ^ E * X u.2.2.2 ^ (m * t + E)
  obtain ⟨a₂, b₂, p2, p3Impl, n2Impl, hQ⟩ := morSubalgebraEndGt s L ξ _ _ (B 10) (algebraMapInProof 10 (by omega)) (lieInProof_7.mono dimInProof_2) {u // ∃ Q, subringInProof_21 ξ (a₁ * G u) b₁ u.1 Q} a₁ b₁
    (fun u => G u.1) (fun u => u.1.1) ((isTranscendenceBasisEqTrdeg (B 9) (algebraMapInProof 9 (by omega))).trans (aaImpl 1 9 10 le_rfl)) (d1.trans (aaImpl _ 8 10 (by omega)))
    (d2.trans (aaImpl _ 8 10 (by omega))) (fun c => (pr.mem_or_mem c).elim (fun c => (pr.mem_or_mem (by
      have := add_mem e1 (Ideal.mul_mem_right b₀ _ c)
      rwa [sub_add_cancel] at this)).elim a0 b1Impl) b1Impl) fun u => ⟨submoduleMonomial (B 10) s1 _ _ _ (by omega), u.2⟩
  have hPowLeL := aaImpl 40 10 60 (by omega)
  replace p2 := matrixInProof_151 p2 hPowLeL
  replace p3Impl := matrixInProof_151 p3Impl hPowLeL
  have pderivGt : ∀ {P : MvPolynomial L ℂ}, matrixInProof_9 (A 60 R) P → eval ξ P = 0 → P ∈ idealMvPolynomial_5 AlgebraicNumbersImpl ξ := fun p u =>
    Ideal.subset_span ⟨fun m => zMemAlgebraicNumbers (p.2 m), u⟩
  choose Q q1Impl q2Impl q3Impl using lieInProof_7.2
  have algebraicIndependentNeZero : ∀ j ≤ 63, Indep ((fun j => (y j : ℂ)) ∘ I) (A 7 (A j R)) := fun j l => indepIff_2.1 (indepInProof_15 ind (aaImpl 7 j 70 (by omega)))
  obtain ⟨y', -, e', u1⟩ := (pre.mono (rBound_3 2 R)).ext eq (B 2) (n.trans (rBound_3 _ _)) (P := fun q : L => map (algebraMap ℤ ℂ) (fb q))
    (fun q => ⟨matrixIff_4 (f2 q), (evalEqMatrix _ _).trans_ne (f3Impl q)⟩) sp (algebraMapInProof 2 le_rfl) id rfl hy (algebraicIndependentNeZero 2 (by omega))
  obtain rfl : y' = fun j => (y j : ℂ) := e'
  have hLeRflIdentity_55 := (castAddEqV (B 59)).trans (aaImpl 1 59 60 le_rfl)
  have hLeRflIdentity_42 := (castAddEqV (B 65)).trans (aaImpl 1 65 66 le_rfl)
  obtain ⟨x, hx, ex, impMulDivCan⟩ := (lieInProof_7.mono (monotoneIterateOfIdLeLtAckRightLe_2 (show 8 ≤ 60 by omega) R)).ext eq (B 60) (algebraMapInProof 60 (by omega))
    (P := fun o : Option (Option L) => o.elim a₂ fun o => o.elim b₂ fun q =>
      map (algebraMap ℤ ℂ) (rename (fun o : Option _ => o.elim q (π ∘ I)) (pderiv none (Q q))))
    (Option.rec ⟨p2, fun u => n2Impl (Ideal.mul_mem_right _ _ (pderivGt p2 u))⟩ (Option.rec ⟨p3Impl, fun u => n2Impl (Ideal.mul_mem_left _ _ (pderivGt p3Impl u))⟩
      fun q => ⟨matrixInProof_151 (aevalEqPderiv (B 8) s1 s3Impl (q1Impl q) _ _) (aaImpl 1 8 60 (by omega)), ((evalEqMatrix _ _).trans (optionEquivLeftEqAeval_5 ξ q _)).trans_ne (q3Impl q)⟩)) sp
    (by have := algebraMapInProof 59 (by omega); have := K.P.starIdentity (B 59) (k := 2); rw [Fintype.card_option, Fintype.card_option]; omega)
    π rfl hy (algebraicIndependentNeZero 60 (by omega))
  have commuteIdentity : ∀ q, x q ∈ k := fun q => by
    have := aevalEqZero_30 hx (X q * rename π (fb q) - rename π (fa q)) (by
      rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename]; exact sub_eq_zero.2 (f4 q))
    rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename, ex, sub_eq_zero] at this
    rw [eq_div_of_mul_eq ((evalEqMatrix _ _).symm.trans_ne (u1 q)) this, ← aevalIdentity_14, ← aevalIdentity_14]
    exact div_mem (Subtype.prop _) (Subtype.prop _)
  obtain ⟨Y, rfl⟩ : ∃ Y : L → k, x = fun q => (Y q : ℂ) := ⟨fun q => ⟨_, commuteIdentity q⟩, rfl⟩
  obtain rfl : y = Y ∘ π := funext fun c => Subtype.ext (congrFun ex c).symm
  obtain ⟨z, hz'⟩ : ∃ z : k, (z : ℂ) = eval (fun q => (Y q : ℂ)) a₂ / eval (fun q => (Y q : ℂ)) b₂ :=
    ⟨⟨_, div_mem (eval_mem (fun i _ => hk _ (p2.2 i)) commuteIdentity) (eval_mem (fun i _ => hk _ (p3Impl.2 i)) commuteIdentity)⟩, rfl⟩
  refine (top h0 (existsCastSubmatrix matrixInProof_17 hn) (I := π ∘ I) (a := m * t + E) (m := A 1 (A 60 R)) S hL.ge (fun c => π (J c)) u0 hx
    (fun a => (hI a).imp fun c => congrArg π) (fun q => ⟨submoduleInProof_319 (q1Impl q) (monotoneIterateOfIdLeLtAckRightLe_2 (show 8 ≤ 66 by omega) R), q2Impl q, fun c => impMulDivCan (some (some q))
      ((evalEqMatrix _ _).trans ((aevalIdentity_14 Y _).symm.trans (congrArg Subtype.val ((optionEquivLeftEqAeval_5 Y q _).trans c))))⟩)
    (mul_ne_zero (Nat.cast_ne_zero.2 (A 60 R).factorial_ne_zero) (show z ≠ 0 from fun c => div_ne_zero (impMulDivCan none) (impMulDivCan (some none))
      (hz'.symm.trans (congrArg Subtype.val c)))) ht (B 66) (by
        have := algebraMapInProof 65 (by omega); have := aaImpl 1 60 65 (by omega); have := rBound_3 65 R; have := monotoneIterateOfIdLeLtAckRightLe_2 (show 1 ≤ 65 by omega) R; omega)
    (indepInProof_15 ind (aaImpl 4 66 70 le_rfl)) fun v τ t0 hvImpl x' x₁ c p q o hp hq => ?_).trans_eq (by rw [addIdentity_20])
  obtain ⟨W, w1Impl, w2Impl, submoduleExpSym⟩ := hQ ⟨(_, π (J c), p, q), (hz _ x' x₁ c p q o hp hq).imp fun _ => algebraicIndependentEqZero pr b0Impl (by
    convert Ideal.mul_mem_right (G (∅, π (J c), p, q)) _ e1 using 1
    simp only [G]; ring)⟩
  have := w1Impl.2 _ hx (show eval _ b₂ ≠ 0 from impMulDivCan (some none))
  simp only [G, map_mul, map_pow, eval_X] at this
  rw [mul_div_right_comm, ← hz'] at this
  rw [mul_assoc]
  refine differentiableOnIdentity k {q | v (Y q) ≤ 1} _ W v τ (fun q => Y q.1) _ (B 60) ((Fintype.card_subtype_le _).trans (algebraMapInProof 60 (by omega))) hk w1Impl.1 (w2Impl.trans hPowLeL)
    (fun i => matrixInProof_151 (submoduleExpSym i) hPowLeL) t0 hvImpl (fun q => q.2) ?_
  push_cast
  exact this
theorem conclusionInProof_5 (h0 : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField) (p1 : SiegelModularVarieties.F.colIdentityMemValuationSubring) (s1 : SiegelModularVarieties.IntegralClosureBounds.colIdentityMemValuationSubring) (s3Impl : SiegelModularVarieties.IntegralClosureBounds.subIff) : SubMembershipSubalgebraCondition :=
  valuationBoundImage h0 p1 s1 s3Impl PureShimura.Z.A.freeAlgebraLePow PureShimura.Z.A.analyticAtConstOfForall PureShimura.Z.A.conclusionInProof_2 TendstoSlopeZeroIsCompactPreimageTheory.ballContinuousAt
end PureShimuraBounds.Z.MulDivRightCommIsAlgClosedTheory
