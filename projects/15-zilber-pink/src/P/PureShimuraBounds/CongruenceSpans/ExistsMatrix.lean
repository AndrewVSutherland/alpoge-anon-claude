import P.IntegralShimuraModels.IntegralLieConnections.AlgebraMapFactoria
import P.PureShimuraBounds.SpreadingOutSubrings.LiePlaceMaxCondition
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.SubalgebraIffLie
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.Gstep

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.subalgebraInProof_2
open Matrix PureShimura PureShimura.L PureShimura.ChevalleyGroups PureShimura.IntegralLieConnections AckLeAckLtAckRightTheory IsLocalRing
open PadicEtaleCharts.SplitTorusWeights (matrixIff_3 mvPolynomialEqInr)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {R b : ℕ}

theorem existsRBoundSep {s : matrixInProof_3.DepTauCardDepData} {l} {H : SingleSubmoduleSpanCoprimeData s.N l} {μ} (d : s.L = H.L ∧ Std H ∧ ∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) (hR : ContainsSpecialLinearImpl R)
    (sz : Sc R H.L) (e : submoduleInProof_12 R 6 ≤ b) : ∃ 𝒬, C.SubmoduleMvPolynomialOutRowData b s H μ 𝒬 := by
  have σ := d.2.1
  have h := rBound_8 hR
  obtain ⟨c, c1, 𝒬, q, sep⟩ := subalgebraIffLie H σ hR sz
  obtain ⟨c', c2, subMembership⟩ := gMemSubalgebra H σ hR sz
  obtain ⟨c'', c3Impl, -, logLeNatAbs⟩ := valuationLtOne_14 _ l H σ R hR sz
  obtain ⟨S, s1, s2⟩ := topEqMatrix_2 σ sz h
  have tendstoGtAtTop : R ≤ b := (xLePow_2 6 R).trans e
  have addBound : submoduleInProof_12 R 3 ≤ b := (powBoundInProof_27 (by omega) R).trans e
  have z : ∀ {x : ℤ}, BoundedDegreeCondition_3 R 1 x → |x| ≤ b := fun a => by rw [Int.abs_eq_natAbs]; exact Nat.cast_le.2 ((a.trans_eq (pow_one R)).trans tendstoGtAtTop)
  refine ⟨𝒬, ⟨d, ⟨max c c', fun k _ _ ok g => ⟨sep k (subalgebraInProof_100 (le_max_left _ _) ok) g, fun μ =>
    ⟨subalgebraInProof_99 ⊤ g, fun h => subMembership k (subalgebraInProof_100 (le_max_right _ _) ok) μ g h.1 h.2⟩⟩⟩, ⟨S, s2⟩,
      lieMemSubalgebra genSubmodule comapIdentityConnectedComponentIn submoduleMatrixSubalgebra Decompositions.unitRangeFilter PureShimura.PadicFrobenius.hInlGt.subringInProof_264 H σ⟩, ⟨d.1 ▸ ⟨sz.1.trans tendstoGtAtTop, fun i j k => z (sz.c i j k)⟩,
    ((lLeN σ).trans sz.1).trans tendstoGtAtTop, fun i a => z (sz.wt σ i a), fun a => z ?_, fun Q u => ⟨(q Q u).1.trans addBound, fun m =>
      ((q Q u).2 m).trans (Nat.cast_le.2 addBound)⟩⟩, ⟨S, fun δ u i j => subringMono (s1 δ u i j) e, s2⟩, fun p n k _ _ _ hp lt n0 g a1 a2 a3 => ?_⟩
  · obtain ⟨i, f⟩ := σ.base.1 a
    have := d.2.2 i
    have := (s.w i).2
    rw [f, single_one_dotProduct] at *
    rw [BoundedDegreeCondition_3, pow_one]; omega
  have un : ∀ c ≤ subgroupInProof R 7, IsUnit (c.factorial : k) := fun c u => Ne.isUnit fun o => (hp.dvd_factorial.1 ((CharP.cast_eq_zero_iff k p _).1 o)).not_gt
    (((u.trans (subgroupSubmodule h)).trans ((powBoundInProof_27 (by omega) R).trans e)).trans_lt lt)
  have h2 : (2 : k) ≠ 0 := by simpa using (un 2 (le_trans (by omega) (xBound h))).ne_zero
  have w : ∀ u : FlipCondition s.N k, Commute u (matrixMembership s k) ↔ SubringCondition_20 H μ u := fun u => (iffMatrixMembership h2 u).trans
    (forall₃_congr fun i j _ => by have := d.2.2 i; have := d.2.2 j; omega)
  replace sep := sep k (Decompositions.subringInProof_78 (un c c1))
  obtain ⟨g', g1, g2⟩ := Decompositions.mulEqOne (subalgebraInProof_57 σ sz h le_rfl k (un _ (ackBound_9 h (by omega)))).1.toTwoFamGenSymData
    (subMembership k (Decompositions.subringInProof_78 (un c' (c2.trans (ackBound_9 h (by omega))))) μ g ((sep g).2 ⟨a1, a3⟩) ((w g).1 a2))
  haveI : ExpChar k p := .prime hp
  haveI : IsAdicComplete (maximalIdeal k) k := by rw [maximalIdeal_eq_bot]; infer_instance
  haveI : IsAlgClosed (ResidueField k) := .of_ringEquiv k _ (.ofBijective (residue k) ⟨(residue k).injective, Ideal.Quotient.mk_surjective⟩)
  obtain ⟨u, u1, primrecGtUnpair⟩ := logLeNatAbs (evalGt ⊤ μ) k (iterateFrobenius k p n) (p ^ n) 1 (hp.two_le.trans (Nat.le_self_pow n0.ne' p))
    (Decompositions.subringInProof_78 (un c'' (c3Impl.trans (ackBound_9 h (by omega))))) (fun a => by simp [iterateFrobenius_def]) ⟨isUnit_one, fun y => by simp⟩
    (fun i j o => by rw [not_not.1 (mt one_apply_ne o)]) g' g1
  obtain ⟨wittVector, u4⟩ := subalgebraInProof_99 ⊤ u u1
  rw [mul_one, one_mul] at primrecGtUnpair
  exact ⟨u, ((sep u).1 wittVector).1, (w u).2 u4, ((sep u).1 wittVector).2, (congrArg (· * g) primrecGtUnpair.symm).trans (by rw [mul_assoc, mul_eq_one_comm.1 g2, mul_one])⟩
theorem existsMatrix_26 (o : SubringMatrixConditionCondition) (D : Dt) (hR : ContainsSpecialLinearImpl R) (c : D.n ≤ R) (e : A 1 R ≤ b) :
    ∃ (s : matrixInProof_3.DepTauCardDepData) (l : ℕ) (H : SingleSubmoduleSpanCoprimeData s.N l), ∃ ν 𝒬 E₀, C.SubmoduleMvPolynomialOutRowData b s H ν 𝒬 ∧ FInProof D s E₀ := by
  obtain ⟨s, l, H, ν, -, E, ⟨⟨d1, σ, d2⟩, -⟩, b1Impl, ⟨f1, f2, f3Impl, f4, f5⟩, b2Impl⟩ := o D
  have h := rBound_8 hR
  obtain ⟨H', w, σ', sz, β, u, sh, hm⟩ := chartAtEqFderiv σ ((f1 ▸ E.rank_le_width).trans c) h
  obtain ⟨β', i⟩ := u.exists_right_inv
  have u' := isUnit_det_of_left_inverse i
  have t : ∀ a j, β' a j ≠ 0 → s.w j = s.w a := fun a j z => Fin.ext (Int.natCast_inj.1 (by
    rw [d2, d2, not_not.1 (mt (Decompositions.ProjectiveVarietiesCondition.fderivIdentity (H := H) (w := .refl _) (fun i j r => sh i j (sub_ne_zero.2 r)) i a j) z)]; rfl))
  have k : ∀ a (M M' : Matrix (Fin s.N) (Fin D.n) ℂ), (∀ j, s.w j = s.w a → M j = M' j) → (β' * M) a = (β' * M') a := fun a M M' z =>
    funext fun x => by
      rw [mul_apply, mul_apply]
      exact Finset.sum_congr rfl fun j _ => (em (β' a j = 0)).elim (fun r => by rw [r, zero_mul, zero_mul]) fun r => by rw [z j (t a j r)]
  rw [← w] at d2
  have grImpl : ∀ a j k, H'.L.c a k j ≠ 0 → (s.w k : ℕ) + 1 = s.w a + s.w j := fun a j k z => by
    have := d2 k
    rw [H'.grImpl _ _ _ z, add_dotProduct] at this
    have := d2 a
    have := d2 j
    omega
  obtain ⟨𝒬, q⟩ := existsRBoundSep (s := ⟨s.N, H'.L, s.w, grImpl, s.m, s.low⟩) ⟨rfl, σ', d2⟩ (hR.trans (xBound h)) sz (((monotoneInProof.iterate 6 (subgroupSubmodule h)).trans ((submoduleIdentity_85 6 2).le.trans (powBoundUnfold hR))).trans e)
  refine ⟨⟨s.N, H'.L, s.w, grImpl, s.m, s.low⟩, l, H', ν, 𝒬, β' * E, q, b1Impl, ⟨(rank_mul_eq_right_of_isUnit_det _ _ u').trans f1, matrixIff_3.1 (((matrixIff_3.2 hm).fderivIdentity i).mul (matrixIff_3.2 (d1 ▸ f2))),
    fun x => by rw [← f3Impl, ← mulVec_mulVec, (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 u')).eq_iff' (mulVec_zero _)],
    by rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ u', f4], fun a => ⟨fun z => ?_, fun z => ?_⟩⟩, ?_⟩
  · exact (congrFun (Matrix.mul_assoc β' E _) a).trans ((k a (E * D.natDegreeNeEval_2 D.y₀) 0 fun j r => (f5 j).1 (r.trans_ne z)).trans (congrFun (Matrix.mul_zero β') a))
  · exact (congrFun (Matrix.mul_assoc β' E _) a).trans (k a (E * D.pm D.y₀) E fun j r => (f5 j).2 (r.trans z))
  · change β' * E * (-Complex.I • D.ofRealIdentity_2 D.y₀) = matrixMembership s ℂ * (β' * E)
    rw [Matrix.mul_assoc, b2Impl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, matrixMembership, mvPolynomialEqInr.2 fun a j z => by rw [t a j z]]

end PureShimuraBounds.subalgebraInProof_2
