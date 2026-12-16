module
public import P.RationalPointApproximation.PlaceApproximation.MvPolynomialEqLam
public import P.Framework.SubmoduleSystems.CAT0Geometry.AddBound

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {n n' : B.T.toLatticeSystem.X}

private theorem hSSIdentityMem (T : ArithmeticProofFramework.ClosedSubmoduleSystem) : T.o ∈ T.C Unit :=
  T.L_le_C Unit (by simpa only [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] using T.pow_mem Unit)

private theorem closedLeAbsSelf {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {Λ : T.Sub Unit} (h : ElimInrCondition T Λ) (t : ℝ) : ElimInrCondition T (T.scale t Λ) := by
  obtain ⟨hL, φ, h1, h2⟩ := h
  have ho := hSSIdentityMem T
  have hΛ := T.L_le_C Unit hL
  have hlo : T.scale (φ + |t|) T.o ≤ T.scale t Λ :=
    calc T.scale (φ + |t|) T.o ≤ T.scale (t + φ) T.o :=
          ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith [le_abs_self t, neg_abs_le t]) ho
      _ = T.scale t (T.scale φ T.o) := ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ ho
      _ ≤ T.scale t Λ := (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof t (T.scale_mem_C _ _ ho) hΛ).2 h1
  have hupImpl : T.scale t Λ ≤ T.scale (-(φ + |t|)) T.o :=
    calc T.scale t Λ ≤ T.scale t (T.scale (-φ) T.o) := (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof t hΛ (T.scale_mem_C _ _ ho)).2 h2
      _ = T.scale (t + -φ) T.o := (ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ ho).symm
      _ ≤ T.scale (-(φ + |t|)) T.o := ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith [le_abs_self t, neg_abs_le t]) ho
  exact ⟨ArithmeticProofFramework.ClosedSubmoduleSystem.hSTendstoMem t hL, φ + |t|, hlo, hupImpl⟩

private theorem hLH1 {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {Λ Λ' : T.Sub Unit} (h : ElimInrCondition T Λ) (h' : ElimInrCondition T Λ') :
    ElimInrCondition T (Λ ⊓ Λ') := by
  obtain ⟨hL, φ, h1, h2⟩ := h
  obtain ⟨hL', φ', h1Impl, -⟩ := h'
  have ho := hSSIdentityMem T
  exact ⟨(T.L Unit).inf_mem hL hL', max φ φ',
    le_inf ((ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (le_max_left φ φ') ho).trans h1)
      ((ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (le_max_right φ φ') ho).trans h1Impl),
    inf_le_left.trans (h2.trans (ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (neg_le_neg (le_max_left φ φ')) ho))⟩

private def aevalIdentity_180 {Λ : B.T.Sub Unit} (h : ElimInrCondition B.T Λ) (w : M.F) : B.T.toLatticeSystem.X :=
  algebraicIndependentEqZero h ((B.isTranscendenceBasisInProof Λ h).surjectiveIffValuation.realizeFiltration w)

private theorem aevalIdentityIdentity_127 {Λ : B.T.Sub Unit} (h : ElimInrCondition B.T Λ) (w : M.F) :
    (aevalIdentity_180 h w).pt.1 = ((B.isTranscendenceBasisInProof Λ h).surjectiveIffValuation.realizeFiltration w).pt.1 := by
  unfold aevalIdentity_180
  exact subtypeEqInProof h _

private theorem isLUBGtGrpOver_2 {Λ : B.T.Sub Unit} (h : ElimInrCondition B.T Λ) {w : M.F}
    (hw : (Set.range w.step).Finite) :
    IsLUB (Set.range fun β : ℝ => B.T.scale (-β) (subInProof_104 h (B.grpOver (w.step β))))
      ((B.isTranscendenceBasisInProof Λ h).surjectiveIffValuation.realizeFiltration w).pt.1 :=
  (B.isTranscendenceBasisInProof Λ h).surjectiveIffValuation.isLUB_realizeFiltration w hw

private theorem isLUBGtGrpOver {Λ : B.T.Sub Unit} (h : ElimInrCondition B.T Λ) {w : M.F} (hw : (Set.range w.step).Finite)
    {E : ℝ} (hE : valuationLePow h ≤ E) :
    IsLUB (Set.range fun β : ℝ => B.T.scale (-β) (Λ ⊓ B.T.scale (-E) (B.grpOver (w.step β)))) (aevalIdentity_180 h w).pt.1 := by
  have e : ∀ β, subInProof_104 h (B.grpOver (w.step β)) = Λ ⊓ B.T.scale (-E) (B.grpOver (w.step β)) := fun β => by
    rw [← closedSubmoduleSystemEq h (B.hGrpOverIdentity _).1 hE, ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity]
  rw [aevalIdentityIdentity_127]
  simp only [← e]
  exact isLUBGtGrpOver_2 h hw

private theorem integralIdentityIdentity_45 {Λ : B.T.Sub Unit} (h : ElimInrCondition B.T Λ) (w : M.F) :
    B.T.toLatticeSystem.logIndex (aevalIdentity_180 h w).pt.1 = B.T.toLatticeSystem.logIndex Λ + w.firstMoment := by
  have h1 : (B.T.isTranscendenceBasisInProof Λ h).toLatticeSystem.logIndex ((B.isTranscendenceBasisInProof Λ h).surjectiveIffValuation.realizeFiltration w).pt.1 = w.firstMoment :=
    (B.isTranscendenceBasisInProof Λ h).surjectiveIffValuation.integralIdentityIdentity_8 w
  rw [integralIdentityIdentity_12 h ((B.isTranscendenceBasisInProof Λ h).surjectiveIffValuation.realizeFiltration w).pt.2] at h1
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  rw [aevalIdentityIdentity_127]
  linarith

private theorem aevalIdentityBound_13 {Λ₁ Λ₂ : B.T.Sub Unit} (h₁ : ElimInrCondition B.T Λ₁) (h₂ : ElimInrCondition B.T Λ₂) (hle : Λ₁ ≤ Λ₂)
    {w : M.F} (hw : (Set.range w.step).Finite) : (aevalIdentity_180 h₁ w).pt.1 ≤ (aevalIdentity_180 h₂ w).pt.1 := by
  have l₂ := isLUBGtGrpOver h₂ hw (le_max_right (valuationLePow h₁) (valuationLePow h₂))
  refine (isLUBGtGrpOver h₁ hw (le_max_left (valuationLePow h₁) (valuationLePow h₂))).2 ?_
  rintro _ ⟨β, rfl⟩
  refine le_trans ?_ (l₂.1 ⟨β, rfl⟩)
  have hX := B.T.scale_mem_C (-max (valuationLePow h₁) (valuationLePow h₂)) _ (B.hGrpOverIdentity (w.step β)).1.1
  exact (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof (-β) ((B.T.C Unit).inf_mem (B.T.L_le_C Unit h₁.1) hX)
    ((B.T.C Unit).inf_mem (B.T.L_le_C Unit h₂.1) hX)).2 (inf_le_inf_right _ hle)

private theorem addIdentity_718 (t β E : ℝ) {Λ S : B.T.Sub Unit} (hΛ : Λ ∈ B.T.C Unit) (hS : S ∈ B.T.C Unit) :
    B.T.scale t (B.T.scale (-β) (Λ ⊓ B.T.scale (-(E + t)) S)) = B.T.scale (-β) (B.T.scale t Λ ⊓ B.T.scale (-E) S) := by
  have hX : Λ ⊓ B.T.scale (-(E + t)) S ∈ B.T.C Unit := (B.T.C Unit).inf_mem hΛ (B.T.scale_mem_C _ S hS)
  rw [← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ hX, show t + -β = -β + t by ring, ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ hX,
    ArithmeticProofFramework.ClosedSubmoduleSystem.infMemHSEq _ hΛ (B.T.scale_mem_C _ S hS), ← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ hS, show t + -(E + t) = -E by ring]

private theorem aevalIdentityIdentity_134 {Λ : B.T.Sub Unit} (h : ElimInrCondition B.T Λ) (t : ℝ) (ht : ElimInrCondition B.T (B.T.scale t Λ))
    {w : M.F} (hw : (Set.range w.step).Finite) : (aevalIdentity_180 ht w).pt.1 = B.T.scale t (aevalIdentity_180 h w).pt.1 := by
  obtain ⟨E, hE, hEImpl⟩ : ∃ E, valuationLePow ht ≤ E ∧ valuationLePow h ≤ E + t :=
    ⟨valuationLePow ht + valuationLePow h + |t|, by linarith [valueNonneg_186 h, abs_nonneg t],
      by linarith [valueNonneg_186 ht, neg_abs_le t]⟩
  have lt := isLUBGtGrpOver ht hw hE
  have l := isLUBGtGrpOver h hw hEImpl
  have hΛ := B.T.L_le_C Unit h.1
  have hS : ∀ β, B.grpOver (w.step β) ∈ B.T.C Unit := fun β => (B.hGrpOverIdentity _).1.1
  have hf : ∀ β, B.T.scale (-β) (Λ ⊓ B.T.scale (-(E + t)) (B.grpOver (w.step β))) ∈ B.T.C Unit := fun β =>
    B.T.scale_mem_C _ _ ((B.T.C Unit).inf_mem hΛ (B.T.scale_mem_C _ _ (hS β)))
  have hU := B.T.L_le_C Unit (aevalIdentity_180 h w).pt.2
  have hU' := B.T.L_le_C Unit (aevalIdentity_180 ht w).pt.2
  apply le_antisymm
  · apply lt.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    rw [← addIdentity_718 t β E hΛ (hS β)]
    exact (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof t (hf β) hU).2 (l.1 ⟨β, rfl⟩)
  · have h1 : (aevalIdentity_180 h w).pt.1 ≤ B.T.scale (-t) (aevalIdentity_180 ht w).pt.1 := by
      apply l.2
      rintro _ ⟨β, rfl⟩
      dsimp only
      have hb := lt.1 ⟨β, rfl⟩
      dsimp only at hb
      rw [← addIdentity_718 t β E hΛ (hS β)] at hb
      have e : B.T.scale (-t) (B.T.scale t (B.T.scale (-β) (Λ ⊓ B.T.scale (-(E + t)) (B.grpOver (w.step β))))) =
          B.T.scale (-β) (Λ ⊓ B.T.scale (-(E + t)) (B.grpOver (w.step β))) := by
        rw [← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ (hf β), neg_add_cancel, ArithmeticProofFramework.ClosedSubmoduleSystem.sIdentity (hf β)]
      rw [← e]
      exact (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof (-t) (B.T.scale_mem_C _ _ (hf β)) hU').2 hb
    calc B.T.scale t (aevalIdentity_180 h w).pt.1 ≤ B.T.scale t (B.T.scale (-t) (aevalIdentity_180 ht w).pt.1) :=
          (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof t hU (B.T.scale_mem_C _ _ hU')).2 h1
      _ = (aevalIdentity_180 ht w).pt.1 := by
          rw [← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ hU', add_neg_cancel, ArithmeticProofFramework.ClosedSubmoduleSystem.sIdentity hU']

private theorem aevalIdentityBound_12 {x x' : B.T.toLatticeSystem.X} (hx : ElimInrCondition B.T x.pt.1) (hx' : ElimInrCondition B.T x'.pt.1)
    {w : M.F} (hw : (Set.range w.step).Finite) (r : ℝ) :
    L2Point.shiftedRelativeRank (aevalIdentity_180 hx w) (aevalIdentity_180 hx' w) r ≤ L2Point.shiftedRelativeRank x x' r := by
  have hsh : ∀ A : B.T.L Unit, (ShiftLattice.shift r A).1 = B.T.scale (-r) A.1 := fun A => by
    rw [B.T.scale_eq_shift_neg, neg_neg]
    rfl
  have h'' := closedLeAbsSelf hx' (-r)
  have h0 := hLH1 hx h''
  have hb : ShiftLattice.shift r (aevalIdentity_180 hx' w).pt = (aevalIdentity_180 h'' w).pt :=
    Subtype.ext (by rw [hsh, aevalIdentityIdentity_134 hx' (-r) h'' hw])
  have hca : (aevalIdentity_180 h0 w).pt ≤ (aevalIdentity_180 hx w).pt := aevalIdentityBound_13 h0 hx inf_le_left hw
  have hcb : (aevalIdentity_180 h0 w).pt ≤ (aevalIdentity_180 h'' w).pt := aevalIdentityBound_13 h0 h'' inf_le_right hw
  have hvImpl : ∀ A : B.T.L Unit, RealValuedLattice.val A = B.T.toLatticeSystem.logIndex A.1 := fun A => rfl
  unfold L2Point.shiftedRelativeRank
  rw [hb]
  refine (RealValuedLattice.relBound _ hcb).trans (le_of_eq ?_)
  simp only [RealValuedLattice.rel]
  rw [inf_eq_right.2 hca]
  simp only [hvImpl, Sublattice.coe_inf, integralIdentityIdentity_45, hsh]
  ring

private theorem distBound_286 {x x' : B.T.toLatticeSystem.X} (hx : ElimInrCondition B.T x.pt.1) (hx' : ElimInrCondition B.T x'.pt.1)
    {w : M.F} (hw : (Set.range w.step).Finite) : dist (aevalIdentity_180 hx w) (aevalIdentity_180 hx' w) ≤ dist x x' := by
  show L2Point.l2Dist _ _ ≤ L2Point.l2Dist _ _
  unfold L2Point.l2Dist
  apply Real.sqrt_le_sqrt
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact MeasureTheory.setIntegral_mono_on
    ((L2Point.integrableOnIoi_2 _ _).add (L2Point.integrableOnIoi_2 _ _))
    ((L2Point.integrableOnIoi_2 _ _).add (L2Point.integrableOnIoi_2 _ _)) measurableSet_Ioi
    fun r _ => add_le_add (aevalIdentityBound_12 hx hx' hw r) (aevalIdentityBound_12 hx' hx hw r)

theorem distBound_214 (h : ElimInrCondition B.T n.pt.1) (h' : ElimInrCondition B.T n'.pt.1) (hn : B.surjectiveIffValuation.integralIdentity n = 0)
    (hn' : B.surjectiveIffValuation.integralIdentity n' = 0) (z : M.F) : dist (mvPolynomialEqLam B n z) (mvPolynomialEqLam B n' z) ≤ dist n n' := by
  have hclImpl : IsClosed {w : M.F | dist (aevalIdentity_180 h w) (aevalIdentity_180 h' w) ≤ dist n n'} :=
    isClosed_le (((algebraicIndependentEqZero h).continuous.comp (B.isTranscendenceBasisInProof _ h).surjectiveIffValuation.continuous_realizeFiltration).dist
      ((algebraicIndependentEqZero h').continuous.comp (B.isTranscendenceBasisInProof _ h').surjectiveIffValuation.continuous_realizeFiltration)) continuous_const
  have hallImpl := (hclImpl.closure_subset_iff (s := {w : M.F | (Set.range w.step).Finite})).2
    fun w hw => distBound_286 h h' hw
  rw [L2Filtration.dense_finiteRange.closure_eq] at hallImpl
  rw [unfoldDifPosEq h, unfoldDifPosEq h']
  exact hallImpl (Set.mem_univ z.shiftByNegFirstMoment)

end ArtinLSeries.PlaceApproximation
