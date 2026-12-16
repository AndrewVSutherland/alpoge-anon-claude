module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal2

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.ZeroNeTopSupMemTheory
open SubmoduleSystem SubmoduleSystem.Sub ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {n : T.toSubmoduleSystem.Sub Unit}

theorem integrableOnIoi_5 {f : ℝ → ℝ} (hf : Antitone f) {a : ℝ} (h : ∀ r, a ≤ r → f r = 0) :
    IntegrableOn f (Ioi 0) := by
  have cover : Ioi (0 : ℝ) ⊆ Icc 0 (max a 0) ∪ Ioi (max a 0) := fun r hr => by
    rcases le_or_gt r (max a 0) with h' | h'
    exacts [.inl ⟨le_of_lt hr, h'⟩, .inr h']
  refine (IntegrableOn.union ((hf.antitoneOn _).integrableOn_isCompact isCompact_Icc) ?_).mono_set cover
  exact integrableOn_zero.congr_fun (fun r hr => (h r ((le_max_left _ _).trans (le_of_lt hr))).symm)
    measurableSet_Ioi

def drop (A B : T.toSubmoduleSystem.Sub Unit) (r : ℝ) : ℝ := (T.rel A (T.scale (-r) B)).toReal

theorem dropNonneg (A B : T.toSubmoduleSystem.Sub Unit) (r : ℝ) : 0 ≤ drop A B r := ENNReal.toReal_nonneg

theorem relEqDrop (A B : T.L Unit) (r : ℝ) : RealValuedLattice.rel A (ShiftLattice.shift r B) = drop A.1 B.1 r := by
  rw [drop, T.scale_eq_shift_neg, neg_neg, LatticeSystem.relEqENNReal_2, ENNReal.toReal_ofReal (RealValuedLattice.relNonneg _ _)]
  rfl

theorem maxIdentity_2 (x x' : T.toLatticeSystem.X) (r : ℝ) : L2Point.shiftedRelativeRank x x' r = drop x.pt.1 x'.pt.1 r :=
  relEqDrop x.pt x'.pt r

theorem specIdentity_5 : (ShiftLattice.base : T.L Unit).1 = T.o := ClosedSubmoduleSystem.nIdentity T.o

variable {A A' B B' : T.toSubmoduleSystem.Sub Unit}

theorem dropEqRel (hB : B ∈ T.L Unit) : drop A B 0 = (T.rel A B).toReal := by
  rw [drop, neg_zero, sIdentity (T.L_le_C _ hB)]

theorem antitoneDrop (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : Antitone (drop A B) := fun r r' h => by
  have le : T.scale (-r) B ≤ T.scale (-r') B := subAddCancelSubNonnegLe (neg_le_neg h) (T.L_le_C _ hB)
  refine ENNReal.toReal_mono (LatticeSystem.relDistinct (N := T.toLatticeSystem) ⟨A, hA⟩ ⟨_, hSTendstoMem (-r) hB⟩) ?_
  simpa only [T.rel_eq_zero_of_le le, add_zero] using T.relBound_2 A (T.scale (-r) B) (T.scale (-r') B)

theorem dropEqZero (hB : B ∈ T.L Unit) {a b r : ℝ} (h : A ≤ T.scale (-a) T.o) (h' : T.scale b T.o ≤ B)
    (hr : a + b ≤ r) : drop A B r = 0 := by
  have hC := T.L_le_C _ submoduleSystemSubMem_2
  have e : T.scale (-r + b) T.o = T.scale (-r) (T.scale b T.o) := singleEqMul _ _ hC
  have le : A ≤ T.scale (-r) B := h.trans <| (subAddCancelSubNonnegLe (by linarith) hC).trans <| e.trans_le <|
    (monotoneInProof _ (T.scale_mem_C _ _ hC) (T.L_le_C _ hB)).2 h'
  rw [drop, T.rel_eq_zero_of_le le, ENNReal.toReal_zero]

def valuationIdentity_4 (hn : n ∈ T.L Unit) {φ : ℝ} (h : T.scale φ T.o ≤ n) (h' : n ≤ T.scale (-φ) T.o) : T.toLatticeSystem.X where
  pt := ⟨n, hn⟩
  chain s hs := by
    have := T.scale_eq_shift_neg (-s) (⟨n, hn⟩ : T.L Unit)
    rw [neg_neg] at this
    exact ((sIdentity (T.L_le_C _ hn)).ge.trans (subAddCancelSubNonnegLe (neg_nonpos.2 hs) (T.L_le_C _ hn))).trans this.le
  integrableOn_rel_pt_shift_base := by
    simp only [relEqDrop, specIdentity_5]
    exact integrableOnIoi_5 (antitoneDrop hn submoduleSystemSubMem_2) (a := φ + 0) fun r =>
      dropEqZero submoduleSystemSubMem_2 h' (sIdentity (T.L_le_C _ submoduleSystemSubMem_2)).le
  integrableOn_rel_base_shift_pt := by
    simp only [relEqDrop, specIdentity_5]
    refine integrableOnIoi_5 (antitoneDrop submoduleSystemSubMem_2 hn) (a := 0 + φ) fun r => dropEqZero hn ?_ h
    rw [neg_zero, sIdentity (T.L_le_C _ submoduleSystemSubMem_2)]

theorem relLeDist_2 (x x' : T.toLatticeSystem.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := by
  have h := L2Point.rankBound x x'
  have rk : ShiftLattice.rank (T.L Unit) = 1 := by
    show ((Fintype.card Unit : ℕ) : ℝ) = 1
    simp
  rw [rk, Real.sqrt_one, one_mul, RealValuedLattice.relIdentity_2] at h
  rw [LatticeSystem.relEqENNReal_2, ENNReal.toReal_ofReal (RealValuedLattice.relNonneg _ _)]
  linarith [RealValuedLattice.relNonneg x'.pt x.pt]

theorem distIdentity_11 (x x' : T.toLatticeSystem.X) :
    dist x x' = √(2 * ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r)) := by
  simp only [L2Point.distEqIoi, maxIdentity_2]

theorem onePointLeCard (x x' : T.toLatticeSystem.X) {φ : ℝ} (h₁ : T.scale φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.scale (-φ) T.o)
    (h₁' : T.scale φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.scale (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ : 0 ≤ φ := valueNonneg_80 (h₁.trans h₂)
  have hx := x.pt.2
  have hx' := x'.pt.2
  set g := fun r => drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r
  have anti : Antitone g := (antitoneDrop hx hx').add (antitoneDrop hx' hx)
  have zero : ∀ r, φ + φ ≤ r → g r = 0 := fun r hr => by
    simp only [g, dropEqZero hx' h₂ h₁' hr, dropEqZero hx h₂' h₁ hr, add_zero]
  have int := integrableOnIoi_5 anti zero
  have split : ∫ r in Ioi (0:ℝ), g r = ∫ r in (0:ℝ)..φ + φ, g r := by
    rw [intervalIntegral.integral_of_le (by linarith), ← Ioc_union_Ioi_eq_Ioi (by linarith : (0:ℝ) ≤ φ + φ),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (int.mono_set Ioc_subset_Ioi_self)
        (int.mono_set (Ioi_subset_Ioi (by linarith))),
      show ∫ r in Ioi (φ + φ), g r = 0 from setIntegral_eq_zero_of_forall_eq_zero fun r hr => zero r (le_of_lt hr),
      add_zero]
  have bound : ∫ r in (0:ℝ)..φ + φ, g r ≤ ∫ _ in (0:ℝ)..φ + φ, g 0 :=
    intervalIntegral.integral_mono_on (by linarith) anti.intervalIntegrable intervalIntegrable_const
      fun r hr => anti hr.1
  have g0Impl : g 0 = (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal := by
    simp only [g, dropEqRel hx', dropEqRel hx]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, g0Impl] at bound
  have pos : 0 ≤ ∫ r in Ioi (0:ℝ), g r :=
    setIntegral_nonneg measurableSet_Ioi fun r _ => add_nonneg (dropNonneg _ _ _) (dropNonneg _ _ _)
  rw [distIdentity_11, Real.sq_sqrt (mul_nonneg zero_le_two pos), split]
  nlinarith [bound]

def trunc (x : T.toLatticeSystem.X) (φ : ℕ) : T.toLatticeSystem.X :=
  valuationIdentity_4 (n := x.pt.1 ⊓ T.scale (-(φ : ℝ)) T.o ⊔ T.scale φ T.o) (φ := φ)
    ((T.L Unit).sup_mem ((T.L Unit).inf_mem x.pt.2 (hSTendstoMem _ submoduleSystemSubMem_2)) (hSTendstoMem _ submoduleSystemSubMem_2)) le_sup_right
    (sup_le inf_le_right (subAddCancelSubNonnegLe (neg_le_self φ.cast_nonneg) (T.L_le_C _ submoduleSystemSubMem_2)))

theorem truncIdentity_8 (x : T.toLatticeSystem.X) (φ : ℕ) :
    (trunc x φ).pt.1 = x.pt.1 ⊓ T.scale (-(φ : ℝ)) T.o ⊔ T.scale φ T.o := rfl

theorem tendstoGtRel_6 (x : T.toLatticeSystem.X) :
    Tendsto (fun φ => T.rel (trunc x φ).pt.1 x.pt.1 + T.rel x.pt.1 (trunc x φ).pt.1) atTop (𝓝 0) := by
  have tails := (T.tails x.pt.1 x.pt.2).comp tendsto_natCast_atTop_atTop
  simp only [ClosedSubmoduleSystem.nIdentity] at tails
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tails (fun _ => bot_le) fun φ => ?_
  simp only [Function.comp_apply, truncIdentity_8]
  rw [add_comm]
  generalize T.scale (-(φ : ℝ)) T.o = P
  generalize T.scale (φ : ℝ) T.o = Q
  generalize x.pt.1 = X
  refine add_le_add ((T.relBound_2 X (X ⊓ P) _).trans ?_) ((T.relBound_2 _ (Q ⊔ X) X).trans ?_)
  · rw [T.rel_eq_zero_of_le le_sup_left, add_zero]
    simpa only [inf_idem, inf_comm P] using T.relBound_7 X P X
  · rw [T.rel_eq_zero_of_le (sup_le (inf_le_left.trans le_sup_right) le_sup_left), zero_add]
    simpa only [sup_idem] using T.relLeENNReal Q X X

theorem dropBound (x : T.toLatticeSystem.X) (φ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r ≤ drop T.o x.pt.1 r + drop x.pt.1 T.o r := by
  have hC := T.L_le_C _ submoduleSystemSubMem_2
  let O : T.L Unit := ⟨T.o, submoduleSystemSubMem_2⟩
  let P : T.L Unit := ⟨_, hSTendstoMem (-(φ : ℝ)) submoduleSystemSubMem_2⟩
  let Q : T.L Unit := ⟨_, hSTendstoMem (φ : ℝ) submoduleSystemSubMem_2⟩
  have hPowBoundIdentity_3 : Q ≤ O := T.scale_le _ φ.cast_nonneg _ hC
  have hSIdentityIdentity : O ≤ P := (sIdentity hC).ge.trans (subAddCancelSubNonnegLe (neg_nonpos.2 φ.cast_nonneg) hC)
  have hx : x.pt ≤ ShiftLattice.shift r x.pt := x.chain r hr
  have e₁ : drop (trunc x φ).pt.1 x.pt.1 r = RealValuedLattice.rel (x.pt ⊓ P ⊔ Q) (ShiftLattice.shift r x.pt) :=
    (relEqDrop _ _ r).symm
  have e₂ : drop x.pt.1 (trunc x φ).pt.1 r = RealValuedLattice.rel x.pt (ShiftLattice.shift r (x.pt ⊓ P ⊔ Q)) :=
    (relEqDrop _ _ r).symm
  have e₃ : drop T.o x.pt.1 r = RealValuedLattice.rel O (ShiftLattice.shift r x.pt) := (relEqDrop O x.pt r).symm
  have e₄ : drop x.pt.1 T.o r = RealValuedLattice.rel x.pt (ShiftLattice.shift r O) := (relEqDrop x.pt O r).symm
  rw [e₁, e₂, e₃, e₄]
  refine add_le_add ?_ ?_
  · refine (RealValuedLattice.relBound_13 _ _ _).trans ?_
    rw [RealValuedLattice.relEqZero (inf_le_left.trans hx), zero_add]
    exact RealValuedLattice.relBound_3 hPowBoundIdentity_3 _
  · have le : x.pt ⊓ ShiftLattice.shift r O ≤ ShiftLattice.shift r (x.pt ⊓ P ⊔ Q) := by
      rw [OrderIso.map_sup, OrderIso.map_inf]
      exact le_sup_of_le_left (inf_le_inf hx ((ShiftLattice.shift r).monotone hSIdentityIdentity))
    refine (RealValuedLattice.relBound _ le).trans_eq ?_
    rw [RealValuedLattice.rel, RealValuedLattice.rel, ← inf_assoc, inf_idem]

theorem tendstoTrunc (x : T.toLatticeSystem.X) : Tendsto (trunc x) atTop (𝓝 x) := by
  have hx := x.pt.2
  have hG : IntegrableOn (fun r => drop T.o x.pt.1 r + drop x.pt.1 T.o r) (Ioi 0) :=
    ((L2Point.integrableOnIoi L2Point.o x).add (L2Point.integrableOnIoi x L2Point.o)).congr_fun
      (fun r _ => by simp only [Pi.add_apply, maxIdentity_2, L2Point.baseIdentity_4, specIdentity_5]) measurableSet_Ioi
  have lim : Tendsto (fun φ : ℕ => ∫ r in Ioi (0:ℝ),
      (drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r)) atTop (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun φ => ((antitoneDrop (trunc x φ).pt.2 hx).add
      (antitoneDrop hx (trunc x φ).pt.2)).measurable.aestronglyMeasurable) hG (fun φ => ?_) ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      rw [Real.norm_of_nonneg (add_nonneg (dropNonneg _ _ _) (dropNonneg _ _ _))]
      exact dropBound x φ (le_of_lt hr)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      have up := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendstoGtRel_6 x)
      rw [ENNReal.toReal_zero] at up
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
        (fun φ => add_nonneg (dropNonneg _ _ _) (dropNonneg _ _ _)) fun φ => ?_
      have ht := (trunc x φ).pt.2
      refine (add_le_add (antitoneDrop ht hx (le_of_lt hr)) (antitoneDrop hx ht (le_of_lt hr))).trans_eq ?_
      rw [dropEqRel hx, dropEqRel ht, Function.comp_apply, ENNReal.toReal_add
        (LatticeSystem.relDistinct (N := T.toLatticeSystem) _ _) (LatticeSystem.relDistinct (N := T.toLatticeSystem) _ _)]
  rw [integral_zero] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  have := (lim.const_mul 2).sqrt
  rw [mul_zero, Real.sqrt_zero] at this
  exact this.congr fun φ => (distIdentity_11 _ _).symm

end ArithmeticProofFramework.ZeroNeTopSupMemTheory
