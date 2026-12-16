module

public import P.Framework.GaussianModels.StepRankIntegrals.Low
public import P.Framework.GaussianModels.StepRankIntegrals.Matrix

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace SupCommLeSupOfLeLeftTheory
open SubmoduleSystem SubmoduleSystem.Sub

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}

def linearIndependentEqInl (x : ρ → PartitionPath MixedAlphabetIndex) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) :
    FilteredColumnSystem MixedAlphabetIndex ρ (ρ ⊕ Fin n) :=
  ⟨Matrix.fromCols 1 v, Sum.elim (fun j => (x j).dilate ξ) fun _ => PartitionPath.zero, rootInProof n b ξ ϑ⟩

def expExpPos_3 (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

theorem valueNeZero_227 (t : ℝ) : expExpPos_3 t ≠ 0 := NNReal.coe_ne_zero.1 (Real.exp_pos t).ne'

private theorem relBound_87 {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] (A B C : T.Sub ι) :
    T.rel (A ⊓ C) (B ⊓ C) ≤ T.rel A B := by
  refine le_of_eq_of_le (T.toMeasuredSubmoduleSystem.relIdentity_3 ?_) (T.toMeasuredSubmoduleSystem.relBound_3 inf_le_left B)
  rw [inf_comm B C, ← inf_assoc, inf_right_idem]

private theorem relIdentity_112 {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] (φ : ℝ) (A B : T.Sub ι) :
    T.rel (T.subInProof φ A) (T.subInProof φ B) = T.rel A (T.subInProof φ B) := by
  rw [ClosedSubmoduleSystem.subInProof, sup_comm]
  exact T.toMeasuredSubmoduleSystem.relIdentity_9 (le_sup_right : _ ≤ B ⊔ _) A
variable {Z : PowerInvariantGaussianModel} {x : ρ → PartitionPath MixedAlphabetIndex} (hx : ∀ j, (x j).IsFinitelySupportedFiltration) {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → Z.M.Sub ρ} (h : MatrixSubStepIntervalIntegralData (fun j => Z.F (x j)) b v S) {ϑ : ℝ} (hValuePos_4 : 0 < ϑ)

omit [Fintype ρ] in
include hx in
theorem expIsAdmissible (t : ℝ) : (linearIndependentEqInl x b v (Real.exp t) ϑ).IsAdmissible PartitionPath.IsFinitelySupportedFiltration := by
  refine ⟨?_, matrixFromCols_2 v⟩
  rintro (j | i)
  · exact aevalIffImpMap.scale (hx j) (Real.exp_pos t)
  · exact aevalIffImpMap.zero
omit [Fintype ρ] in
include hx in
theorem expIdentity_87 (t : ℝ) :
    (fun i => Z.F ((linearIndependentEqInl x b v (Real.exp t) ϑ).x i)) = elimInProof_74 n (fun j => Z.F (x j)) (expExpPos_3 t) := by
  funext i
  rcases i with j | i
  · exact Z.rep.evalIffEqScaleRoots aevalIffImpMap Z.model (hx j) (valueNeZero_227 t)
  · exact Z.rep.zero
section Local
variable {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.LocalImpl ℓ)

def relGrpOver_10 (D : Z.LocalImpl ℓ) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ) (ϑ : ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, D.R.T.rel (D.grpOverPrimes_2.grpOver (S (i + 1)))
    (D.R.T.subInProof ϑ (D.grpOverPrimes_2.grpOver (S i) ⊔ columnImage (fun j => v j i) D.R.T.o))

def relInProof_11 (D : Z.LocalImpl ℓ) (x : ρ → PartitionPath MixedAlphabetIndex) (b : ρ → ℝ) (φ t : ℝ) : ℝ≥0∞ :=
  ∑ j, D.R.T.rel (D.R.subInProof_76 (x j) (b j) t) (D.R.T.subInProof φ (D.R.mvPolynomialEqLam (x j) (b j)))

omit [DecidableEq ρ] in
include hx hℓ in
theorem tendstoRel (φ : ℝ) : Tendsto (relInProof_11 D x b φ) atTop (𝓝 0) := by
  unfold relInProof_11
  have hj := tendsto_finset_sum Finset.univ fun j _ =>
    (ClosedSubmoduleSystem.rangeGtRel (fun t => (D.R.T.C Unit).inf_mem hSSIdentityMem
      (D.R.T.scale_mem_C _ _ (D.R.mem _ (aevalIffImpMap.scale (hx j) (Real.exp_pos t)))))
      (D.R.antitoneInProof_6 aevalIffImpMap (Z.model.letIBGt hℓ).bGt (Z.hxModel hℓ D.R)
        (hx j) (b j))).2 φ
  rw [Finset.sum_const_zero] at hj
  exact hj
omit [DecidableEq ρ] in
theorem tendstoGt_18 : Tendsto (relGrpOver_10 D v S) atTop
    (𝓝 (∑ i : Fin n, D.R.T.rel (D.grpOverPrimes_2.grpOver (S (i + 1)))
    (D.grpOverPrimes_2.grpOver (S i) ⊔ columnImage (fun j => v j i) D.R.T.o))) := by
  unfold relGrpOver_10
  refine tendsto_finset_sum _ fun i _ => ?_
  refine (ClosedSubmoduleSystem.tendstoGtRel_2 (D.grpOverPrimes_2.pure _).1.1 ((D.R.T.C ρ).sup_mem (D.grpOverPrimes_2.pure _).1.1
    (scalarColumnImageMembership _ hSSIdentityMem))).congr fun φ => relIdentity_112 φ _ _
include hx h in
theorem relBound_58 (hValuePos_4 : 0 ≤ ϑ) (t : ℝ) :
    D.R.T.rel ((isUnitGtElim (linearIndependentEqInl x b v (Real.exp t) ϑ).v fun i =>
        D.R.T.scale (-(linearIndependentEqInl x b v (Real.exp t) ϑ).β i)
        (D.R.U ((linearIndependentEqInl x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ)
      (low (D.grpOverPrimes_2.grpOver (S 0)) (fun i : Fin n => columnImage (fun j => v j i) D.R.T.o) ϑ) ≤
        relInProof_11 D x b (ϑ * (n + 1)) t := by
  have ho : D.R.T.o ∈ D.R.T.C Unit := hSSIdentityMem
  set A₁ := isUnitGtElim (1 : Matrix ρ ρ ℤ) fun j =>
    D.R.T.scale (Real.exp t * b j) (D.R.U ((x j).dilate (Real.exp t))) with hA₁
  set A₂ := isUnitGtElim v fun i : Fin n => D.R.T.scale (ϑ * ((i : ℕ) + 1)) D.R.T.o with hA₂
  set L := low (D.grpOverPrimes_2.grpOver (S 0)) (fun i : Fin n => columnImage (fun j => v j i) D.R.T.o) ϑ
  have hAtomBoundIdentity : A₂ ≤ D.R.T.o.pow ρ := atomBound fun i => (scalarColumnImageBound _ _).trans
    ((ClosedSubmoduleSystem.univIdentitySupIdentityEq _ ho).symm.le.trans (D.R.T.scale_le _ (by positivity) _ ClosedSubmoduleSystem.hSSIdentityMem))
  have hAtomBoundIdentity_2 : A₂ ≤ L := atomBound fun i => by
    rw [← scalarColumnImageIdentity_2 _ _ ho]
    exact le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ i) le_rfl))
  calc _ = D.R.T.rel ((A₁ ⊔ A₂) ⊓ D.R.T.o.pow ρ) L := by
        congr 2
        refine (matrixEqInl _ _ _).trans ?_
        simp only [hA₁, hA₂, linearIndependentEqInl, rootInProof, Sum.elim_inl, Sum.elim_inr, neg_neg, D.R.U_zero]
    _ ≤ D.R.T.rel (A₁ ⊓ D.R.T.o.pow ρ) L + D.R.T.rel A₂ L :=
        (D.R.T.toMeasuredSubmoduleSystem.relBound_3 (le_of_eq (by
          rw [sup_comm A₁ A₂, sup_inf_assoc_of_le A₁ hAtomBoundIdentity, sup_comm])) _).trans
          (relBound_12 _ _ _ _)
    _ = D.R.T.rel (isUnitGtElim 1 fun j => D.R.subInProof_76 (x j) (b j) t) L := by
        rw [D.R.T.rel_eq_zero_of_le hAtomBoundIdentity_2, add_zero, hA₁, matrixIdentity_334]
        rfl
    _ ≤ _ := (relBound_22 _ _ _ _).trans (Finset.sum_le_sum fun j _ => by
        refine (D.R.T.toMeasuredSubmoduleSystem.relBound _ ?_).trans
          ((D.R.T.toMeasuredSubmoduleSystem.relIdentity_21 _ _ _).trans_le
            (D.R.T.toMeasuredSubmoduleSystem.relBound _ le_sup_left))
        rw [ClosedSubmoduleSystem.subInProof, SubmoduleSystem.Sub.subDirectSumSubmodules]
        refine sup_le (le_sup_of_le_left (le_sup_of_le_left ?_)) (le_sup_of_le_right ?_)
        · rw [← D.hGrpOverIdentity_3 _ _ (hx j)]
          refine (grpOverBound_6 D.grpOverPrimes_2 (fun j' => (1 : Matrix ρ ρ ℤ) j' j) _).trans
            (D.grpOverPrimes_2.grpOver.monotone ?_)
          rw [h.zero]
          simpa [Matrix.one_apply] using
            scalarColumnImageBound_2 (1 : Matrix ρ ρ ℚ) (fun j => (Z.F (x j)).step (b j)) j
        · rw [ClosedSubmoduleSystem.nIdentity, ClosedSubmoduleSystem.univIdentitySupIdentityEq _ ho]
          exact scalarColumnImageBound _ _)
include hx h hValuePos_4 hℓ in
theorem eNNRealBound_34 (t : ℝ) : relGrpOver_10 D v S ϑ ≤
    ENNReal.ofReal (Z.J (linearIndependentEqInl x b v (Real.exp t) ϑ) - Z.Δ ℓ (linearIndependentEqInl x b v (Real.exp t) ϑ)) +
      relInProof_11 D x b (ϑ * (n + 1)) t := by
  have hs : (linearIndependentEqInl x b v (Real.exp t) ϑ).IsAdmissible PartitionPath.IsFinitelySupportedFiltration := expIsAdmissible hx t
  obtain ⟨B, hupImpl, hB⟩ := grpOverEqENNReal hℓ D hs
  rw [expIdentity_87 hx t] at hupImpl
  have hEqInProof_34 : ∀ k, D.R.T.IsPure (D.grpOverPrimes_2.grpOver (S k)) := fun k => (D.grpOverPrimes_2.pure _).1
  have hAddBound_24 : ∀ i : Fin n, columnImage (fun j => v j i) D.R.T.o ≤ D.grpOverPrimes_2.grpOver (S (i + 1)) := fun i => by
    rw [← nIdentity D.R.T.o, ← D.grpOverPrimes_2.subIdentity_2 Z.rep.mass]
    exact (grpOverBound_6 D.grpOverPrimes_2 _ _).trans (D.grpOverPrimes_2.grpOver.monotone (h.scalarColumnImageLeAdd i))
  have hB' : ∀ k ≤ n, D.R.T.scale (ϑ * k) (D.grpOverPrimes_2.grpOver (S k)) ≤ B ⊓ D.R.T.o.pow ρ := fun k hk => by
    have hk₀ : (0 : ℝ) ≤ ϑ * k := by positivity
    refine le_inf ?_ ((D.R.T.scale_le _ hk₀ _ (hEqInProof_34 k).1).trans (hEqInProof_34 k).2.1)
    have hk₁ := hupImpl (-(ϑ * k))
    rw [neg_neg] at hk₁
    refine le_trans ((ClosedSubmoduleSystem.monotoneInProof _ (hEqInProof_34 k).1 (D.grpOverPrimes_2.pure _).1.1).2
      (D.grpOverPrimes_2.grpOver.monotone (h.matrixBound_67 (valueNeZero_227 t) hValuePos_4 hk le_rfl))) hk₁
  have hle := relBound_41 hEqInProof_34 (fun i k hik hk => D.grpOverPrimes_2.grpOver.monotone (h.mono hik hk))
    (fun _ => scalarColumnImageMembership _ hSSIdentityMem) hAddBound_24 hValuePos_4.le hB'
  exact hle.trans ((D.R.T.toMeasuredSubmoduleSystem.relBound_2 _ _ _).trans
    (add_le_add ((relBound_87 _ _ _).trans hB.le) (relBound_58 (D := D) hx h hValuePos_4.le t)))
end Local

include hx h hValuePos_4 in
theorem eNNRealBound_7 (D : ∀ ℓ : Nat.Primes, Z.LocalImpl ℓ) (P : Finset Nat.Primes) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ w ∈ matrixInProof_370 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) fun k =>
      Sum.elim (fun j => FiniteMassSubmoduleSystem.rank ((Z.F (x j)).step (b j)))
        (fun i : Fin n => FiniteMassSubmoduleSystem.rank (S (i + 1)) - FiniteMassSubmoduleSystem.rank (S i)) k + ε,
      ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * relGrpOver_10 (D ℓ) v S ϑ ≤
        ENNReal.ofReal (logWeightPlusEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) + ENNReal.ofReal ε := by
  have hε₂ : 0 < ε / 2 := half_pos hε
  have hMap_296 := (tendsto_order.1 (tendsto_finset_sum P fun ℓ _ => ENNReal.Tendsto.const_mul
    (a := .ofReal (Real.log ℓ)) (tendstoRel (D := D ℓ) (b := b) hx ℓ.2 (ϑ * (n + 1)))
      (Or.inr ENNReal.ofReal_ne_top))).2
      (ENNReal.ofReal (ε / 2)) (by simpa using hε₂)
  obtain ⟨t, ht₁, ht₂⟩ := (hMap_296.and (Filter.eventually_all.2 fun j => (tendsto_order.1
    (tendstoGtStep_10 (Z.F (x j)) (b j) (c := ϑ * n + 1) (by positivity))).2 _
      (lt_add_of_pos_right _ hε))).exists
  set s := linearIndependentEqInl x b v (Real.exp t) ϑ
  have hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration := expIsAdmissible hx t
  obtain ⟨sh, w, hsh, hw, hLogNonneg_2⟩ := Z.model.primeDefectAxioms.star s hs (P.map (.subtype _))
    (fun _ hℓ => (Finset.mem_map.1 hℓ).elim fun p hp => hp.2 ▸ p.2) (ε / 2) hε₂
  have hEDistinct : ∀ β', jd (Matrix.fromCols 1 v) (elimInProof_74 n (fun j => Z.F (x j)) (expExpPos_3 t))
      (rootInProof n b (expExpPos_3 t) ϑ) + ∑ i, sh i * (β' i - rootInProof n b (expExpPos_3 t) ϑ i) ≤
        jd (Matrix.fromCols 1 v) (elimInProof_74 n (fun j => Z.F (x j)) (expExpPos_3 t)) β' := fun β' => by
    have e := hsh β'
    dsimp only at e
    rw [repDegGt hs, repDegGt (s := s.withShifts β') hs] at e
    rw [← expIdentity_87 hx t]
    exact e
  refine ⟨w, wMemMatrix hw fun k => ?_, ?_⟩
  · rcases k with j | i
    · exact (h.inlLeStep (valueNeZero_227 t) hValuePos_4 Z.rep.mass hEDistinct j).trans (ht₂ j).le
    · exact (h.inrLeAdd (valueNeZero_227 t) hValuePos_4 Z.rep.mass hEDistinct i).trans (le_add_of_nonneg_right hε.le)
  calc _ ≤ ENNReal.ofReal (∑ ℓ ∈ P, Real.log ℓ * (Z.J s - Z.Δ ℓ s)) +
        ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * relInProof_11 (D ℓ) x b (ϑ * (n + 1)) t := by
        rw [ENNReal.ofReal_sum_of_nonneg fun (ℓ : Nat.Primes) _ => mul_nonneg
          (Real.log_natCast_nonneg _) (sub_nonneg.2 (Z.model.primeDefectAxioms.le ℓ ℓ.2 _ hs)),
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ℓ _ => ?_
        rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ← mul_add]
        gcongr
        exact eNNRealBound_34 (D := D ℓ) hx h hValuePos_4 ℓ.2 t
    _ ≤ ENNReal.ofReal (logWeightPlusEntropy _ w + ε / 2) +
        ENNReal.ofReal (ε / 2) := add_le_add (ENNReal.ofReal_le_ofReal
          ((Finset.sum_map P (.subtype _) fun ℓ : ℕ => Real.log ℓ * (Z.J s - Z.Δ ℓ s)).symm.trans_le
            hLogNonneg_2)) ht₁.le
    _ ≤ _ := by
        refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
        rw [add_assoc, ← ENNReal.ofReal_add hε₂.le hε₂.le, add_halves]
        rfl
end SupCommLeSupOfLeLeftTheory
end ArithmeticProofFramework
