module

public import P.Framework.GaussianModels.CentralLimitModels.PowerInvariantGaussianModel
public import P.Framework.GaussianModels.CentralLimitModels.LimConstAddLe
import P.Framework.GaussianModels.CentralLimitModels.MeasureEqProd

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.AntitoneIoiTheory
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false

section IsCMCondition
variable {N : Type} [CoordinateAlphabet N] {Q : PartitionPath N → Prop} {f : ColumnFunctional N} {x x' : PartitionPath N}

theorem isAdmissibleInProof_5 (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (FilteredColumnSystem.twoColumnTest x x' ϑ).IsAdmissible Q :=
  ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
theorem addIdentity_245 (h : ColumnFunctionalAxioms Q f) (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    f (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + f (FilteredColumnSystem.twoColumnTest x' x (-ϑ)) := by
  have r := h.raise (FilteredColumnSystem.twoColumnTest x' x (-ϑ)) ϑ (isAdmissibleInProof_5 hx' hx _)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at r
  rw [add_comm, ← r]
  have v := isAdmissibleInProof_5 hx' hx (-ϑ)
  have v' := isAdmissibleInProof_5 hx hx' ϑ
  refine le_antisymm (h.mono _ _ 1 1 (.of fun i j => if i = !j then 1 else 0) ⟨v.1, v.2⟩ v'
    (mul_one 1) (mul_one 1) ?_ ?_) (h.mono _ _ 1 1 (.of fun i j => if i = !j then 1 else 0) v'
      ⟨v.1, v.2⟩ (mul_one 1) (mul_one 1) ?_ ?_)
  all_goals first
    | ext _ j; rw [Matrix.one_mul, Matrix.mul_apply]; cases j <;> simp [FilteredColumnSystem.twoColumnTest, FilteredColumnSystem.withShifts]
    | intro i j; cases i <;> cases j <;> simp [FilteredColumnSystem.twoColumnTest, FilteredColumnSystem.withShifts]
variable (f x x') in
def completionIdentity (ϑ : ℝ) : ℝ := (f (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ) + (f (FilteredColumnSystem.twoColumnTest x' x ϑ) - ϑ)

private theorem computableGt_12 (φ : PartitionPath N → PartitionPath N) (ϑ : ℝ) :
    (FilteredColumnSystem.twoColumnTest x x' ϑ).mapLabels φ = FilteredColumnSystem.twoColumnTest (φ x) (φ x') ϑ := by
  unfold FilteredColumnSystem.mapLabels FilteredColumnSystem.twoColumnTest
  congr 1
  funext b
  cases b <;> rfl

theorem completionIdentityIdentity_13 : completionIdentity f x x' = completionIdentity f x' x :=
  funext fun _ => add_comm _ _
theorem completionIdentityIdentity_9 (h : ColumnFunctionalAxioms Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (SampleSpace N)}
    (hg : IsRenaming g) : completionIdentity f (x.move g) (x'.move g) = completionIdentity f x x' := by
  funext ϑ
  simp only [completionIdentity, ← h.move _ g (isAdmissibleInProof_5 hx hx' ϑ) hg, ← h.move _ g (isAdmissibleInProof_5 hx' hx ϑ) hg,
    computableGt_12]
theorem completionIdentityIdentity_2 (h : ColumnFunctionalAxioms Q f) (hx : Q x) (hx' : Q x') {I I' : Finset N} (hI : x.IsFiltrationOn I)
    (hI' : x'.IsFiltrationOn I) {w : PartitionPath N} (hw : Q w) (hw' : w.IsFiltrationOn I') (hd : Disjoint I I') :
    completionIdentity f (x.add w) (x'.add w) = completionIdentity f x x' := by
  funext ϑ
  simp only [completionIdentity, ← h.context _ I I' w (isAdmissibleInProof_5 hx hx' ϑ)
      (fun b => by cases b; exacts [hI, hI']) hw hw' hd,
    ← h.context _ I I' w (isAdmissibleInProof_5 hx' hx ϑ) (fun b => by cases b; exacts [hI', hI]) hw hw' hd,
    computableGt_12]
variable [DecidableEq N]

theorem maxIdentity_2 (R : ClosedSubUZeroData Q f) (h : ColumnFunctionalAxioms Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X}
    (hn : n.pt.1 = R.U x) (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) :
    L2Point.shiftedRelativeRank n n' ϑ = f (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ := by
  have p : R.T.scale (-ϑ) (R.U x') = (ShiftLattice.shift ϑ n'.pt).1 := by
    rw [← hn', R.T.scale_eq_shift_neg, neg_neg]
    try rfl
  rw [← R.relEqENNReal_9 hx hx' h, ← hn, p, LatticeSystem.relEqENNReal_2,
    ENNReal.toReal_ofReal (RealValuedLattice.relNonneg _ _)]
  rfl
theorem completionIdentityEqAdd (R : ClosedSubUZeroData Q f) (h : ColumnFunctionalAxioms Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X}
    (hn : n.pt.1 = R.U x) (hn' : n'.pt.1 = R.U x') :
    completionIdentity f x x' = fun ϑ => L2Point.shiftedRelativeRank n n' ϑ + L2Point.shiftedRelativeRank n' n ϑ := by
  funext ϑ
  simp only [completionIdentity, maxIdentity_2 R h hx hx' hn hn', maxIdentity_2 R h hx' hx hn' hn]
end IsCMCondition

section MonotoneColIsModularLatticeData
variable {L : Type*} [Lattice L] [ShiftLattice L] (F G : L2Point L)
theorem valueNonneg_34 (r : ℝ) : 0 ≤ L2Point.shiftedRelativeRank F G r := RealValuedLattice.relNonneg _ _
theorem antitoneInProof_3 : Antitone (L2Point.shiftedRelativeRank F G) :=
  fun _ _ hr => RealValuedLattice.relBound _ (G.monotoneGtShift hr)
theorem distEqIoi_4 :
    dist F G ^ 2 = 2 * ∫ r in Ioi (0 : ℝ), (L2Point.shiftedRelativeRank F G r + L2Point.shiftedRelativeRank G F r) := by
  rw [L2Point.distEqIoi, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi
    fun r _ => add_nonneg (valueNonneg_34 F G r) (valueNonneg_34 G F r)))]
end MonotoneColIsModularLatticeData

section Cube
variable {q : ℕ} {I : Finset MixedAlphabetIndex} {x : Bool → PartitionPath MixedAlphabetIndex}

variable (x) in
def expIdentity (A : Finset (Fin q)) (s : Fin q → Bool) : PartitionPath MixedAlphabetIndex :=
  PartitionPath.mprInProof A fun i => (x (s i)).mvPolynomialIffAeval_2 i

variable (I) in
def detGtFromBlocks (A : Finset (Fin q)) : Finset MixedAlphabetIndex := A.biUnion fun i => I.image (MixedAlphabetIndex.supIdentity i)

private theorem disjointImage_2 {i j : Fin q} (h : i ≠ j) :
    Disjoint (I.image (MixedAlphabetIndex.supIdentity i)) (I.image (MixedAlphabetIndex.supIdentity j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact h (Fin.ext (MixedAlphabetIndex.supIdentityIff e).1.symm)
theorem disjointImage_3 {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (MixedAlphabetIndex.supIdentity i)) (detGtFromBlocks I A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => disjointImage_2 (j := j) fun e => h (e ▸ hj)
theorem expIdentityIdentity_17 (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    expIdentity x (insert i A) s = ((x (s i)).mvPolynomialIffAeval_2 i).add (expIdentity x A s) :=
  PartitionPath.insertIdentity A i _
theorem expIdentityIdentity_11 {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    expIdentity x A (Function.update s i b) = expIdentity x A s := by
  unfold expIdentity PartitionPath.mprInProof
  funext t
  have e : ∀ j ∈ A, (x (Function.update s i b j)).mvPolynomialIffAeval_2 j t = (x (s j)).mvPolynomialIffAeval_2 j t :=
    fun j hj => by rw [Function.update_of_ne (a := j) (a' := i) fun e => h (e ▸ hj)]
  split_ifs
  exacts [Finset.sup_congr rfl e, Finset.inf_congr rfl e]
variable (hx : ∀ b, (x b).IsFiltrationOn I)
include hx

theorem expIdentity_79 (A : Finset (Fin q)) (s : Fin q → Bool) : (expIdentity x A s).IsFiltrationOn (detGtFromBlocks I A) :=
  PartitionPath.biUnionInProof A _ _ (fun i _ => (hx _).mvPolynomialIffAeval_2 i) fun _ _ _ _ => disjointImage_2
variable {f : ColumnFunctional MixedAlphabetIndex} (h : ColumnFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration f)
include h

theorem completionIdentityIdentity_10 (c : ℕ) (b : Bool) :
    completionIdentity f ((x b).mvPolynomialIffAeval_2 c) ((x !b).mvPolynomialIffAeval_2 c) = completionIdentity f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := moveIdentity_5 c I
  rw [hg _ (hx b), hg _ (hx !b), completionIdentityIdentity_9 h ⟨_, hx b⟩ ⟨_, hx !b⟩ g.2]
  cases b
  exacts [completionIdentityIdentity_13, rfl]
theorem completionIdentityIdentity_11 (s : Fin q → Bool) (i : Fin q) :
    completionIdentity f (expIdentity x Finset.univ s) (expIdentity x Finset.univ (Function.update s i !s i)) =
      completionIdentity f (x true) (x false) := by
  have hi := Finset.notMem_erase i Finset.univ
  rw [← Finset.insert_erase (Finset.mem_univ i), expIdentityIdentity_17, expIdentityIdentity_17, Function.update_self,
    expIdentityIdentity_11 hi, completionIdentityIdentity_2 h ⟨_, (hx _).mvPolynomialIffAeval_2 i⟩ ⟨_, (hx _).mvPolynomialIffAeval_2 i⟩ ((hx _).mvPolynomialIffAeval_2 i)
      ((hx _).mvPolynomialIffAeval_2 i) ⟨_, expIdentity_79 hx _ s⟩ (expIdentity_79 hx _ s) (disjointImage_3 hi)]
  exact completionIdentityIdentity_10 hx h i (s i)
end Cube

section Zero
variable (Z : PowerInvariantGaussianModel) {x x' : PartitionPath MixedAlphabetIndex}

theorem distIdentity_98 (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (ϑ : ℝ) :
    Z.J (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + gaussianPositivePart (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, hc⟩ := Z.normal x x' hx hx'
  have law : L2Filtration.jointRankMeasure (Z.F x) (Z.F x') = measureInProof_5 p q r :=
    L2Filtration.genMeasurableSpaceEq fun a b => by rw [L2Filtration.jointRankMeasure_Ici_prod_Ici, realIdentity_2, ← hc a b]; rfl
  have hd : dist (Z.F x) (Z.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 := by
    rw [L2Filtration.dist_sq_eq_integral_sq_sub, law, integralEqPow]
  rw [Z.rep.withLpIdentity aevalIffImpMap Z.model hx hx' ϑ, law, maxIdentity_6 hd]
theorem completionIdentityEqDist (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) :
    completionIdentity Z.J x x' = fun ϑ => 2 * gaussianPositivePart (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [completionIdentity, distIdentity_98 Z hx hx', distIdentity_98 Z hx' hx, dist_comm]
  ring
theorem distIdentity_86 {I I' : Finset MixedAlphabetIndex} {y y' : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I)
    (hy : y.IsFiltrationOn I') (hy' : y'.IsFiltrationOn I') (hd : Disjoint I I') :
    dist (Z.F (x.add y)) (Z.F (x'.add y')) ^ 2 =
      dist (Z.F x) (Z.F x') ^ 2 + dist (Z.F y) (Z.F y') ^ 2 := by
  rw [Z.add I I' x y hx hy hd, Z.add I I' x' y' hx' hy' hd]
  exact FiniteMassSubmoduleSystem.Indep.distIdentity_29 (Z.prod.pEqZero hd) (SubmoduleSystem.submoduleSystemGt _) (SubmoduleSystem.submoduleSystemGt _) Z.rep.mass
    (fun a => .gen ⟨x, a, ⟨I, hx⟩, hx, rfl⟩) (fun a => .gen ⟨y, a, ⟨I', hy⟩, hy, rfl⟩)
    (fun a => .gen ⟨x', a, ⟨I, hx'⟩, hx', rfl⟩) (fun a => .gen ⟨y', a, ⟨I', hy'⟩, hy', rfl⟩)
    ((Z.rep.addEqRange aevalIffImpMap Z.model ⟨I, hx⟩).1.trans
      (Z.rep.addEqRange aevalIffImpMap Z.model ⟨I, hx'⟩).1.symm)
theorem integrableOnEqIoi_3 (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) : IntegrableOn (completionIdentity Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, completionIdentity Z.J x x' ϑ :=
  Z.rep.integrableOnEqIoi aevalIffImpMap Z.model hx hx'
theorem distEqCard {q : ℕ} {I : Finset MixedAlphabetIndex} {x : Bool → PartitionPath MixedAlphabetIndex} (hx : ∀ b, (x b).IsFiltrationOn I)
    (A : Finset (Fin q)) (s : Fin q → Bool) :
    dist (Z.F (expIdentity x A s)) (Z.F (expIdentity x A fun i => !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [expIdentity, PartitionPath.emptyEqAevalIff]
  | insert i A hi ih =>
    simp only [expIdentityIdentity_17]
    rw [distIdentity_86 Z ((hx (s i)).mvPolynomialIffAeval_2 i) ((hx !s i).mvPolynomialIffAeval_2 i) (expIdentity_79 hx A s)
      (expIdentity_79 hx A _) (disjointImage_3 hi), ih,
      (integrableOnEqIoi_3 Z ⟨_, (hx (s i)).mvPolynomialIffAeval_2 i⟩ ⟨_, (hx !s i).mvPolynomialIffAeval_2 i⟩).2,
      completionIdentityIdentity_10 hx Z.model.columnFunctionalAxioms i (s i), ← (integrableOnEqIoi_3 Z ⟨_, hx true⟩ ⟨_, hx false⟩).2,
      Finset.card_insert_of_notMem hi]
    push_cast
    ring
end Zero

section Prime
variable (Z : PowerInvariantGaussianModel) {ℓ : ℕ} (hℓ : ℓ.Prime) {x x' : PartitionPath MixedAlphabetIndex}
include hℓ

theorem logLeC_2 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FilteredColumnSystem MixedAlphabetIndex ρ κ}
    (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) {C : ℝ} (hC : ∀ sh w, IsRowAllocation s.v sh w → logWeightPlusEntropy s.v w ≤ C) :
    Real.log ℓ * (Z.J s - Z.Δ ℓ s) ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.primeDefectAxioms.star s hs {ℓ}
    (by simpa using hℓ) ε hε
  rw [Finset.sum_singleton] at le
  linarith [hC sh w hw]
theorem completionIdentityBound_2 (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (ϑ : ℝ) :
    completionIdentity Z.J x x' ϑ - 2 ≤ completionIdentity (Z.Δ ℓ) x x' ϑ := by
  have c := fun (y y' : PartitionPath MixedAlphabetIndex) (hy : y.IsFinitelySupportedFiltration) (hy' : y'.IsFinitelySupportedFiltration) =>
    logLeC_2 Z hℓ (isAdmissibleInProof_5 hy hy' ϑ) (C := Real.log 2) fun sh w hw => by
      have row := hw.row ()
      simp only [Fintype.sum_bool] at row
      have existsNeZeroInjective := Real.binEntropy_le_log_two (p := w () true)
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← row, add_sub_cancel_left] at existsNeZeroInjective
      simpa [logWeightPlusEntropy, FilteredColumnSystem.twoColumnTest, Fintype.sum_bool, Finset.univ_unique] using existsNeZeroInjective
  have two : Real.log 2 ≤ Real.log ℓ := Real.log_le_log two_pos (by exact_mod_cast hℓ.two_le)
  have hLogEqLogPos_2 : 0 < Real.log ℓ := (Real.log_pos one_lt_two).trans_le two
  have := c x x' hx hx'
  have := c x' x hx' hx
  simp only [completionIdentity]
  nlinarith
variable (R : ClosedSubUZeroData PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ))
include R

theorem integrableOnEqIoi_2 : ∃ n : {x : PartitionPath MixedAlphabetIndex // x.IsFinitelySupportedFiltration} → R.T.X, ∀ x x',
    IntegrableOn (completionIdentity (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧ Antitone (completionIdentity (Z.Δ ℓ) x.1 x'.1) ∧
      (∀ ϑ, 0 ≤ completionIdentity (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
        dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, completionIdentity (Z.Δ ℓ) x.1 x'.1 ϑ := by
  choose pt hptImpl using fun y : {x : PartitionPath MixedAlphabetIndex // x.IsFinitelySupportedFiltration} =>
    R.cDistinct aevalIffImpMap Z.model (Z.model.letIBGt hℓ) y.2
  refine ⟨pt, fun y y' => ?_⟩
  rw [completionIdentityEqAdd R (Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ) y.2 y'.2 (hptImpl y).1 (hptImpl y').1]
  exact ⟨(L2Point.integrableOnIoi _ _).add (L2Point.integrableOnIoi _ _),
    (antitoneInProof_3 _ _).add (antitoneInProof_3 _ _), fun _ => add_nonneg (valueNonneg_34 _ _ _)
      (valueNonneg_34 _ _ _), distEqIoi_4 _ _⟩
theorem ioiBound_6 {I : Finset MixedAlphabetIndex} {x : Bool → PartitionPath MixedAlphabetIndex} (hx : ∀ b, (x b).IsFiltrationOn I) :
    ∫ ϑ in Ioi 0, completionIdentity Z.J (x true) (x false) ϑ ≤
      ∫ ϑ in Ioi 0, completionIdentity (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨pts, hpts⟩ := integrableOnEqIoi_2 Z hℓ R
  have plus : ∀ b, (x b).IsFinitelySupportedFiltration := fun b => ⟨I, hx b⟩
  have cont : Continuous (completionIdentity Z.J (x true) (x false)) := by
    rw [completionIdentityEqDist Z (plus true) (plus false)]
    exact continuous_const.mul (continuousInProof_20 _)
  refine ioiLeA (integrableOnEqIoi_3 Z (plus true) (plus false)).1 fun n hn ξ hξ => ?_
  have valuationIdentity_7 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have pc : ∀ s : Fin (n ^ 2) → Bool, (expIdentity x Finset.univ s).IsFinitelySupportedFiltration :=
    fun s => ⟨_, expIdentity_79 hx _ s⟩
  have diag : ∀ s : Fin (n ^ 2) → Bool,
      2 * ((n : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, completionIdentity Z.J (x true) (x false) t) - 2 * n * ξ) ≤
        dist (pts ⟨_, pc s⟩) (pts ⟨_, pc fun i => !s i⟩) ^ 2 := fun s => by
    obtain ⟨int, -, nn, hsq⟩ := hpts ⟨_, pc s⟩ ⟨_, pc fun i => !s i⟩
    have supportEqUpdate : dist (Z.F (expIdentity x Finset.univ s)) (Z.F (expIdentity x Finset.univ fun i => !s i)) =
        n * dist (Z.F (x true)) (Z.F (x false)) :=
      (sq_eq_sq₀ dist_nonneg (mul_nonneg valuationIdentity_7.le dist_nonneg)).1 (by
        rw [distEqCard Z hx, Finset.card_univ, Fintype.card_fin]; push_cast; ring)
    have low := integralLeIoi cont int nn valuationIdentity_7 hξ fun t => by
      have g := completionIdentityBound_2 Z hℓ (pc s) (pc fun i => !s i) (n * t)
      simp only [completionIdentityEqDist Z (pc _) (pc _), supportEqUpdate, mulIdentity_184 valuationIdentity_7.le] at g
      simp only [completionIdentityEqDist Z (plus true) (plus false)]
      linarith
    rw [hsq]
    linarith
  have key := (Finset.sum_le_sum fun s _ => diag s).trans
    ((IsCompleteCAT0.distBound_119 _ fun s => pts ⟨_, pc s⟩).trans_eq
      (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by
        rw [(hpts ⟨_, pc s⟩ ⟨_, pc _⟩).2.2.2, completionIdentityIdentity_11 hx (Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ)]))
  simp at key
  nlinarith
theorem hxModelEq (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) {ϑ : ℝ} (hValuePos_4 : 0 ≤ ϑ) :
    Z.Δ ℓ (FilteredColumnSystem.twoColumnTest x x' ϑ) = Z.J (FilteredColumnSystem.twoColumnTest x x' ϑ) := by
  obtain ⟨I, hI⟩ := PartitionPath.polynomialNeNum (fun b : Bool => if b then x else x')
    fun b => by cases b; exacts [hx', hx]
  obtain ⟨pts, hpts⟩ := integrableOnEqIoi_2 Z hℓ R
  have le (t : ℝ) := And.intro (Z.model.primeDefectAxioms.le ℓ hℓ _ (isAdmissibleInProof_5 hx hx' t))
    (Z.model.primeDefectAxioms.le ℓ hℓ _ (isAdmissibleInProof_5 hx' hx t))
  have e := volumeRestrictEq (hpts ⟨x, hx⟩ ⟨x', hx'⟩).1 (integrableOnEqIoi_3 Z hx hx').1
    (fun t => add_le_add (sub_le_sub_right (le t).1 _) (sub_le_sub_right (le t).2 _))
    (ioiBound_6 Z hℓ R hI) (hpts ⟨x, hx⟩ ⟨x', hx'⟩).2.1 (by
      rw [completionIdentityEqDist Z hx hx']
      exact continuous_const.mul (continuousInProof_20 _)) hValuePos_4
  have := le ϑ
  simp only [completionIdentity] at e
  linarith [this.1, this.2]
end Prime

end ArithmeticProofFramework.AntitoneIoiTheory
